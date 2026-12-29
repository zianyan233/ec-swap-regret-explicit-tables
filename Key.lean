import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite certificates for a deviation kernel and price construction. -/
namespace SwapTable
open Finset

variable {I F A : Type} [Fintype I] [Fintype F] [Fintype A]

/-- On a single row, a separable score with a common offset is
dominated in expectation under *any* plan coupling. -/
theorem minorant (u x : F → ℝ) (q : F → F → ℝ)
    (price : F → ℝ) (b : ℝ)
    (hx : ∀ f, 0 ≤ x f) (one : ∑ f, x f = 1)
    (offset : ∀ f, b ≤ (∑ g, q f g * u g) - price f) :
    b + (∑ f, x f * price f) - (∑ f, x f * u f) ≤
    (∑ f, x f * (∑ g, q f g * u g)) - (∑ f, x f * u f) := by
  have h := sum_le_sum (s := univ) fun f _ =>
    mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp (offset f)) (hx f)
  simp only [mul_add, sum_add_distrib, ← sum_mul, one, one_mul] at h
  exact sub_le_sub h le_rfl

/-- Realization of a row by contextwise payments. -/
theorem implement (p z r w : I → ℝ) (b S : ℝ)
    (pos : ∀ i, p i ≠ 0) (mass : ∑ i, p i = 1)
    (table : ∀ i, S * w i = b + z i / p i - r i) :
    S * ∑ i, p i * w i = b + (∑ i, z i) - ∑ i, p i * r i := by
  calc
    _ = ∑ i, (p i * b + z i - p i * r i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_left_comm, table, mul_sub, mul_add, mul_div_cancel₀ _ (pos i)]
    _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, mass, one_mul]

/-- The same deviation distribution must work for all rows at the given plan. -/
theorem cap (u : I → F → ℝ) (w μ : I → ℝ) (q : F → ℝ) (a : F)
    (hm : ∀ i, 0 ≤ μ i) (hq : ∀ b, 0 ≤ q b) (one : ∑ b, q b = 1)
    (br : ∀ b, ∑ i, μ i * u i b ≤ ∑ i, μ i * u i a)
    (row : ∀ i, w i ≤ (∑ b, q b * u i b) - u i a) :
    ∑ i, μ i * w i ≤ 0 := by
  calc
    _ ≤ ∑ i, μ i * ((∑ b, q b * u i b) - u i a) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row i) (hm i)
    _ = (∑ b, q b * ∑ i, μ i * u i b) - ∑ i, μ i * u i a := by
      simp only [mul_sub, sum_sub_distrib, mul_sum]
      rw [sum_comm]
      congr 1
      exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ (∑ b, q b * ∑ i, μ i * u i a) - ∑ i, μ i * u i a :=
      sub_le_sub (sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (br b) (hq b)) le_rfl
    _ = 0 := by rw [← sum_mul, one, one_mul, sub_self]

/-- Scalar potential estimate, including a sign change across zero. -/
theorem step (x y : ℝ) :
    max (x+y) 0 ^ 2 ≤ max x 0 ^ 2 + 2 * max x 0 * y + y^2 := by
  rcases le_total 0 (x+y) with h|h
  · rw [max_eq_left h]
    rcases le_total 0 x with e|e
    · rw [max_eq_left e]; exact le_of_eq (by ring)
    · rw [max_eq_right e]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg e h, mul_nonpos_of_nonpos_of_nonneg e
        (show 0 ≤ y by linarith)]
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (max x 0 + y)]

/-- Positive residual weighting makes the first-order term vanish, even at zero mass. -/
theorem cancel (x y : A → ℝ) (v : ℝ)
    (avg : (∑ a, max (x a) 0) * v = ∑ a, max (x a) 0 * y a) :
    ∑ a, max (x a) 0 * (y a - v) = 0 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, avg, sub_self]

/-- Potential for one block of options, with the increments already centered. -/
theorem potential (δ : ℕ → A → ℝ) (M : ℝ) (K : ℕ)
    (bd : ∀ k < K, ∀ a, δ k a ^ 2 ≤ M^2)
    (orth : ∀ k < K, ∑ a, max (∑ j ∈ range k, δ j a) 0 * δ k a = 0) :
    (∑ a, max (∑ j ∈ range K, δ j a) 0 ^ 2) ≤
      (K : ℝ) * (Fintype.card A : ℝ) * M^2 := by
  induction K with
  | zero => simp
  | succ k ih =>
    specialize ih (fun j hj => bd j (Nat.lt_succ_of_lt hj))
      (fun j hj => orth j (Nat.lt_succ_of_lt hj))
    let x := fun a => ∑ j ∈ range k, δ j a
    calc
      _ ≤ ∑ a, (max (x a) 0 ^ 2 + 2 * (max (x a) 0 * δ k a) + M^2) := by
        apply sum_le_sum
        intro a _
        rw [sum_range_succ]
        have h := step (x a) (δ k a)
        rw [mul_assoc 2] at h
        exact h.trans (add_le_add_right (bd k (Nat.lt_succ_self k) a) _)
      _ = (∑ a, max (x a) 0 ^ 2) + (Fintype.card A : ℝ) * M^2 := by
        have h : ∑ a, max (x a) 0 * δ k a = 0 := orth k (Nat.lt_succ_self k)
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, h]
        simp
      _ ≤ _ := by
        rw [Nat.cast_succ]
        unfold x
        linarith

theorem option_bound (δ : ℕ → A → ℝ) (M L : ℝ) (K : ℕ) (a : A)
    (bd : ∀ k < K, ∀ b, δ k b ^ 2 ≤ M^2)
    (orth : ∀ k < K, ∑ b, max (∑ j ∈ range k, δ j b) 0 * δ k b = 0)
    (pos : 0 ≤ L) (budget : (K : ℝ) * Fintype.card A * M^2 ≤ L^2) :
    ∑ k ∈ range K, δ k a ≤ L := by
  have h := (potential δ M K bd orth).trans budget
  have z : max (∑ j ∈ range K, δ j a) 0 ^ 2 ≤ L^2 :=
    (single_le_sum (f := fun b => max (∑ j ∈ range K, δ j b) 0 ^ 2)
      (fun b _ => sq_nonneg _) (mem_univ a)).trans h
  exact (le_max_left _ (0 : ℝ)).trans (by nlinarith)

end SwapTable

namespace SwapTable
open Finset

variable {I F B : Type} [Fintype I] [Fintype F] [Fintype B]

/-- Simultaneously removing cell surpluses: one deduction per cell; a
plan cannot be cut below zero. Each individual deduction is honored,
but overlap is charged at most once per deduction. -/
theorem clip (old : F → ℝ) (cut : F → B → ℝ)
    (nonneg : ∀ f b, 0 ≤ cut f b) (small : ∀ f b, cut f b ≤ old f)
    (pos : ∀ f, 0 ≤ old f) :
    let kept := fun f => max (old f - ∑ b, cut f b) 0
    (∀ f, 0 ≤ kept f ∧ kept f ≤ old f) ∧
    (∀ f b, kept f ≤ old f - cut f b) ∧
    (∑ f, old f) - (∑ f, kept f) ≤ ∑ b, ∑ f, cut f b := by
  intro kept
  refine ⟨fun f => ⟨le_max_right _ _, max_le ?_ (pos f)⟩, fun f b =>
    max_le ?_ (sub_nonneg.mpr (small f b)), ?_⟩
  · exact sub_le_self _ (sum_nonneg fun b _ => nonneg f b)
  · exact sub_le_sub le_rfl (single_le_sum (f := cut f) (fun j _ => nonneg f j) (mem_univ b))
  · rw [← sum_sub_distrib, sum_comm (f := fun b f => cut f b)]
    apply sum_le_sum
    intro f _
    have h : old f - ∑ b, cut f b ≤ kept f := le_max_left _ _
    linarith

/-- The part of two masses outside a shared submeasure costs at most twice
its mass. The test can depend on an arbitrary whole-plan swap. -/
theorem refill (old new kept v : F → ℝ)
    (ho : ∀ f, kept f ≤ old f) (hn : ∀ f, kept f ≤ new f)
    (same : ∑ f, new f = ∑ f, old f) (box : ∀ f, -1 ≤ v f ∧ v f ≤ 1) :
    ∑ f, new f * v f ≤ (∑ f, old f * v f) + 2 * (∑ f, old f - ∑ f, kept f) := by
  have h : ∑ f, (new f * v f - old f * v f) ≤
      ∑ f, ((new f - kept f) + (old f - kept f)) := by
    apply sum_le_sum
    intro f _
    nlinarith [mul_nonneg (sub_nonneg.mpr (hn f)) (sub_nonneg.mpr (box f).2),
      mul_nonneg (sub_nonneg.mpr (ho f)) (sub_nonneg.mpr (box f).1)]
  simp only [sum_add_distrib, sum_sub_distrib, same] at h
  linarith

/-- Lower bound for the best score. Counts are in units of auxiliary
rounds. The comparator identity is for one simultaneous choice of a
whole-plan swap and all deficit prices. -/
theorem lower (K : ℕ) (hk : 0 < (K : ℝ)) (L R base best : ℝ)
    (old new kept v : I → F → ℝ) (score : ℕ → ℝ) (δ : B → ℕ → ℝ)
    (ho : ∀ i f, kept i f ≤ old i f) (hn : ∀ i f, kept i f ≤ new i f)
    (same : ∀ i, ∑ f, new i f = ∑ f, old i f)
    (box : ∀ i f, -1 ≤ v i f ∧ v i f ≤ 1)
    (swap : (K : ℝ) * (R + base) ≤ ∑ i, ∑ f, new i f * v i f)
    (price : ℝ)
    (repair : 2 * (∑ i, ((∑ f, old i f) - ∑ f, kept i f)) ≤ price)
    (identity : (∑ b, ∑ k ∈ range K, δ b k) =
      (∑ i, ∑ f, old i f * v i f) + price - (K : ℝ) * base - ∑ k ∈ range K, score k)
    (block : ∀ b, ∑ k ∈ range K, δ b k ≤ L)
    (budget : (Fintype.card B : ℝ) * L ≤ K)
    (pick : ∀ k < K, score k ≤ best) :
    R - 1 ≤ best := by
  have h := sum_le_sum (s := (univ : Finset I))
    fun i _ => refill (old i) (new i) (kept i) (v i) (ho i) (hn i) (same i) (box i)
  rw [sum_add_distrib, ← mul_sum] at h
  have g := sum_le_sum (s := (univ : Finset B)) fun b _ => block b
  have t := sum_le_sum (s := range K) fun k h => pick k (mem_range.mp h)
  simp only [sum_const, card_univ, card_range, nsmul_eq_mul] at g t
  apply le_of_mul_le_mul_left _ hk
  linarith

/-- At positive scale the lower certificate and the common-kernel upper
certificate give excess against *each* commitment and best response. -/
theorem excess (u : I → F → ℝ) (pay : I → F → ℝ) (q : F → F → ℝ)
    (S R total : ℝ) (hs : 0 < S) (lowerScore : R - 1 ≤ S * total)
    (hq : ∀ a b, 0 ≤ q a b) (one : ∀ a, ∑ b, q a b = 1)
    (row : ∀ i a, S * pay i a ≤ (∑ b, q a b * u i b) - u i a)
    (μ : I → ℝ) (hm : ∀ i, 0 ≤ μ i) (a : F)
    (br : ∀ b, ∑ i, μ i * u i b ≤ ∑ i, μ i * u i a) :
    (R - 1) / S ≤ total - (Fintype.card I : ℝ) * ∑ i, μ i * pay i a := by
  have h := cap u (fun i => S * pay i a) μ (q a) a hm (hq a) (one a) br
    (fun i => row i a)
  have z : S * (∑ i, μ i * pay i a) ≤ 0 := by
    rw [mul_sum]
    simpa only [mul_left_comm S] using h
  have v := nonpos_of_mul_nonpos_right z hs
  have g := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) v
  exact le_trans (b := total) ((div_le_iff₀ hs).mpr (by rw [mul_comm]; exact lowerScore))
    (by linarith)

end SwapTable

#print axioms SwapTable.cap
#print axioms SwapTable.step
#print axioms SwapTable.cancel
#print axioms SwapTable.potential
#print axioms SwapTable.option_bound
#print axioms SwapTable.refill
#print axioms SwapTable.lower
#print axioms SwapTable.excess
#print axioms SwapTable.clip
#print axioms SwapTable.minorant
#print axioms SwapTable.implement
