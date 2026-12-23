import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Wenzl's recursion in an algebra with Temperley–Lieb relations

Let `A` be an algebra over a commutative ring with elements `e i`, `i < N`, that satisfy the
relations of Temperley and Lieb with loop value `δ`, and let `Δ` be the sequence with `Δ 0 = 1`,
`Δ 1 = δ`, `Δ (k + 2) = δ * Δ (k + 1) - Δ k`. If `f` obeys Wenzl's recursion and the `Δ k` that are
inverted are units, then `f (n + 1)` is an idempotent killed on both sides by `e i` for `i < n`,
congruent to `1` modulo the two-sided ideal of these `e i`.
-/

namespace Canon.TemperleyLieb

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The relations of Temperley and Lieb with loop value `δ` on `e i`, `i < N`. -/
structure IsTLFamily (δ : R) (N : ℕ) (e : ℕ → A) : Prop where
  sq : ∀ i < N, e i * e i = δ • e i
  up : ∀ i, i + 1 < N → e i * e (i + 1) * e i = e i
  down : ∀ i, i + 1 < N → e (i + 1) * e i * e (i + 1) = e (i + 1)
  comm : ∀ i j, i + 2 ≤ j → j < N → e i * e j = e j * e i

variable {δ : R} {N : ℕ} {e : ℕ → A} {Δ : ℕ → R} {f : ℕ → A}

/-- The properties that Wenzl's induction carries from one step to the next. -/
structure WenzlStep (N : ℕ) (e : ℕ → A) (Δ : ℕ → R) (f : ℕ → A) (n : ℕ) : Prop where
  idem : IsIdempotentElem (f (n + 1))
  left : ∀ i < n, e i * f (n + 1) = 0
  right : ∀ i < n, f (n + 1) * e i = 0
  comm : ∀ j < N, n < j → Commute (e j) (f (n + 1))
  absorb_left : f n * f (n + 1) = f (n + 1)
  absorb_right : f (n + 1) * f n = f (n + 1)
  sandwich : n < N → Δ n • (e n * f (n + 1) * e n) = Δ (n + 1) • (f n * e n)
  comm_prev : ∀ j < N, n ≤ j → Commute (e j) (f n)

/-- Wenzl's recursion yields elements with the properties of `WenzlStep`. -/
theorem wenzlStep (he : IsTLFamily δ N e) (hΔ0 : Δ 0 = 1) (hΔ1 : Δ 1 = δ)
    (hΔ : ∀ k, Δ (k + 2) = δ * Δ (k + 1) - Δ k) (hf0 : f 0 = 1) (hf1 : f 1 = 1)
    (hf : ∀ n, n < N → f (n + 2) =
      f (n + 1) - (Δ n * Ring.inverse (Δ (n + 1))) • (f (n + 1) * e n * f (n + 1))) :
    ∀ n ≤ N, (∀ k, 1 ≤ k → k ≤ n → IsUnit (Δ k)) → WenzlStep N e Δ f n := by
  intro n
  induction n with
  | zero =>
    intro _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hf0, hf1, IsIdempotentElem, hΔ0, hΔ1]
    intro h
    exact he.sq 0 h
  | succ n ih =>
    intro hn hu
    have h := ih (by omega) fun k h1 h2 => hu k h1 (by omega)
    have hu0 : IsUnit (Δ n) := by
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · simp [hΔ0]
      · exact hu n hp (by omega)
    have hu1 : IsUnit (Δ (n + 1)) := hu (n + 1) (by omega) le_rfl
    have hn' : n < N := hn
    set c : R := Δ n * Ring.inverse (Δ (n + 1)) with hc
    have hcd : c * Δ (n + 1) = Δ n := by
      rw [hc, mul_assoc, Ring.inverse_mul_cancel _ hu1, mul_one]
    have hidem : f (n + 1) * f (n + 1) = f (n + 1) := h.idem
    have hf2 := hf n hn'
    rw [← hc] at hf2
    have hcomm : e n * f n = f n * e n := h.comm_prev n hn' le_rfl
    have hefe : c • (e n * f (n + 1) * e n) = f n * e n := by
      apply hu0.smul_left_cancel.mp
      rw [smul_comm, h.sandwich hn', smul_smul, hcd]
    have hl : e n * f (n + 2) = 0 := by
      rw [hf2, mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc, ← smul_mul_assoc, hefe, ← hcomm,
        mul_assoc, h.absorb_left, sub_self]
    have hr : f (n + 2) * e n = 0 := by
      rw [hf2, sub_mul, smul_mul_assoc, mul_assoc (f (n + 1) * e n), mul_assoc (f (n + 1)),
        ← mul_assoc (e n), ← mul_smul_comm, hefe, ← mul_assoc, h.absorb_right, sub_self]
    have hfl : f (n + 1) * f (n + 2) = f (n + 2) := by
      simp [hf2, mul_sub, ← mul_assoc, hidem]
    have hfr : f (n + 2) * f (n + 1) = f (n + 2) := by
      simp [hf2, sub_mul, mul_assoc, hidem]
    refine ⟨?_, ?_, ?_, ?_, hfl, hfr, ?_, fun j hj hj' => h.comm j hj (by omega)⟩
    · show f (n + 2) * f (n + 2) = f (n + 2)
      calc f (n + 2) * f (n + 2)
          = f (n + 2) * f (n + 1) -
              c • (f (n + 2) * f (n + 1) * e n * f (n + 1)) := by
            simp [hf2, mul_sub, mul_assoc]
        _ = f (n + 2) := by simp [hfr, hr]
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · simp [hf2, mul_sub, ← mul_assoc, h.left i hi]
      · exact hl
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · simp [hf2, sub_mul, mul_assoc, h.right i hi]
      · exact hr
    · intro j hj hj'
      have hjn : Commute (e j) (e n) := (he.comm n j (by omega) hj).symm
      have hjf : Commute (e j) (f (n + 1)) := h.comm j hj (by omega)
      rw [hf2]
      exact hjf.sub_right (((hjf.mul_right hjn).mul_right hjf).smul_right c)
    · intro hn2
      have hjf : Commute (e (n + 1)) (f (n + 1)) := h.comm (n + 1) hn2 (by omega)
      have h1 : e (n + 1) * f (n + 1) * e (n + 1) = δ • (f (n + 1) * e (n + 1)) := by
        rw [hjf.eq, mul_assoc, he.sq _ hn2, mul_smul_comm]
      have h2 : e (n + 1) * (f (n + 1) * e n * f (n + 1)) * e (n + 1) =
          f (n + 1) * e (n + 1) := by
        calc e (n + 1) * (f (n + 1) * e n * f (n + 1)) * e (n + 1)
            = e (n + 1) * f (n + 1) * e n * (f (n + 1) * e (n + 1)) := by simp [mul_assoc]
          _ = f (n + 1) * e (n + 1) * e n * (e (n + 1) * f (n + 1)) := by rw [hjf.eq]
          _ = f (n + 1) * (e (n + 1) * e n * e (n + 1)) * f (n + 1) := by simp [mul_assoc]
          _ = f (n + 1) * (e (n + 1) * f (n + 1)) := by rw [he.down n hn2, mul_assoc]
          _ = f (n + 1) * e (n + 1) := by rw [hjf.eq, ← mul_assoc, hidem]
      rw [hf2, mul_sub, mul_smul_comm, sub_mul, smul_mul_assoc, h1, h2, ← sub_smul, smul_smul]
      congr 1
      rw [hΔ, mul_sub, mul_comm (Δ (n + 1)) c, hcd, mul_comm]

/-- Every element of Wenzl's sequence is congruent to `1` modulo the ideal of the generators. -/
theorem one_sub_mem_of_recursion {I : TwoSidedIdeal A} (hI : ∀ i < N, e i ∈ I) (hf1 : f 1 = 1)
    (c : ℕ → R)
    (hf : ∀ n, n < N → f (n + 2) = f (n + 1) - c n • (f (n + 1) * e n * f (n + 1))) :
    ∀ n ≤ N, 1 - f (n + 1) ∈ I := by
  intro n hn
  induction n with
  | zero => simp [hf1, I.zero_mem]
  | succ n ih =>
    rw [hf n hn, sub_sub_eq_add_sub, add_sub_right_comm, Algebra.smul_def]
    exact I.add_mem (ih (by omega))
      (I.mul_mem_left _ _ (I.mul_mem_right _ _ (I.mul_mem_left _ _ (hI n hn))))

end Canon.TemperleyLieb
