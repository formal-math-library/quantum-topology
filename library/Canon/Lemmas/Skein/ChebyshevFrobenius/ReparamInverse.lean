/-
The inverse of a smooth reparametrisation of the line that commutes with the unit shift.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Inverse of a reparametrisation commuting with the shift

A smooth function `S` of the real line whose derivative vanishes nowhere and which satisfies
`S (x + 1) = S x + m` with `m = ±1` is a diffeomorphism of the line; its inverse `R` satisfies
`R (s + 1) = R s + m`.

## Main results

* `Skein.KCF.exists_inverse_of_shift`: the inverse, with its properties.
-/

open scoped ContDiff
open Set

namespace Skein.KCF

/-- A smooth function of the line with nowhere zero derivative which shifts by `m = ±1` when the
variable grows by `1` has a smooth inverse, which shifts by `m` when the variable grows by `1`
and whose derivative vanishes nowhere. -/
theorem exists_inverse_of_shift {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (hd : ∀ x, deriv S x ≠ 0)
    {m : ℤ} (hm : |m| = 1) (hshift : ∀ x, S (x + 1) = S x + m) :
    ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ (∀ s, S (R s) = s) ∧ (∀ x, R (S x) = x) ∧
      (∀ s, R (s + 1) = R s + m) ∧ ∀ s, deriv R s ≠ 0 := by
  have hSd : ∀ t, HasDerivAt S (deriv S t) t := fun t =>
    (hS.differentiable (by simp) t).hasDerivAt
  have hdc : Continuous (deriv S) := hS.continuous_deriv (by simp)
  have hmm : (m : ℝ) * m = 1 := by
    have h1 : m * m = 1 := by rw [← abs_mul_abs_self, hm, one_mul]
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h1
  -- the derivative has a constant sign
  have hsign : (∀ x, 0 < deriv S x) ∨ ∀ x, deriv S x < 0 := by
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨ha, hb⟩ := hcon
    obtain ⟨a, ha⟩ := not_forall.1 ha
    obtain ⟨b, hb⟩ := not_forall.1 hb
    rw [not_lt] at ha hb
    have h0 : (0 : ℝ) ∈ deriv S '' uIcc a b :=
      intermediate_value_uIcc hdc.continuousOn (mem_uIcc.2 (Or.inl ⟨ha, hb⟩))
    obtain ⟨c, -, hc⟩ := h0
    exact hd c hc
  -- the shift by an integer
  have hnat : ∀ (k : ℕ) (x : ℝ), S (x + k) = S x + k * m := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have h1 := hshift (x + k)
      rw [ih] at h1
      rw [show x + ((k + 1 : ℕ) : ℝ) = x + k + 1 by push_cast; ring, h1]
      push_cast
      ring
  have hint : ∀ (k : ℤ) (x : ℝ), S (x + k) = S x + k * m := by
    intro k x
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simpa using hnat n x
    · have h1 := hnat n (x + ((-(n : ℤ) : ℤ) : ℝ))
      rw [show x + ((-(n : ℤ) : ℤ) : ℝ) + n = x by push_cast; ring] at h1
      push_cast at h1 ⊢
      linarith
  -- `S` is onto
  have hsurj : Function.Surjective S := by
    intro y
    obtain ⟨k, hk⟩ := exists_nat_ge |y - S 0|
    have h1 : S (0 + ((k * m : ℤ) : ℝ)) = S 0 + k := by
      rw [hint]
      push_cast
      rw [mul_assoc, hmm, mul_one]
    have h2 : S (0 + ((-(k * m) : ℤ) : ℝ)) = S 0 - k := by
      rw [hint]
      push_cast
      rw [neg_mul, mul_assoc, hmm, mul_one]
      ring
    have h3 := abs_le.1 hk
    have hy : y ∈ uIcc (S (0 + ((-(k * m) : ℤ) : ℝ))) (S (0 + ((k * m : ℤ) : ℝ))) := by
      rw [h1, h2]
      exact mem_uIcc.2 (Or.inl ⟨by linarith [h3.1], by linarith [h3.2]⟩)
    obtain ⟨c, -, hc⟩ := intermediate_value_uIcc hS.continuous.continuousOn hy
    exact ⟨c, hc⟩
  -- `S` is a homeomorphism of the line
  obtain ⟨e, he⟩ : ∃ e : ℝ ≃ₜ ℝ, ∀ x, e x = S x := by
    rcases hsign with hpos | hneg
    · exact ⟨((strictMono_of_deriv_pos hpos).orderIsoOfSurjective S hsurj).toHomeomorph,
        fun _ => rfl⟩
    · have hanti : StrictAnti S := strictAnti_of_deriv_neg hneg
      have hmono : StrictMono fun x => -S x := fun x y hxy => neg_lt_neg (hanti hxy)
      have hsurj' : Function.Surjective fun x => -S x := fun y => by
        obtain ⟨x, hx⟩ := hsurj (-y)
        exact ⟨x, by simp [hx]⟩
      exact ⟨(hmono.orderIsoOfSurjective _ hsurj').toHomeomorph.trans (Homeomorph.neg ℝ),
        fun x => neg_neg (S x)⟩
  have hfe : (e : ℝ → ℝ) = S := funext he
  have hR : ContDiff ℝ ∞ (e.symm : ℝ → ℝ) :=
    e.contDiff_symm_deriv (f' := deriv S) hd (by rw [hfe]; exact hSd) (by rw [hfe]; exact hS)
  have hSR : ∀ s, S (e.symm s) = s := fun s => by
    rw [← he]
    exact e.apply_symm_apply s
  have hinj : Function.Injective S := by
    rw [← hfe]
    exact e.injective
  refine ⟨e.symm, hR, hSR, fun x => ?_, fun s => ?_, fun s => ?_⟩
  · rw [← he]
    exact e.symm_apply_apply x
  · apply hinj
    rw [hSR, hint, hSR, hmm]
  · have h1 : HasDerivAt (e.symm : ℝ → ℝ) (deriv e.symm s) s :=
      (hR.differentiable (by simp) s).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => S (e.symm s)) (deriv S (e.symm s) * deriv e.symm s) s :=
      (hSd (e.symm s)).comp s h1
    have h3 : HasDerivAt (fun s : ℝ => S (e.symm s)) 1 s := by
      have : (fun s : ℝ => S (e.symm s)) = fun s => s := funext hSR
      rw [this]
      exact hasDerivAt_id s
    have h4 := h2.unique h3
    intro h0
    rw [h0, mul_zero] at h4
    exact zero_ne_one h4
