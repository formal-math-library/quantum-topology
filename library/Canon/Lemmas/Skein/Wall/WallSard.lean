import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Sard's lemma for a pencil of functions on the line

For functions `x` and `f` on the line and a set `O` on which both are differentiable and `f` has
no zero, almost every real number `w` makes all zeros of `x + w f` in `O` nondegenerate
(`Skein.KRel.ae_forall_deriv_add_mul_ne_zero`).  It is the measure-theoretic step in moving
the core of a tangle germ transverse to a wall by a slide along the wall's normal direction.
-/

open MeasureTheory Set

namespace Skein.KRel

/-- **Sard's lemma for a pencil of functions on the line.**  Let `x` and `f` be differentiable
at the points of a set `O` of the line on which `f` does not vanish.  For almost every real
number `w`, every zero in `O` of the function `x + w f` is nondegenerate: the bad `w` are the
critical values of `-x / f` on `O`. -/
theorem ae_forall_deriv_add_mul_ne_zero {x f : ℝ → ℝ} {O : Set ℝ}
    (hx : ∀ s ∈ O, DifferentiableAt ℝ x s) (hf : ∀ s ∈ O, DifferentiableAt ℝ f s)
    (hne : ∀ s ∈ O, f s ≠ 0) :
    ∀ᵐ w ∂(volume : Measure ℝ), ∀ s ∈ O, x s + w * f s = 0 →
      deriv (fun t => x t + w * f t) s ≠ 0 := by
  set Z : Set ℝ := {s | s ∈ O ∧ deriv x s * f s - x s * deriv f s = 0} with hZ
  have hnull : volume ((fun s => -x s / f s) '' Z) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
      (fun s hs => ?_) (fun s _ => by simp)
    have hd : HasDerivAt (fun s => -x s / f s)
        ((-deriv x s * f s - -x s * deriv f s) / f s ^ 2) s :=
      ((hx s hs.1).hasDerivAt.neg).div (hf s hs.1).hasDerivAt (hne s hs.1)
    have h0 : (-deriv x s * f s - -x s * deriv f s) / f s ^ 2 = 0 := by
      have := hs.2
      rw [div_eq_zero_iff]
      left
      linarith
    rw [h0] at hd
    simpa using hd.hasFDerivAt.hasFDerivWithinAt (s := Z)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with w hw s hs h0 hd
  have hderiv : deriv (fun t => x t + w * f t) s = deriv x s + w * deriv f s :=
    ((hx s hs).hasDerivAt.add ((hf s hs).hasDerivAt.const_mul w)).deriv
  rw [hderiv] at hd
  refine hw ⟨s, ⟨hs, ?_⟩, ?_⟩
  · have hxs : x s = -(w * f s) := by linarith
    have hds : deriv x s = -(w * deriv f s) := by linarith
    rw [hxs, hds]
    ring
  · have hxs : x s = -(w * f s) := by linarith
    show -x s / f s = w
    rw [hxs, neg_neg, mul_div_assoc, div_self (hne s hs), mul_one]

end Skein.KRel
