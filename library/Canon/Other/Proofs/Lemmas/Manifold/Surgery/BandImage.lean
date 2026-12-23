import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.MappingClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandDipole

/-!
# Images and reversals of bands through a point

A diffeomorphism carries a band through the base point to one whose class is the image of its
class, and the band turned by half a turn runs backwards.

## Main results

* `Canon.IsAnnularBand.comp_neg`: the turned band is a band;
* `Canon.BandDipole.loopClass_comp_diffeomorphism`, `Canon.BandDipole.loopClass_comp_neg`: their
  classes.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open Skein.Torus (planeManifoldOrientation)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {e : ℝ × ℝ → M}

/-- The plane turned by half a turn keeps its orientation. -/
theorem isOrientationPreserving_neg :
    IsOrientationPreserving planeManifoldOrientation planeManifoldOrientation
      (fun q : ℝ × ℝ => -q) := fun q => by
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ _).toLinearMap
    Skein.Torus.planeOrientation Skein.Torus.planeOrientation
  rw [differential, mfderiv_eq_fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [show (fun q : ℝ × ℝ => -q) = ⇑(-ContinuousLinearMap.id ℝ (ℝ × ℝ)) from rfl,
    ContinuousLinearMap.fderiv,
    show (-ContinuousLinearMap.id ℝ (ℝ × ℝ)).toLinearMap = (-1 : ℝ) • LinearMap.id from
      LinearMap.ext fun v => by simp, LinearMap.det_smul, LinearMap.det_id]
  norm_num

/-- Turning a band by half a turn gives a band. -/
theorem IsAnnularBand.comp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {e : ℝ × ℝ → M} (he : IsAnnularBand I e) :
    IsAnnularBand I fun q => e (-q) where
  contMDiff := he.contMDiff.comp contDiff_neg.contMDiff
  periodic x s := by
    show e (-(x + 1), -s) = e (-x, -s)
    rw [← he.periodic (-(x + 1)) (-s)]
    congr 2
    ring
  injective_mod p q h := by
    obtain ⟨h₂, m, hm⟩ := he.injective_mod _ _ h
    exact ⟨neg_injective h₂, -m, by simp at hm; push_cast; linarith⟩
  bijective_mfderiv q := by
    rw [show (fun q => e (-q)) = e ∘ Neg.neg from rfl, mfderiv_comp q
      (he.contMDiff.mdifferentiableAt (by simp))
      (contDiff_neg.differentiable (n := ∞) (by simp) q).mdifferentiableAt, mfderiv_eq_fderiv]
    refine (he.bijective_mfderiv _).comp ?_
    rw [fderiv_fun_neg, fderiv_fun_id]
    exact ⟨fun a b h => neg_injective h, fun w => ⟨-w, neg_neg w⟩⟩

namespace BandDipole

variable {x₀ y₀ : M}

/-- The class of an image band is the image of the class. -/
theorem loopClass_comp_diffeomorphism (he : IsAnnularBand (𝓡 2) e) (h0 : e (0, 0) = x₀)
    {φ : M ≃ₜ M} (hφ : φ ∈ diffeomorphismGroup (𝓡 2) M) (hx : φ x₀ = y₀) :
    loopClass (he.comp_diffeomorphism hφ) (show (⇑φ ∘ e) (0, 0) = y₀ by rw [comp_apply, h0, hx]) =
      FundamentalGroup.mapOfEq ⟨φ, φ.continuous⟩ hx (loopClass he h0) := by
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

/-- The class of a band turned by half a turn is the inverse class. -/
theorem loopClass_comp_neg (he : IsAnnularBand (𝓡 2) e) (h0 : e (0, 0) = x₀) :
    loopClass he.comp_neg (show e (-(0, 0)) = x₀ by simp [h0]) = (loopClass he h0)⁻¹ := by
  simp only [loopClass, FundamentalGroup.inv_def, FundamentalGroup.fromPath,
    ← Path.Homotopic.Quotient.mk_symm]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  show e (-((t : ℝ), (0 : ℝ))) = e ((unitInterval.symm t : ℝ), 0)
  rw [unitInterval.coe_symm_eq, show -((t : ℝ), (0 : ℝ)) = (-(t : ℝ), 0) by simp,
    show (1 : ℝ) - t = -(t : ℝ) + 1 by ring, he.periodic]

end BandDipole

end Canon

end
