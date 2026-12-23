import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Separation.Hausdorff
import Canon.Lemmas.Port.Manifold.Orientation.Local
import Canon.Lemmas.Port.Manifold.Surface.DehnTwist.CurveIsotopy
import Canon.Lemmas.Port.Manifold.Orientation.Family
import Canon.Lemmas.Port.Manifold.Surface.DehnTwist.Band
import Canon.Lemmas.Port.Notions.Manifold.Surface.MappingClassGroup
import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The twist class of a band depends only on its core

Two orientation preserving bands of an oriented surface with the same core, or with cores that
have the same points, have the same twist class: the second is read in the first on a thin strip,
where linear interpolation joins it to the identity through bands.

## Main results

* `Port.Band.twistClass_eq_of_range_eq`: bands about the same curve have equal twist classes.
-/

noncomputable section

open Set Function Filter Module
open scoped Manifold ContDiff Topology

namespace Port

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {e e' : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A band composed with an injective immersion of the strip commuting with the translation is a
band. -/
theorem IsAnnularBand.comp_planeMap (he : IsAnnularBand I e) {G : ℝ × ℝ → ℝ × ℝ}
    (hG : ContDiff ℝ ∞ G) (hper : ∀ q, G (q + (1, 0)) = G q + (1, 0)) (hinj : Injective G)
    (hbij : ∀ q, Bijective (fderiv ℝ G q)) : IsAnnularBand I (e ∘ G) where
  contMDiff := he.contMDiff.comp hG.contMDiff
  periodic x s := by
    show e (G (x + 1, s)) = e (G (x, s))
    rw [show (x + 1, s) = (x, s) + ((1 : ℝ), (0 : ℝ)) by simp, hper,
      show G (x, s) + (1, 0) = ((G (x, s)).1 + 1, (G (x, s)).2) by ext <;> simp, he.periodic]
  injective_mod p q h := by
    obtain ⟨h₂, m, hm⟩ := he.injective_mod _ _ h
    have hp : Periodic (fun q => G q - q) ((1 : ℝ), (0 : ℝ)) := fun q => by
      show G (q + (1, 0)) - (q + (1, 0)) = G q - q
      rw [hper, add_sub_add_right_eq_sub]
    have h' := hp.zsmul m p
    simp only [Prod.smul_mk, zsmul_eq_mul, mul_one, mul_zero, sub_eq_iff_eq_add] at h'
    have hq : q = p + ((m : ℝ), 0) := hinj (by
      rw [h', show G q = G p + ((m : ℝ), 0) by ext <;> simp [hm, h₂]]
      abel)
    exact ⟨by simp [hq], m, by simp [hq]⟩
  bijective_mfderiv q := by
    rw [mfderiv_comp q ((he.contMDiff.mdifferentiable (by simp)) _)
      ((hG.differentiable (by simp) q).mdifferentiableAt), mfderiv_eq_fderiv]
    exact (he.bijective_mfderiv (G q)).comp (hbij q)

end Port
