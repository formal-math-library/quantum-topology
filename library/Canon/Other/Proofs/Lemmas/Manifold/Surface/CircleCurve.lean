import Canon.Other.Proofs.Lemmas.Manifold.ImmersionDifferential
import Canon.Other.Proofs.Lemmas.Knot.MarkedMobius
import Canon.Other.Proofs.Lemmas.Skein.CurveWinding
import Canon.Other.Proofs.Skein.Curves
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# The simple closed curve of an embedded circle

A smooth embedding of the standard circle, composed with `t ↦ exp (2πit)`, is a simple closed
curve with the same points.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.SimpleClosedCurve

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The simple closed curve `t ↦ f (exp (2πit))` of a smooth embedding `f` of the circle. -/
def ofCircle (f : Circle → F) (hf : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f) :
    SimpleClosedCurve (𝓡 2) F where
  toFun t := f (Circle.exp (2 * Real.pi * t))
  contMDiff_toFun :=
    (hf.isImmersion.contMDiff.comp contMDiff_circleExp).comp
      (contDiff_const.mul contDiff_id).contMDiff
  periodic t := by simp [mul_add]
  injective_mod _ _ h := circleExp_two_pi_injective_mod (hf.isEmbedding.injective h)
  immersion t h0 := by
    have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    have hγ : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun u : ℝ => Circle.exp (2 * Real.pi * u) :=
      contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
    have hc := mfderiv_comp t (hf.isImmersion.contMDiff.mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp))
    have h1 : mfderiv (𝓡 1) (𝓡 2) f (Circle.exp (2 * Real.pi * t))
        (mfderiv 𝓘(ℝ) (𝓡 1) (fun u : ℝ => Circle.exp (2 * Real.pi * u)) t (1 : ℝ)) = 0 :=
      (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) hc).symm.trans h0
    exact MobiusBand.mfderiv_circleExp_ne_zero t (Manifold.injective_mfderiv_of_isImmersionAt
      (hf.isImmersion.isImmersionAt _) (by simp) (h1.trans (map_zero _).symm))

variable {f : Circle → F} (hf : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f)

@[simp]
theorem ofCircle_apply (t : ℝ) : ofCircle f hf t = f (Circle.exp (2 * Real.pi * t)) :=
  rfl

/-- The curve has the points of the circle. -/
@[simp]
theorem range_ofCircle : (ofCircle f hf).range = Set.range f := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact mem_range_self _
  · rintro _ ⟨z, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact ⟨s / (2 * Real.pi), congrArg f (congrArg Circle.exp (by field_simp))⟩

end Canon.SimpleClosedCurve

end
