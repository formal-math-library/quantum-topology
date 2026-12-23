/-
Differentials of functions of the coordinate of the half line.
-/
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Differentials on products with the half line

A collar of a manifold with boundary is a map of a product `[0, ∞) × N`, and it is usually given
by a formula in the coordinate `t` of the half line.  This file computes the differential of
such maps when the second factor is a vector space: the half line is Mathlib's
`EuclideanHalfSpace 1`, whose tangent spaces are `EuclideanSpace ℝ (Fin 1)`, and the differential
of the coordinate is the coordinate projection.

## Main results

* `Manifold.hasMFDerivAt_comp_halfLineCoord_prod`: the differential at `(s, y)` of
  `(s, y) ↦ F (t, y)`, `t` the coordinate of `s`, is the derivative of `F` at `(t, y)` composed
  with the coordinate projection on the first factor.
-/

open Set Function
open scoped Topology ContDiff Manifold

noncomputable section

namespace Manifold

/-- The differential of a function of the coordinate of the half line and of a vector variable:
if `F : ℝ × E₂ → E₃` has derivative `F'` at `(t, y)`, `t` the coordinate of the point `s` of the
half line, then `(s, y) ↦ F (t, y)` has at `(s, y)` the differential `(x, w) ↦ F' (x 0, w)`,
where a tangent vector `x : EuclideanSpace ℝ (Fin 1)` of the half line is read through its
coordinate `x 0`.  Boundary points of the half line are included. -/
theorem hasMFDerivAt_comp_halfLineCoord_prod {E₂ E₃ : Type*} [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {F : ℝ × E₂ → E₃} {F' : ℝ × E₂ →L[ℝ] E₃} (p : EuclideanHalfSpace 1 × E₂)
    (hF : HasFDerivAt F F' (halfLineCoord p.1, p.2)) :
    HasMFDerivAt ((𝓡∂ 1).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₃)
      (fun q : EuclideanHalfSpace 1 × E₂ => F (halfLineCoord q.1, q.2)) p
      (F'.comp ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).prodMap
        (ContinuousLinearMap.id ℝ E₂))) := by
  refine ⟨?_, ?_⟩
  · have h1 : ContinuousAt (fun q : EuclideanHalfSpace 1 × E₂ => (halfLineCoord q.1, q.2)) p :=
      ((continuous_halfLineCoord.comp continuous_fst).prodMk continuous_snd).continuousAt
    exact ContinuousAt.comp (g := F) hF.continuousAt h1
  · set L : EuclideanSpace ℝ (Fin 1) × E₂ →L[ℝ] ℝ × E₂ :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).prodMap
        (ContinuousLinearMap.id ℝ E₂) with hLdef
    have hL : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) × E₂ => L x) L
        ((𝓡∂ 1) p.1, p.2) := L.hasFDerivAt
    have hcomp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) × E₂ => F (L x)) (F'.comp L)
        ((𝓡∂ 1) p.1, p.2) := HasFDerivAt.comp (g := F) ((𝓡∂ 1) p.1, p.2) hF hL
    have key : ∀ q : EuclideanHalfSpace 1 × E₂,
        writtenInExtChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₃) p
          (fun q : EuclideanHalfSpace 1 × E₂ => F (halfLineCoord q.1, q.2))
          ((𝓡∂ 1) q.1, q.2) = F (L ((𝓡∂ 1) q.1, q.2)) := by
      intro q
      simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, prodChartedSpace_chartAt,
        mfld_simps]
      rfl
    have hpt : extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₂)) p p = ((𝓡∂ 1) p.1, p.2) := by
      simp only [extChartAt, chartAt_self_eq, prodChartedSpace_chartAt, mfld_simps]
    rw [hpt]
    refine hcomp.hasFDerivWithinAt.congr ?_ (key p)
    rintro x ⟨q, rfl⟩
    exact key q

end Manifold
