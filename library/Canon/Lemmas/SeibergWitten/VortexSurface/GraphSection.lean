/-
Sections of the spinor line bundle near surfaces that are graphs over a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphEquation
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame

/-!
# Sections near graphs over a curve

A surface near a holomorphic curve `C` is given by a function `f`, in the discs normal to `C`. If a
section `σ` of the spinor line bundle is zero on the surface, its derivative along the discs
identifies functions on `C` with sections along the surface.

## Main definition

* `SeibergWitten.VortexSurface.discDeriv`: this derivative.
-/

open EmbeddedContact FarFloer.Taubes
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The derivative of `σ` along the disc normal to the curve `C` at `z`, at the point of the surface
that is `f` in the frame `b`. -/
def discDeriv (α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ)
    (J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y) (E : TangentBundle (𝓡 3) Y → Y)
    (C : Parametrisation Y) (b : C.Domain → ℝ × Space) (σ : ℝ → Y → ℍ[ℝ]) (f : C.Domain → ℂ)
    (z : C.Domain) : ℂ →L[ℝ] ℍ[ℝ] :=
  fderiv ℝ (fun w => let p := (constantMove α J E C b w).map z; σ p.1 p.2) (f z)

end SeibergWitten.VortexSurface
