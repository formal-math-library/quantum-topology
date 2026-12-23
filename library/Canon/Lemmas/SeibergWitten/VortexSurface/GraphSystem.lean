/-
Linearised equations of surfaces with further unknowns and equations as systems.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.Basic
import Canon.Lemmas.SeibergWitten.VortexSurface.FunctionBorder
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphBorder

/-!
# Systems of linearised equations of surfaces

## Main definition

* `SeibergWitten.VortexSurface.graphsSystem G δ θ A b`: the deformed linearised equations of the
  surfaces `G`, with further unknowns and equations that are given by functions on the product.
-/

universe u

open Complex EmbeddedContact FarFloer.Taubes Manifold MonopoleFloer
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ} {v : Y → Fin 3 → ℝ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {E : TangentBundle (𝓡 3) Y → Y}
  {n : ℕ} (G : Fin n → NormalGraph α J (leftMul he v) E)

/-- The deformed linearised equations of the surfaces, with the limits `A` and with further unknowns
and equations. -/
def graphsSystem (δ : ℝ) (θ : ℝ → ℝ) (A : (graphsCurve G).Domain → ℝ → ℂ →L[ℝ] ℂ)
    (b : FunctionBorder Y) : SurfaceSystem (graphsCurve G) :=
  ⟨graphsTerm G δ θ, A, b.m, b.n,
    fun i => onSum (.refl _) fun k => graphUnknown (G k) (b.unknown i),
    fun i => onSum (.refl _) fun k => graphEquation (G k) (b.equation i)⟩

variable {G} in
theorem operator_graphsSystem {δ : ℝ} {θ : ℝ → ℝ} {A : (graphsCurve G).Domain → ℝ → ℂ →L[ℝ] ℂ}
    {b : FunctionBorder Y} (h : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ)) :
    (graphsSystem G δ θ A b).operator (isSurfaceField_graphs G) h =
      b.lift (graphsOperator h) (functionVector G) (functionForm G) 0 :=
  rfl

end SeibergWitten.VortexSurface
