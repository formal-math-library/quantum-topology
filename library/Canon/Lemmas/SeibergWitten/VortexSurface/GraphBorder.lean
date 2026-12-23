/-
Unknowns and equations that are given by functions on the product, on surfaces in it.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.NormalGraph
import Canon.Lemmas.SeibergWitten.VortexSurface.Basic
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphSection
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame

/-!
# Unknowns and equations on surfaces

Functions on the product with values in the quaternions give unknowns and equations for the
linearised Seiberg-Witten equations near vortices along a surface. They work like the following
unknowns and equations for the linearised equation of the surface.

## Main definitions

* `SeibergWitten.VortexSurface.graphSpinor`: the conormal spinors of the surface.
* `SeibergWitten.VortexSurface.graphUnknown`, `SeibergWitten.VortexSurface.graphEquation`: the
  functions on the surface.
* `SeibergWitten.VortexSurface.functionVector`, `SeibergWitten.VortexSurface.functionForm`: the
  vectors of the unknowns and the linear forms of the equations.
-/

universe u

open Complex EmbeddedContact FarFloer.Taubes Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The components of a tangent vector of the product. -/
def components (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (y : Y)
    (w : ℝ × Space) : ℍ[ℝ] :=
  w.1 + imQ ((he.toBasisAt (mem_univ y)).equivFun w.2)

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {E : TangentBundle (𝓡 3) Y → Y}

section Surface

variable (C : NormalGraph α J (leftMul he v) E) (H : ℝ → Y → ℍ[ℝ]) (z : C.curve.Domain)

/-- The derivative of the surface along the vector field. -/
def graphTangent : ℍ[ℝ] :=
  components he (C.map z).2 (curveDeriv (moved E C.curve
    (frameSection α J C.curve C.frame C.function ())) z (C.field z))

/-- The area of the surface with respect to the vector field. -/
def graphArea : ℝ :=
  let h := graphTangent C z
  let h' := components he (C.map z).2 (curveDeriv (moved E C.curve
    (frameSection α J C.curve C.frame C.function ())) z (I * C.field z))
  √(‖h‖ ^ 2 * ‖h'‖ ^ 2 - ⟪h, h'⟫ ^ 2)

/-- The part of the vector of the normal disc that is orthogonal to the surface. -/
def graphNormal (w : ℂ) : ℍ[ℝ] :=
  let h := graphTangent C z
  let a := components he (C.map z).2
    (normalDeriv α J E C.curve C.frame C.field z (C.function z) (0, w)) * h⁻¹
  (1 / 2 : ℝ) • ((a + imQ (v (C.map z).2) * a * imQ (v (C.map z).2)) * h)

/-- The conormal spinor at a point of the surface that is given by the number `c`. -/
def graphSpinor (σ : ℝ → Y → ℍ[ℝ]) (c : ℂ) : ℍ[ℝ] :=
  (graphTangent C z)⁻¹ * (imQ (v (C.map z).2) *
    discDeriv α J E C.curve C.frame σ C.function z (I * c))

/-- The function on the surface of the unknown that is given by `H`. -/
def graphUnknown : ℂ :=
  -I * graphQuotient α J E C.curve C.frame C.field C.function z
    (tangentVector e (C.map z) (H (C.map z).1 (C.map z).2 * graphTangent C z))

/-- The function on the surface of the equation that is given by `H`. -/
def graphEquation : ℂ :=
  let f (w : ℂ) : ℝ := graphArea C z *
    ⟪graphNormal C z w, imQ (v (C.map z).2) * star (H (C.map z).1 (C.map z).2)⟫
  ⟨f 1, f I⟩

end Surface

variable {n : ℕ} (G : Fin n → NormalGraph α J (leftMul he v) E) (H : ℝ → Y → ℍ[ℝ])

open Classical in
/-- The vector of the unknown that is given by `H`. -/
def functionVector : GraphsSquare G :=
  let f (z : surface (graphsCurve G)) : ℂ :=
    onSum (.refl _) (fun k => graphUnknown (G k) H) z.1
  if h : MemLp f 2 (surfaceMetric (isSurfaceField_graphs G)).volume then h.toLp f else 0

open Classical in
/-- The linear form of the equation that is given by `H`. -/
def functionForm : GraphsSobolev G →L[ℝ] ℝ :=
  let f (z : surface (graphsCurve G)) : ℂ :=
    onSum (.refl _) (fun k => graphEquation (G k) H) z.1
  (innerSL ℝ (if h : MemLp f 2 (surfaceMetric (isSurfaceField_graphs G)).volume then h.toLp f
    else 0)).comp (MetricBundle.trivial (surfaceMetric (isSurfaceField_graphs G)) ℂ).jetValue

end SeibergWitten.VortexSurface
