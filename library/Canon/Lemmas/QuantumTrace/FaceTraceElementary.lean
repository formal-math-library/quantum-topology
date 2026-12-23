/-
The Elementary Cases of the quantum trace for the face trace of a triangle.
-/
import Canon.Lemmas.QuantumTrace.ElementaryCases
import Canon.Lemmas.QuantumTrace.FaceTrace
import Canon.Lemmas.QuantumTrace.ReturnArcTriangle

/-!
# The Elementary Cases for face traces

A face trace of a triangulated surface (`Skein.IsFaceTrace`) is an algebra map whose splitting
over the faces is the tensor power of the triangle trace applied to the triangular
decomposition.  When the surface is a triangle, a face trace takes the values that the
Elementary Cases of `Skein.IsQuantumTrace` prescribe: the corner value on a vertical arc between
two sides, and the scalar of a returning arc on a vertical arc with both ends on one side.

## Main statement

* `Skein.IsFaceTrace.coe_apply_mk_eq_of_isElementaryValue`: the Elementary Cases for a face
  trace of a triangulation with one face whose three sides lie on three different edges.  The
  returning arcs of the model triangle are the scalars `Skein.IsQuantumTrace.returnValue` by
  `Skein.StatedSkein.mk_returnArc`.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Surface

universe u

namespace Skein

variable {R : Type*} [CommRing R] {w : Rˣ}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*} [Fintype F]
  [Subsingleton F] {lam : IdealTriangulation S F E}
  {T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam.side}

/-- **A face trace of a triangle takes the values of the Elementary Cases.**  Let `lam` be an
ideal triangulation with one face `f`, whose three sides lie on three different edges, and `T` a
face trace of `lam`.  Then for every stated tangle `K` and every value `x` which the Elementary
Cases prescribe for it, `T [K] = x`. -/
theorem IsFaceTrace.coe_apply_mk_eq_of_isElementaryValue (hT : IsFaceTrace w o lam T) (f : F)
    (hf : Function.Injective (lam.side f)) {K : StatedSurfaceTangle (𝓡∂ 2) S}
    {x : ChekhovFock R w lam.side} (hKx : IsQuantumTrace.IsElementaryValue w lam f K x) :
    (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) = x := by
  obtain ⟨ρ, ψ, hρ, hψ, hT⟩ := hT
  exact IsQuantumTrace.coe_apply_mk_eq_of_isElementaryValue_of_isTriangularDecomposition w f hf
    ρ hρ ψ hψ
    (fun k ε₁ ε₂ K₀ p₁ p₂ hK hlt hs =>
      StatedSkein.mk_returnArc ModelTriangle.orientation ModelTriangle.triangulation.{u}
        ModelTriangle.isSmooth_triangulation () (IdealTriangulation.side_unit_injective _) w k
        ε₁ ε₂ K₀ p₁ p₂ hK hlt hs)
    T hT hKx

end Skein
