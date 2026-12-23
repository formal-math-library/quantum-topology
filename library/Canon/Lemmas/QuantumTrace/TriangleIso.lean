/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.FaceTrace
import Canon.Lemmas.QuantumTrace.TriangleCornerTensor
import Canon.Lemmas.QuantumTrace.TriangleModelPresentation
import Canon.Lemmas.QuantumTrace.TriangleModelSpan
import Canon.Lemmas.QuantumTrace.TriangleModelStack
import Canon.Lemmas.QuantumTrace.TriangleStateSum
import Canon.Lemmas.Skein.BigonCounitExists
import Canon.Lemmas.Skein.BigonTriangleMidCoactionTheorem

/-!
# Lê's presentation of the stated skein algebra of the ideal triangle

The stated skein algebra of an ideal triangle is presented by its twelve corner arcs and Lê's
relations between them: the algebra map from the presented algebra
(`Skein.TriangleAlgebra`) which sends the generators to the corner arcs is an isomorphism.

The map exists because the corner arcs satisfy the relations
(`Skein.BigonTriangle.exists_algHom_triangleAlgebra`).  It is injective because the stated
skein module of the triangle maps to the tensor square of `O_{q²}(SL(2))`, by the coactions at
the two edges next to the removed point of the strip, the filling of that point and the counit
of the bigon, in such a way that the products of a word of arcs of one corner and a word of arcs
of another corner go to the tensor products of the words
(`Skein.BigonTriangle.exists_linearMap_cornerTensor_of_counit`,
`Skein.TriangleAlgebra.bijective_of_cornerTensor`).  It is onto because the stacks of arcs of
these two corners span the stated skein module: the triangle is cut along a line parallel to an
edge into a bigon and a triangle, and a stated tangle squeezed to one side or the other of the
line is computed by the cut in two ways
(`Skein.BigonTriangle.exists_isMidCoaction`, `Skein.BigonTriangle.span_stack_of_isMidCoaction`).

## Main statements

* `Skein.BigonTriangle.bijective_of_apply_gen`: the presentation of the model triangle, the
  strip without a point of its boundary.
* `Skein.StatedSkein.exists_algEquiv_triangleAlgebra`: the presentation of the stated skein
  algebra of every smooth ideal triangle with three different sides.
* `Skein.exists_isCornerArcPresentation`: the presentation of the stated skein algebra of the
  model triangle of the triangulations by the corner arcs.
-/

open scoped Manifold ContDiff Topology TensorProduct
open Set Function Surface QuantumGroup

universe u v t

noncomputable section

namespace Skein

namespace BigonTriangle

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **Lê's presentation of the stated skein algebra of the model triangle.**  An algebra map
from Lê's presented algebra of the ideal triangle to the stated skein algebra of the strip
without a point of its boundary which sends the generators to the corner arcs is bijective. -/
theorem bijective_of_apply_gen
    (ψ : TriangleAlgebra R r →ₐ[R] StatedSkein orientation R r)
    (hψ : ∀ g, ψ (TriangleAlgebra.gen R r g) = cornerArc R r g) :
    Function.Bijective ψ := by
  obtain ⟨ε, hε⟩ := Bigon.exists_counit R r
  obtain ⟨Ψ, hΨ⟩ := exists_linearMap_cornerTensor_of_counit R r ε hε ψ hψ
  obtain ⟨Δ, hΔ⟩ := exists_isMidCoaction R r
  refine TriangleAlgebra.bijective_of_cornerTensor ψ Ψ hΨ ?_
  rw [eq_top_iff, ← span_stack_of_isMidCoaction hΔ ε hε]
  refine Submodule.span_mono ?_
  rintro _ ⟨n, m, ηD, μD, ηU, μU, rfl⟩
  exact ⟨m, n, ηU, μU, ηD, μD,
    (apply_cornerAlgHom_mul_eq_mk_stackTangle ψ hψ ηD μD ηU μU).symm⟩

end BigonTriangle

/-- **Lê's presentation of the stated skein algebra of an ideal triangle.**  For a smooth ideal
triangulation with one face whose three sides are three different edges, there is an
isomorphism of algebras from the algebra presented by the generators `α_k(ε, ε')` and Lê's
relations onto the stated skein algebra of the surface which sends the generator `α_k(ε, ε')`
to the class of every vertical arc from the side `k + 1`, with the state `ε`, to the side `k`,
with the state `ε'`. -/
theorem StatedSkein.exists_algEquiv_triangleAlgebra {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {F : Type v} {E : Type t} [Subsingleton F]
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) (f : F)
    (hf : Function.Injective (lam.side f)) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ φ : TriangleAlgebra R r ≃ₐ[R] StatedSkein o R r,
      ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) S) (p₁ p₂ : S × ℝ),
        K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ lam.edgeSet (lam.side f (k + 1)) →
        p₂.1 ∈ lam.edgeSet (lam.side f k) →
        φ (TriangleAlgebra.gen R r (k, ε, ε')) = StatedSkein.mk o R r K := by
  obtain ⟨ψM, hψM⟩ := BigonTriangle.exists_algHom_triangleAlgebra R r
  exact StatedSkein.exists_algEquiv_triangleAlgebra_of_bigonTriangle o lam h f hf R r ψM hψM
    (BigonTriangle.bijective_of_apply_gen R r ψM hψM)

/-- **The presentation of the model triangle by the corner arcs exists**: there is an
isomorphism from Lê's presented algebra of the ideal triangle onto the stated skein algebra of
the model triangle which sends the generators to the classes of the corner arcs. -/
theorem exists_isCornerArcPresentation (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ ψ : TriangleAlgebra R r ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R r,
      IsCornerArcPresentation r ψ :=
  StatedSkein.exists_algEquiv_triangleAlgebra ModelTriangle.orientation.{u}
    ModelTriangle.triangulation.{u} ModelTriangle.isSmooth_triangulation.{u} ()
    (IdealTriangulation.side_unit_injective ModelTriangle.triangulation.{u}) R r

end Skein
