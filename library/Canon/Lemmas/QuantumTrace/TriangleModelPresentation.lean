/-
The corner arcs of the strip without a point, and the transport of Lê's presentation from this
model to every smooth ideal triangle.
-/
import Canon.Lemmas.QuantumTrace.TriangleRelations
import Canon.Lemmas.Surface.ModelTriangle

/-!
# The corner arcs of the model triangle and Lê's presentation

The strip `[0, 1] × ℝ` without the point `(1, 1/2)` is an ideal triangle, modelled on the product
of a half-line and a line (`Skein.BigonTriangle.surface`, `Skein.BigonTriangle.triangulation`).
This file transports to it, along an identification with a smooth ideal triangle modelled on the
half-plane, the two facts known for such triangles: vertical arcs between two given sides with
given states have one class, and the corner arcs satisfy the relations of Lê's presentation.  So
there is an algebra map from the presented algebra to the stated skein algebra of the model which
sends the generator `α_k(ε, ε')` to the corner arc `Skein.BigonTriangle.cornerArc R r (k, ε, ε')`,
and the corner arcs `α_1` and `α_2` are the images of the arc of the bigon under the embeddings
of the bigon above and below the removed point.

Conversely every smooth ideal triangle is identified with the model, so that the stated skein
algebra of every smooth ideal triangle is presented by the corner arcs as soon as the map of the
model is bijective.

## Main statements

* `Skein.BigonTriangle.exists_algHom_triangleAlgebra`: the algebra map from Lê's presented
  algebra to the stated skein algebra of the model, with its values on the generators.
* `Skein.StatedSkein.exists_algEquiv_triangleAlgebra_of_bigonTriangle`: if the map of the model
  is bijective, the stated skein algebra of every smooth ideal triangle is presented by its
  corner arcs.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace BigonTriangle

open Surface

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **An identification of the model with a triangle over the half-plane.**  The stated skein
algebra of the strip without a point is isomorphic to that of the ideal triangle with its charts
in the half-plane, by an isomorphism which sends the class of a vertical arc from the side `i` to
the side `j` to the class of a vertical arc from the side `i` to the side `j`, with the same
states, and whose inverse does the same. -/
theorem exists_algEquiv_modelTriangle :
    ∃ e : StatedSkein orientation R r ≃ₐ[R] StatedSkein ModelTriangle.orientation.{0} R r,
      (∀ (K : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) ℤˣ)
        (p₁ p₂ : surface × ℝ) (ε ε' : ℤˣ) (i j : Fin 3), K.IsVerticalArc p₁ p₂ ε ε' →
        p₁.1 ∈ triangulation.edgeSet i → p₂.1 ∈ triangulation.edgeSet j →
        ∃ (K' : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{0}) (q₁ q₂ : ModelTriangle.{0} × ℝ),
          e (StatedSkein.mk orientation R r K) =
              StatedSkein.mk ModelTriangle.orientation.{0} R r K' ∧
            K'.IsVerticalArc q₁ q₂ ε ε' ∧ q₁.1 ∈ ModelTriangle.triangulation.{0}.edgeSet i ∧
            q₂.1 ∈ ModelTriangle.triangulation.{0}.edgeSet j) := by
  obtain ⟨χ, κ, h1, h2, hχ, hκ, hχf, -⟩ := exists_markedEmbedding_pair isSmooth_triangulation
    ModelTriangle.isSmooth_triangulation.{0} () (fun _ _ e => e) () (fun _ _ e => e)
  obtain ⟨e, he, -⟩ := StatedSkein.exists_algEquiv_mapEmbedding hχ hκ h1 h2 R r
  have hedge : ∀ (i : Fin 3) (z : surface), z ∈ triangulation.edgeSet i →
      χ z ∈ ModelTriangle.triangulation.{0}.edgeSet i := by
    rintro i z ⟨-, k, x, rfl, hx, rfl⟩
    exact ⟨(), k, x, rfl, hx, (hχf x).symm⟩
  exact ⟨e, fun K p₁ p₂ ε ε' i j hK h1 h2 =>
    ⟨K.mapEmbedding hχ, _, _, he K, hK.mapEmbedding hχ, hedge i _ h1, hedge j _ h2⟩⟩

/-- **The corner arcs of the model satisfy the relations of Lê's presentation**: there is an
algebra map from the algebra presented by the generators `α_k(ε, ε')` and Lê's relations to the
stated skein algebra of the strip without a point which sends every generator to the corner arc
of the same name. -/
theorem exists_algHom_triangleAlgebra :
    ∃ ψ : TriangleAlgebra R r →ₐ[R] StatedSkein orientation R r,
      ∀ g : TriangleGen, ψ (TriangleAlgebra.gen R r g) = cornerArc R r g := by
  obtain ⟨e, he⟩ := exists_algEquiv_modelTriangle R r
  obtain ⟨ψ₀, hψ₀⟩ := StatedSkein.exists_algHom_triangleAlgebra ModelTriangle.orientation.{0}
    ModelTriangle.triangulation.{0} ModelTriangle.isSmooth_triangulation () (fun _ _ e => e) R r
  refine ⟨(e.symm : StatedSkein ModelTriangle.orientation.{0} R r →ₐ[R] _).comp ψ₀, ?_⟩
  rintro ⟨k, ε, ε'⟩
  obtain ⟨q₁, q₂, hc, hq₁, hq₂⟩ := exists_isVerticalArc_cornerTangle (k, ε, ε')
  obtain ⟨L, a₁, a₂, eL, hL, ha₁, ha₂⟩ := he _ q₁ q₂ ε ε' _ _ hc hq₁ hq₂
  rw [AlgHom.comp_apply, hψ₀ k ε ε' L a₁ a₂ hL ha₁ ha₂, ← eL]
  exact e.symm_apply_apply _

end BigonTriangle

open BigonTriangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {F E : Type*} [Subsingleton F]

/-- **Lê's presentation of a smooth ideal triangle, from the model.**  If the algebra map from
Lê's presented algebra to the stated skein algebra of the strip without a point which sends the
generators to the corner arcs is bijective, then the stated skein algebra of every smooth ideal
triangle with three different sides is presented by its corner arcs: there is an isomorphism of
algebras from the presented algebra which sends the generator `α_k(ε, ε')` to the class of every
vertical arc from the side `k + 1`, with state `ε`, to the side `k`, with state `ε'`. -/
theorem StatedSkein.exists_algEquiv_triangleAlgebra_of_bigonTriangle
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) (f : F)
    (hf : Function.Injective (lam.side f)) (R : Type*) [CommRing R] (r : Rˣ)
    (ψM : TriangleAlgebra R r →ₐ[R] StatedSkein BigonTriangle.orientation R r)
    (hψM : ∀ g : TriangleGen, ψM (TriangleAlgebra.gen R r g) = cornerArc R r g)
    (hbij : Function.Bijective ψM) :
    ∃ φ : TriangleAlgebra R r ≃ₐ[R] StatedSkein o R r,
      ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) S) (p₁ p₂ : S × ℝ),
        K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ lam.edgeSet (lam.side f (k + 1)) →
        p₂.1 ∈ lam.edgeSet (lam.side f k) →
        φ (TriangleAlgebra.gen R r (k, ε, ε')) = StatedSkein.mk o R r K := by
  obtain ⟨ψ, hψ⟩ := StatedSkein.exists_algHom_triangleAlgebra o lam h f hf R r
  obtain ⟨χ, κ, h1, h2, hχ, hκ, hχf, -⟩ := exists_markedEmbedding_pair isSmooth_triangulation h ()
    (fun _ _ e => e) f hf
  obtain ⟨e, he, -⟩ := StatedSkein.exists_algEquiv_mapEmbedding hχ hκ h1 h2 R r
  have hedge : ∀ (i : Fin 3) (z : surface), z ∈ triangulation.edgeSet i →
      χ z ∈ lam.edgeSet (lam.side f i) := by
    rintro i z ⟨-, k, x, rfl, hx, rfl⟩
    exact ⟨f, k, x, rfl, hx, (hχf x).symm⟩
  have hcomp : ψ = (e : StatedSkein BigonTriangle.orientation R r →ₐ[R] _).comp ψM := by
    refine TriangleAlgebra.algHom_ext ?_
    rintro ⟨k, ε, ε'⟩
    obtain ⟨q₁, q₂, hc, hq₁, hq₂⟩ := exists_isVerticalArc_cornerTangle (k, ε, ε')
    rw [AlgHom.comp_apply, hψM, cornerArc]
    exact (hψ k ε ε' _ _ _ (hc.mapEmbedding hχ) (hedge _ _ hq₁) (hedge _ _ hq₂)).trans
      (he _).symm
  have hb : Function.Bijective ψ := by
    rw [hcomp]
    exact e.bijective.comp hbij
  exact ⟨AlgEquiv.ofBijective ψ hb, hψ⟩

end Skein
