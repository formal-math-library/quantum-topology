import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteConerves
import Canon.Lemmas.DerivedGeometry.LocallyTrivialPoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras

/-!
# Coverings of discrete animated algebras are coverings of algebras

The target of a flat edge out of a discrete animated algebra is discrete, so an étale covering of
one is, followed by an invertible edge, the edge of an étale covering of algebras.

## Main results

* `DerivedGeometry.exists_discreteEdge_of_etaleCovering`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- **An étale covering of a discrete animated algebra comes from one of algebras.** -/
theorem exists_discreteEdge_of_etaleCovering {R : CommAlgCat.{u} k}
    {b : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (e : Edge (discreteVertex R) b)
    (he : e.edge ∈ etaleCoverings k) :
    ∃ (S : CommAlgCat.{u} k) (φ : R ⟶ S), φ.hom.toRingHom.Etale ∧
      φ.hom.toRingHom.FaithfullyFlat ∧
      ∃ c : Edge b (discreteVertex S), Nonempty (Edge.CompStruct e c (discreteEdge φ)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨S, d, hd⟩ := exists_edge_ofAlgebraFunctor_of_isTruncated
    (isTruncated_of_isFlat e he.1.1 (isTruncated_discreteVertex R))
  obtain ⟨c, hc, -⟩ := exists_inverse_edge hd
  obtain ⟨e₁, ⟨s⟩⟩ := InfinityCat.exists_compStruct e c
  obtain ⟨φ, hφ⟩ := exists_homMk_eq_discreteEdge e₁
  have s' : Edge.CompStruct e c (discreteEdge φ) :=
    ((TwoCells.nonempty_compStruct_iff e c (discreteEdge φ)).2
      (((TwoCells.nonempty_compStruct_iff e c e₁).1 ⟨s⟩).trans hφ.symm)).some
  have h₁ : animatedAlgebras.IsEtale (discreteEdge φ).edge :=
    animatedAlgebras.IsEtale.comp s' he.1
      (animatedAlgebras.isEtale_of_isInvertibleEdge _ hc)
  have h₂ : animatedAlgebras.IsFaithfullyFlat (discreteEdge φ).edge :=
    animatedAlgebras.IsFaithfullyFlat.comp s' he.2
      (animatedAlgebras.isFaithfullyFlat_of_isInvertibleEdge _ hc)
  exact ⟨S, φ, (DiscreteValues.ringHom_discreteEdge_iff φ RingHom.Etale.respectsIso).1 h₁.2,
    (DiscreteValues.ringHom_discreteEdge_iff φ RingHom.FaithfullyFlat.respectsIso).1 h₂.2,
    c, ⟨s'⟩⟩

end SatakeTheory.RankOne.DerivedGeometry

end
