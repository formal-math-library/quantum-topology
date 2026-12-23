/-
Isomorphisms from the states of an open-closed TQFT onto an algebra.
-/
import Canon.Lemmas.OpenClosedTFT.AlgebraicData
import Canon.Published3.Frobenius.KnowledgeableImage
import Canon.Published3.Frobenius.KnowledgeableVectorSpace
import Canon.Published3.OpenClosed.KnowledgeableFrobenius

/-!
# Isomorphisms from the states of an open-closed TQFT

The states of an open-closed TQFT in vector spaces form a knowledgeable Frobenius algebra, the image
of that of `2Cob^ext`.  A pair of linear isomorphisms from the closed and the open states onto a
knowledgeable Frobenius algebra respects the products, units, forms and the map of the zipper
exactly if it is an isomorphism from the algebra of states.

## Main result

* `Published3.Links.OpenClosedTQFT.isDataIso_iff`: this equivalence.
-/

open CategoryTheory OpenClosedWord Published3.KnowledgeableFrobenius

universe u

noncomputable section

namespace Published3.Links.OpenClosedTQFT

variable {k : Type u} [Field k]

/-- The knowledgeable Frobenius algebra of the states of a theory in vector spaces. -/
abbrev states (Z : OpenClosedTQFT (ModuleCat.{u} k)) : OpenClosed.KnowledgeableAlgebra.{u, u} k :=
  toAlgebra (map Z.toFunctor Published3.OpenClosed.knowledgeableFrobenius)

/-- Linear isomorphisms from the states of a theory carry the induced maps to the structure maps of
an algebra exactly if they are an isomorphism of knowledgeable Frobenius algebras. -/
theorem isDataIso_iff {Z : OpenClosedTQFT (ModuleCat.{u} k)}
    {K : OpenClosed.KnowledgeableAlgebra.{u, u} k} {φ : Z.obj circle ≃ₗ[k] K.closedAlgebra}
    {ψ : Z.obj interval ≃ₗ[k] K.openAlgebra} :
    _root_.OpenClosedTQFT.IsDataIso Z K φ ψ ↔
      ∃ e : (states Z).Iso K, (∀ x, e.closedEquiv x = φ x) ∧ ∀ a, e.openEquiv a = ψ a := by
  refine ⟨fun h => ⟨⟨.ofLinearEquiv (A₁ := (states Z).closedAlgebra) φ h.closedUnit h.closedMul,
    .ofLinearEquiv (A₁ := (states Z).openAlgebra) ψ h.openUnit h.openMul, h.closedCounit,
    h.openCounit, h.closedToOpen⟩, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  rintro ⟨e, hφ, hψ⟩
  obtain rfl : φ = e.closedEquiv.toLinearEquiv := LinearEquiv.ext fun x => (hφ x).symm
  obtain rfl : ψ = e.openEquiv.toLinearEquiv := LinearEquiv.ext fun a => (hψ a).symm
  exact ⟨map_mul e.closedEquiv, map_one e.closedEquiv, e.form_closedEquiv, map_mul e.openEquiv,
    map_one e.openEquiv, e.openCounit_openEquiv, e.toOpen_comm⟩

end Published3.Links.OpenClosedTQFT
