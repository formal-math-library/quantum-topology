import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Composite.Choices
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Composite.OneLabel
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Composite.Unions
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.InteriorEdges
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.InteriorValues

/-!
# Families of algebras of choices are composite

For a section over discs and families which restricts to every framed manifold as topological
chiral homology, the families of algebras of choices for its values on pieces are composite at
every restriction.

## Main results

* `Canon.Bordism.PreChoice.isCompositeAlgebra_atVertex`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon.Bordism

open MultiSimplex

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} {A : DiscAlgebra n S}
  {Φ : NerveSection (DiscsAndFamilies.toGamma n).toNerve S.diagram} {m : SegalGamma}
  {k : MultiSimplex n} {a : SimplexCategory}
  {b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a}

/-- The families of algebras of choices are composite at every restriction, for a section over
discs and families which restricts to framed manifolds as chiral homology, sends maps of tuples
inducing weak equivalences of spaces of discs to equivalences and inverts maps of tuples keeping
every index and covering their targets. -/
theorem PreChoice.isCompositeAlgebra_atVertex
    (hext : ∀ {N : ℕ} (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))),
      A.IsChiralHomologyExtension M (DiscsAndOpens.restrictSection Φ M))
    (hΦ : ∀ {T T' : FamilyTuple n} (φ : T ⟶ T'), IsIso φ.map →
      (∀ Z, IsWeakEquivalence (DiscsAndFamilies.postcompMap φ Z)) →
        PieceValues.InvertsTupleMap Φ φ)
    (hunion : ∀ {T T' : FamilyTuple n} (φ : T ⟶ T') (h : T.simplex = T'.simplex),
      φ.simplexMap = eqToHom h → (∀ i, φ.map.toFun i ≠ none) → PieceValues.Covers φ →
        PieceValues.InvertsTupleMap Φ φ)
    (P : PreChoice (PieceValues.ofSection Φ) b) ⦃m' : SegalGamma⦄ (f : m ⟶ m')
    ⦃v : MultiSimplex (n + 1)⦄ (g : v ⟶ (snocZero n).obj k)
    (i : Fin ((v (Fin.last n)).len + 1)) (r : Fin (a.len + 1)) :
    IsCompositeAlgebra
      ((P.toFamily.transport ((S.gridDiagram n).map f) g (𝟙 a)).atVertex i r) :=
  PreChoice.isCompositeAlgebra_atVertex_of_one (fun _ b Q r ↦
    (hext _).isCompositeAlgebra
      (CutBoxes.isEquivalentTo_pieces_of_interior
        (fun f hf ↦ CutBoxes.isEquivalenceEdge_restrictSection_pieces (b := b) Φ hΦ f hf)
        (Q.isEquivalentTo_interior r))
      fun e h₁ h₂ _ ↦ DiscsAndOpens.isEquivalenceEdge_restrictSection_union hunion e h₁ h₂)
    P f g i r

end Canon.Bordism
