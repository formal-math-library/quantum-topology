import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoiceCells
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoiceExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoicesAlgebra
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoicesHypotheses
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Composite.Vertex
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.InteriorEdges
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial

/-!
# The family of composite algebras over framed bordisms

A section over discs and families which restricts to framed manifolds as topological chiral
homology and inverts the evident maps of tuples gives, through its space of choices, a diagram
trivially fibred over framed bordisms with a map to composite algebras under which every bordism
goes to its topological chiral homology.

## Main results

* `Canon.DiscAlgebra.exists_chiralHomologyFamily`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

open Bordism

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

/-- A section over discs and families with the properties of topological chiral homology gives a
diagram equivalent to framed bordisms with a map to composite algebras whose cells, also made
degenerate in the last index, are the chiral homology of the bordisms below. -/
theorem DiscAlgebra.exists_chiralHomologyFamily (D : DiscAlgebra n S)
    (Φ : NerveSection (DiscsAndFamilies.toGamma n).toNerve S.diagram)
    (hext : ∀ {N : ℕ} (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))),
      D.IsChiralHomologyExtension M (DiscsAndOpens.restrictSection Φ M))
    (hiso : ∀ {T T' : FamilyTuple n} (φ : T ⟶ T'), IsIso φ.map →
      (∀ X, IsWeakEquivalence (DiscsAndFamilies.postcompMap φ X)) →
        PieceValues.InvertsTupleMap Φ φ)
    (hinert : ∀ {T T' : FamilyTuple n} (φ : T ⟶ T') (h : T.simplex = T'.simplex),
      φ.simplexMap = eqToHom h → SegalGamma.IsInert φ.map → PieceValues.Covers φ →
        PieceValues.InvertsTupleMap Φ φ)
    (hunion : ∀ {T T' : FamilyTuple n} (φ : T ⟶ T') (h : T.simplex = T'.simplex),
      φ.simplexMap = eqToHom h → (∀ i, φ.map.toFun i ≠ none) → PieceValues.Covers φ →
        PieceValues.InvertsTupleMap Φ φ) :
    ∃ (P : GammaSpace.{u} n) (π : P ⟶ PBordFr n ⋙ SSet.uliftFunctor.{u, 0})
      (T : P ⟶ (S.moritaGamma n).truncate),
      IsLevelwiseWeakEquivalence π ∧ (∀ p, Function.Surjective ((π.app p).app (op ⦋0⦌))) ∧
      ∀ (v : MultiSimplex (n + 1))
        (p : (P.obj (SegalGamma.mk 1, op ((MultiSimplex.firstIndices n).obj v))) _⦋0⦌),
        D.IsChiralHomologyOfBordism v
          ((π.app (SegalGamma.mk 1, op ((MultiSimplex.firstIndices n).obj v))).app (op ⦋0⦌) p).down
          (((GammaSpace.intoAmbient T).app (SegalGamma.mk 1, op v)).app (op ⦋0⦌) p) := by
  let V := PieceValues.ofSection Φ
  have hI : V.InvertsOverIdentities := PieceValues.invertsOverIdentities_ofSection Φ hiso
  have hrlp := choices.rlp_forget_app (V := V) @hI
    (PieceValues.invertsMerging_ofSection Φ hinert hunion)
    fun _ P ↦ P.isMoritaFamily hI (PieceValues.invertsInert_ofSection Φ hinert) fun v _ Q r ↦
      CategoryTheory.Functor.map_id (S.gridDiagram n) (SegalGamma.mk 1) ▸
        PreChoice.isCompositeAlgebra_atVertex hext hiso hunion Q (𝟙 _)
          (MultiSimplex.toSnocZero v) r 0
  refine ⟨choices V, choices.forget V, choices.toMorita V,
    fun p ↦ IsWeakEquivalence.of_rlp (hrlp p), fun p ↦ surjective_app_zero_of_rlp (hrlp p),
    fun v c ↦ D.isChiralHomologyOfBordism_intoAmbient Φ v c (hext _) fun f hf ↦
      CutBoxes.isEquivalenceEdge_restrictSection_pieces Φ hiso f hf⟩

end Canon
