import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoicesFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Monoidal.Inert
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Monoidal.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Monoidal.Union
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.UniversalExtension

/-!
# Composite algebras over framed bordisms in a good target

The universal extension of an algebra over little discs restricts to every framed manifold as
topological chiral homology, inverts inert maps of tuples which keep their members, and sends
disjoint unions to equivalences. Its space of choices is then a diagram equivalent to framed
bordisms with a map to composite algebras.

## Main results

* `Canon.DiscsAndFamilies.isChiralHomologyExtension_of_isColimitCylinder`
* `Canon.DiscAlgebra.exists_chiralHomologyFamily_of_isGood`

See more: Lurie, *On the classification of topological field theories*, Section 4.1.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

open RelativeExtension
open Bordism.PieceValues (Covers InvertsTupleMap)

variable {n N : ℕ} {S : SymmetricMonoidalQuasicategory.{u + 1}} {D : DiscAlgebra n S}

/-- An inert map of tuples of open subsets which keeps the members covers its targets. -/
theorem OpenTuple.covers_familyTupleMap {M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))}
    {U V : OpenTuple M.carrier} (φ : U ⟶ V) (hφ : SegalGamma.IsInert φ.1)
    (h : ∀ i j, φ.1.toFun i = some j → U.member i = V.member j) :
    Covers (familyTupleMap φ) := fun j p hp ↦ by
  obtain ⟨i, hi, -⟩ := hφ j
  refine ⟨i, hi, p, ?_, ?_⟩
  · show p ∈ (M.openMember (U.member i)).carrier
    rw [h i j hi]
    exact hp
  · show (p.1, TopologicalSimplex.map (𝟙 _) p.2) = p
    rw [TopologicalSimplex.map_id]
    rfl

/-- A total extension of an algebra with colimit cocones on the discs over every tuple is
topological chiral homology on every manifold. -/
theorem DiscsAndFamilies.isChiralHomologyExtension_of_isColimitCylinder
    {Φ : PartialSection (upMap.{u + 1} (toGamma n).toNerve) S.diagram fun {_} _ ↦ True}
    (hr : ∀ {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m),
      Φ.toNerveSection.app ((inclDiscs n).app m σ) = D.toSection.app σ)
    (hc : ∀ (T : FamilyTuple n) (c : SegalGamma)
      (h : vertexObj (upMap.{u + 1} (toGamma n).toNerve) (tuplePoint T) ⟶ c),
      SSet.IsColimitCylinder
        (sliceCocone (upMap.{u + 1} (toGamma n).toNerve) (P := IsDiscVertex) Φ (tuplePoint T) h)
        (vertexValue (upMap.{u + 1} (toGamma n).toNerve) Φ (tuplePoint T) h))
    (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))) :
    D.IsChiralHomologyExtension M (DiscsAndOpens.restrictSection Φ.toNerveSection M) := by
  refine isChiralHomologyExtension_toNerveSection hr hc M fun e he he' ↦ ?_
  obtain ⟨U, V, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  have e' : (nerveMap (OpenTuple.toFamilyTuple M)).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
      ComposableArrows.mk₁ ((OpenTuple.toFamilyTuple M).map φ) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [e']
  exact invertsTupleMap_of_isInert hr hc (OpenTuple.familyTupleMap φ) rfl rfl he
    (OpenTuple.covers_familyTupleMap φ he he')

/-- In a good target an algebra over little discs gives a diagram equivalent to framed bordisms
with a map to composite algebras under which every bordism goes to its topological chiral
homology. -/
theorem DiscAlgebra.exists_chiralHomologyFamily_of_isGood (hS : S.IsGood) (D : DiscAlgebra n S) :
    ∃ (P : GammaSpace.{u + 1} n) (π : P ⟶ PBordFr n ⋙ SSet.uliftFunctor.{u + 1, 0})
      (T : P ⟶ (S.moritaGamma n).truncate),
      IsLevelwiseWeakEquivalence π ∧ (∀ p, Function.Surjective ((π.app p).app (op ⦋0⦌))) ∧
      ∀ (v : MultiSimplex (n + 1))
        (p : (P.obj (SegalGamma.mk 1, op ((MultiSimplex.firstIndices n).obj v))) _⦋0⦌),
        D.IsChiralHomologyOfBordism v
          ((π.app (SegalGamma.mk 1, op ((MultiSimplex.firstIndices n).obj v))).app (op ⦋0⦌) p).down
          (((GammaSpace.intoAmbient T).app (SegalGamma.mk 1, op v)).app (op ⦋0⦌) p) := by
  obtain ⟨Φ, hr, hc⟩ := DiscsAndFamilies.exists_universalExtension hS D
  exact D.exists_chiralHomologyFamily Φ.toNerveSection
    (DiscsAndFamilies.isChiralHomologyExtension_of_isColimitCylinder hr hc)
    (fun φ _ ↦ DiscsAndFamilies.invertsTupleMap_of_isWeakEquivalence hc φ)
    (DiscsAndFamilies.invertsTupleMap_of_isInert hr hc)
    (DiscsAndFamilies.invertsTupleMap_of_covers hc)

end Canon
