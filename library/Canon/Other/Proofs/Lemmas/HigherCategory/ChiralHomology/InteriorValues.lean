import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoiceVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ExtensionPullback
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxesPointTuples
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceTrans
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.PushAlongIso

/-!
# Values of a choice on interior cut boxes

A choice for the values on pieces of a section over discs and families gives, at a vertex, an
equivalence on interior cut boxes between the section, restricted to the framed manifold of the
bordism, and the family of composite algebras.

## Main results

* `Canon.Bordism.PreChoice.isEquivalentTo_interior`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

namespace Bordism

/-- At a vertex, a choice for the values of a section over discs and families makes the section,
restricted to the framed manifold of the bordism and read on interior cut boxes, equivalent to
the family of composite algebras. -/
theorem PreChoice.isEquivalentTo_interior
    {Φ : NerveSection (DiscsAndFamilies.toGamma n).toNerve S.diagram}
    {v : MultiSimplex (n + 1)}
    {b : StructuredFamily (framingStructure n) 1
      (fun i ↦ ((MultiSimplex.firstIndices n).obj v i).len) ⦋0⦌}
    (P : PreChoice (m := SegalGamma.mk 1) (k := (MultiSimplex.firstIndices n).obj v)
      (a := ⦋0⦌) (PieceValues.ofSection Φ) b) (r : Fin ((v (Fin.last n)).len + 1)) :
    ((DiscsAndOpens.restrictSection Φ
        (b.family.isBordismFamily_total.thickenedManifold b.str)).pullback
      (nerveMap ((CutBoxes.IsInterior (k := (MultiSimplex.firstIndices n).obj v)
          (I := b.family.intervals)).ι ⋙ CutBoxes.pieces
            (b.family.isBordismFamily_total.thickenedManifold b.str) _ _) ≫
        (DiscsAndOpens.ofOpens
          (b.family.isBordismFamily_total.thickenedManifold b.str)).ofNerve)).IsEquivalentTo
      fun {m} c ↦ (S.diagram.map (SegalGamma.oneSmash _)).app m
        (((P.toFamily.transport (𝟙 _) (MultiSimplex.toSnocZero v) (𝟙 _)).atVertex r 0).app (m := m)
          ((c ⋙ (CutBoxes.IsInterior (k := (MultiSimplex.firstIndices n).obj v)
            (I := b.family.intervals)).ι) ⋙
              CutBoxes.toOver ((MultiSimplex.firstIndices n).obj v) b.family.intervals)) := by
  let k := (MultiSimplex.firstIndices n).obj v
  let M := b.family.isBordismFamily_total.thickenedManifold b.str
  let ι := (CutBoxes.IsInterior (k := k) (I := b.family.intervals)).ι
  let Φ' : NerveSection (nerveMap (FamilyTuple.toGamma n)) S.diagram :=
    FamilyTuple.ofNerve_toNerve n ▸ Φ.pullback (DiscsAndFamilies.ofFamilies n).ofNerve
  let R := ι ⋙ CutBoxes.pieces M k b.family.intervals ⋙ OpenTuple.toFamilyTuple M
  let G₁ := ι ⋙ CutBoxes.toOver k b.family.intervals ⋙ (Over.forget k).op ⋙
    SegalGamma.ofSimplices n
  let η : CutBoxes.interiorPieces b ⋙ FamilyTuple.toGamma n ⟶ G₁ :=
    Functor.whiskerLeft (CutBoxes.toFamilyBoxes k b.family.intervals)
      (oneLabel b.family.intervals)
  let A : NerveSection (nerveMap G₁) S.diagram := Φ'.restrictAlong R rfl
  let A' : NerveSection (nerveMap G₁) S.diagram :=
    NerveSection.pushAlong (K := 𝟭 SegalGamma) (Φ'.restrictAlong (CutBoxes.interiorPieces b) rfl) η
  have hiso : A'.IsEquivalentTo A.app :=
    NerveSection.isEquivalentTo_pushAlong_of_natIso S.isQuasicategory Φ'
      (CutBoxes.piecesIso b) rfl rfl η fun X ↦ heq_of_eq (CutBoxes.piecesIso_hom_app_map b X).symm
  have hB := (P.isEquivalentTo_atVertex r).pullback
    (nerveMap (CutBoxes.toFamilyBoxes k b.family.intervals))
  have castApp : ∀ {X : SSet.{0}} {p q : X ⟶ nerve SegalGamma} (e : q = p)
      (s : NerveSection q S.diagram) {m : SimplexCategoryᵒᵖ} (x : X.obj m),
      HEq ((e ▸ s : NerveSection p S.diagram).app x) (s.app x) := by
    rintro X p _ rfl s m x
    rfl
  have hpieces : ∀ {m : SimplexCategoryᵒᵖ} (σ : (nerve _).obj m), A'.app σ =
      (NerveSection.pullback (NerveSection.pushAlong (K := 𝟭 SegalGamma)
        (((PieceValues.ofSection Φ).value b).restrictAlong (labelled b.family.intervals) rfl)
        (oneLabel b.family.intervals))
        (nerveMap (CutBoxes.toFamilyBoxes k b.family.intervals))).app σ := fun {m} σ ↦
    congrArg _ (eq_of_heq ((Φ'.restrictAlong_app _ rfl σ).trans
      ((NerveSection.restrictAlong_app ((PieceValues.ofSection Φ).value b)
          (labelled b.family.intervals) rfl
          ((nerveMap (CutBoxes.toFamilyBoxes k b.family.intervals)).app m σ)).trans
        (Φ'.restrictAlong_app (FamilyBoxes.pieces b) FamilyBoxes.pieces_toGamma
          ((nerveMap (labelled b.family.intervals)).app m
            ((nerveMap (CutBoxes.toFamilyBoxes k b.family.intervals)).app m σ)))).symm))
  have hvertex : A'.IsEquivalentTo fun {m} c ↦ (S.diagram.map (SegalGamma.oneSmash _)).app m
        (((P.toFamily.transport (𝟙 _) (MultiSimplex.toSnocZero v) (𝟙 _)).atVertex r 0).app (m := m)
          ((c ⋙ ι) ⋙ CutBoxes.toOver k b.family.intervals)) := by
    rw [show A' = _ from NerveSection.ext (funext fun _ ↦ funext hpieces)]
    exact hB
  have hS : A = (DiscsAndOpens.restrictSection Φ M).pullback
      (nerveMap (ι ⋙ CutBoxes.pieces M k b.family.intervals) ≫
        (DiscsAndOpens.ofOpens M).ofNerve) :=
    NerveSection.ext (funext fun m ↦ funext fun σ ↦ eq_of_heq
      ((Φ'.restrictAlong_app _ rfl σ).trans ((castApp (FamilyTuple.ofNerve_toNerve n) _ _).trans
        (HEq.trans
          (NerveSection.app_heq Φ (congrArg (fun g ↦ (nerveMap (ι ⋙
              CutBoxes.pieces M k b.family.intervals) ≫ g).app m σ)
            (DiscsAndOpens.ofOpens_toFamilies M).symm))
          (castApp (DiscsAndOpens.toFamilies_toGamma M) (Φ.pullback (DiscsAndOpens.toFamilies M))
            ((nerveMap (ι ⋙ CutBoxes.pieces M k b.family.intervals) ≫
              (DiscsAndOpens.ofOpens M).ofNerve).app m σ)).symm))))
  exact hS ▸ (hiso.symm S.isQuasicategory).trans S.isQuasicategory hvertex

end Bordism

end Canon
