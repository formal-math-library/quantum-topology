import Canon.Lemmas.SatakeTheory.Existence.DirectImage.FamilyPullback
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.ColourPairs
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ActionOrbit
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap

/-!
# Maps of the parts without scalars on fibres

A map of the parts without scalars of two families over the operators of Hecke actions gives
functors between the fibres of the families over operators without scalars.  If it keeps
coCartesian edges, these functors keep what is carried along operations, and if it keeps colours,
they keep pairs of colours and modules.

## Main definitions and results

* `SatakeTheory.plainFibreIso`: the fibres of the part without scalars are fibres of the family.
* `SatakeTheory.Carries.comp_plainFibreIso_inv`: what is carried in them.
* `SatakeTheory.plainFibreMap`: the functors on fibres.
* `SatakeTheory.Carries.plainFibreMap`, `SatakeTheory.IsPair.plainFibreMap`: what they keep.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
  LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

variable {A B R K : SSet.{u + 1}} {QA : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {QB : B ⟶ nerve HeckeActionOperad.{u + 1}}

private theorem exists_plainFibreIso (Q : A ⟶ nerve HeckeActionOperad.{u + 1})
    (P : PlainOperator.{u + 1}) :
    ∃ e : (fibre (plainProj Q) (nerveEquiv.symm P) : SSet.{u + 1}) ≅
        fibre Q (nerveEquiv.symm P.operator),
      e.hom ≫ (fibre Q _).ι = (fibre (plainProj Q) _).ι ≫ pullback.fst _ _ :=
  exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback Q (nerveMap PlainOperator.toHecke))
    (ComposableArrows.ext₀ rfl)

/-- The fibres of the part without scalars are those of the family. -/
def plainFibreIso (Q : A ⟶ nerve HeckeActionOperad.{u + 1}) (P : PlainOperator.{u + 1}) :
    (fibre (plainProj Q) (nerveEquiv.symm P) : SSet.{u + 1}) ≅
      fibre Q (nerveEquiv.symm P.operator) :=
  (exists_plainFibreIso Q P).choose

@[reassoc]
theorem plainFibreIso_hom_ι (Q : A ⟶ nerve HeckeActionOperad.{u + 1}) (P : PlainOperator.{u + 1}) :
    (plainFibreIso Q P).hom ≫ (fibre Q _).ι = (fibre (plainProj Q) _).ι ≫ pullback.fst _ _ :=
  (exists_plainFibreIso Q P).choose_spec

/-- What is carried in a family is carried in its part without scalars. -/
theorem Carries.comp_plainFibreIso_inv (hA : IsCoCartesianFibration QA)
    {P P' : PlainOperator.{u + 1}} {f : P ⟶ P'}
    {a : K ⟶ (fibre QA (nerveEquiv.symm P.operator) : SSet.{u + 1})}
    {b : K ⟶ (fibre QA (nerveEquiv.symm P'.operator) : SSet.{u + 1})}
    (h : Carries QA (PlainOperator.toHecke.map f) a b) :
    Carries (plainProj QA) f (a ≫ (plainFibreIso QA P).inv) (b ≫ (plainFibreIso QA P').inv) := by
  refine .of_isPullback (IsPullback.of_hasPullback QA (nerveMap PlainOperator.toHecke)) hA
    (plainFibreIso_hom_ι QA P) (plainFibreIso_hom_ι QA P') (plainFibreIso QA P').isIso_hom
    ((congrArg₂ (Carries QA _) ?_ ?_).mpr h)
  · exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id a))
  · exact (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id b))

variable {Φ : plainPart QA ⟶ plainPart QB} (hΦ : Φ ≫ plainProj QB = plainProj QA)

/-- The functor between fibres of two families that a map of their parts without scalars gives. -/
def plainFibreMap (P : PlainOperator.{u + 1}) :
    (fibre QA (nerveEquiv.symm P.operator) : SSet.{u + 1}) ⟶
      fibre QB (nerveEquiv.symm P.operator) :=
  (plainFibreIso QA P).inv ≫ InfinityCat.fibreMap Φ hΦ _ ≫ (plainFibreIso QB P).hom

theorem plainFibreIso_hom_comp (P : PlainOperator.{u + 1}) :
    (plainFibreIso QA P).hom ≫ plainFibreMap hΦ P =
      InfinityCat.fibreMap Φ hΦ _ ≫ (plainFibreIso QB P).hom :=
  (plainFibreIso QA P).hom_inv_id_assoc _

theorem plainFibreMap_ι (P : PlainOperator.{u + 1}) : plainFibreMap hΦ P ≫ (fibre QB _).ι =
    (plainFibreIso QA P).inv ≫ (fibre (plainProj QA) _).ι ≫ Φ ≫ pullback.fst _ _ := by
  have h : InfinityCat.fibreMap Φ hΦ (nerveEquiv.symm P) ≫ (fibre (plainProj QB) _).ι =
      (fibre (plainProj QA) _).ι ≫ Φ := Subcomplex.lift_ι _ _
  rw [plainFibreMap, Category.assoc, Category.assoc, plainFibreIso_hom_ι, reassoc_of% h]

/-- **The functors keep what is carried** along operations without scalars. -/
theorem Carries.plainFibreMap (hA : IsCoCartesianFibration QA) (hB : IsCoCartesianFibration QB)
    (hc : ∀ e, IsCoCartesianEdge (plainProj QA) e → IsCoCartesianEdge (plainProj QB) (Φ.app _ e))
    {P P' : PlainOperator.{u + 1}} {f : P ⟶ P'}
    {a : K ⟶ (fibre QA (nerveEquiv.symm P.operator) : SSet.{u + 1})}
    {b : K ⟶ (fibre QA (nerveEquiv.symm P'.operator) : SSet.{u + 1})}
    (h : Carries QA (PlainOperator.toHecke.map f) a b) :
    Carries QB (PlainOperator.toHecke.map f) (a ≫ plainFibreMap hΦ P)
      (b ≫ plainFibreMap hΦ P') := by
  have sB := IsPullback.of_hasPullback QB (nerveMap PlainOperator.toHecke)
  refine (congrArg₂ (Carries QB _) ?_ ?_).mp (((h.comp_plainFibreIso_inv hA).map hΦ
    hc).comp_nerveMap sB.w (fun _ => hB.isCoCartesianEdge_app_of_isPullback sB)
      (plainFibreIso_hom_ι QB P) (plainFibreIso_hom_ι QB P'))
  · exact (congrArg (· ≫ _) (Category.assoc _ _ _)).trans (Category.assoc _ _ _)
  · exact (congrArg (· ≫ _) (Category.assoc _ _ _)).trans (Category.assoc _ _ _)

variable {r : R ⟶ nerve FactorisationOperad.{u + 1}} {cA : A ⟶ R} {cB : B ⟶ R}
  {hcA : cA ≫ r = QA ≫ nerveMap algebraPart} {hcB : cB ≫ r = QB ≫ nerveMap algebraPart}

/-- **The functors keep colours**, if the map does. -/
theorem plainFibreMap_comp_coloursAt [InnerFibration r]
    (hcol : AreNaturallyEquivalentOver r (Φ ≫ pullback.fst _ _ ≫ cB) (pullback.fst _ _ ≫ cA))
    (P : PlainOperator.{u + 1}) :
    AreNaturallyEquivalent (plainFibreMap hΦ P ≫ coloursAt hcB P.operator)
      (coloursAt hcA P.operator) := by
  refine DerivedGeometry.areNaturallyEquivalent_of_ι
    ((congrArg₂ (AreNaturallyEquivalentOver r) ?_ ?_).mp
      (CatTransfer.areNaturallyEquivalentOver_comp_left
        ((plainFibreIso QA P).inv ≫ (fibre (plainProj QA) _).ι) hcol))
  · rw [Category.assoc, Category.assoc, coloursAt_ι, ← Category.assoc (plainFibreMap hΦ P),
      plainFibreMap_ι]
    simp only [Category.assoc]
  · rw [coloursAt_ι, Category.assoc, ← plainFibreIso_hom_ι_assoc, Iso.inv_hom_id_assoc]

/-- **The functors keep pairs of colours and modules.** -/
theorem IsPair.plainFibreMap [InnerFibration r] (hA : IsCoCartesianFibration QA)
    (hB : IsCoCartesianFibration QB)
    (hc : ∀ e, IsCoCartesianEdge (plainProj QA) e → IsCoCartesianEdge (plainProj QB) (Φ.app _ e))
    (hcol : AreNaturallyEquivalentOver r (Φ ≫ pullback.fst _ _ ≫ cB) (pullback.fst _ _ ≫ cA))
    {P P' : PlainOperator.{u + 1}} {φ : P ⟶ P'}
    {c : K ⟶ (fibre r (nerveEquiv.symm P.operator.points) : SSet.{u + 1})}
    {m : K ⟶ (fibre QA (nerveEquiv.symm P'.operator) : SSet.{u + 1})}
    {g : K ⟶ (fibre QA (nerveEquiv.symm P.operator) : SSet.{u + 1})}
    (h : IsPair hcA (PlainOperator.toHecke.map φ) c m g) :
    IsPair hcB (PlainOperator.toHecke.map φ) c (m ≫ plainFibreMap hΦ P')
      (g ≫ plainFibreMap hΦ P) := by
  have : Quasicategory (fibre r (nerveEquiv.symm P.operator.points) : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fibre _ _
  exact ⟨((congrArg (AreNaturallyEquivalent · _) (Category.assoc _ _ _)).mpr
    ((plainFibreMap_comp_coloursAt hΦ hcol P).comp_left g)).trans h.1,
    h.2.plainFibreMap hΦ hA hB hc⟩

end SatakeTheory

end
