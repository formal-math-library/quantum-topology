import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.CompositeExtension
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointImages
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.ConnectiveAffine
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AffineCounits
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Edges

/-!
# Direct images of structure sheaves

The direct image of the structure sheaf along an affine map changes base along every map.  For an
affine source it is the direct image of the free module from the universal point.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_baseChange_structureSheaf_iso`: base change.
* `SatakeTheory.MainEquivalence.exists_pointValueFunctor_adjunction`: affine sources.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  SatakeTheory.Tori

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {U V X : Prestack k}

section

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Direct images, in the monoidal homotopy category. -/
def colourAdjunction {q : U ⟶ V} {R} (a : inverseImage q ⊣ R) : pullbackColourMap hm q ⊣
    (hoToColours hm U).inv ⋙ R ⋙ hoToColours hm V :=
  (((hoToColours hm V).asEquivalence.symm.toAdjunction.comp a).comp
    (hoToColours hm U).asEquivalence.toAdjunction).ofNatIsoLeft
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (hoToColoursSquare hm q) ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (hoToColours hm V).asEquivalence.counitIso _ ≪≫
            Functor.leftUnitor _)

/-- The direct image of the structure sheaf, in the monoidal homotopy category. -/
def colourImageIso (R : StableHomotopy (isStableCategory_qcoh U) ⥤
    StableHomotopy (isStableCategory_qcoh V)) :
    ((hoToColours hm U).inv ⋙ R ⋙ hoToColours hm V).obj (𝟙_ _) ≅
      (hoToColours hm V).obj (R.obj (hoObj (structureSheaf U))) :=
  (R ⋙ hoToColours hm V).mapIso ((hoToColours hm U).inv.mapIso (colourUnit hm U) ≪≫
    ((hoToColours hm U).asEquivalence.unitIso.app _).symm)

end

/-- **Base change of the direct image of the structure sheaf** along an affine map. -/
theorem nonempty_baseChange_structureSheaf_iso {b : U ⟶ V}
    (hb : IsAffineMorphism (Hom.points b)) (g : X ⟶ V) {R R'} (a : inverseImage b ⊣ R)
    (a' : inverseImage (fibreProduct.fst g b) ⊣ R') :
    Nonempty ((inverseImage g).obj (R.obj (hoObj (structureSheaf U))) ≅
      R'.obj (hoObj (structureSheaf (fibreProduct g b)))) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let c := colourAdjunction (hm := hm) a
  let c' := colourAdjunction (hm := hm) a'
  let T := ((hoToColours hm U).inv ⋙ R ⋙ hoToColours hm V).obj (𝟙_ _)
  let α : (pullbackColourMap hm b).obj T ⟶ 𝟙_ _ := c.counit.app (𝟙_ _)
  have hα : IsIso (c.homEquiv T _ α) := by
    rw [show c.homEquiv T _ α = 𝟙 T from
      (c.homEquiv_unit _ _ _).trans (c.right_triangle_components _)]
    infer_instance
  obtain ⟨β, hβ⟩ := _root_.MainEquivalence.exists_couniversal_fibreProduct hb
    ((isUniversalArrowTo_op_iff_bijective α).1 ((isUniversalArrowTo_op_iff c α).2 hα)) g (𝟙_ _)
  have := (isUniversalArrowTo_op_iff c' _).1 ((isUniversalArrowTo_op_iff_bijective β).2 hβ)
  exact ⟨(hoToColours hm X).preimageIso ((hoToColoursSquare hm g).app _ ≪≫
    (pullbackColourMap hm g).mapIso (colourImageIso R).symm ≪≫ (ρ_ _).symm ≪≫
      asIso (c'.homEquiv _ _ β) ≪≫ ((hoToColours hm _).inv ⋙ R' ⋙ hoToColours hm X).mapIso
        (Functor.Monoidal.εIso (pullbackColourMap hm _)).symm ≪≫ colourImageIso R')⟩

attribute [local instance] DivisionRing.toRatAlgebra

/-- The direct image of the structure sheaf of an affine prestack is the direct image of the free
module from its universal point. -/
theorem exists_pointValueFunctor_adjunction {T Y : Prestack k} {σ : T ⟶ Y}
    {y : (dgPoints T : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y) {A}
    (hσ : (dgPoints.algebra Y).app _ ((dgPointsMap σ).app _ y) = algebraVertex A) {R}
    (a : inverseImage σ ⊣ R) : ∃ G, Nonempty (pointValueFunctor hσ ⊣ G) ∧
      Nonempty (G.obj (freeModule A) ≅ R.obj (hoObj (structureSheaf T))) := by
  have hyA : (dgPoints.algebra T).app _ y = algebraVertex A := by
    rw [← hσ, ← dgPointsMap_algebra σ]
    rfl
  have : (pointValueFunctor hyA).IsEquivalence := StableHomotopy.isEquivalence_map
    (isEquivalence_pointValue (isCoCartesianFamily_moduleFamilyProj k).1 hyA hy)
  have h : inverseImage σ ⋙ pointValueFunctor hyA = pointValueFunctor hσ :=
    (StableHomotopy.map_comp _ _).symm.trans
      (congrArg _ (underlyingPullback_comp_pointValue _ hyA rfl hσ))
  have h' : (pointValueFunctor hyA).obj (hoObj (structureSheaf T)) = freeModule A :=
    congrArg hoObj (pointValue_structureSheaf hyA)
  refine ⟨(pointValueFunctor hyA).inv ⋙ R,
    ⟨(a.comp (pointValueFunctor hyA).asEquivalence.toAdjunction).ofNatIsoLeft (eqToIso h)⟩,
    ⟨R.mapIso ?_⟩⟩
  rw [← h']
  exact ((pointValueFunctor hyA).asEquivalence.unitIso.app (hoObj (structureSheaf T))).symm

end SatakeTheory.MainEquivalence
