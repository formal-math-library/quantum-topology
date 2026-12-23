import Canon.Lemmas.InfinityCat.LocalizationEnlarge
import Canon.Lemmas.InfinityCat.LocalizationFunctors
import Canon.Lemmas.PointedMorita.AlignedOpens
import Canon.Lemmas.PointedMorita.BasicFamily
import Canon.Lemmas.PointedMorita.RealizationChains
import Canon.Lemmas.FurtherNotions.GluedExcision.Models.ChainLocalization

/-!
# Families of cells are a localization of aligned families of boxes

Let hyperplanes be given by numbers that increase strictly in every direction.  The families of
cells are the localization of the aligned families of boxes at the maps that become isomorphisms of
families of cells.  So a map out of the aligned families of boxes that only sees their cells comes
from a map out of the families of cells, which is unique.  The same is true for the families of
cells with a property, for instance for those of basic cells.

## Main definitions

* `FactorizationHomology.BoxTuple.toCells`: the functor from aligned families of boxes.

## Main results

* `FactorizationHomology.isLocalizationAt_cells`
* `FactorizationHomology.isLocalizationAt_cellsOfOpens`,
  `FactorizationHomology.isLocalizationAt_basicCellsOfOpens`: the cases of all aligned families of
  boxes and of those of basic boxes, as families of open subsets.
-/

universe u

open CategoryTheory SSet Simplicial
open InfinityCat FurtherTheory FurtherNotions.GluedExcision

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory} (s : ∀ d, Fin (K d).len → ℝ)
  (P : ObjectProperty (CellFamily.{u} K))

namespace CellFamily

/-- Families of cells that are isomorphic to basic families are basic. -/
instance : (IsBasic.{u} (K := K)).IsClosedUnderIsomorphisms where
  of_iso {p q} e hp b d := by
    obtain ⟨a, ha, -⟩ := Option.bind_eq_some_iff.1
      (congrFun (congrArg Subtype.val e.inv_hom_id) b : (e.inv.1 b).bind e.hom.1 = some b)
    have h := e.inv.2.1 b a ha d
    exact (Fin.le_def.1 h.2).trans ((hp a d).trans (Nat.succ_le_succ (Fin.le_def.1 h.1)))

namespace Realization

/-- The families of cells are the localization of their realizations by boxes. -/
theorem isLocalizationAt_forgetFull (hs : ∀ d, StrictMono (s d)) : IsLocalizationAt
    (nerveEdges ((MorphismProperty.isomorphisms _).inverseImage (forgetFull s P)))
    (nerveMap (forgetFull s P)) := by
  have h : IsLocalizationAt
      (nerveEdges ((MorphismProperty.isomorphisms _).inverseImage (liftedForget s P)))
      (nerveMap (liftedForget s P)) := by
    refine isLocalizationAt_of_le (isLocalizationAt_nerveMap_of_chainLift fun τ =>
      isContractible_nerve_chainLift τ hs) (fun e ⟨he, he'⟩ => ?_) fun e he => ?_
    · change IsIso _
      rw [he']
      infer_instance
    · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
      have : IsIso ((liftedForget s P).map f) := he
      rw [nerveMap_app_mk₁]
      exact isInvertibleEdge_nerve_mk₁ _
  exact isLocalizationAt_iso_comp (nerveLiftIso (P.inverseImage (forget s)).FullSubcategory).symm
    (fun e => isIso_iff_of_reflects_iso ((forgetFull s P).map (ComposableArrows.hom e))
      ULiftHom.equiv.functor)
    (isLocalizationAt_comp_of_isEquivalence h (isEquivalence_of_isIso (nerveLiftIso _).hom))

variable [P.IsClosedUnderIsomorphisms]

/-- The realizations of the families of cells with a property are aligned families of boxes. -/
def fullEquivalence : (P.inverseImage (forget s)).FullSubcategory ≌
    (P.inverseImage (BoxTuple.toCellFamily s)).FullSubcategory :=
  (toAligned.{u} s).asEquivalence.congrFullSubcategory (funext fun x => propext
    (P.prop_iff_of_iso ((toAlignedCompIso s).app x)))

end Realization

end CellFamily

/-- The families of cells of aligned families of boxes, for the families of cells with a
property. -/
def BoxTuple.toCells : (P.inverseImage (toCellFamily s)).FullSubcategory ⥤ P.FullSubcategory :=
  P.lift ((P.inverseImage (toCellFamily s)).ι ⋙ toCellFamily s) fun U => U.property

open CellFamily.Realization

variable [P.IsClosedUnderIsomorphisms]

/-- The boxes of a realization have the cells of the realization. -/
def fullEquivalenceCompIso :
    (fullEquivalence s P).functor ⋙ BoxTuple.toCells s P ≅ forgetFull s P :=
  NatIso.ofComponents (fun x => P.isoMk ((toAlignedCompIso s).app x.obj)) fun f =>
    ObjectProperty.hom_ext _ ((toAlignedCompIso s).hom.naturality f.hom)

variable {P}

/-- **The families of cells are the localization of the aligned families of boxes** at the maps that
become isomorphisms of families of cells.  The aligned families may be replaced by an equivalent
category `A`, for instance one in another universe. -/
theorem isLocalizationAt_cells (hs : ∀ d, StrictMono (s d)) {A : Type u} [Category.{0} A]
    {F : A ⥤ P.FullSubcategory}
    (e : A ≌ (P.inverseImage (BoxTuple.toCellFamily s)).FullSubcategory)
    (i : e.functor ⋙ BoxTuple.toCells s P ≅ F) : IsLocalizationAt
      (nerveEdges ((MorphismProperty.isomorphisms _).inverseImage F)) (nerveMap F) :=
  isLocalizationAt_nerveMap_of_equivalence (isLocalizationAt_forgetFull s P hs)
    (e.trans (fullEquivalence s P).symm)
    (Functor.isoWhiskerLeft (e.functor ⋙ (fullEquivalence s P).inverse)
        (fullEquivalenceCompIso s P).symm ≪≫
      Functor.isoWhiskerLeft e.functor (Functor.isoWhiskerRight (fullEquivalence s P).counitIso
        (BoxTuple.toCells s P)) ≪≫ i)

variable {s}

/-- **The families of cells are the localization of the aligned families of open boxes** at the maps
that become isomorphisms of families of cells. -/
theorem isLocalizationAt_cellsOfOpens (hs : ∀ d, StrictMono (s d)) : IsLocalizationAt
    (nerveEdges ((MorphismProperty.isomorphisms _).inverseImage (cellsOfOpens.{u} s)))
    (nerveMap (cellsOfOpens s)) := by
  let P : ObjectProperty (CellFamily.{u} K) := ⊤
  have h := isLocalizationAt_cells (P := P) s hs (F := P.lift (cellsOfOpens s) fun _ => trivial)
    ((BoxTuple.boxesOf BoxTuple.IsAligned).asEquivalence.trans
      (ObjectProperty.topEquivalence _).symm) (Iso.refl _)
  have e : nerveEdges ((MorphismProperty.isomorphisms _).inverseImage (P.lift (cellsOfOpens s)
      fun _ => trivial)) = nerveEdges ((MorphismProperty.isomorphisms _).inverseImage
        (cellsOfOpens s)) :=
    funext fun e => propext (isIso_iff_of_reflects_iso _ P.ι).symm
  exact e ▸ isLocalizationAt_comp_of_isEquivalence h
    (CoherentNerve.isEquivalence_nerveMap (ObjectProperty.topEquivalence _))

/-- **The families of basic cells are the localization of the aligned families of basic open boxes**
at the maps that become isomorphisms of families of cells. -/
theorem isLocalizationAt_basicCellsOfOpens (hs : ∀ d, StrictMono (s d)) : IsLocalizationAt
    (nerveEdges ((MorphismProperty.isomorphisms _).inverseImage (basicCellsOfOpens.{u} s)))
    (nerveMap (basicCellsOfOpens s)) := by
  let G : (BoxTuple.opensWith.{u} (BoxTuple.IsAligned ⊓ BoxTuple.IsBasic s)).FullSubcategory ⥤
      ((CellFamily.IsBasic.{u} (K := K)).inverseImage (BoxTuple.toCellFamily s)).FullSubcategory :=
    ObjectProperty.lift _ (ObjectProperty.ιOfLE (BoxTuple.opensWith_mono inf_le_left) ⋙
      BoxTuple.boxesOf BoxTuple.IsAligned) fun U => ((basicCellsOfOpens s).obj U).property
  have : (G ⋙ ObjectProperty.ι _).Faithful := Functor.Faithful.comp
    (ObjectProperty.ιOfLE (BoxTuple.opensWith_mono inf_le_left)) (BoxTuple.boxesOf _)
  have : (G ⋙ ObjectProperty.ι _).Full := Functor.Full.comp
    (ObjectProperty.ιOfLE (BoxTuple.opensWith_mono inf_le_left)) (BoxTuple.boxesOf _)
  have : G.Faithful := .of_comp G (ObjectProperty.ι _)
  have : G.Full := .of_comp_faithful G (ObjectProperty.ι _)
  have : G.EssSurj := ⟨fun U => ⟨⟨BoxTuple.opens U.obj.obj, U.obj.obj.box, fun _ => rfl,
    U.obj.property, U.property⟩, ⟨eqToIso (ObjectProperty.FullSubcategory.ext
      (ObjectProperty.FullSubcategory.ext (BoxTuple.of_choose (Q' := (· = U.obj.obj)) _
        ⟨U.obj.obj.box, fun _ => rfl, rfl⟩)))⟩⟩⟩
  have : G.IsEquivalence := { }
  exact isLocalizationAt_cells s hs G.asEquivalence (Iso.refl _)

end FactorizationHomology
