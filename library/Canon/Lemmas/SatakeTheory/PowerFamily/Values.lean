import Canon.Lemmas.LanglandsTheory.Family.BoxData
import Canon.Lemmas.LanglandsTheory.Family.PartValueFamilies
import Canon.Lemmas.SatakeTheory.PowerFamily.Evaluation

/-!
# Values at parts of families of functors

The value at a part, and the arrow along a map of parts, of the value at an object of `L` of a
section with values in functors from `L` are the values at that object of those of the section.

## Main results

* `SatakeTheory.sectionsPullback_evalSections`: values commute with pullback.
* `SatakeTheory.partValue_powerValue`, `SatakeTheory.valueEdge_powerValue`,
  `SatakeTheory.valueHom_powerValue`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {B E K K' L : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {a' : K' ⟶ B}
  [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)

/-- **Pullback of sections commutes with values.** -/
theorem sectionsPullback_evalSections (f : K' ⟶ K) (hf : f ≫ a = a') :
    L ◁ sectionsPullback (powerProj p L) f hf ≫ evalSections L (a' ▷ NFin.{w}) hp =
      evalSections L (a ▷ NFin.{w}) hp ≫ sectionsPullback p f hf := by
  refine sectionsOn_hom_ext ?_ ?_
  · rw [whiskerLeft_evalSections_family, whiskerLeft_sectionsPullback_familiesMap,
      relativeDiagrams.diagram_natural, ← exchangeFirst_natural_left_assoc,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_sectionsPullback_familiesMap,
      whisker_exchange_assoc, evalSections_family]
  · rw [Category.assoc, evalSections_proj, whiskerLeft_snd_assoc, sectionsPullback_proj,
      Category.assoc, sectionsPullback_proj, evalSections_proj]

/-- Pullback of sections commutes with the value at an object. -/
theorem sectionsPullback_sectionsAtObject (f : K' ⟶ K) (hf : f ≫ a = a') (l : L _⦋0⦌) :
    sectionsPullback (powerProj p L) f hf ≫ sectionsAtObject (a' ▷ NFin.{w}) hp l =
      sectionsAtObject (a ▷ NFin.{w}) hp l ≫ sectionsPullback p f hf := by
  rw [sectionsAtObject, sectionsAtObject, Category.assoc, ← sectionsPullback_evalSections,
    lift_whiskerLeft_assoc, comp_lift_assoc, SSet.comp_const, Category.id_comp, Category.comp_id]

/-- The pullback of the value of an object of sections at an object. -/
theorem sectionsPullback_app_sectionsAtObject (f : K' ⟶ K) (hf : f ≫ a = a') (l : L _⦋0⦌)
    (y : (sectionsOn (powerProj p L) a) _⦋0⦌) :
    (sectionsPullback p f hf).app _ ((sectionsAtObject (a ▷ NFin.{w}) hp l).app _ y) =
      (sectionsAtObject (a' ▷ NFin.{w}) hp l).app _
        ((sectionsPullback (powerProj p L) f hf).app _ y) := by
  rw [← NatTrans.comp_app_apply, ← sectionsPullback_sectionsAtObject, NatTrans.comp_app_apply]

/-- The family of the value at an object. -/
theorem familyAt_sectionsAtObject (l : L _⦋0⦌) (y : (sectionsOn (powerProj p L) a) _⦋0⦌) :
    familyAt ((sectionsAtObject (a ▷ NFin.{w}) hp l).app _ y) = familyAt y ≫ powerValue p l := by
  rw [familyAt, familyAt, Category.assoc, ← sectionsAtObject_family, ← SSet.const_comp,
    lift_whiskerLeft_assoc]

/-- The family of the value of an edge at an object. -/
theorem edgeFamily_sectionsAtObject (l : L _⦋0⦌) (e : (sectionsOn (powerProj p L) a) _⦋1⦌) :
    edgeFamily ((sectionsAtObject (a ▷ NFin.{w}) hp l).app _ e) =
      edgeFamily e ≫ powerValue p l := by
  rw [edgeFamily, edgeFamily, Category.assoc, ← sectionsAtObject_family, ← whiskerLeft_comp_assoc,
    SSet.yonedaEquiv_symm_comp]

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {n : ℕ} {σ : ComposableArrows O n}
  {s : partPoints ω σ ⟶ relativeDiagrams p L}
  (hs : IsCorrespondenceSection ω β (powerProj p L) σ s) (l : L _⦋0⦌)

include hp hs in
/-- The value at an object of a section is a section. -/
theorem isCorrespondenceSection_powerValue :
    IsCorrespondenceSection ω β p σ (s ≫ powerValue p l) :=
  evalSection_const s l ▸ isCorrespondenceSection_evalSection hp hs _

variable (hl : IsCorrespondenceSection ω β p σ (s ≫ powerValue p l))

/-- The value at a part is the value of the value at the part. -/
theorem partValue_powerValue (x : SubOperation π σ) :
    SSet.yonedaEquiv (partValue x hl) =
      (sectionsAtObject (partSpace.base ω β x ▷ NFin.{w}) hp l).app _
        (SSet.yonedaEquiv (partValue x hs)) := by
  refine familyAt_ext ?_ ?_
  · refine (pointedSetAt_partValue hl x).trans ((pointedSetAt_partValue hs x).symm.trans ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (sectionsAtObject_proj hp l) _) _).symm
  · rw [familyAt_sectionsAtObject, familyAt_partValue, familyAt_partValue, Category.assoc]

variable {x y : SubOperation π σ} {f : x ⟶ y} (h : PartTransport ω β f)

/-- The edge of a transport is the value of the edge. -/
theorem valueEdge_powerValue :
    (h.valueEdge hl).edge = (sectionsAtObject (partSpace.base ω β x ▷ NFin.{w}) hp l).app _
      (h.valueEdge hs).edge := by
  refine edgeFamily_ext ?_ ?_
  · refine (proj_valueEdge hl h).trans ((proj_valueEdge hs h).symm.trans ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (sectionsAtObject_proj hp l) _) _).symm
  · rw [edgeFamily_sectionsAtObject, edgeFamily_valueEdge, edgeFamily_valueEdge, Category.assoc]

/-- **The arrow of a transport** is the value of the arrow. -/
theorem valueHom_powerValue :
    h.valueHom hl ≍ (mapHomotopyCategory ((truncation 2).map
      (sectionsAtObject (partSpace.base ω β x ▷ NFin.{w}) hp l))).map (h.valueHom hs) :=
  homMk_heq_of_edge_eq _ _ _ (valueEdge_powerValue hp hs l hl h).symm

end SatakeTheory

end
