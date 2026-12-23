/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.VonNeumann.BimoduleMaps
import Canon.Lemmas.StatementNotions.ConformalNets.DefectClasses
import Canon.Lemmas.StatementNotions.ConformalNets.EqualCategories
import Canon.Lemmas.StatementNotions.ConformalNets.TensorClasses
import Canon.Lemmas.FieldTheoryResults.ConformalNets.DualityWitnesses

/-!
# Classes of defects

In a dicategory object of conformal nets every 1-morphism between two nets is a defect and every
2-morphism between two defects is a sector. Two defects have one class in the homotopy category if
and only if an invertible sector joins them.

## Main results

* `StatementNotions.ConformalNets.exists_defectArrow`: morphisms of the homotopy category between nets
  are classes of defects.
* `StatementNotions.ConformalNets.defectArrow_eq_iff`: equality of these classes.
-/

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConformalNets FieldTheoryResults.Dicategory ConformalNet
  VonNeumannAlgebra StatementNotions.CellClasses

namespace StatementNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {O : FieldTheoryResults.ConformalNets.Operations} {C : Dicategory ConcreteTwoCategory.smc.{1, 0}}
  (h : IsNetsDicategory O C.toTransformations) {A B : FiniteNet} {D E : Defect A B}

/-- Every 1-morphism between two nets is a defect. -/
theorem exists_defectMor (F : HomBicategory C ((netCell h.operations.cells).obj A)
    ((netCell h.operations.cells).obj B)) : ∃ D : Defect A B, defectMor h D = F := by
  obtain ⟨F, hs, ht⟩ := F
  obtain ⟨⟨A', B', D⟩, rfl⟩ := (bijective_functorOfEq_obj h.operations.cells.eq.1.2.1).2 F
  obtain rfl := (bijective_functorOfEq_obj h.operations.cells.eq.1.1).1
    ((src_defectCell h.operations.cells D).symm.trans hs)
  obtain rfl := (bijective_functorOfEq_obj h.operations.cells.eq.1.1).1
    ((tgt_defectCell h.operations.cells D).symm.trans ht)
  exact ⟨D, rfl⟩

/-- Every 2-morphism between two defects is a sector. -/
theorem exists_sectorMor (f : defectMor h D ⟶ defectMor h E) :
    ∃ H : DefectSector D E, sectorMor h H = f := by
  obtain ⟨f, hs, ht⟩ := f
  obtain ⟨⟨A', B', D', E', H⟩, rfl⟩ := (bijective_functorOfEq_obj h.operations.cells.eq.1.2.2).2 f
  have hD := (bijective_functorOfEq_obj h.operations.cells.eq.1.2.1).1
    ((src_sectorCell h.operations.cells H).symm.trans hs)
  have hE := (bijective_functorOfEq_obj h.operations.cells.eq.1.2.1).1
    ((tgt_sectorCell h.operations.cells H).symm.trans ht)
  cases hD
  cases hE
  exact ⟨H, rfl⟩

/-- A 3-morphism of sectors is a map of bimodules. -/
theorem exists_bimoduleMor {H L : DefectSector D E} (f : sectorMor h H ⟶ sectorMor h L) :
    ∃ g : H.sector.toBimodule ⟶ L.sector.toBimodule, bimoduleMor h g = f := by
  obtain ⟨f, hs, ht⟩ := f
  obtain ⟨f, rfl⟩ := (bijective_functorOfEq_map h.operations.cells.eq.1.2.2
    ⟨A, B, D, E, H⟩ ⟨A, B, D, E, L⟩).2 f
  have hu : SectorObj.upperFunctor.map f = 𝟙 (⟨A, B, D⟩ : DefectObj) :=
    eq_of_isEqUpTo (isEqUpTo_of_isEqToHom (isEqToHom_of_functorOfEq _
      ((isEqUpTo_map (sectorCell_source h.operations.cells) f).symm.isEqToHom hs))
        (IsEqToHom.refl _) rfl)
  have hl : SectorObj.lowerFunctor.map f = 𝟙 (⟨A, B, E⟩ : DefectObj) :=
    eq_of_isEqUpTo (isEqUpTo_of_isEqToHom (isEqToHom_of_functorOfEq _
      ((isEqUpTo_map (sectorCell_target h.operations.cells) f).symm.isEqToHom ht))
        (IsEqToHom.refl _) rfl)
  have hu' (x) : f.upper.hom BiInterval.standard x = x :=
    congrArg (fun k : DefectHom ⟨A, B, D⟩ ⟨A, B, D⟩ => k.iso.hom BiInterval.standard x) hu
  have hl' (x) : f.lower.hom BiInterval.standard.reverse x = x := congrArg
    (fun k : DefectHom ⟨A, B, E⟩ ⟨A, B, E⟩ => k.iso.hom BiInterval.standard.reverse x) hl
  let g : H.sector.toBimodule ⟶ L.sector.toBimodule :=
    { toCLM := SectorHom.toCLM f
      comp_left := fun x => (f.comm_upper _ BiInterval.isUpper_standard x).trans
        (congrArg (fun z => L.sector.upper _ BiInterval.isUpper_standard z ∘L f.toCLM) (hu' x))
      comp_right := fun y => (f.comm_lower _ BiInterval.isLower_standard_reverse _).trans
        (congrArg (fun z => L.sector.lower _ BiInterval.isLower_standard_reverse z ∘L f.toCLM)
          (hl' _)) }
  exact ⟨g, Subtype.ext (congrArg (sectorCell h.operations.cells).map
    (eq_bimoduleHom g f hu hl rfl).symm)⟩

/-- Different maps of bimodules give different 3-morphisms. -/
theorem injective_bimoduleMor {H L : DefectSector D E} :
    Function.Injective (bimoduleMor h (H := H) (L := L)) := fun f g e =>
  Bimodule.Hom.ext (congrArg SectorHom.toCLM ((bijective_functorOfEq_map
    h.operations.cells.eq.1.2.2 ⟨A, B, D, E, H⟩ ⟨A, B, D, E, L⟩).1 (congrArg Subtype.val e) :
      bimoduleHom f = bimoduleHom g))

/-- Isomorphic 2-morphisms are unitarily equivalent sectors. -/
theorem isUnitarilyEquivalent_of_iso {H L : DefectSector D E} (e : sectorMor h H ≅ sectorMor h L) :
    H.sector.toBimodule.IsUnitarilyEquivalent L.sector.toBimodule := by
  obtain ⟨f, hf⟩ := exists_bimoduleMor h e.hom
  obtain ⟨g, hg⟩ := exists_bimoduleMor h e.inv
  refine FurtherNotions.BimoduleMaps.nonempty_iso_iff.1 ⟨⟨f, g, injective_bimoduleMor h ?_,
    injective_bimoduleMor h ?_⟩⟩
  · exact ((sectorReading h A B).three_comp f g).trans ((congrArg₂ (· ≫ ·) hf hg).trans
      (e.hom_inv_id.trans ((sectorReading h A B).three_id H).symm))
  · exact ((sectorReading h A B).three_comp g f).trans ((congrArg₂ (· ≫ ·) hg hf).trans
      (e.inv_hom_id.trans ((sectorReading h A B).three_id L).symm))

/-- A sector that is isomorphic to an identity is a vacuum sector. -/
theorem isVacuum_of_iso {V : DefectSector D D} (e : 𝟙 (defectMor h D) ≅ sectorMor h V) :
    V.sector.IsVacuum := by
  obtain ⟨S, U, hl, hr⟩ := isVacuum_vacuum O D
  obtain ⟨U', hl', hr'⟩ := isUnitarilyEquivalent_of_iso h (eqToIso (id_defectMor h D).symm ≪≫ e)
  exact ⟨S, U.trans U', fun x v => (congrArg U' (hl x v)).trans (hl' x _),
    fun y v => (congrArg U' (hr y v)).trans (hr' y _)⟩

/-- The chosen vertical fusion of two sectors is a vertical fusion. -/
theorem isVerticalFusion_vertical (O : FieldTheoryResults.ConformalNets.Operations) {F : Defect A B}
    (H : DefectSector D E) (K : DefectSector E F) :
    Sector.IsVerticalFusion H.sector K.sector (O.vertical H K).sector :=
  ⟨O.standard E, (O.verticalFusion H K).product, (O.verticalFusion H K).iso,
    (O.verticalFusion H K).isBimoduleUnitary.1, (O.verticalFusion H K).isBimoduleUnitary.2⟩

/-- Defects that are isomorphic by classes of 2-morphisms are joined by an invertible sector. -/
theorem exists_isInvertible_of_iso
    (e : (⟨defectMor h D⟩ : HomotopyOneCategory (HomBicategory C _ _)) ≅ ⟨defectMor h E⟩) :
    ∃ H : DefectSector D E, H.sector.IsInvertible := by
  obtain ⟨f, g, ⟨i⟩, ⟨j⟩⟩ := HomotopyOneCategory.nonempty_iso_iff_equivalent.1 ⟨e⟩
  obtain ⟨H, rfl⟩ := exists_sectorMor h f
  obtain ⟨K, rfl⟩ := exists_sectorMor h g
  exact ⟨H, K.sector, _, _, ⟨isVerticalFusion_vertical O H K,
    isVacuum_of_iso h (i ≪≫ eqToIso (sectorMor_comp h H K))⟩, isVerticalFusion_vertical O K H,
    isVacuum_of_iso h (j.symm ≪≫ eqToIso (sectorMor_comp h K H))⟩

/-- **Two defects have one class in the homotopy category** if and only if an invertible sector
joins them. -/
theorem defectArrow_eq_iff : defectArrow h D = defectArrow h E ↔
    ∃ H : DefectSector D E, H.sector.IsInvertible := by
  refine ⟨fun e => exists_isInvertible_of_iso h (HoCat.oneClass_eq_iff.1 e).some, ?_⟩
  rintro ⟨H, hH⟩
  obtain ⟨H, K, V, W, ⟨w, hV⟩, w', hW⟩ := exists_separable_inverse hH
  have := (defectReading h).isIso_two H K V W w hV w' hW
  exact HoCat.oneClass_eq_iff.2 ⟨@asIso _ _ _ _ ((defectReading h).two H) this⟩

/-- Every morphism between two nets is the class of a defect. -/
theorem exists_defectArrow (f : netObject h A ⟶ netObject h B) :
    ∃ D : Defect A B, defectArrow h D = f := by
  obtain ⟨F, rfl⟩ := Quot.exists_rep f
  obtain ⟨D, rfl⟩ := exists_defectMor h F
  exact ⟨D, rfl⟩

end StatementNotions.ConformalNets
