import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafSections

/-!
# Crystals on the point

Crystals on the point are complexes of vector spaces, so maps to the unit that are not zero have
sections, and there are no maps between different shifts of the unit.

## Main results

* `SatakeTheory.Transforms.Crystals.exists_section_of_ne_zero`
* `SatakeTheory.Transforms.Crystals.eq_zero_of_ne_zero`
* `SatakeTheory.Transforms.Crystals.exists_braiding_eq_smul`: the braiding of shifts of the unit.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor LanglandsSpectral
open DerivedGeometry.Prestack (point toPoint isStableCategory_qcoh
  preservesSmallColimits_underlyingPullback_field)

namespace SatakeTheory.Transforms

/-- Tensoring with an invertible object is an equivalence. -/
theorem isEquivalence_tensorRight_of_iso {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] {L L' : C} (e : L ⊗ L' ≅ 𝟙_ C) : (tensorRight L).IsEquivalence :=
  Functor.IsEquivalence.mk' (tensorRight L')
    ((rightUnitorNatIso C).symm ≪≫ (tensoringRight C).mapIso e.symm ≪≫ tensorRightTensor L L')
    ((tensorRightTensor L' L).symm ≪≫ (tensoringRight C).mapIso (β_ L' L ≪≫ e) ≪≫
      rightUnitorNatIso C)

namespace Crystals

variable {k : Type u} [Field k] [CharZero k]

section Shift

variable {X : ClassicalPrestack k} (V : Crystals X) (n : ℤ)

/-- Shifts are tensor products with shifts of the unit. -/
def tensorShiftIso : V ⊗ (𝟙_ (Crystals X))⟦n⟧ ≅ V⟦n⟧ :=
  ((tensorLeft V).commShiftIso n).app (𝟙_ _) ≪≫ (shiftFunctor _ n).mapIso (ρ_ V)

/-- Tensoring with a shift and back. -/
def tensorShiftCancel : V⟦n⟧ ⊗ (𝟙_ (Crystals X))⟦-n⟧ ≅ V :=
  tensorShiftIso (V⟦n⟧) (-n) ≪≫ (shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).app V

instance : (tensorRight ((𝟙_ (Crystals X))⟦-n⟧)).IsEquivalence :=
  isEquivalence_tensorRight_of_iso (β_ _ _ ≪≫ tensorShiftCancel (𝟙_ _) n)

end Shift

variable (k) in
/-- Sheaves on the point as crystals on the point. -/
def ofPoint : StableHomotopy (isStableCategory_qcoh (point k)) ⥤ Crystals (base k) :=
  hoPull (toPoint (base k).deRham) ⋙ ofStable (base k)

instance : (ofPoint k).IsEquivalence :=
  have : (hoPull (toPoint (base k).deRham)).IsEquivalence :=
    StableHomotopy.isEquivalence_map (RK1.isEquivalence_underlyingPullback_toPoint_base k)
  inferInstanceAs (_ ⋙ _).IsEquivalence

instance : (ofPoint k).Additive := inferInstanceAs (_ ⋙ _).Additive

instance : (ofPoint k).Linear k := inferInstanceAs ((_ ⋙ _).Linear k)

/-- The unit is the structure sheaf of the point. -/
theorem nonempty_ofPoint_iso :
    Nonempty ((ofPoint k).obj (unitObject (point k)) ≅ 𝟙_ (Crystals (base k))) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso (isCoCartesianFamily_moduleFamilyProj k)
    (base k).deRham
  exact ⟨(ofStable (base k)).mapIso (eqToIso (hoPull_obj_unitObject _)) ≪≫ e⟩

/-- Maps to the unit that are not zero have sections. -/
theorem exists_section_of_ne_zero {V : Crystals (base k)} {p : V ⟶ 𝟙_ (Crystals (base k))}
    (hp : p ≠ 0) : ∃ u, u ≫ p = 𝟙 _ := by
  obtain ⟨i⟩ := nonempty_ofPoint_iso (k := k)
  let j := (ofPoint k).objObjPreimageIso V
  obtain ⟨g, hg⟩ := (ofPoint k).map_surjective (j.hom ≫ p ≫ i.inv)
  let z := (shiftFunctorZero (StableHomotopy (isStableCategory_qcoh (point k))) ℤ).app
    (unitObject (point k))
  have hg' : g ≫ z.inv ≠ 0 := fun h => hp (by
    have h' : g = 0 := by simpa using congrArg (· ≫ z.hom) h
    rw [h', Functor.map_zero] at hg
    simpa using congrArg (j.inv ≫ · ≫ i.hom) hg.symm)
  have h : IsSplitEpi (g ≫ z.inv) := Tori.isSplitEpi_shift_point (n := 0) hg'
  obtain ⟨⟨u, hu⟩⟩ := h.exists_splitEpi
  have hu' : (z.inv ≫ u) ≫ g = 𝟙 _ := by
    have h' := congrArg (z.inv ≫ · ≫ z.hom) hu
    simpa using h'
  refine ⟨i.inv ≫ (ofPoint k).map (z.inv ≫ u) ≫ j.hom, ?_⟩
  have h' : j.hom ≫ p = (ofPoint k).map g ≫ i.hom := by simp [hg]
  rw [Category.assoc, Category.assoc, h', ← Functor.map_comp_assoc, hu']
  exact (congrArg (i.inv ≫ · ≫ i.hom) ((ofPoint k).map_id _)).trans (by simp)

/-- There are no maps between different shifts of the unit. -/
theorem eq_zero_of_ne_zero {n : ℤ} (hn : n ≠ 0)
    (f : 𝟙_ (Crystals (base k)) ⟶ (𝟙_ (Crystals (base k)))⟦n⟧) : f = 0 := by
  obtain ⟨i⟩ := nonempty_ofPoint_iso (k := k)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh (point k))
    (hD := isStableCategory_qcoh (base k).deRham)
    (preservesSmallColimits_underlyingPullback_field (toPoint (base k).deRham))
  let : (ofPoint k).CommShift ℤ := inferInstanceAs ((hoPull _ ⋙ ofStable _).CommShift ℤ)
  obtain ⟨g, hg⟩ := (ofPoint k).map_surjective
    (i.hom ≫ f ≫ i.inv⟦n⟧' ≫ ((ofPoint k).commShiftIso n).inv.app _)
  have h : g = 0 := RK1.eq_zero_of_hom_unit_shift_point k n hn g
  rw [h, Functor.map_zero] at hg
  have h' := congrArg (i.inv ≫ · ≫ ((ofPoint k).commShiftIso n).hom.app _ ≫ i.hom⟦n⟧' ) hg.symm
  simpa [← Functor.map_comp] using h'

/-- Endomorphisms of the unit are numbers. -/
theorem exists_eq_smul_unit (f : 𝟙_ (Crystals (base k)) ⟶ 𝟙_ (Crystals (base k))) :
    ∃ c : k, f = c • 𝟙 _ := by
  obtain ⟨i⟩ := nonempty_ofPoint_iso (k := k)
  obtain ⟨g, hg⟩ := (ofPoint k).map_surjective (i.hom ≫ f ≫ i.inv)
  obtain ⟨c, rfl⟩ := exists_eq_smul_unitObject g
  refine ⟨c, ?_⟩
  have h := congrArg (i.inv ≫ · ≫ i.hom) hg
  rw [Functor.map_smul, CategoryTheory.Functor.map_id] at h
  simpa using h.symm

/-- The braiding of a shift of the unit with itself is a number. -/
theorem exists_braiding_eq_smul (n : ℤ) : ∃ c : k, c ≠ 0 ∧
    (β_ ((𝟙_ (Crystals (base k)))⟦n⟧) ((𝟙_ (Crystals (base k)))⟦n⟧)).hom = c • 𝟙 _ := by
  let L := (𝟙_ (Crystals (base k)))⟦n⟧
  let F := tensorRight ((𝟙_ (Crystals (base k)))⟦-n⟧)
  let e : F.obj (F.obj (L ⊗ L)) ≅ 𝟙_ _ :=
    F.mapIso (F.mapIso (tensorShiftIso L n) ≪≫ tensorShiftCancel L n) ≪≫ tensorShiftCancel _ n
  obtain ⟨c, hc⟩ := exists_eq_smul_unit (e.inv ≫ F.map (F.map (β_ L L).hom) ≫ e.hom)
  have h1 : (β_ L L).hom = c • 𝟙 _ := by
    refine F.map_injective (F.map_injective ?_)
    have h2 := congrArg (e.hom ≫ · ≫ e.inv) hc
    simpa [F] using h2
  by_cases h : c = 0
  · rw [h, zero_smul] at h1
    have h' : 𝟙 (L ⊗ L) = 0 := by rw [← (β_ L L).hom_inv_id, h1, zero_comp]
    exact ⟨1, one_ne_zero, h1.trans (by rw [one_smul]; exact h'.symm)⟩
  · exact ⟨c, h, h1⟩

end Crystals

end SatakeTheory.Transforms

end
