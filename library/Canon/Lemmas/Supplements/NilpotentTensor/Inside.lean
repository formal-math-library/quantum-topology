import Canon.Lemmas.Supplements.NilpotentTensor.AdjointSubcategory
import Canon.Lemmas.TensorCat.FullSubcategory
import Mathlib.CategoryTheory.Abelian.Subcategory

/-!
# The adjoint subcategory of a tensor subcategory

A tensor subcategory `P` of a category `C` with duals is a category with duals of its own. Its
adjoint subcategory, formed inside `P`, consists of the objects of the adjoint subcategory of the
class `P` in `C`. So each term of the upper central series is the adjoint subcategory of the term
before it.

## Main results

* `Supplements.NilpotentSeries.adjointOf_iff_adjointSubcategory`
* `Supplements.NilpotentSeries.upperCentralTerm_succ_iff_adjointSubcategory`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory ZeroObject

universe v u

namespace Supplements.NilpotentSeries

variable {C : Type u} [Category.{v} C] [Abelian C]

section Subquotients

variable (P : ObjectProperty C) [P.ContainsZero]

/-- A morphism of a full subcategory that is closed under subobjects is a monomorphism there exactly
when it is one in the whole category. -/
theorem mono_fullSubcategory_iff [P.IsClosedUnderSubobjects] {X Y : P.FullSubcategory}
    (f : X ⟶ Y) : Mono f ↔ Mono f.hom :=
  have := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  ⟨fun _ => P.ι.map_mono f, fun h => P.ι.mono_of_mono_map h⟩

/-- A morphism of a full subcategory that is closed under quotients is an epimorphism there exactly
when it is one in the whole category. -/
theorem epi_fullSubcategory_iff [P.IsClosedUnderQuotients] {X Y : P.FullSubcategory}
    (f : X ⟶ Y) : Epi f ↔ Epi f.hom :=
  have := P.preservesEpimorphisms_ι_of_isNormalMonoCategory
  ⟨fun _ => P.ι.map_epi f, fun h => P.ι.epi_of_epi_map h⟩

/-- An object of a full subcategory that is closed under subobjects is simple there exactly when it
is simple in the whole category. -/
theorem simple_fullSubcategory_iff [P.IsClosedUnderSubobjects] (X : P.FullSubcategory) :
    Simple X ↔ Simple X.obj := by
  have h0 {Y Z : P.FullSubcategory} (f : Y ⟶ Z) : f = 0 ↔ f.hom = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => P.hom_ext (by rw [h]; rfl)⟩
  refine ⟨fun hX => ⟨fun {Y} g _ => ?_⟩, fun hX => ⟨fun {Y} f _ => ?_⟩⟩
  · let g' : (⟨Y, P.prop_of_mono g X.property⟩ : P.FullSubcategory) ⟶ X := P.homMk g
    have : Mono g' := (mono_fullSubcategory_iff P g').2 ‹_›
    have h := hX.mono_isIso_iff_nonzero g'
    rw [← isIso_iff_of_reflects_iso g' P.ι, ne_eq, h0] at h
    exact h
  · have : Mono f.hom := (mono_fullSubcategory_iff P f).1 ‹_›
    rw [← isIso_iff_of_reflects_iso f P.ι, ne_eq, h0]
    exact hX.mono_isIso_iff_nonzero f.hom

end Subquotients

variable [MonoidalCategory C] [RightRigidCategory C] [LeftRigidCategory C]

/-- **The adjoint subcategory formed inside a tensor subcategory.** An object of a tensor
subcategory `P` lies in the adjoint subcategory of the class `P` exactly when it lies in the adjoint
subcategory of the category `P`, whatever right duals `P` is given. -/
theorem adjointOf_iff_adjointSubcategory {P : ObjectProperty C} (hP : IsTensorSubcategory P)
    [P.IsMonoidal] [RightRigidCategory P.FullSubcategory] [HasBinaryBiproducts P.FullSubcategory]
    (X : P.FullSubcategory) : adjointOf P X.obj ↔ adjointSubcategory P.FullSubcategory X := by
  have := hP.isClosedUnderSubobjects
  have := hP.isClosedUnderQuotients
  have := hP.isClosedUnderFiniteProducts
  have : P.IsClosedUnderIsomorphisms := ⟨fun e => hP.prop_of_iso e⟩
  have : P.ContainsZero := ⟨0, isZero_zero C, P.prop_of_mono (0 : (0 : C) ⟶ 𝟙_ C) hP.prop_unit⟩
  let _ : LeftRigidCategory P.FullSubcategory :=
    { leftDual Y :=
        { leftDual := ⟨ᘁY.obj, (hP.prop_duals Y.obj Y.property).2⟩
          exact := P.exactPairingFullSubcategory ⟨ᘁY.obj, _⟩ Y } }
  have hr (Y : P.FullSubcategory) : Nonempty ((Yᘁ).obj ≅ Y.objᘁ) := by
    have : ExactPairing Y.obj (Yᘁ).obj := Functor.Monoidal.mapExactPairing P.ι Y Yᘁ
    exact ⟨rightDualIso this inferInstance⟩
  have hA := isTensorSubcategory_adjointSubcategory (C := P.FullSubcategory)
  have := hA.isClosedUnderSubobjects
  have := hA.isClosedUnderQuotients
  have := preservesBinaryBiproducts_of_preservesBiproducts P.ι
  have hb (Y Z : P.FullSubcategory) : Nonempty ((Y ⊞ Z).obj ≅ Y.obj ⊞ Z.obj) :=
    ⟨P.ι.mapBiprod Y Z⟩
  constructor
  · intro h
    obtain ⟨_, h'⟩ := h (fun Z => ∃ hZ : P Z, adjointSubcategory P.FullSubcategory ⟨Z, hZ⟩)
      (isTensorSubcategory_of_biprod ⟨hP.prop_unit, hA.prop_unit⟩
        (fun ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ => ⟨hP.prop_tensor _ _ h₁ h₂, hA.prop_tensor _ _ h₁' h₂'⟩)
        (fun Y ⟨hY, hY'⟩ => ⟨⟨(hP.prop_duals Y hY).1,
          hA.prop_of_iso (P.isoMk (hr ⟨Y, hY⟩).some) (hA.prop_duals _ hY').1⟩,
          (hP.prop_duals Y hY).2, (hA.prop_duals _ hY').2⟩)
        (fun {Y Z} f _ ⟨hZ, hZ'⟩ => ⟨P.prop_of_mono f hZ, by
          let f' : (⟨Y, P.prop_of_mono f hZ⟩ : P.FullSubcategory) ⟶ ⟨Z, hZ⟩ := P.homMk f
          have : Mono f' := (mono_fullSubcategory_iff P f').2 ‹_›
          exact ObjectProperty.prop_of_mono _ f' hZ'⟩)
        (fun {Y Z} f _ ⟨hY, hY'⟩ => ⟨P.prop_of_epi f hY, by
          let f' : (⟨Y, hY⟩ : P.FullSubcategory) ⟶ ⟨Z, P.prop_of_epi f hY⟩ := P.homMk f
          have : Epi f' := (epi_fullSubcategory_iff P f').2 ‹_›
          exact ObjectProperty.prop_of_epi _ f' hY'⟩)
        fun {Y Z} ⟨hY, hY'⟩ ⟨hZ, hZ'⟩ => ⟨hP.prop_biprod hY hZ,
          hA.prop_of_iso (P.isoMk (hb ⟨Y, hY⟩ ⟨Z, hZ⟩).some) (hA.prop_biprod hY' hZ')⟩)
      fun Y hY hYP => ⟨hP.prop_tensor _ _ hYP (hP.prop_duals Y hYP).1,
        hA.prop_of_iso (P.isoMk (whiskerLeftIso Y (hr ⟨Y, hYP⟩).some))
          fun Q h1 ht hd hm he hb hs => hs ⟨Y, hYP⟩ ((simple_fullSubcategory_iff P _).2 hY)⟩
    exact h'
  · intro h
    have hD := isTensorSubcategory_adjointOf P
    have := hD.isClosedUnderSubobjects
    have := hD.isClosedUnderQuotients
    refine h ((adjointOf P).inverseImage P.ι) hD.prop_unit (hD.prop_tensor _ _)
      (fun {Y} hY => hD.prop_of_iso (hr Y).some.symm (hD.prop_duals _ hY).1)
      (fun f _ hZ => ?_) (fun f _ hY => ?_)
      (fun {Y Z} hY hZ => hD.prop_of_iso (hb Y Z).some.symm (hD.prop_biprod hY hZ))
      fun Y hY => ?_
    · have := (mono_fullSubcategory_iff P f).1 ‹_›
      exact (adjointOf P).prop_of_mono f.hom hZ
    · have := (epi_fullSubcategory_iff P f).1 ‹_›
      exact (adjointOf P).prop_of_epi f.hom hY
    · exact hD.prop_of_iso (whiskerLeftIso Y.obj (hr Y).some.symm)
        fun Q _ h => h Y.obj ((simple_fullSubcategory_iff P Y).1 hY) Y.property

/-- **Each term of the upper central series is the adjoint subcategory of the term before it.** An
object of `C⁽ⁿ⁾` lies in `C⁽ⁿ⁺¹⁾` exactly when it lies in the adjoint subcategory of the category
`C⁽ⁿ⁾`, whatever right duals that category is given. -/
theorem upperCentralTerm_succ_iff_adjointSubcategory (n : ℕ) [(upperCentralTerm C n).IsMonoidal]
    [RightRigidCategory (upperCentralTerm C n).FullSubcategory]
    [HasBinaryBiproducts (upperCentralTerm C n).FullSubcategory]
    (X : (upperCentralTerm C n).FullSubcategory) :
    upperCentralTerm C (n + 1) X.obj ↔
      adjointSubcategory (upperCentralTerm C n).FullSubcategory X :=
  adjointOf_iff_adjointSubcategory (isTensorSubcategory_upperCentralTerm n) X

end Supplements.NilpotentSeries
