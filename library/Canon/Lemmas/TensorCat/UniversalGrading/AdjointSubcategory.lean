import Canon.CategoryTheory.Monoidal.Fusion.FrobeniusPerron
import Canon.Lemmas.TensorCat.UniversalGrading

/-!
# The adjoint subcategory of a fusion category is its adjoint part

* `TensorCat.adjointSubcategory_eq_adjointPart`: for a fusion category over an algebraically
  closed field, the least class closed under the unit object, tensor products, duals, subobjects,
  quotients and direct sums that contains every `Y ⊗ Yᘁ`, `Y` simple, is the adjoint part of
  `Canon.Lemmas.TensorCat.UniversalGrading`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

omit [MonoidalCategory C] [IsFusion k C] [IsAlgClosed k] in
/-- A class closed under subobjects, quotients and direct sums is closed under retracts and
bilimit bicones. -/
theorem prop_closed_of_mono_epi [HasBinaryBiproducts C] (P : ObjectProperty C)
    (hmono : ∀ {Y Z : C} (f : Y ⟶ Z) [Mono f], P Z → P Y)
    (hsum : ∀ {Y Z : C}, P Y → P Z → P (Y ⊞ Z)) :
    P.IsStableUnderRetracts ∧
      ∀ {Y Z : C} (b : BinaryBicone Y Z), b.IsBilimit → P Y → P Z → P b.pt := by
  refine ⟨⟨fun r hY => hmono r.i hY⟩, fun b hb hY hZ => ?_⟩
  exact hmono (biprod.uniqueUpToIso _ _ hb).hom (hsum hY hZ)

/-- **The adjoint subcategory is the adjoint part.** -/
theorem adjointSubcategory_eq_adjointPart [RightRigidCategory C] [HasBinaryBiproducts C] :
    adjointSubcategory C = adjointPart k C := by
  have hT := isThickMonoidal_adjointPart k (C := C)
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  ext X
  constructor
  · intro hX
    refine hX (adjointPart k C) (ObjectProperty.prop_unit _) ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun hY hZ => (adjointPart k C).prop_tensor hY hZ
    · exact fun {Y} hY => IsThickMonoidal.prop_rightDual k (adjointPart k C) hY
    · intro Y Z f _ hZ a
      rintro ⟨g, hg⟩
      exact hZ a ⟨g ≫ f, fun h0 => hg (by rw [← cancel_mono f, h0, zero_comp])⟩
    · intro Y Z f _ hY a ha
      obtain ⟨g, hg⟩ : ∃ g : Z ⟶ a.out, g ≠ 0 := by
        have := IsLocallyFinite.finite_hom (k := k) Z a.out
        have h1 : 0 < finrank k (Z ⟶ a.out) := Nat.pos_of_ne_zero (by
          rw [finrank_hom_symm_of_split k hsplit]
          exact (exists_hom_ne_zero_iff k a Z).1 ha)
        exact Module.finrank_pos_iff_exists_ne_zero.mp h1
      refine hY a ((exists_hom_ne_zero_iff k a Y).2 ?_)
      rw [finrank_hom_symm_of_split k hsplit]
      have := IsLocallyFinite.finite_hom (k := k) Y a.out
      exact (Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨f ≫ g, fun h0 => hg (by rw [← cancel_epi f, h0, comp_zero])⟩).ne'
    · exact fun hY hZ => hT.prop_biprod _ (BinaryBiproduct.isBilimit _ _) hY hZ
    · exact fun Y _ => adjointPart_tensor_of_exactPairing k Y Yᘁ
  · intro hX P h1 htensor _ hmono _ hsum hgen
    obtain ⟨hret, hbi⟩ := prop_closed_of_mono_epi P hmono hsum
    have : IsThickMonoidal P :=
      { prop_unit := h1
        prop_tensor := fun _ _ hY hZ => htensor hY hZ
        of_retract := hret.of_retract
        prop_biprod := hbi }
    refine (adjointPart_le_iff k P).2 (fun a => ?_) X hX
    obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k a (a.out)ᘁ
    exact IsThickMonoidal.prop_of_iso P (whiskerLeftIso a.out e.symm)
      (hgen a.out inferInstance)

end TensorCat
