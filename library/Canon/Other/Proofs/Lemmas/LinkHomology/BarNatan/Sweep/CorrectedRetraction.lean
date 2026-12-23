import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BlockMatrix

/-!
# Retractions corrected by the homotopy of a layer

Let the differential of a sum of two layers have no entry from the second to the first, let the
first layer retract, and let a retraction of the whole be given by the rows of its inclusion at
the second layer and at the retract of the first. Corrected by the homotopy of the first layer,
its projection is determined by these rows; so it respects any filtration that they respect. The
dual holds for the inclusion, given by the columns of the projection.

## Main results

* `CategoryTheory.DeformationRetraction.exists_corrected_projection`;
* `CategoryTheory.DeformationRetraction.exists_corrected_inclusion`.
-/

namespace CategoryTheory.DeformationRetraction

open Limits

variable {C : Type*} [Category C] [Preadditive C] {F : Bool → C} (b : Bicone F)
  (d : b.pt ⟶ b.pt) {M Z : C} {dM : M ⟶ M} {dZ : Z ⟶ Z}

/-- The projection of a retraction given by two rows, corrected by the homotopy of the first
layer. -/
theorem exists_corrected_projection (ht : ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt)
    (hz : b.entry d true false = 0) (hd : d ≫ d = 0)
    (T : DeformationRetraction (b.entry d false false) dM) (R : DeformationRetraction d dZ)
    {X : F true ⟶ Z} {Y : M ⟶ Z} (hX : X ≫ R.g = b.ι true) (hY : Y ≫ R.g = T.g ≫ b.ι false)
    {P : Z ⟶ F true} {Q : Z ⟶ M} (hPQ : P ≫ X + Q ≫ Y = 𝟙 Z) :
    ∃ p : b.pt ⟶ Z, d ≫ p = p ≫ dZ ∧ R.g ≫ p = 𝟙 Z ∧ b.ι true ≫ p = X ∧
      b.ι false ≫ p = T.f ≫ Y - T.h ≫ b.entry d false true ≫ X ∧
      p = R.f - (d ≫ (b.π false ≫ T.h ≫ b.ι false) +
        (b.π false ≫ T.h ≫ b.ι false) ≫ d) ≫ R.f := by
  set h := b.π false ≫ T.h ≫ b.ι false with hh
  have h₀ : b.ι true ≫ h = 0 := by
    rw [hh, ← Category.assoc, Bicone.ι_comp_π_of_ne (b := b) (show true ≠ false by decide),
      zero_comp]
  have h₁ : b.ι false ≫ h = T.h ≫ b.ι false := by
    rw [hh, ← Category.assoc, bicone_ι_π_self, Category.id_comp]
  have d₁ : b.ι true ≫ d = b.entry d true true ≫ b.ι true := by
    rw [Bicone.ι_comp_eq_sum ht, Fintype.sum_bool, hz, zero_comp, add_zero]
  have d₀ : b.ι false ≫ d =
      b.entry d false false ≫ b.ι false + b.entry d false true ≫ b.ι true := by
    rw [Bicone.ι_comp_eq_sum ht, Fintype.sum_bool, add_comm]
  have fX : b.ι true ≫ R.f = X := by rw [← hX, Category.assoc, R.g_f, Category.comp_id]
  have fY : T.g ≫ b.ι false ≫ R.f = Y := by
    rw [← Category.assoc, ← hY, Category.assoc, R.g_f, Category.comp_id]
  have gh : R.g ≫ h = 0 := by
    rw [← Category.id_comp (R.g ≫ h), ← hPQ]
    simp only [Preadditive.add_comp, Category.assoc, reassoc_of% hX, reassoc_of% hY, h₀, h₁,
      comp_zero, reassoc_of% T.g_h, zero_comp, add_zero]
  refine ⟨R.f - (d ≫ h + h ≫ d) ≫ R.f, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [Preadditive.comp_sub, Preadditive.comp_add, Preadditive.sub_comp,
      Preadditive.add_comp, Category.assoc, ← R.comm_f, reassoc_of% hd, zero_comp, comp_zero,
      zero_add, add_zero]
  · simp only [Preadditive.comp_sub, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      R.g_f, ← reassoc_of% R.comm_g, reassoc_of% gh, zero_comp, comp_zero, add_zero, sub_zero]
  · simp only [Preadditive.comp_sub, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      fX,       reassoc_of% d₁, reassoc_of% h₀, zero_comp, comp_zero, add_zero, sub_zero]
  · have key : b.ι false ≫ (𝟙 b.pt - (d ≫ h + h ≫ d)) =
        T.f ≫ T.g ≫ b.ι false - T.h ≫ b.entry d false true ≫ b.ι true := by
      have e := congrArg (· ≫ b.ι false) T.homotopy
      simp only [Preadditive.add_comp, Category.assoc, Category.id_comp] at e
      simp only [Preadditive.comp_sub, Preadditive.comp_add, Category.comp_id, reassoc_of% h₁,
        d₀, reassoc_of% d₀, Preadditive.add_comp, Category.assoc, h₀, h₁, comp_zero, add_zero]
      nth_rewrite 1 [← e]
      abel
    have := congrArg (· ≫ R.f) key
    simp only [Preadditive.sub_comp, Category.assoc, Category.id_comp, fX, fY] at this
    exact this

/-- The inclusion of a retraction given by two columns, corrected by the homotopy of the second
layer. -/
theorem exists_corrected_inclusion (ht : ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt)
    (hz : b.entry d true false = 0) (hd : d ≫ d = 0)
    (T : DeformationRetraction (b.entry d true true) dM) (R : DeformationRetraction d dZ)
    {X : Z ⟶ F false} {Y : Z ⟶ M} (hX : R.f ≫ X = b.π false) (hY : R.f ≫ Y = b.π true ≫ T.f)
    {P : F false ⟶ Z} {Q : M ⟶ Z} (hPQ : X ≫ P + Y ≫ Q = 𝟙 Z) :
    ∃ i : Z ⟶ b.pt, dZ ≫ i = i ≫ d ∧ i ≫ R.f = 𝟙 Z ∧ i ≫ b.π false = X ∧
      i ≫ b.π true = Y ≫ T.g - X ≫ b.entry d false true ≫ T.h ∧
      i = R.g - R.g ≫ (d ≫ (b.π true ≫ T.h ≫ b.ι true) +
        (b.π true ≫ T.h ≫ b.ι true) ≫ d) := by
  set h := b.π true ≫ T.h ≫ b.ι true with hh
  have h₀ : h ≫ b.π false = 0 := by
    rw [hh, Category.assoc, Category.assoc,
      Bicone.ι_comp_π_of_ne (b := b) (show true ≠ false by decide), comp_zero, comp_zero]
  have h₁ : h ≫ b.π true = b.π true ≫ T.h := by
    rw [hh, Category.assoc, Category.assoc, bicone_ι_π_self, Category.comp_id]
  have d₁ : d ≫ b.π false = b.π false ≫ b.entry d false false := by
    rw [Bicone.comp_π_eq_sum ht, Fintype.sum_bool, hz, comp_zero, zero_add]
  have d₀ : d ≫ b.π true =
      b.π false ≫ b.entry d false true + b.π true ≫ b.entry d true true := by
    rw [Bicone.comp_π_eq_sum ht, Fintype.sum_bool, add_comm]
  have gX : R.g ≫ b.π false = X := by rw [← hX, reassoc_of% R.g_f]
  have gY : R.g ≫ b.π true ≫ T.f = Y := by rw [← hY, reassoc_of% R.g_f]
  have hf : h ≫ R.f = 0 := by
    rw [← Category.comp_id (h ≫ R.f), ← hPQ]
    simp only [Preadditive.comp_add, Category.assoc, reassoc_of% hX, reassoc_of% hY,
      reassoc_of% h₀, reassoc_of% h₁, reassoc_of% T.h_f, comp_zero, zero_comp, add_zero]
  refine ⟨R.g - R.g ≫ (d ≫ h + h ≫ d), ?_, ?_, ?_, ?_, rfl⟩
  · simp only [Preadditive.comp_sub, Preadditive.comp_add, Preadditive.sub_comp,
      Preadditive.add_comp, Category.assoc, R.comm_g, reassoc_of% R.comm_g, hd, comp_zero,
      add_zero, reassoc_of% hd, zero_comp, zero_add]
  · simp only [Preadditive.sub_comp, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      R.g_f, R.comm_f, reassoc_of% hf, hf, zero_comp, comp_zero, add_zero, sub_zero]
  · simp only [Preadditive.sub_comp, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      gX, d₁, h₀, reassoc_of% h₀, zero_comp, comp_zero, add_zero, sub_zero]
  · have key : (𝟙 b.pt - (d ≫ h + h ≫ d)) ≫ b.π true =
        b.π true ≫ T.f ≫ T.g - b.π false ≫ b.entry d false true ≫ T.h := by
      have e := congrArg (b.π true ≫ ·) T.homotopy
      simp only [Preadditive.comp_add, Category.comp_id] at e
      simp only [Preadditive.sub_comp, Preadditive.add_comp, Category.id_comp, Category.assoc,
        h₁, d₀, reassoc_of% d₀, Preadditive.comp_add, reassoc_of% h₁, reassoc_of% h₀,
        zero_comp, zero_add]
      nth_rewrite 1 [← e]
      abel
    have := congrArg (R.g ≫ ·) key
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, Category.id_comp,
      reassoc_of% gX, reassoc_of% gY] at this ⊢
    exact this

end CategoryTheory.DeformationRetraction
