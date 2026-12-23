import Canon.Other.Proofs.Lemmas.Category.Coend.Crossing
import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.SlotTensorPlaced

/-!
# Handles in the slots of their pattern

Two objects placed in the slots of the ends of a handle map into the slot product of the places of
the pattern. The pairs of two handles pass each other there by the linked, nested or unlinked
exchange prescribed by their position, and two pairs of one handle multiply to the pair of the
tensor products with the first objects crossed, as in the coend algebra.
-/

open CategoryTheory MonoidalCategory
open Canon.SlotTensor

noncomputable section

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Two pairs pass each other by the four passings of their members. -/
theorem SlotTensor.Swaps.pairs {m : ℕ} {P Q R S : C} {Xp Xq Xr Xs : Fin m → C}
    {fp : P ⟶ slots Xp} {fq : Q ⟶ slots Xq} {fr : R ⟶ slots Xr} {fs : S ⟶ slots Xs}
    {crp : R ⊗ P ⟶ P ⊗ R} {crq : R ⊗ Q ⟶ Q ⊗ R} {csp : S ⊗ P ⟶ P ⊗ S}
    {csq : S ⊗ Q ⟶ Q ⊗ S} (hrp : Swaps fr fp crp) (hrq : Swaps fr fq crq) (hsp : Swaps fs fp csp)
    (hsq : Swaps fs fq csq) :
    Swaps (mul fr fs) (mul fp fq)
      (𝟙 _ ⊗≫ R ◁ csp ▷ Q ⊗≫ (crp ⊗ₘ csq) ⊗≫ P ◁ crq ▷ S ⊗≫ 𝟙 _) := by
  convert Swaps.mul_left (hrp.mul_right hrq) (hsp.mul_right hsq) using 1
  calc _ = 𝟙 _ ⊗≫ R ◁ csp ▷ Q ⊗≫ ((R ⊗ P) ◁ csq ≫ crp ▷ (Q ⊗ S)) ⊗≫ P ◁ crq ▷ S ⊗≫ 𝟙 _ := by
        rw [tensorHom_def']
    _ = _ := by monoidal

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n)

/-- The family of slots of a handle. -/
abbrev handleSlots (i : Fin n) (A B : C) : Fin (2 * n) → C :=
  fun q => placed (P.fst i) A q ⊗ placed (P.snd i) B q

/-- Two objects placed at the ends of a handle. -/
def handleMap (i : Fin n) (A B : C) : A ⊗ B ⟶ slots (P.handleSlots i A B) :=
  mul (placeMap (P.fst i) A) (placeMap (P.snd i) B)

instance isIso_handleMap (i : Fin n) (A B : C) : IsIso (P.handleMap i A B) :=
  isIso_mul

/-- Two handles start at different places. -/
theorem fst_ne {i j : Fin n} (h : i ≠ j) : P.fst i ≠ P.fst j :=
  fun e => h (congrArg Prod.fst (P.place.injective e))

/-- Two handles end at different places. -/
theorem snd_ne {i j : Fin n} (h : i ≠ j) : P.snd i ≠ P.snd j :=
  fun e => h (congrArg Prod.fst (P.place.injective e))

/-- No place is both a start and an end. -/
theorem fst_ne_snd (i j : Fin n) : P.fst i ≠ P.snd j :=
  fun e => Bool.false_ne_true (congrArg Prod.snd (P.place.injective e))

/-- Two handles meet no common slot. -/
theorem handleSlots_braiding {i j : Fin n} (h : i ≠ j) (A B A' B' : C) (q : Fin (2 * n)) :
    (β_ (P.handleSlots i A B q) (P.handleSlots j A' B' q)).hom ≫
      (β_ (P.handleSlots j A' B' q) (P.handleSlots i A B q)).hom = 𝟙 _ := by
  by_cases hq : q = P.fst i ∨ q = P.snd i
  · refine braiding_braiding_of_iso_unit _ ((placedNe ?_ A' ⊗ᵢ placedNe ?_ B') ≪≫ λ_ _) <;>
      rcases hq with rfl | rfl
    · exact P.fst_ne h
    · exact (P.fst_ne_snd j i).symm
    · exact P.fst_ne_snd i j
    · exact P.snd_ne h
  · obtain ⟨h₁, h₂⟩ := not_or.1 hq
    exact braiding_braiding_of_iso_unit' ((placedNe h₁ A ⊗ᵢ placedNe h₂ B) ≪≫ λ_ _) _

/-- Handles linked with `i` first pass each other by the linked exchange. -/
theorem swaps_linked {i j : Fin n} (h : P.IsLinked i j) (A B A' B' : C) :
    Swaps (P.handleMap j A' B') (P.handleMap i A B) (linkedExchange A B A' B').hom := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  unfold handleMap
  convert Swaps.pairs (commutes_placeMap h₁ A A') (swaps_placeMap h₂ A' B)
    (commutes_placeMap (h₁.trans (h₂.trans h₃)) A B') (commutes_placeMap h₃ B B') using 1
  simp only [linkedExchange, tensorμ, tensorδ]
  monoidal

/-- A handle nested inside `i` passes it by the nested exchange. -/
theorem swaps_nested {i j : Fin n} (h : P.IsNested i j) (A B A' B' : C) :
    Swaps (P.handleMap j A' B') (P.handleMap i A B) (nestedExchange A B A' B').hom := by
  obtain ⟨h₁, h₂⟩ := h
  unfold handleMap
  convert Swaps.pairs (commutes_placeMap h₁ A A') (swaps_placeMap ((P.lt j).trans h₂) A' B)
    (commutes_placeMap (h₁.trans (P.lt j)) A B') (swaps_placeMap h₂ B' B) using 1
  simp only [nestedExchange, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_inv, tensorHom_def]
  monoidal

/-- An unlinked handle after `i` passes it by the braiding of the pairs. -/
theorem swaps_unlinked {i j : Fin n} (h : P.IsUnlinked i j) (A B A' B' : C) :
    Swaps (P.handleMap j A' B') (P.handleMap i A B) (β_ (A' ⊗ B') (A ⊗ B)).hom := by
  have h₁ := P.lt i
  have h₂ := P.lt j
  unfold handleMap
  convert Swaps.pairs (commutes_placeMap (h₁.trans h) A A') (commutes_placeMap h B A')
    (commutes_placeMap (h₁.trans (h.trans h₂)) A B') (commutes_placeMap (h.trans h₂) B B') using 1
  simp only [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
    tensorHom_def]
  monoidal

/-- Two pairs of one handle multiply to the pair of their tensor products, the first objects
crossed. -/
theorem exists_handleMap_mul (i : Fin n) (A B A' B' : C) :
    ∃ ψ : ∀ q, P.handleSlots i A B q ⊗ P.handleSlots i A' B' q ⟶
        P.handleSlots i (A' ⊗ A) (B ⊗ B') q,
      mul (P.handleMap i A B) (P.handleMap i A' B') ≫ slotsMap ψ =
        CoendCowedge.crossing A B A' B' ≫ P.handleMap i (A' ⊗ A) (B ⊗ B') := by
  refine ⟨fun q => tensorμ _ _ _ _ ≫ ((placedMul (P.fst i) A A' q ≫
    placedMap (P.fst i) (β_ A A').hom q) ⊗ₘ placedMul (P.snd i) B B' q), ?_⟩
  rw [← slotsMap_comp, handleMap, handleMap, handleMap,
    reassoc_of% (interchange (placeMap (P.fst i) A) (placeMap (P.snd i) B')
      (commutes_placeMap (P.lt i) A' B)),
    ← mul_slotsMap, ← slotsMap_comp, reassoc_of% (mul_placeMap_placeMap (P.fst i) A A'),
    mul_placeMap_placeMap, placeMap_natural, comp_mul_left, ← Category.assoc]
  congr 1
  simp only [CoendCowedge.crossing, tensorμ, BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- The pair of unit objects is all units. -/
theorem exists_handleMap_unit (i : Fin n) :
    ∃ v : ∀ q, 𝟙_ C ⟶ P.handleSlots i (𝟙_ C) (𝟙_ C) q,
      P.handleMap i (𝟙_ C) (𝟙_ C) = (λ_ (𝟙_ C)).hom ≫ units v := by
  obtain ⟨v, hv⟩ := placeMap_unit (C := C) (P.fst i)
  obtain ⟨w, hw⟩ := placeMap_unit (C := C) (P.snd i)
  exact ⟨_, by rw [handleMap, hv, hw, units_mul_units]⟩

end GluingPattern

end Canon

end
