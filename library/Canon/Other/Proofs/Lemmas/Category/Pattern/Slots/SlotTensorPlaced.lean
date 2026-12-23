import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.SlotTensor
import Mathlib.Logic.Function.Basic

/-!
# Objects placed in single slots

An object placed in one slot, the other slots holding the unit, maps isomorphically to the slot
product; two objects placed in one slot multiply to their tensor product, and objects placed in two
different slots pass each other by the braiding or its inverse.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.SlotTensor

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {m : ℕ}

/-- The family with `A` in the slot `a` and the unit elsewhere. -/
def placed (a : Fin m) (A : C) : Fin m → C :=
  Function.update (fun _ => 𝟙_ C) a A

/-- The slot of a placed object. -/
def placedSelf (a : Fin m) (A : C) : placed a A a ≅ A :=
  eqToIso (Function.update_self ..)

/-- The other slots hold the unit. -/
def placedNe {a q : Fin m} (h : q ≠ a) (A : C) : placed a A q ≅ 𝟙_ C :=
  eqToIso (Function.update_of_ne h ..)

/-- A placed object as a map into the slot product. -/
def placeMap (a : Fin m) (A : C) : A ⟶ slots (placed a A) :=
  (placedSelf a A).inv ≫ single a fun _ h => (placedNe h A).inv

instance isIso_placeMap (a : Fin m) (A : C) : IsIso (placeMap a A) := by
  have := isIso_single a (fun q (h : q ≠ a) => (placedNe h A).inv) fun q hq => inferInstance
  dsimp only [placeMap]
  infer_instance

/-- A map between placed objects in all slots. -/
def placedMap (a : Fin m) {A B : C} (f : A ⟶ B) (q : Fin m) : placed a A q ⟶ placed a B q :=
  if h : q = a then by subst h; exact (placedSelf q A).hom ≫ f ≫ (placedSelf q B).inv
  else (placedNe h A).hom ≫ (placedNe h B).inv

/-- Placing is natural. -/
theorem placeMap_natural (a : Fin m) {A B : C} (f : A ⟶ B) :
    placeMap a A ≫ slotsMap (placedMap a f) = f ≫ placeMap a B := by
  rw [placeMap, Category.assoc, single_slotsMap a _ _ fun q hq => (placedNe hq B).inv]
  · simp [placeMap, placedMap]
  · intro q hq
    simp [placedMap, hq]

/-- Objects at the unit are all units. -/
theorem placeMap_unit (a : Fin m) :
    ∃ v : ∀ q, 𝟙_ C ⟶ placed a (𝟙_ C) q, placeMap a (𝟙_ C) = units v := by
  refine ⟨fun q => if h : q = a then by subst h; exact (placedSelf q _).inv
    else (placedNe h _).inv, ?_⟩
  rw [← comp_single a, placeMap, dite_eq_left_iff.2 fun h => absurd rfl h]
  congr 1
  congr 1
  funext q hq
  simp [hq]

variable [BraidedCategory C]

/-- Two objects in one slot are multiplied to their product. -/
def placedMul (a : Fin m) (A B : C) (q : Fin m) :
    placed a A q ⊗ placed a B q ⟶ placed a (A ⊗ B) q :=
  if h : q = a then by
    subst h; exact ((placedSelf q A).hom ⊗ₘ (placedSelf q B).hom) ≫ (placedSelf q _).inv
  else ((placedNe h A).hom ⊗ₘ (placedNe h B).hom) ≫ (λ_ _).hom ≫ (placedNe h _).inv

/-- Two objects placed in one slot multiply to their placed product. -/
theorem mul_placeMap_placeMap (a : Fin m) (A B : C) :
    mul (placeMap a A) (placeMap a B) ≫ slotsMap (placedMul a A B) = placeMap a (A ⊗ B) := by
  rw [placeMap, placeMap, comp_mul, single_mul_single, Category.assoc,
    single_slotsMap a _ _ fun q hq => (placedNe hq (A ⊗ B)).inv]
  · simp [placeMap, placedMul]
  · intro q hq
    simp [placedMul, hq, tensorHom_comp_tensorHom_assoc]

/-- Placed objects in two slots pass each other by the braiding, the later in front. -/
theorem commutes_placeMap {a b : Fin m} (h : a < b) (A B : C) :
    Commutes (placeMap b B) (placeMap a A) := by
  have := commutes_single h (X := placed b B) (Y := placed a A)
    (fun _ hq => (placedNe hq B).inv) fun _ hq => (placedNe hq A).inv
  simp only [Commutes, Swaps, placeMap, comp_mul, Category.assoc] at this ⊢
  rw [this, BraidedCategory.braiding_naturality_assoc]

/-- The braiding with an object isomorphic to the unit is its own inverse. -/
theorem braiding_braiding_of_iso_unit (X : C) {Y : C} (e : Y ≅ 𝟙_ C) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ := by
  rw [← cancel_mono (X ◁ e.hom), Category.assoc, ← BraidedCategory.braiding_naturality_left,
    ← BraidedCategory.braiding_naturality_right_assoc]
  simp [braiding_tensorUnit_left, braiding_tensorUnit_right]

/-- The braiding with an object isomorphic to the unit on the left is its own inverse. -/
theorem braiding_braiding_of_iso_unit' {X : C} (e : X ≅ 𝟙_ C) (Y : C) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ := by
  rw [← cancel_mono (e.hom ▷ Y), Category.assoc, ← BraidedCategory.braiding_naturality_right,
    ← BraidedCategory.braiding_naturality_left_assoc]
  simp [braiding_tensorUnit_left, braiding_tensorUnit_right]

/-- Placed objects in two slots pass each other by the inverse braiding, the earlier in front. -/
theorem swaps_placeMap {a b : Fin m} (h : a < b) (A B : C) :
    Swaps (placeMap a A) (placeMap b B) (β_ B A).inv :=
  Swaps.symm (c := β_ B A) (commutes_placeMap h A B) fun q => by
    rcases eq_or_ne q a with rfl | hq
    · exact braiding_braiding_of_iso_unit' (placedNe (Fin.ne_of_lt h) B) _
    · exact braiding_braiding_of_iso_unit _ (placedNe hq A)

end Canon.SlotTensor

end
