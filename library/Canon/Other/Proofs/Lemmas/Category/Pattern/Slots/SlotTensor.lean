import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Tensor products over slots

In a braided category the tensor product over `m` slots in their order is lax monoidal for the
slotwise tensor product of families: two products are shuffled by moving the later slots of the
first over the earlier slots of the second. Maps into such products are multiplied by this shuffle;
maps concentrated in single slots pass each other by the braiding, the later slot in front.

## Main statements

* `Canon.SlotTensor.mul_assoc`: shuffled products are associative.
* `Canon.SlotTensor.commutes_single`: a later single slot passes an earlier one.
* `Canon.SlotTensor.interchange`: middle factors which pass each other are interchanged.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.SlotTensor

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of a family over its slots, bracketed to the right. -/
@[reducible] def slots : ∀ {m : ℕ}, (Fin m → C) → C
  | 0, _ => 𝟙_ C
  | _ + 1, X => X 0 ⊗ slots fun q => X q.succ

/-- The map of products of a family of maps. -/
def slotsMap : ∀ {m : ℕ} {X Y : Fin m → C}, (∀ q, X q ⟶ Y q) → (slots X ⟶ slots Y)
  | 0, _, _, _ => 𝟙 _
  | _ + 1, _, _, f => f 0 ⊗ₘ slotsMap fun q => f q.succ

/-- The product of identities is the identity. -/
theorem slotsMap_id : ∀ {m : ℕ} (X : Fin m → C), slotsMap (fun q => 𝟙 (X q)) = 𝟙 (slots X)
  | 0, _ => rfl
  | _ + 1, X =>
      (congrArg (𝟙 (X 0) ⊗ₘ ·) (slotsMap_id fun q => X q.succ)).trans (id_tensorHom_id _ _)

/-- Products of maps compose slotwise. -/
@[reassoc]
theorem slotsMap_comp : ∀ {m : ℕ} {X Y Z : Fin m → C} (f : ∀ q, X q ⟶ Y q) (g : ∀ q, Y q ⟶ Z q),
    slotsMap f ≫ slotsMap g = slotsMap fun q => f q ≫ g q
  | 0, _, _, _, _, _ => Category.id_comp _
  | m + 1, _, _, _, f, g => by
    simp only [slotsMap, tensorHom_comp_tensorHom]
    rw [slotsMap_comp]

/-- The product of isomorphisms. -/
def slotsIso : ∀ {m : ℕ} {X Y : Fin m → C}, (∀ q, X q ≅ Y q) → (slots X ≅ slots Y)
  | 0, _, _, _ => Iso.refl _
  | _ + 1, _, _, f => f 0 ⊗ᵢ slotsIso fun q => f q.succ

/-- The product of isomorphisms is the product of their maps. -/
theorem slotsIso_hom : ∀ {m : ℕ} {X Y : Fin m → C} (f : ∀ q, X q ≅ Y q),
    (slotsIso f).hom = slotsMap fun q => (f q).hom
  | 0, _, _, _ => rfl
  | _ + 1, _, _, f => congrArg ((f 0).hom ⊗ₘ ·) (slotsIso_hom fun q => f q.succ)

instance isIso_slotsMap {m : ℕ} {X Y : Fin m → C} (f : ∀ q, X q ⟶ Y q) [∀ q, IsIso (f q)] :
    IsIso (slotsMap f) :=
  (slotsIso_hom fun q => asIso (f q)) ▸ Iso.isIso_hom _

/-- The map into a product whose slots all receive the unit. -/
def units : ∀ {m : ℕ} {X : Fin m → C}, (∀ q, 𝟙_ C ⟶ X q) → (𝟙_ C ⟶ slots X)
  | 0, _, _ => 𝟙 _
  | _ + 1, _, u => (λ_ _).inv ≫ (u 0 ⊗ₘ units fun q => u q.succ)

/-- Maps of all units compose slotwise. -/
theorem units_slotsMap : ∀ {m : ℕ} {X Y : Fin m → C} (u : ∀ q, 𝟙_ C ⟶ X q) (f : ∀ q, X q ⟶ Y q),
    units u ≫ slotsMap f = units fun q => u q ≫ f q
  | 0, _, _, _, _ => Category.id_comp _
  | m + 1, _, _, u, f => by
    simp only [units, slotsMap, Category.assoc, tensorHom_comp_tensorHom]
    rw [units_slotsMap]

/-- The map of all units is invertible if each is. -/
theorem isIso_units : ∀ {m : ℕ} {X : Fin m → C} (u : ∀ q, 𝟙_ C ⟶ X q), (∀ q, IsIso (u q)) →
    IsIso (units u)
  | 0, _, _, _ => inferInstanceAs (IsIso (𝟙 _))
  | m + 1, _, u, hu => by
    have := hu 0
    have := isIso_units (fun q => u q.succ) fun q => hu q.succ
    dsimp only [units]
    infer_instance

/-- The map of one slot into a product whose other slots receive the unit. -/
def single : ∀ {m : ℕ} (p : Fin m) {X : Fin m → C}, (∀ q, q ≠ p → (𝟙_ C ⟶ X q)) →
    (X p ⟶ slots X)
  | 0, p => p.elim0
  | _ + 1, p => Fin.cases
      (motive := fun p => ∀ {X : Fin _ → C}, (∀ q, q ≠ p → (𝟙_ C ⟶ X q)) → (X p ⟶ slots X))
      (fun {X} u => (ρ_ _).inv ≫ (X 0 ◁ units fun q => u q.succ (Fin.succ_ne_zero q)))
      (fun p {_} u => (λ_ _).inv ≫ (u 0 (Fin.succ_ne_zero p).symm ⊗ₘ
        single p fun q hq => u q.succ fun h => hq (Fin.succ_inj.1 h))) p

/-- One slot which is the first. -/
theorem single_zero {m : ℕ} {X : Fin (m + 1) → C} (u : ∀ q, q ≠ 0 → (𝟙_ C ⟶ X q)) :
    single 0 u = (ρ_ _).inv ≫ (X 0 ◁ units fun q => u q.succ (Fin.succ_ne_zero q)) :=
  rfl

/-- One slot which is not the first. -/
theorem single_succ {m : ℕ} (p : Fin m) {X : Fin (m + 1) → C}
    (u : ∀ q, q ≠ p.succ → (𝟙_ C ⟶ X q)) :
    single p.succ u = (λ_ _).inv ≫ (u 0 (Fin.succ_ne_zero p).symm ⊗ₘ
      single p fun q hq => u q.succ fun h => hq (Fin.succ_inj.1 h)) :=
  rfl

/-- One slot is natural for slotwise maps which respect the units. -/
@[reassoc]
theorem single_slotsMap : ∀ {m : ℕ} (p : Fin m) {X Y : Fin m → C}
    (u : ∀ q, q ≠ p → (𝟙_ C ⟶ X q)) (f : ∀ q, X q ⟶ Y q) (v : ∀ q, q ≠ p → (𝟙_ C ⟶ Y q)),
    (∀ q hq, u q hq ≫ f q = v q hq) → single p u ≫ slotsMap f = f p ≫ single p v := by
  intro m
  induction m with
  | zero => exact fun p => p.elim0
  | succ m ih =>
    intro p X Y u f v h
    cases p using Fin.cases with
    | zero =>
      simp only [single_zero, slotsMap, Category.assoc, whiskerLeft_comp_tensorHom, units_slotsMap]
      simp_rw [h]
      rw [tensorHom_def, ← rightUnitor_inv_naturality_assoc]
    | succ p =>
      simp only [single_succ, slotsMap, Category.assoc, tensorHom_comp_tensorHom]
      rw [h, ih p _ _ (fun q hq => v q.succ fun e => hq (Fin.succ_inj.1 e))
        fun q hq => h _ _, ← whiskerLeft_comp_tensorHom, ← leftUnitor_inv_naturality_assoc]

/-- One slot is all of the product if the units of the others are invertible. -/
theorem isIso_single : ∀ {m : ℕ} (p : Fin m) {X : Fin m → C} (u : ∀ q, q ≠ p → (𝟙_ C ⟶ X q)),
    (∀ q hq, IsIso (u q hq)) → IsIso (single p u) := by
  intro m
  induction m with
  | zero => exact fun p => p.elim0
  | succ m ih =>
    intro p X u hu
    cases p using Fin.cases with
    | zero =>
      have := isIso_units (fun q => u q.succ (Fin.succ_ne_zero q)) fun q => hu _ _
      rw [single_zero]
      infer_instance
    | succ p =>
      have := hu 0 (Fin.succ_ne_zero p).symm
      have := ih p (fun q hq => u q.succ fun e => hq (Fin.succ_inj.1 e)) fun q hq => hu _ _
      rw [single_succ]
      infer_instance

variable [BraidedCategory C]

/-- The shuffle of two products into the product of the slotwise tensor products. -/
def interleave : ∀ {m : ℕ} (X Y : Fin m → C), slots X ⊗ slots Y ⟶ slots fun q => X q ⊗ Y q
  | 0, _, _ => (λ_ _).hom
  | _ + 1, X, Y => tensorμ _ _ _ _ ≫ (_ ◁ interleave (fun q => X q.succ) fun q => Y q.succ)

/-- The shuffle is invertible. -/
theorem isIso_interleave : ∀ {m : ℕ} (X Y : Fin m → C), IsIso (interleave X Y)
  | 0, _, _ => inferInstanceAs (IsIso (λ_ _).hom)
  | m + 1, X, Y => by
    have := isIso_interleave (fun q => X q.succ) fun q => Y q.succ
    have : IsIso (tensorμ (X 0) (slots fun q => X q.succ) (Y 0) (slots fun q => Y q.succ)) :=
      ⟨tensorδ _ _ _ _, tensorμ_tensorδ .., tensorδ_tensorμ ..⟩
    dsimp only [interleave]
    infer_instance

/-- The shuffle is natural. -/
@[reassoc]
theorem slotsMap_interleave : ∀ {m : ℕ} {X X' Y Y' : Fin m → C} (f : ∀ q, X q ⟶ X' q)
    (g : ∀ q, Y q ⟶ Y' q),
    (slotsMap f ⊗ₘ slotsMap g) ≫ interleave X' Y' =
      interleave X Y ≫ slotsMap fun q => f q ⊗ₘ g q
  | 0, _, _, _, _, _, _ => by
    simp only [slotsMap, id_tensorHom_id, Category.id_comp, Category.comp_id]
    rfl
  | m + 1, _, _, _, _, f, g => by
    simp only [slotsMap, interleave, Category.assoc]
    rw [reassoc_of% (tensorμ_natural (f 0) (slotsMap fun q => f q.succ) (g 0)
      (slotsMap fun q => g q.succ)), tensorHom_comp_whiskerLeft, slotsMap_interleave,
      whiskerLeft_comp_tensorHom]

/-- The shuffle is associative. -/
@[reassoc]
theorem interleave_assoc : ∀ {m : ℕ} (X Y Z : Fin m → C),
    interleave X Y ▷ slots Z ≫ interleave _ Z ≫ slotsMap (fun q => (α_ (X q) (Y q) (Z q)).hom) =
      (α_ _ _ _).hom ≫ slots X ◁ interleave Y Z ≫ interleave X _
  | 0, _, _, _ => by
    dsimp only [interleave, slots, slotsMap]
    monoidal
  | m + 1, X, Y, Z => by
    have ih := interleave_assoc (fun q => X q.succ) (fun q => Y q.succ) fun q => Z q.succ
    dsimp only [interleave, slots, slotsMap]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [← id_tensorHom (X 0 ⊗ Y 0) (interleave (fun q => X q.succ) fun q => Y q.succ),
      tensorμ_natural_left_assoc, id_whiskerRight, id_tensorHom,
      ← id_tensorHom (Y 0 ⊗ Z 0) (interleave (fun q => Y q.succ) fun q => Z q.succ),
      tensorμ_natural_right_assoc, whiskerLeft_id, id_tensorHom,
      ← reassoc_of% (tensor_associativity (X 0) (slots fun q => X q.succ) (Y 0)
        (slots fun q => Y q.succ) (Z 0) (slots fun q => Z q.succ))]
    simp only [whiskerLeft_comp_tensorHom, tensorHom_comp_whiskerLeft,
      tensorHom_comp_whiskerLeft_assoc, Category.assoc]
    rw [ih]

/-- The product of two maps into slot products. -/
def mul {m : ℕ} {P Q : C} {X Y : Fin m → C} (f : P ⟶ slots X) (g : Q ⟶ slots Y) :
    P ⊗ Q ⟶ slots fun q => X q ⊗ Y q :=
  (f ⊗ₘ g) ≫ interleave X Y

section

variable {m : ℕ} {P Q R : C} {X Y Z : Fin m → C}

/-- Products are natural in both factors. -/
theorem mul_slotsMap (f : P ⟶ slots X) (g : Q ⟶ slots Y) {X' Y' : Fin m → C}
    (a : ∀ q, X q ⟶ X' q) (b : ∀ q, Y q ⟶ Y' q) :
    mul (f ≫ slotsMap a) (g ≫ slotsMap b) = mul f g ≫ slotsMap fun q => a q ⊗ₘ b q := by
  simp only [mul, ← tensorHom_comp_tensorHom, Category.assoc, slotsMap_interleave]

/-- Products are natural in the left factor. -/
theorem mul_slotsMap_left (f : P ⟶ slots X) (g : Q ⟶ slots Y) {X' : Fin m → C}
    (a : ∀ q, X q ⟶ X' q) :
    mul (f ≫ slotsMap a) g = mul f g ≫ slotsMap fun q => a q ▷ Y q := by
  simpa [slotsMap_id] using mul_slotsMap f g a fun q => 𝟙 (Y q)

/-- Products are natural in the right factor. -/
theorem mul_slotsMap_right (f : P ⟶ slots X) (g : Q ⟶ slots Y) {Y' : Fin m → C}
    (b : ∀ q, Y q ⟶ Y' q) :
    mul f (g ≫ slotsMap b) = mul f g ≫ slotsMap fun q => X q ◁ b q := by
  simpa [slotsMap_id] using mul_slotsMap f g (fun q => 𝟙 (X q)) b

/-- A map before the left factor comes out of the product. -/
theorem comp_mul_left {P' : C} (p : P' ⟶ P) (f : P ⟶ slots X) (g : Q ⟶ slots Y) :
    mul (p ≫ f) g = p ▷ Q ≫ mul f g := by
  simp [mul, tensorHom_def]

/-- A map before the right factor comes out of the product. -/
theorem comp_mul_right {Q' : C} (q : Q' ⟶ Q) (f : P ⟶ slots X) (g : Q ⟶ slots Y) :
    mul f (q ≫ g) = P ◁ q ≫ mul f g := by
  simp [mul, ← id_tensorHom]

/-- Maps before both factors come out of the product. -/
theorem comp_mul {P' Q' : C} (p : P' ⟶ P) (q : Q' ⟶ Q) (f : P ⟶ slots X) (g : Q ⟶ slots Y) :
    mul (p ≫ f) (q ≫ g) = (p ⊗ₘ q) ≫ mul f g := by
  simp [mul]

/-- Shuffled products are associative. -/
theorem mul_assoc (f : P ⟶ slots X) (g : Q ⟶ slots Y) (h : R ⟶ slots Z) :
    mul (mul f g) h ≫ slotsMap (fun q => (α_ (X q) (Y q) (Z q)).hom) =
      (α_ P Q R).hom ≫ mul f (mul g h) := by
  simp only [mul, Category.assoc]
  rw [← tensorHom_comp_whiskerRight_assoc, interleave_assoc, associator_naturality_assoc,
    tensorHom_comp_whiskerLeft_assoc]

/-- Shuffled products are associative, solved for the other bracketing. -/
theorem mul_assoc' (f : P ⟶ slots X) (g : Q ⟶ slots Y) (h : R ⟶ slots Z) :
    mul f (mul g h) ≫ slotsMap (fun q => (α_ (X q) (Y q) (Z q)).inv) =
      (α_ P Q R).inv ≫ mul (mul f g) h := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← mul_assoc, Category.assoc, slotsMap_comp]
  simp [slotsMap_id]

end

/-- All units times all units. -/
theorem units_mul_units : ∀ {m : ℕ} {X Y : Fin m → C} (u : ∀ q, 𝟙_ C ⟶ X q) (v : ∀ q, 𝟙_ C ⟶ Y q),
    mul (units u) (units v) = (λ_ _).hom ≫ units fun q => (λ_ _).inv ≫ (u q ⊗ₘ v q) := by
  intro m
  induction m with
  | zero =>
    intro X Y u v
    simp only [mul, units, interleave]
    monoidal
  | succ m ih =>
    intro X Y u v
    simp only [mul, units, interleave, ← tensorHom_comp_tensorHom, Category.assoc]
    rw [tensorμ_natural_assoc, tensorHom_comp_whiskerLeft]
    rw [show (units (fun q => u q.succ) ⊗ₘ units fun q => v q.succ) ≫ interleave _ _ =
        _ from ih _ _]
    simp only [tensorμ, braiding_tensorUnit_left]
    monoidal

/-- One slot times the unit. -/
theorem single_mul_units : ∀ {m : ℕ} (p : Fin m) {X Y : Fin m → C}
    (u : ∀ q, q ≠ p → (𝟙_ C ⟶ X q)) (v : ∀ q, 𝟙_ C ⟶ Y q),
    mul (single p u) (units v) =
      X p ◁ v p ≫ single p fun q hq => (λ_ _).inv ≫ (u q hq ⊗ₘ v q) := by
  intro m
  induction m with
  | zero => exact fun p => p.elim0
  | succ m ih =>
    intro p X Y u v
    cases p using Fin.cases with
    | zero =>
      simp only [mul, units, single_zero, interleave, ← tensorHom_comp_tensorHom, Category.assoc,
        ← id_tensorHom (X 0)]
      rw [tensorμ_natural_assoc, tensorHom_comp_whiskerLeft]
      rw [show (units (fun q => u q.succ (Fin.succ_ne_zero q)) ⊗ₘ units fun q => v q.succ) ≫
        interleave _ _ = _ from units_mul_units _ _]
      simp only [tensorμ, tensorHom_def, braiding_tensorUnit_left]
      monoidal
    | succ p =>
      simp only [mul, units, single_succ, interleave, ← tensorHom_comp_tensorHom, Category.assoc]
      rw [tensorμ_natural_assoc, tensorHom_comp_whiskerLeft]
      rw [show (single p _ ⊗ₘ units fun q => v q.succ) ≫ interleave _ _ = _ from ih p _ _]
      simp only [tensorμ, tensorHom_def', braiding_tensorUnit_right]
      monoidal

/-- The unit times one slot. -/
theorem units_mul_single : ∀ {m : ℕ} (p : Fin m) {X Y : Fin m → C}
    (v : ∀ q, 𝟙_ C ⟶ X q) (u : ∀ q, q ≠ p → (𝟙_ C ⟶ Y q)),
    mul (units v) (single p u) =
      v p ▷ Y p ≫ single p fun q hq => (λ_ _).inv ≫ (v q ⊗ₘ u q hq) := by
  intro m
  induction m with
  | zero => exact fun p => p.elim0
  | succ m ih =>
    intro p X Y v u
    cases p using Fin.cases with
    | zero =>
      simp only [mul, units, single_zero, interleave, ← tensorHom_comp_tensorHom, Category.assoc,
        ← id_tensorHom (Y 0)]
      rw [tensorμ_natural_assoc, tensorHom_comp_whiskerLeft]
      rw [show (units (fun q => v q.succ) ⊗ₘ units fun q => u q.succ (Fin.succ_ne_zero q)) ≫
        interleave _ _ = _ from units_mul_units _ _]
      simp only [tensorμ, tensorHom_def, braiding_tensorUnit_left]
      monoidal
    | succ p =>
      simp only [mul, units, single_succ, interleave, ← tensorHom_comp_tensorHom, Category.assoc]
      rw [tensorμ_natural_assoc, tensorHom_comp_whiskerLeft]
      rw [show (units (fun q => v q.succ) ⊗ₘ single p _) ≫ interleave _ _ = _ from ih p _ _]
      simp only [tensorμ, tensorHom_def', braiding_tensorUnit_left]
      monoidal

omit [BraidedCategory C] in
/-- At the unit object one slot is all slots. -/
theorem comp_single : ∀ {m : ℕ} (p : Fin m) {X : Fin m → C} (v : ∀ q, 𝟙_ C ⟶ X q),
    v p ≫ single p (fun q _ => v q) = units v := by
  intro m
  induction m with
  | zero => exact fun p => p.elim0
  | succ m ih =>
    intro p X v
    cases p using Fin.cases with
    | zero =>
      rw [single_zero, rightUnitor_inv_naturality_assoc, ← tensorHom_def, ← unitors_inv_equal]
      rfl
    | succ p =>
      rw [single_succ, leftUnitor_inv_naturality_assoc, whiskerLeft_comp_tensorHom]
      exact congrArg (fun z => (λ_ _).inv ≫ (v 0 ⊗ₘ z)) (ih p fun q => v q.succ)

/-- The shuffle with units on the left. -/
theorem units_interleave : ∀ {m : ℕ} (X : Fin m → C),
    units (fun _ : Fin m => 𝟙 (𝟙_ C)) ▷ slots X ≫ interleave _ X =
      (λ_ _).hom ≫ slotsMap fun q => (λ_ (X q)).inv
  | 0, _ => by dsimp only [units, interleave, slots, slotsMap]; monoidal
  | m + 1, X => by
    have ih := units_interleave fun q => X q.succ
    dsimp only [units, interleave, slots, slotsMap]
    rw [comp_whiskerRight, Category.assoc, id_tensorHom, ← id_tensorHom (𝟙_ C) (units _),
      tensorμ_natural_left_assoc, id_whiskerRight, id_tensorHom, ← whiskerLeft_comp, ih]
    simp only [tensorμ, braiding_tensorUnit_left, tensorHom_def]
    monoidal

/-- The product with all units on the left. -/
theorem units_mul {m : ℕ} {P : C} {X Y : Fin m → C} (u : ∀ q, 𝟙_ C ⟶ X q) (f : P ⟶ slots Y) :
    mul (units u) f = (λ_ P).hom ≫ f ≫ slotsMap fun q => (λ_ (Y q)).inv ≫ u q ▷ Y q := by
  have h : units u = units (fun _ : Fin m => 𝟙 (𝟙_ C)) ≫ slotsMap u := by simp [units_slotsMap]
  rw [h, mul_slotsMap_left, mul, tensorHom_def', Category.assoc, Category.assoc,
    reassoc_of% (units_interleave Y), slotsMap_comp, leftUnitor_naturality_assoc]

/-- The shuffle with units on the right. -/
theorem interleave_units : ∀ {m : ℕ} (X : Fin m → C),
    slots X ◁ units (fun _ : Fin m => 𝟙 (𝟙_ C)) ≫ interleave X _ =
      (ρ_ _).hom ≫ slotsMap fun q => (ρ_ (X q)).inv
  | 0, _ => by dsimp only [units, interleave, slots, slotsMap]; monoidal
  | m + 1, X => by
    have ih := interleave_units fun q => X q.succ
    dsimp only [units, interleave, slots, slotsMap]
    rw [whiskerLeft_comp, Category.assoc, id_tensorHom, ← id_tensorHom (𝟙_ C) (units _),
      tensorμ_natural_right_assoc, whiskerLeft_id, id_tensorHom, ← whiskerLeft_comp, ih]
    simp only [tensorμ, braiding_tensorUnit_right, tensorHom_def]
    monoidal

/-- The product with all units on the right. -/
theorem mul_units {m : ℕ} {P : C} {X Y : Fin m → C} (u : ∀ q, 𝟙_ C ⟶ X q) (f : P ⟶ slots Y) :
    mul f (units u) = (ρ_ P).hom ≫ f ≫ slotsMap fun q => (ρ_ (Y q)).inv ≫ Y q ◁ u q := by
  have h : units u = units (fun _ : Fin m => 𝟙 (𝟙_ C)) ≫ slotsMap u := by simp [units_slotsMap]
  rw [h, mul_slotsMap_right, mul, tensorHom_def, Category.assoc, Category.assoc,
    reassoc_of% (interleave_units Y), slotsMap_comp, rightUnitor_naturality_assoc]

/-- Two maps into the same slot. -/
theorem single_mul_single : ∀ {m : ℕ} (p : Fin m) {X Y : Fin m → C}
    (u : ∀ q, q ≠ p → (𝟙_ C ⟶ X q)) (v : ∀ q, q ≠ p → (𝟙_ C ⟶ Y q)),
    mul (single p u) (single p v) =
      single (X := fun q => X q ⊗ Y q) p fun q hq => (λ_ _).inv ≫ (u q hq ⊗ₘ v q hq) := by
  intro m
  induction m with
  | zero => exact fun p => p.elim0
  | succ m ih =>
    intro p X Y u v
    cases p using Fin.cases with
    | zero =>
      simp only [mul, single_zero, interleave, ← tensorHom_comp_tensorHom, Category.assoc,
        ← id_tensorHom (X 0), ← id_tensorHom (Y 0)]
      rw [tensorμ_natural_assoc, tensorHom_comp_whiskerLeft]
      rw [show (units (fun q => u q.succ (Fin.succ_ne_zero q)) ⊗ₘ
        units fun q => v q.succ (Fin.succ_ne_zero q)) ≫ interleave _ _ = _ from units_mul_units _ _]
      simp only [tensorμ, braiding_tensorUnit_left]
      monoidal
    | succ p =>
      simp only [mul, single_succ, interleave, ← tensorHom_comp_tensorHom, Category.assoc]
      rw [tensorμ_natural_assoc, tensorHom_comp_whiskerLeft]
      rw [show (single p _ ⊗ₘ single p _) ≫ interleave _ _ = _ from ih p _ _]
      simp only [tensorμ, braiding_tensorUnit_right]
      monoidal

/-- `c` is the map by which `f` passes `g`: their two products differ by `c` and, in each slot, by
the braiding. -/
def Swaps {m : ℕ} {P Q : C} {X Y : Fin m → C} (f : P ⟶ slots X) (g : Q ⟶ slots Y)
    (c : P ⊗ Q ⟶ Q ⊗ P) : Prop :=
  mul f g ≫ slotsMap (fun q => (β_ (X q) (Y q)).hom) = c ≫ mul g f

/-- `f` passes `g` by the braiding. -/
abbrev Commutes {m : ℕ} {P Q : C} {X Y : Fin m → C} (f : P ⟶ slots X) (g : Q ⟶ slots Y) : Prop :=
  Swaps f g (β_ P Q).hom

/-- A slot passes every earlier one. -/
theorem commutes_single : ∀ {m : ℕ} {p r : Fin m}, p < r → ∀ {X Y : Fin m → C}
    (u : ∀ q, q ≠ r → (𝟙_ C ⟶ X q)) (v : ∀ q, q ≠ p → (𝟙_ C ⟶ Y q)),
    Commutes (single r u) (single p v) := by
  intro m
  induction m with
  | zero => exact fun {p} => p.elim0
  | succ m ih =>
    intro p r h X Y u v
    cases r using Fin.cases with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ r =>
      cases p using Fin.cases with
      | zero =>
        have hs : mul (single r fun q hq => u q.succ fun e => hq (Fin.succ_inj.1 e))
              (units fun q => v q.succ (Fin.succ_ne_zero q)) ≫
              slotsMap (fun q => (β_ (X q.succ) (Y q.succ)).hom) =
            (β_ _ _).hom ≫ mul (units fun q => v q.succ (Fin.succ_ne_zero q))
              (single r fun q hq => u q.succ fun e => hq (Fin.succ_inj.1 e)) := by
          rw [single_mul_units, units_mul_single, Category.assoc,
            single_slotsMap r _ _ (fun q hq => (λ_ _).inv ≫ (v q.succ (Fin.succ_ne_zero q) ⊗ₘ
              u q.succ fun e => hq (Fin.succ_inj.1 e))) fun q hq => by
                rw [Category.assoc, BraidedCategory.braiding_naturality]
                simp [← unitors_equal],
            BraidedCategory.braiding_naturality_right_assoc]
        simp only [Commutes, Swaps, mul, single_succ, single_zero, interleave, slotsMap,
          ← tensorHom_comp_tensorHom, Category.assoc, ← id_tensorHom (Y 0)]
        rw [tensorμ_natural_assoc, tensorHom_comp_whiskerLeft_assoc, tensorHom_comp_tensorHom,
          BraidedCategory.braiding_naturality]
        simp only [mul, Category.assoc] at hs
        simp only [Category.assoc]
        rw [hs, ← tensorHom_comp_tensorHom, tensorμ_natural_assoc, tensorHom_comp_whiskerLeft]
        simp only [tensorμ, braiding_tensorUnit_left, braiding_tensorUnit_right]
        monoidal
      | succ p =>
        have hs := ih (Fin.succ_lt_succ_iff.1 h)
          (fun q hq => u q.succ fun e => hq (Fin.succ_inj.1 e))
          fun q hq => v q.succ fun e => hq (Fin.succ_inj.1 e)
        simp only [Commutes, Swaps, mul, single_succ, interleave, slotsMap,
          ← tensorHom_comp_tensorHom, Category.assoc] at hs ⊢
        rw [tensorμ_natural_assoc, tensorHom_comp_whiskerLeft_assoc, tensorHom_comp_tensorHom,
          BraidedCategory.braiding_naturality]
        simp only [Category.assoc]
        rw [hs, ← tensorHom_comp_tensorHom, tensorμ_natural_assoc, tensorHom_comp_whiskerLeft]
        simp only [tensorμ, braiding_tensorUnit_right]
        monoidal

section

variable {m : ℕ} {P Q R : C} {X Y Z : Fin m → C} {f : P ⟶ slots X} {g : Q ⟶ slots Y}
  {h : R ⟶ slots Z}

/-- A product of isomorphisms is one. -/
theorem isIso_mul [IsIso f] [IsIso g] : IsIso (mul f g) := by
  have := isIso_interleave X Y
  dsimp only [mul]
  infer_instance

/-- Isomorphisms pass each other by only one map. -/
theorem Swaps.unique [IsIso f] [IsIso g] {c c' : P ⊗ Q ⟶ Q ⊗ P} (h : Swaps f g c)
    (h' : Swaps f g c') : c = c' := by
  have := isIso_mul (f := g) (g := f)
  rw [← cancel_mono (mul g f), ← h, h']

/-- Passing survives slotwise maps. -/
theorem Swaps.map {c : P ⊗ Q ⟶ Q ⊗ P} (hc : Swaps f g c) {X' Y' : Fin m → C}
    (a : ∀ q, X q ⟶ X' q) (b : ∀ q, Y q ⟶ Y' q) :
    Swaps (f ≫ slotsMap a) (g ≫ slotsMap b) c := by
  simp only [Swaps, mul_slotsMap, Category.assoc, slotsMap_comp,
    BraidedCategory.braiding_naturality]
  rw [← slotsMap_comp, reassoc_of% hc]

/-- Where no slot meets both families a passing is undone by the inverse passing. -/
theorem Swaps.symm {c : P ⊗ Q ≅ Q ⊗ P} (hc : Swaps f g c.hom)
    (hd : ∀ q, (β_ (X q) (Y q)).hom ≫ (β_ (Y q) (X q)).hom = 𝟙 _) : Swaps g f c.inv := by
  rw [Swaps, Iso.eq_inv_comp, ← Category.assoc, ← hc, Category.assoc, slotsMap_comp]
  simp [hd, slotsMap_id]

/-- A product passes what both factors pass. -/
theorem Swaps.mul_left {c : P ⊗ R ⟶ R ⊗ P} {d : Q ⊗ R ⟶ R ⊗ Q} (cf : Swaps f h c)
    (cg : Swaps g h d) :
    Swaps (mul f g) h ((α_ _ _ _).hom ≫ P ◁ d ≫ (α_ _ _ _).inv ≫ c ▷ Q ≫ (α_ _ _ _).hom) := by
  have e : (fun q => (β_ (X q ⊗ Y q) (Z q)).hom) = fun q => (α_ (X q) (Y q) (Z q)).hom ≫
      X q ◁ (β_ (Y q) (Z q)).hom ≫ (α_ (X q) (Z q) (Y q)).inv ≫
      (β_ (X q) (Z q)).hom ▷ Y q ≫ (α_ (Z q) (X q) (Y q)).hom :=
    funext fun q => BraidedCategory.braiding_tensor_left_hom _ _ _
  rw [Swaps, e]
  simp only [← slotsMap_comp]
  rw [reassoc_of% (mul_assoc f g h), ← reassoc_of% (mul_slotsMap_right f (mul g h)), cg,
    comp_mul_right, Category.assoc, reassoc_of% (mul_assoc' f h g),
    ← reassoc_of% (mul_slotsMap_left (mul f h) g), cf, comp_mul_left, Category.assoc, mul_assoc]
  simp

/-- What passes both factors passes the product. -/
theorem Swaps.mul_right {c : P ⊗ Q ⟶ Q ⊗ P} {d : P ⊗ R ⟶ R ⊗ P} (cg : Swaps f g c)
    (ch : Swaps f h d) :
    Swaps f (mul g h) ((α_ _ _ _).inv ≫ c ▷ R ≫ (α_ _ _ _).hom ≫ Q ◁ d ≫ (α_ _ _ _).inv) := by
  have e : (fun q => (β_ (X q) (Y q ⊗ Z q)).hom) = fun q => (α_ (X q) (Y q) (Z q)).inv ≫
      (β_ (X q) (Y q)).hom ▷ Z q ≫ (α_ (Y q) (X q) (Z q)).hom ≫
      Y q ◁ (β_ (X q) (Z q)).hom ≫ (α_ (Y q) (Z q) (X q)).inv :=
    funext fun q => BraidedCategory.braiding_tensor_right_hom _ _ _
  rw [Swaps, e]
  simp only [← slotsMap_comp]
  rw [reassoc_of% (mul_assoc' f g h), ← reassoc_of% (mul_slotsMap_left (mul f g) h), cg,
    comp_mul_left, Category.assoc, reassoc_of% (mul_assoc g f h),
    ← reassoc_of% (mul_slotsMap_right g (mul f h)), ch, comp_mul_right, Category.assoc, mul_assoc']
  simp

/-- Passing by the braiding survives a map before the front factor. -/
theorem Commutes.comp_left (hc : Commutes f g) {P' : C} (p : P' ⟶ P) : Commutes (p ≫ f) g := by
  rw [Commutes, Swaps, comp_mul_left, Category.assoc, hc, comp_mul_right,
    BraidedCategory.braiding_naturality_left_assoc]

/-- All units pass everything. -/
theorem commutes_units (u : ∀ q, 𝟙_ C ⟶ X q) (g : Q ⟶ slots Y) : Commutes (units u) g := by
  rw [Commutes, Swaps, units_mul, mul_units, Category.assoc, Category.assoc, slotsMap_comp,
    braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id_assoc]
  congr 2
  refine congrArg _ (funext fun q => ?_)
  simp [braiding_tensorUnit_left]

/-- Passing is compatible with maps of the front factor. -/
theorem Swaps.comp_left [IsIso g] {P' : C} {X' : Fin m → C} {f' : P' ⟶ slots X'} [IsIso f']
    {k : P ⟶ P'} {ψ : ∀ q, X q ⟶ X' q} (hk : f ≫ slotsMap ψ = k ≫ f')
    {c : P ⊗ Q ⟶ Q ⊗ P} {c' : P' ⊗ Q ⟶ Q ⊗ P'} (h : Swaps f g c) (h' : Swaps f' g c') :
    k ▷ Q ≫ c' = c ≫ Q ◁ k := by
  have := isIso_mul (f := g) (g := f')
  rw [← cancel_mono (mul g f'), Category.assoc, ← h', ← Category.assoc, ← comp_mul_left, ← hk,
    mul_slotsMap_left, Category.assoc, slotsMap_comp]
  simp only [BraidedCategory.braiding_naturality_left]
  rw [← slotsMap_comp, reassoc_of% h, ← mul_slotsMap_right, hk, comp_mul_right, Category.assoc]

/-- Passing is compatible with maps of the back factor. -/
theorem Swaps.comp_right [IsIso f] {Q' : C} {Y' : Fin m → C} {g' : Q' ⟶ slots Y'} [IsIso g']
    {k : Q ⟶ Q'} {ψ : ∀ q, Y q ⟶ Y' q} (hk : g ≫ slotsMap ψ = k ≫ g')
    {c : P ⊗ Q ⟶ Q ⊗ P} {c' : P ⊗ Q' ⟶ Q' ⊗ P} (h : Swaps f g c) (h' : Swaps f g' c') :
    P ◁ k ≫ c' = c ≫ k ▷ P := by
  have := isIso_mul (f := g') (g := f)
  rw [← cancel_mono (mul g' f), Category.assoc, ← h', ← Category.assoc, ← comp_mul_right, ← hk,
    mul_slotsMap_right, Category.assoc, slotsMap_comp]
  simp only [BraidedCategory.braiding_naturality_right]
  rw [← slotsMap_comp, reassoc_of% h, ← mul_slotsMap_left, hk, comp_mul_left, Category.assoc]

/-- Three passings satisfy the braid relation. -/
theorem Swaps.braid [IsIso f] [IsIso g] [IsIso h] {cfg : P ⊗ Q ⟶ Q ⊗ P} {cfh : P ⊗ R ⟶ R ⊗ P}
    {cgh : Q ⊗ R ⟶ R ⊗ Q} (hfg : Swaps f g cfg) (hfh : Swaps f h cfh) (hgh : Swaps g h cgh) :
    cfg ▷ R ≫ (α_ _ _ _).hom ≫ Q ◁ cfh ≫ (α_ _ _ _).inv ≫ cgh ▷ P ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ P ◁ cgh ≫ (α_ _ _ _).inv ≫ cfh ▷ Q ≫ (α_ _ _ _).hom ≫ R ◁ cfg := by
  have := isIso_mul (f := g) (g := f)
  have := isIso_mul (f := h) (g := mul g f)
  have e₁ : mul (mul f g) h ≫ slotsMap (fun q => (β_ (X q) (Y q)).hom ▷ Z q) ≫
      slotsMap (fun q => (β_ (Y q ⊗ X q) (Z q)).hom) = (cfg ▷ R ≫ (α_ _ _ _).hom ≫ Q ◁ cfh ≫
        (α_ _ _ _).inv ≫ cgh ▷ P ≫ (α_ _ _ _).hom) ≫ mul h (mul g f) := by
    rw [← reassoc_of% (mul_slotsMap_left (mul f g) h fun q => (β_ (X q) (Y q)).hom), hfg,
      comp_mul_left, Category.assoc, Swaps.mul_left hgh hfh]
    simp only [Category.assoc]
  have e₂ : mul (mul f g) h ≫ slotsMap (fun q => (β_ (X q ⊗ Y q) (Z q)).hom) ≫
      slotsMap (fun q => Z q ◁ (β_ (X q) (Y q)).hom) = ((α_ _ _ _).hom ≫ P ◁ cgh ≫
        (α_ _ _ _).inv ≫ cfh ▷ Q ≫ (α_ _ _ _).hom ≫ R ◁ cfg) ≫ mul h (mul g f) := by
    rw [reassoc_of% (Swaps.mul_left hfh hgh), ← mul_slotsMap_right, hfg, comp_mul_right]
    simp only [Category.assoc]
  rw [← cancel_mono (mul h (mul g f)), ← e₁, ← e₂]
  simp only [slotsMap_comp, BraidedCategory.braiding_naturality_left]

/-- Middle factors which pass each other are interchanged. -/
theorem interchange {P₁ P₂ P₃ P₄ : C} {X₁ X₂ X₃ X₄ : Fin m → C} (f₁ : P₁ ⟶ slots X₁)
    {f₂ : P₂ ⟶ slots X₂} {f₃ : P₃ ⟶ slots X₃} (f₄ : P₄ ⟶ slots X₄) (c : Commutes f₂ f₃) :
    mul (mul f₁ f₂) (mul f₃ f₄) ≫
        slotsMap (fun q => tensorμ (X₁ q) (X₂ q) (X₃ q) (X₄ q)) =
      tensorμ P₁ P₂ P₃ P₄ ≫ mul (mul f₁ f₃) (mul f₂ f₄) := by
  simp only [tensorμ, ← slotsMap_comp]
  rw [reassoc_of% (mul_assoc f₁ f₂ (mul f₃ f₄)),
    ← reassoc_of% (mul_slotsMap_right f₁ (mul f₂ (mul f₃ f₄))), mul_assoc',
    comp_mul_right, Category.assoc,
    ← reassoc_of% (mul_slotsMap_right f₁ (mul (mul f₂ f₃) f₄)),
    ← mul_slotsMap_left (mul f₂ f₃) f₄, c, comp_mul_left, comp_mul_right, Category.assoc,
    ← reassoc_of% (mul_slotsMap_right f₁ (mul (mul f₃ f₂) f₄)), mul_assoc, comp_mul_right,
    Category.assoc, mul_assoc']
  simp

end

end Canon.SlotTensor

end
