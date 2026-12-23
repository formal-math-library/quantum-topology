import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.HookPowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.Insertions
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Coordinates with sections

In a symmetric monoidal category a map `φ` from the unit to `C` multiplies: it maps every object `Z`
to `C ⊗ Z` and every tensor power of `C` to the next one.  The coordinate given by `φ` has a section
on `Y` if the map from `Y` to `C ⊗ Y` has a retraction.  Then letters can be inserted in and removed
from the maps from tensor powers of `C` to `Y`, with the relations of `Insertions.lean`.

## Main definitions

* `SatakeTheory.CoarseFunctor.HasSection`: a coordinate has a section on an object.
* `SatakeTheory.CoarseFunctor.removeLetter`, `SatakeTheory.CoarseFunctor.insertLetter`: removing and
  inserting the first letter.
* `SatakeTheory.CoarseFunctor.letterRep`: the action of permutations on maps from a tensor power.

## Main results

* `SatakeTheory.CoarseFunctor.HasSection.tensor`, `SatakeTheory.CoarseFunctor.HasSection.ihom_obj`:
  tensor products and internal homomorphisms inherit sections.
* `SatakeTheory.CoarseFunctor.removeLetter_insertLetter`,
  `SatakeTheory.CoarseFunctor.removeLetter_swap_insertLetter`: the relations.
-/

universe v u

open CategoryTheory MonoidalCategory BraidRep Equiv

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Sections

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- Multiplication with a map from the unit. -/
def insertFirst {C : D} (φ : 𝟙_ D ⟶ C) (Z : D) : Z ⟶ C ⊗ Z :=
  (λ_ Z).inv ≫ φ ▷ Z

@[reassoc]
theorem insertFirst_naturality {C : D} (φ : 𝟙_ D ⟶ C) {Z Z' : D} (f : Z ⟶ Z') :
    insertFirst φ Z ≫ C ◁ f = f ≫ insertFirst φ Z' := by
  simp [insertFirst, ← whisker_exchange]

@[reassoc]
theorem whiskerLeft_insertFirst [BraidedCategory D] {C : D} (φ : 𝟙_ D ⟶ C) (A Z : D) :
    A ◁ insertFirst φ Z ≫ (α_ _ _ _).inv ≫ (β_ A C).hom ▷ Z ≫ (α_ _ _ _).hom =
      insertFirst φ (A ⊗ Z) := by
  have h : (A ◁ φ) ▷ Z ≫ (β_ A C).hom ▷ Z = (β_ A (𝟙_ D)).hom ▷ Z ≫ (φ ▷ A) ▷ Z := by
    rw [← comp_whiskerRight, BraidedCategory.braiding_naturality_right, comp_whiskerRight]
  simp only [insertFirst, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle_assoc, reassoc_of% h]
  simp

theorem whiskerLeft_insertFirst_eq [SymmetricCategory D] {C : D} (φ : 𝟙_ D ⟶ C) (Z : D) :
    C ◁ insertFirst φ Z = insertFirst φ (C ⊗ Z) ≫ (braidFirst C Z).hom := by
  rw [← whiskerLeft_insertFirst, braidFirst_hom]
  simp [← comp_whiskerRight_assoc]

/-- Multiplication of words with a map from the unit. -/
def insertPow {C : D} (φ : 𝟙_ D ⟶ C) (n : ℕ) : tensorPow C n ⟶ tensorPow C (n + 1) :=
  insertFirst φ (tensorPow C n)

/-- The coordinate given by a map from the unit has a section on `Y`: every map to `Y` extends along
the map from the unit. -/
def HasSection {C : D} (φ : 𝟙_ D ⟶ C) (Y : D) : Prop :=
  ∃ s : C ⊗ Y ⟶ Y, (λ_ Y).inv ≫ φ ▷ Y ≫ s = 𝟙 Y

namespace HasSection

variable {C C₁ Y Y' : D} {φ : 𝟙_ D ⟶ C}

theorem of_comp {g : C ⟶ C₁} (h : HasSection (φ ≫ g) Y) : HasSection φ Y := by
  obtain ⟨s, hs⟩ := h
  exact ⟨g ▷ Y ≫ s, by simpa using hs⟩

theorem exists_section (h : HasSection φ Y) : ∃ s : C ⊗ Y ⟶ Y, insertFirst φ Y ≫ s = 𝟙 Y := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, by rw [insertFirst, Category.assoc, hs]⟩

theorem of_insertFirst {s : C ⊗ Y ⟶ Y} (hs : insertFirst φ Y ≫ s = 𝟙 Y) : HasSection φ Y :=
  ⟨s, by rw [← hs, insertFirst, Category.assoc]⟩

theorem of_iso (h : HasSection φ Y) (e : Y ≅ Y') : HasSection φ Y' := by
  obtain ⟨s, hs⟩ := h.exists_section
  refine of_insertFirst (s := C ◁ e.inv ≫ s ≫ e.hom) ?_
  rw [insertFirst_naturality_assoc, reassoc_of% hs, e.inv_hom_id]

theorem tensor [SymmetricCategory D] (h : HasSection φ Y) (A : D) : HasSection φ (A ⊗ Y) := by
  obtain ⟨s, hs⟩ := h.exists_section
  refine of_insertFirst (s := (α_ _ _ _).inv ≫ (β_ C A).hom ▷ Y ≫ (α_ _ _ _).hom ≫ A ◁ s) ?_
  rw [← whiskerLeft_insertFirst]
  simp [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp, hs]

theorem shift [SymmetricCategory D] [HasShift D ℤ] [(tensorRight Y).CommShift ℤ]
    (h : HasSection φ Y) (j : ℤ) : HasSection φ (Y⟦j⟧) :=
  (h.tensor ((𝟙_ D)⟦j⟧)).of_iso
    (((tensorRight Y).commShiftIso j).app (𝟙_ D) ≪≫ (shiftFunctor D j).mapIso (λ_ Y))

theorem ihom_obj [BraidedCategory D] [MonoidalClosed D] (h : HasSection φ Y) (A : D) :
    HasSection φ ((ihom A).obj Y) := by
  obtain ⟨s, hs⟩ := h.exists_section
  let ev : A ⊗ (ihom A).obj Y ⟶ Y := MonoidalClosed.uncurry (𝟙 _)
  refine of_insertFirst (s := MonoidalClosed.curry ((α_ _ _ _).inv ≫ (β_ A C).hom ▷ _ ≫
    (α_ _ _ _).hom ≫ C ◁ ev ≫ s)) ?_
  rw [← MonoidalClosed.curry_natural_left, whiskerLeft_insertFirst_assoc,
    insertFirst_naturality_assoc, hs, Category.comp_id, MonoidalClosed.curry_uncurry]

end HasSection

end Sections

section Letters

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear ℚ D]
  {C Y Y' : D}

/-- Removing the first letter of a map by a map from the unit. -/
def removeLetter (φ : 𝟙_ D ⟶ C) (n : ℕ) : (tensorPow C (n + 1) ⟶ Y) →ₗ[ℚ] (tensorPow C n ⟶ Y) :=
  Linear.leftComp ℚ Y (insertPow φ n)

/-- Inserting a letter in the first place of a map by a map from `C ⊗ Y`. -/
def insertLetter [MonoidalPreadditive D] (s : C ⊗ Y ⟶ Y') (n : ℕ) :
    (tensorPow C n ⟶ Y) →ₗ[ℚ] (tensorPow C (n + 1) ⟶ Y') :=
  Linear.rightComp ℚ (C ⊗ tensorPow C n) s ∘ₗ ((tensorLeft C).mapAddHom).toRatLinearMap

variable [SymmetricCategory D] (χ : ℤˣ →* ℤˣ)

variable (C Y) in
/-- Permutations act on the maps from a tensor power, twisted by a character. -/
def letterRep (n : ℕ) : Representation ℚ (Perm (Fin n)) (tensorPow C n ⟶ Y) where
  toFun σ := ((χ (Perm.sign σ) : ℤˣ) : ℤ) • permRep C Y n σ
  map_one' := by simp
  map_mul' σ τ := by rw [map_mul, map_mul, map_mul, Units.val_mul, smul_mul_smul_comm]

theorem letterRep_apply {n : ℕ} (σ : Perm (Fin n)) (f : tensorPow C n ⟶ Y) :
    letterRep C Y χ n σ f = ((χ (Perm.sign σ) : ℤˣ) : ℤ) • ((permPow C n σ⁻¹).hom ≫ f) :=
  rfl

variable {χ} in
theorem mem_invariants_letterRep_iff {n : ℕ} {f : tensorPow C n ⟶ Y} :
    f ∈ (letterRep C Y χ n).invariants ↔
      ∀ σ, (permPow C n σ).hom ≫ f = ((χ (Perm.sign σ) : ℤˣ) : ℤ) • f := by
  refine (Equiv.inv (Perm (Fin n))).forall_congr fun {σ} => ?_
  rw [letterRep_apply, Equiv.inv_apply, Perm.sign_inv]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · nth_rw 2 [← h]
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  · rw [h, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

/-- The average of a map over the permutations of letters is a sum of transforms. -/
theorem factorial_smul_average_comp {n : ℕ} (f : tensorPow C n ⟶ Y) :
    (n.factorial : ℚ) • (average χ C n ≫ f) = ∑ σ, letterRep C Y χ n σ f := by
  rw [average, Linear.smul_comp, smul_inv_smul₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero),
    Preadditive.sum_comp]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  rw [letterRep_apply, Equiv.inv_apply, Perm.sign_inv, inv_inv, Preadditive.zsmul_comp]

theorem decomposeFin_symm_zero_inv {n : ℕ} (σ : Perm (Fin n)) :
    (Perm.decomposeFin.symm (0, σ))⁻¹ = Perm.decomposeFin.symm (0, σ⁻¹) := by
  rw [inv_eq_iff_mul_eq_one, ← decomposeFin_symm_zero_mul, mul_inv_cancel,
    Perm.decomposeFin_symm_of_one, swap_self, Perm.one_def]

theorem letterRep_decomposeFin (n : ℕ) (σ : Perm (Fin n)) (f : tensorPow C (n + 1) ⟶ Y) :
    letterRep C Y χ (n + 1) (Perm.decomposeFin.symm (0, σ)) f =
      ((χ (Perm.sign σ) : ℤˣ) : ℤ) • (C ◁ (permPow C n σ⁻¹).hom ≫ f) := by
  rw [letterRep_apply, decomposeFin_symm_zero_inv, permPow_decomposeFin,
    Perm.decomposeFin.symm_sign, if_pos rfl, one_mul]
  rfl

theorem removeLetter_letterRep (φ : 𝟙_ D ⟶ C) (n : ℕ) (σ : Perm (Fin n))
    (f : tensorPow C (n + 1) ⟶ Y) :
    removeLetter φ n (letterRep C Y χ (n + 1) (Perm.decomposeFin.symm (0, σ)) f) =
      letterRep C Y χ n σ (removeLetter φ n f) :=
  ((congrArg _ (letterRep_decomposeFin χ n σ f)).trans (map_zsmul _ _ _)).trans
    (congrArg _ (insertFirst_naturality_assoc φ _ f))

variable [MonoidalPreadditive D]

theorem insertLetter_letterRep (s : C ⊗ Y ⟶ Y') (n : ℕ) (σ : Perm (Fin n)) (f : tensorPow C n ⟶ Y) :
    insertLetter s n (letterRep C Y χ n σ f) =
      letterRep C Y' χ (n + 1) (Perm.decomposeFin.symm (0, σ)) (insertLetter s n f) := by
  rw [letterRep_decomposeFin, letterRep_apply, map_zsmul]
  exact congrArg _ (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _)

/-- Inserting a letter in all places of an invariant map. -/
theorem insertions_letterRep (s : C ⊗ Y ⟶ Y') {n : ℕ} {f : tensorPow C n ⟶ Y}
    (hf : f ∈ (letterRep C Y χ n).invariants) :
    insertions (letterRep C Y' χ) (insertLetter s) n f =
      (n + 1 : ℚ) • (average χ C (n + 1) ≫ insertLetter s n f) := by
  have h := insertions_sum (V := fun n => tensorPow C n ⟶ Y) (W := fun n => tensorPow C n ⟶ Y')
    (insertLetter_letterRep χ s) n f
  have h₁ : ∑ σ, letterRep C Y χ n σ f = (n.factorial : ℚ) • f := by
    rw [Finset.sum_congr rfl fun σ _ => hf σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have h₀ : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [h₁, map_smul, ← factorial_smul_average_comp, Nat.factorial_succ, mul_comm, Nat.cast_mul,
    mul_smul] at h
  simpa using smul_right_injective _ h₀ h

variable {φ : 𝟙_ D ⟶ C}

omit [SymmetricCategory D] in
theorem removeLetter_insertLetter {s : C ⊗ Y ⟶ Y} (hs : insertFirst φ Y ≫ s = 𝟙 Y) {n : ℕ}
    (f : tensorPow C n ⟶ Y) : removeLetter φ n (insertLetter s n f) = f :=
  (insertFirst_naturality_assoc φ f s).trans (by rw [hs, Category.comp_id])

theorem removeLetter_swap_insertLetter {s : C ⊗ Y ⟶ Y'} (n : ℕ) (f : tensorPow C (n + 1) ⟶ Y) :
    removeLetter φ (n + 1) (letterRep C Y' χ (n + 2) (swap 0 1) (insertLetter s (n + 1) f)) =
      (((χ (-1) : ℤˣ) : ℤ) : ℚ) • insertLetter s n (removeLetter φ n f) := by
  have h {A : D} (f : C ⊗ A ⟶ Y) : insertFirst φ (C ⊗ A) ≫ (braidFirst C A).hom ≫ C ◁ f ≫ s =
      C ◁ (insertFirst φ A ≫ f) ≫ s := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_insertFirst_eq, Category.assoc]
  rw [letterRep_apply, swap_inv, permPow_swap, Perm.sign_swap (by simp), Int.cast_smul_eq_zsmul,
    map_zsmul]
  exact congrArg _ (h f)

end Letters

end SatakeTheory.CoarseFunctor

end
