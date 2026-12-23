import Canon.Other.Proofs.Category.Fusion.Deformation

/-!
# Basic lemmas on formal deformations

Functoriality of whiskering in `C[[t]]`, the extension of naturality from morphisms of `C` to
series, and the fact that equivalence of formal deformations is an equivalence relation.
-/

open CategoryTheory MonoidalCategory Finset

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace FormalSeriesCat

theorem coeff_const_comp {X Y : C} (f : X ⟶ Y) {Z : FormalSeriesCat C} (g : of Y ⟶ Z) (n : ℕ) :
    coeff (const f ≫ g) n = f ≫ coeff g n := by
  rw [coeff_comp, sum_eq_single (0, n)]
  · simp [coeff_const]
  · rintro ⟨i, j⟩ hp hne
    have : i ≠ 0 := by rintro rfl; simp_all
    simp [coeff_const, this]
  · simp

theorem coeff_comp_const {W : FormalSeriesCat C} {X Y : C} (f : W ⟶ of X) (g : X ⟶ Y) (n : ℕ) :
    coeff (f ≫ const g) n = coeff f n ≫ g := by
  rw [coeff_comp, sum_eq_single (n, 0)]
  · simp [coeff_const]
  · rintro ⟨i, j⟩ hp hne
    have : j ≠ 0 := by rintro rfl; simp_all
    simp [coeff_const, this]
  · simp

theorem coeff_comp_one {X Y Z : FormalSeriesCat C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    coeff (f ≫ g) 1 = coeff f 0 ≫ coeff g 1 + coeff f 1 ≫ coeff g 0 := by
  rw [coeff_comp, Nat.sum_antidiagonal_succ]
  simp

/-- If two series commute with every coefficient of two others, read as constant series, then
they commute with those series. -/
theorem comm_of_coeff {X X' Y Y' : FormalSeriesCat C} (f : X ⟶ X') (g : Y ⟶ Y') (b : X ⟶ Y)
    (b' : X' ⟶ Y')
    (h : ∀ i, const (coeff f i) ≫ b' = b ≫ const (coeff g i)) : f ≫ b' = b ≫ g := by
  ext n
  rw [coeff_comp, coeff_comp, ← Nat.sum_antidiagonal_swap]
  refine sum_congr rfl fun p _ ↦ ?_
  have := congrArg (fun φ ↦ coeff φ p.1) (h p.2)
  rwa [coeff_const_comp, coeff_comp_const] at this

variable [MonoidalCategory C]

theorem whiskerRight_comp_whiskerRight [MonoidalPreadditive C] {X Y Z : FormalSeriesCat C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (W : C) :
    whiskerRight f W ≫ whiskerRight g W = whiskerRight (f ≫ g) W := by
  ext n
  simp [coeff_comp, coeff_whiskerRight, sum_whiskerRight, comp_whiskerRight]

theorem whiskerLeft_comp_whiskerLeft [MonoidalPreadditive C] (W : C) {X Y Z : FormalSeriesCat C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    whiskerLeft W f ≫ whiskerLeft W g = whiskerLeft W (f ≫ g) := by
  ext n
  simp [coeff_comp, coeff_whiskerLeft, whiskerLeft_sum]

theorem whiskerRight_id [MonoidalPreadditive C] (X : FormalSeriesCat C) (W : C) :
    whiskerRight (𝟙 X) W = 𝟙 (of (X.obj ⊗ W)) := by
  ext n
  rw [coeff_whiskerRight, coeff_id, coeff_id]
  split_ifs <;> simp

theorem whiskerLeft_id [MonoidalPreadditive C] (W : C) (X : FormalSeriesCat C) :
    whiskerLeft W (𝟙 X) = 𝟙 (of (W ⊗ X.obj)) := by
  ext n
  rw [coeff_whiskerLeft, coeff_id, coeff_id]
  split_ifs <;> simp

/-- Whiskering an isomorphism of `C[[t]]` on the right. -/
def whiskerRightIso [MonoidalPreadditive C] {X Y : FormalSeriesCat C} (e : X ≅ Y) (W : C) :
    of (X.obj ⊗ W) ≅ of (Y.obj ⊗ W) where
  hom := whiskerRight e.hom W
  inv := whiskerRight e.inv W
  hom_inv_id := by rw [whiskerRight_comp_whiskerRight, e.hom_inv_id, whiskerRight_id]
  inv_hom_id := by rw [whiskerRight_comp_whiskerRight, e.inv_hom_id, whiskerRight_id]

/-- Whiskering an isomorphism of `C[[t]]` on the left. -/
def whiskerLeftIso [MonoidalPreadditive C] (W : C) {X Y : FormalSeriesCat C} (e : X ≅ Y) :
    of (W ⊗ X.obj) ≅ of (W ⊗ Y.obj) where
  hom := whiskerLeft W e.hom
  inv := whiskerLeft W e.inv
  hom_inv_id := by rw [whiskerLeft_comp_whiskerLeft, e.hom_inv_id, whiskerLeft_id]
  inv_hom_id := by rw [whiskerLeft_comp_whiskerLeft, e.inv_hom_id, whiskerLeft_id]

/-- The interchange law for series. -/
theorem whisker_exchange {X X' Y Y' : FormalSeriesCat C} (f : X ⟶ X') (g : Y ⟶ Y') :
    whiskerLeft X.obj g ≫ whiskerRight f Y'.obj =
      whiskerRight f Y.obj ≫ whiskerLeft X'.obj g := by
  ext n
  rw [coeff_comp, coeff_comp, ← Nat.sum_antidiagonal_swap]
  exact sum_congr rfl fun p _ ↦ MonoidalCategory.whisker_exchange _ _

omit [MonoidalCategory C] in
/-- The constant term of the inverse of an automorphism which is the identity modulo `t`. -/
theorem coeff_zero_inv {X : C} (e : of X ≅ of X) (h : coeff e.hom 0 = 𝟙 X) :
    coeff e.inv 0 = 𝟙 X := by
  have := congrArg (fun φ ↦ coeff φ 0) e.hom_inv_id
  rw [coeff_comp_zero, h, coeff_id, if_pos rfl] at this
  exact (Category.id_comp _).symm.trans this

end FormalSeriesCat

open FormalSeriesCat

namespace FormalDeformation

variable [MonoidalCategory C] [MonoidalPreadditive C] {D₁ D₂ D₃ : FormalDeformation C}

/-- The deformed associator is natural for series. -/
theorem associator_natural (D : FormalDeformation C) {X X' Y Y' Z Z' : C}
    (f : of X ⟶ of X') (g : of Y ⟶ of Y')
    (h : of Z ⟶ of Z') :
    FormalSeriesCat.whiskerRight (FormalSeriesCat.whiskerRight f Y) Z ≫
        (D.associator X' Y Z).hom =
      (D.associator X Y Z).hom ≫ FormalSeriesCat.whiskerRight f (Y ⊗ Z) ∧
    FormalSeriesCat.whiskerRight (FormalSeriesCat.whiskerLeft X g) Z ≫
        (D.associator X Y' Z).hom =
      (D.associator X Y Z).hom ≫ FormalSeriesCat.whiskerLeft X
        (FormalSeriesCat.whiskerRight g Z) ∧
    FormalSeriesCat.whiskerLeft (X ⊗ Y) h ≫ (D.associator X Y Z').hom =
      (D.associator X Y Z).hom ≫ FormalSeriesCat.whiskerLeft X
        (FormalSeriesCat.whiskerLeft Y h) := by
  refine ⟨comm_of_coeff _ _ _ _ fun i ↦ ?_, comm_of_coeff _ _ _ _ fun i ↦ ?_,
    comm_of_coeff _ _ _ _ fun i ↦ ?_⟩
  · simpa [coeff_whiskerRight] using D.associator_naturality (coeff f i) (𝟙 Y) (𝟙 Z)
  · simpa [coeff_whiskerRight, coeff_whiskerLeft] using
      D.associator_naturality (𝟙 X) (coeff g i) (𝟙 Z)
  · simpa [coeff_whiskerLeft] using D.associator_naturality (𝟙 X) (𝟙 Y) (coeff h i)

namespace Equivalence

theorem μ_comm_whiskerRight (E : Equivalence D₁ D₂) {X X' : C} (f : of X ⟶ of X') (Y : C) :
    FormalSeriesCat.whiskerRight f Y ≫ (E.μ X' Y).hom =
      (E.μ X Y).hom ≫ FormalSeriesCat.whiskerRight f Y :=
  comm_of_coeff _ _ _ _ fun i ↦ by
    simpa [coeff_whiskerRight] using E.μ_naturality (coeff f i) (𝟙 Y)

theorem μ_comm_whiskerLeft (E : Equivalence D₁ D₂) (X : C) {Y Y' : C} (f : of Y ⟶ of Y') :
    FormalSeriesCat.whiskerLeft X f ≫ (E.μ X Y').hom =
      (E.μ X Y).hom ≫ FormalSeriesCat.whiskerLeft X f :=
  comm_of_coeff _ _ _ _ fun i ↦ by
    simpa [coeff_whiskerLeft] using E.μ_naturality (𝟙 X) (coeff f i)

/-- The identity equivalence. -/
def refl (D : FormalDeformation C) : Equivalence D D where
  μ _ _ := Iso.refl _
  ε := Iso.refl _
  μ_coeff_zero _ _ := rfl
  ε_coeff_zero := rfl
  μ_naturality f g := by simp
  associativity X Y Z := by simp [FormalSeriesCat.whiskerRight_id, FormalSeriesCat.whiskerLeft_id]
  left_unitality X := by simp [FormalSeriesCat.whiskerRight_id]
  right_unitality X := by simp [FormalSeriesCat.whiskerLeft_id]

/-- The inverse of an equivalence. -/
def symm (E : Equivalence D₁ D₂) : Equivalence D₂ D₁ where
  μ X Y := (E.μ X Y).symm
  ε := E.ε.symm
  μ_coeff_zero X Y := coeff_zero_inv _ (E.μ_coeff_zero X Y)
  ε_coeff_zero := coeff_zero_inv _ E.ε_coeff_zero
  μ_naturality f g := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, E.μ_naturality,
      Iso.inv_hom_id_assoc]
  associativity X Y Z := by
    have c₁ : FormalSeriesCat.whiskerRight (E.μ X Y).inv Z ≫ (E.μ (X ⊗ Y) Z).inv =
        (E.μ (X ⊗ Y) Z).inv ≫ FormalSeriesCat.whiskerRight (E.μ X Y).inv Z := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← E.μ_comm_whiskerRight, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have c₂ : FormalSeriesCat.whiskerLeft X (E.μ Y Z).inv ≫ (E.μ X (Y ⊗ Z)).inv =
        (E.μ X (Y ⊗ Z)).inv ≫ FormalSeriesCat.whiskerLeft X (E.μ Y Z).inv := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← E.μ_comm_whiskerLeft, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    simp only [Iso.symm_hom]
    rw [← Category.assoc, c₁, c₂, Category.assoc, Iso.inv_comp_eq]
    refine (Iso.inv_comp_eq (FormalSeriesCat.whiskerRightIso (E.μ X Y) Z)).mpr ?_
    simp only [FormalSeriesCat.whiskerRightIso]
    have h := congrArg (fun φ ↦ φ ≫ (E.μ X (Y ⊗ Z)).inv ≫
      FormalSeriesCat.whiskerLeft X (E.μ Y Z).inv) (E.associativity X Y Z)
    simp only [Category.assoc, Iso.hom_inv_id_assoc,
      FormalSeriesCat.whiskerLeft_comp_whiskerLeft, Iso.hom_inv_id,
      FormalSeriesCat.whiskerLeft_id, Category.comp_id] at h
    exact h.symm.trans (by simp only)
  left_unitality X := by
    have h := E.μ_comm_whiskerRight E.ε.inv X
    rw [E.left_unitality, Iso.symm_hom, Iso.symm_hom, ← Category.assoc (E.μ _ _).inv]
    rw [show (E.μ (𝟙_ C) X).inv ≫ FormalSeriesCat.whiskerRight E.ε.hom X =
      FormalSeriesCat.whiskerRight E.ε.hom X ≫ (E.μ (𝟙_ C) X).inv from by
        rw [Iso.eq_comp_inv, Category.assoc, E.μ_comm_whiskerRight, Iso.inv_hom_id_assoc]]
    simp [← Category.assoc, whiskerRight_comp_whiskerRight, FormalSeriesCat.whiskerRight_id]
  right_unitality X := by
    rw [E.right_unitality, Iso.symm_hom, Iso.symm_hom, ← Category.assoc (E.μ _ _).inv]
    rw [show (E.μ X (𝟙_ C)).inv ≫ FormalSeriesCat.whiskerLeft X E.ε.hom =
      FormalSeriesCat.whiskerLeft X E.ε.hom ≫ (E.μ X (𝟙_ C)).inv from by
        rw [Iso.eq_comp_inv, Category.assoc, E.μ_comm_whiskerLeft, Iso.inv_hom_id_assoc]]
    simp [← Category.assoc, whiskerLeft_comp_whiskerLeft, FormalSeriesCat.whiskerLeft_id]

/-- The composite of two equivalences. -/
def trans (E : Equivalence D₁ D₂) (E' : Equivalence D₂ D₃) : Equivalence D₁ D₃ where
  μ X Y := E'.μ X Y ≪≫ E.μ X Y
  ε := E'.ε ≪≫ E.ε
  μ_coeff_zero X Y := by
    simp [coeff_comp_zero, E.μ_coeff_zero, E'.μ_coeff_zero]
  ε_coeff_zero := by simp [coeff_comp_zero, E.ε_coeff_zero, E'.ε_coeff_zero]
  μ_naturality f g := by
    simp only [Iso.trans_hom, Category.assoc]
    rw [← E.μ_naturality f g, ← Category.assoc, E'.μ_naturality, Category.assoc]
  associativity X Y Z := by
    simp only [Iso.trans_hom, ← whiskerRight_comp_whiskerRight, ← whiskerLeft_comp_whiskerLeft,
      Category.assoc]
    rw [← Category.assoc (FormalSeriesCat.whiskerRight (E.μ X Y).hom Z),
      E'.μ_comm_whiskerRight, Category.assoc, E.associativity]
    rw [← Category.assoc (FormalSeriesCat.whiskerLeft X (E.μ Y Z).hom), E'.μ_comm_whiskerLeft]
    simp only [← Category.assoc]
    congr 2
    simpa only [Category.assoc] using E'.associativity X Y Z
  left_unitality X := by
    rw [E'.left_unitality, E.left_unitality]
    simp only [Iso.trans_hom, ← whiskerRight_comp_whiskerRight, Category.assoc]
    rw [← Category.assoc (E'.μ _ _).hom, ← E'.μ_comm_whiskerRight, Category.assoc]
  right_unitality X := by
    rw [E'.right_unitality, E.right_unitality]
    simp only [Iso.trans_hom, ← whiskerLeft_comp_whiskerLeft, Category.assoc]
    rw [← Category.assoc (E'.μ _ _).hom, ← E'.μ_comm_whiskerLeft, Category.assoc]

end Equivalence

theorem isEquivalent_equivalence :
    _root_.Equivalence (IsEquivalent (C := C)) :=
  ⟨fun D ↦ ⟨.refl D⟩, fun ⟨E⟩ ↦ ⟨E.symm⟩, fun ⟨E⟩ ⟨E'⟩ ↦ ⟨E.trans E'⟩⟩

end FormalDeformation

end Canon
