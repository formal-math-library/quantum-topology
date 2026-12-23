/-
Calculus in the formal extension of a preadditive (monoidal) category.
-/
import Canon.TensorCat.FormalExt

/-!
# Lemmas on the formal extension of a category

Coefficient formulas for composites in `TensorCat.FormalExt C`, functoriality of the
coefficientwise whiskerings, and the extension of naturality from constant series to all
series.
-/

namespace TensorCat

namespace FormalExt

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The coefficients of a composite in the formal extension: the Cauchy product. -/
theorem comp_apply {X Y Z : FormalExt C} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (f ≫ g) n = ∑ p ∈ Finset.antidiagonal n, f p.1 ≫ g p.2 := rfl

/-- The coefficients of an identity of the formal extension. -/
theorem id_apply (X : FormalExt C) (n : ℕ) :
    (𝟙 X : X ⟶ X) n = if n = 0 then 𝟙 X.as else 0 := rfl

/-- The constant coefficient of an identity of the formal extension. -/
theorem id_apply_zero (X : FormalExt C) : (𝟙 X : X ⟶ X) 0 = 𝟙 X.as := rfl

/-- The coefficients of a constant series. -/
theorem const_apply {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    const f n = if n = 0 then f else 0 := rfl

/-- The constant coefficient of a constant series. -/
theorem const_apply_zero {X Y : C} (f : X ⟶ Y) : const f 0 = f := rfl

/-- The constant series of an identity is the identity of the formal extension. -/
theorem const_id (X : C) : const (𝟙 X) = 𝟙 (of X) := rfl

/-- Two morphisms of the formal extension with the same coefficients are equal. -/
theorem hom_ext {X Y : FormalExt C} {f g : X ⟶ Y} (h : ∀ n, f n = g n) : f = g := funext h

/-- The constant coefficient of a composite is the composite of the constant coefficients. -/
theorem comp_apply_zero {X Y Z : FormalExt C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g) 0 = f 0 ≫ g 0 := by
  rw [comp_apply]
  simp

/-- The linear coefficient of a composite. -/
theorem comp_apply_one {X Y Z : FormalExt C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g) 1 = f 0 ≫ g 1 + f 1 ≫ g 0 := by
  rw [comp_apply]
  have : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  rw [this, Finset.sum_pair (by decide)]

/-- Composition with a constant series on the left acts coefficientwise. -/
theorem const_comp_apply {X Y : C} {Z : FormalExt C} (f : X ⟶ Y) (g : of Y ⟶ Z) (n : ℕ) :
    (const f ≫ g) n = f ≫ g n :=
  Cauchy.const_comp f g n

/-- Composition with a constant series on the right acts coefficientwise. -/
theorem comp_const_apply {X : FormalExt C} {Y Z : C} (f : X ⟶ of Y) (g : Y ⟶ Z) (n : ℕ) :
    (f ≫ const g) n = f n ≫ g :=
  Cauchy.comp_const f g n

/-- The constant coefficient of the inverse of an isomorphism of the formal extension is the
inverse of its constant coefficient. -/
theorem iso_hom_inv_zero {X Y : FormalExt C} (e : X ≅ Y) : e.hom 0 ≫ e.inv 0 = 𝟙 X.as := by
  rw [← comp_apply_zero, e.hom_inv_id]
  rfl

/-- The constant coefficient of the inverse of an isomorphism of the formal extension is the
inverse of its constant coefficient. -/
theorem iso_inv_hom_zero {X Y : FormalExt C} (e : X ≅ Y) : e.inv 0 ≫ e.hom 0 = 𝟙 Y.as := by
  rw [← comp_apply_zero, e.inv_hom_id]
  rfl

/-- The constant coefficients of an isomorphism of the formal extension form an isomorphism
of `C`. -/
def isoZero {X Y : FormalExt C} (e : X ≅ Y) : X.as ≅ Y.as where
  hom := e.hom 0
  inv := e.inv 0
  hom_inv_id := iso_hom_inv_zero e
  inv_hom_id := iso_inv_hom_zero e

/-- If the constant coefficient of an isomorphism is an identity, so is that of its inverse. -/
theorem iso_inv_zero_of_hom_zero {X : C} (e : of X ≅ of X) (h : e.hom 0 = 𝟙 X) :
    e.inv 0 = 𝟙 X := by
  have := iso_hom_inv_zero e
  rw [h] at this
  simpa using this

/-- A family of morphisms commuting with two series against every constant series commutes
with them as a series: naturality extends from constant series to all series. -/
theorem series_naturality {A A' B B' : C} (s : of A ⟶ of A') (t : of B ⟶ of B')
    (f : of A ⟶ of B) (f' : of A' ⟶ of B')
    (h : ∀ i, const (f i) ≫ t = s ≫ const (f' i)) : f ≫ t = s ≫ f' := by
  apply hom_ext
  intro n
  rw [comp_apply, comp_apply, ← Finset.Nat.sum_antidiagonal_swap]
  apply Finset.sum_congr rfl
  intro p _
  have := congrFun (h p.2) p.1
  rw [const_comp_apply, comp_const_apply] at this
  exact this

/-- A sum over an antidiagonal of the coefficients `a, -a, 0, 0, …` in the second index. -/
theorem sum_antidiagonal_snd_sub {M : Type*} [AddCommGroup M] (a : M) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, (if p.2 = 0 then a else if p.2 = 1 then -a else 0) =
      if n = 0 then a else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_eq_add_of_mem (m + 1, 0) (m, 1) (by simp) (by simp) (by simp)]
    · simp
    · rintro ⟨i, j⟩ hc ⟨h1, h2⟩
      rw [Finset.mem_antidiagonal] at hc
      have hj0 : j ≠ 0 := fun h => h1 (by simp only [Prod.mk.injEq]; omega)
      have hj1 : j ≠ 1 := fun h => h2 (by simp only [Prod.mk.injEq]; omega)
      simp [hj0, hj1]

/-- A sum over an antidiagonal of the coefficients `a, -a, 0, 0, …` in the first index. -/
theorem sum_antidiagonal_fst_sub {M : Type*} [AddCommGroup M] (a : M) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, (if p.1 = 0 then a else if p.1 = 1 then -a else 0) =
      if n = 0 then a else 0 := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact sum_antidiagonal_snd_sub a n

/-- The series with all coefficients equal to an isomorphism `e` of `C` (the geometric series
`e / (1 - x)`) is an isomorphism of the formal extension, with inverse `e⁻¹ - e⁻¹ x`. -/
def sequenceIso {X Y : C} (e : X ≅ Y) : of X ≅ of Y where
  hom := fun _ => e.hom
  inv := fun n => if n = 0 then e.inv else if n = 1 then -e.inv else 0
  hom_inv_id := by
    apply hom_ext
    intro n
    rw [comp_apply, id_apply]
    have h : ∀ p ∈ Finset.antidiagonal n,
        e.hom ≫ (if p.2 = 0 then e.inv else if p.2 = 1 then -e.inv else 0) =
          if p.2 = 0 then 𝟙 X else if p.2 = 1 then -𝟙 X else 0 := by
      intro p _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h]
    exact sum_antidiagonal_snd_sub (𝟙 X) n
  inv_hom_id := by
    apply hom_ext
    intro n
    rw [comp_apply, id_apply]
    have h : ∀ p ∈ Finset.antidiagonal n,
        (if p.1 = 0 then e.inv else if p.1 = 1 then -e.inv else 0) ≫ e.hom =
          if p.1 = 0 then 𝟙 Y else if p.1 = 1 then -𝟙 Y else 0 := by
      intro p _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h]
    exact sum_antidiagonal_fst_sub (𝟙 Y) n

/-- All coefficients of the geometric series of `e` are `e`. -/
theorem sequenceIso_hom_apply {X Y : C} (e : X ≅ Y) (n : ℕ) : (sequenceIso e).hom n = e.hom :=
  rfl

/-- Geometric series are natural against constant series. -/
theorem sequenceIso_naturality {X X' Y Y' : C} (e : X ≅ Y) (e' : X' ≅ Y') (f : X ⟶ X')
    (g : Y ⟶ Y') (h : f ≫ e'.hom = e.hom ≫ g) :
    const f ≫ (sequenceIso e').hom = (sequenceIso e).hom ≫ const g := by
  apply hom_ext
  intro n
  rw [const_comp_apply, comp_const_apply]
  exact h

section Monoidal

variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- Left whiskering in the formal extension preserves identities. -/
theorem whiskerLeft_id (X Y : C) : whiskerLeft X (𝟙 (of Y)) = 𝟙 (of (X ⊗ Y)) := by
  apply hom_ext
  intro n
  by_cases h : n = 0 <;> simp [whiskerLeft, id_apply, h]

/-- Right whiskering in the formal extension preserves identities. -/
theorem whiskerRight_id (X Y : C) : whiskerRight (𝟙 (of X)) Y = 𝟙 (of (X ⊗ Y)) := by
  apply hom_ext
  intro n
  by_cases h : n = 0 <;> simp [whiskerRight, id_apply, h]

/-- Left whiskering in the formal extension preserves composition. -/
theorem whiskerLeft_comp (W : C) {X Y Z : C} (f : of X ⟶ of Y) (g : of Y ⟶ of Z) :
    whiskerLeft W (f ≫ g) = whiskerLeft W f ≫ whiskerLeft W g := by
  apply hom_ext
  intro n
  simp [whiskerLeft, comp_apply, CategoryTheory.whiskerLeft_sum]

/-- Right whiskering in the formal extension preserves composition. -/
theorem whiskerRight_comp {X Y Z : C} (f : of X ⟶ of Y) (g : of Y ⟶ of Z) (W : C) :
    whiskerRight (f ≫ g) W = whiskerRight f W ≫ whiskerRight g W := by
  apply hom_ext
  intro n
  simp [whiskerRight, comp_apply, CategoryTheory.sum_whiskerRight]

/-- Left whiskering of an isomorphism of the formal extension. -/
def whiskerLeftIso (W : C) {X Y : C} (e : of X ≅ of Y) : of (W ⊗ X) ≅ of (W ⊗ Y) where
  hom := whiskerLeft W e.hom
  inv := whiskerLeft W e.inv
  hom_inv_id := by rw [← whiskerLeft_comp, e.hom_inv_id, whiskerLeft_id]
  inv_hom_id := by rw [← whiskerLeft_comp, e.inv_hom_id, whiskerLeft_id]

/-- Right whiskering of an isomorphism of the formal extension. -/
def whiskerRightIso {X Y : C} (e : of X ≅ of Y) (W : C) : of (X ⊗ W) ≅ of (Y ⊗ W) where
  hom := whiskerRight e.hom W
  inv := whiskerRight e.inv W
  hom_inv_id := by rw [← whiskerRight_comp, e.hom_inv_id, whiskerRight_id]
  inv_hom_id := by rw [← whiskerRight_comp, e.inv_hom_id, whiskerRight_id]

omit [MonoidalPreadditive C] in
/-- The interchange law for the coefficientwise whiskerings of two series. -/
theorem whisker_exchange {W X Y Z : C} (f : of W ⟶ of X) (g : of Y ⟶ of Z) :
    whiskerLeft W g ≫ whiskerRight f Z = whiskerRight f Y ≫ whiskerLeft X g := by
  apply hom_ext
  intro n
  rw [comp_apply, comp_apply, ← Finset.Nat.sum_antidiagonal_swap]
  apply Finset.sum_congr rfl
  intro p _
  exact MonoidalCategory.whisker_exchange (f p.1) (g p.2)

/-- The tensor product of series, `f ▷ X₂ ≫ Y₁ ◁ g`, is compatible with composition. -/
theorem tensor_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C} (f₁ : of X₁ ⟶ of Y₁) (f₂ : of X₂ ⟶ of Y₂)
    (g₁ : of Y₁ ⟶ of Z₁) (g₂ : of Y₂ ⟶ of Z₂) :
    (whiskerRight f₁ X₂ ≫ whiskerLeft Y₁ f₂) ≫ (whiskerRight g₁ Y₂ ≫ whiskerLeft Z₁ g₂) =
      whiskerRight (f₁ ≫ g₁) X₂ ≫ whiskerLeft Z₁ (f₂ ≫ g₂) := by
  rw [whiskerRight_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
    ← Category.assoc (whiskerLeft Y₁ f₂), whisker_exchange g₁ f₂, Category.assoc]

/-- A family of morphisms `a X Y Z` of the formal extension that is natural against constant
series of tensor products is natural against tensor products of arbitrary series. -/
theorem assoc_naturality_series
    (a : ∀ X Y Z : C, of ((X ⊗ Y) ⊗ Z) ⟶ of (X ⊗ (Y ⊗ Z)))
    (hnat : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃),
      const (MonoidalCategoryStruct.tensorHom (MonoidalCategoryStruct.tensorHom f₁ f₂) f₃) ≫
          a Y₁ Y₂ Y₃ =
        a X₁ X₂ X₃ ≫
          const (MonoidalCategoryStruct.tensorHom f₁ (MonoidalCategoryStruct.tensorHom f₂ f₃)))
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : of X₁ ⟶ of Y₁) (f₂ : of X₂ ⟶ of Y₂) (f₃ : of X₃ ⟶ of Y₃) :
    (whiskerRight (whiskerRight f₁ X₂ ≫ whiskerLeft Y₁ f₂) X₃ ≫ whiskerLeft (Y₁ ⊗ Y₂) f₃) ≫
        a Y₁ Y₂ Y₃ =
      a X₁ X₂ X₃ ≫
        (whiskerRight f₁ (X₂ ⊗ X₃) ≫ whiskerLeft Y₁ (whiskerRight f₂ X₃ ≫ whiskerLeft Y₂ f₃)) := by
  have n1 : ∀ {X X' : C} (f : of X ⟶ of X') (Y Z : C),
      whiskerRight (whiskerRight f Y) Z ≫ a X' Y Z = a X Y Z ≫ whiskerRight f (Y ⊗ Z) := by
    intro X X' f Y Z
    apply series_naturality
    intro i
    have := hnat (f i) (𝟙 Y) (𝟙 Z)
    simpa [whiskerRight] using this
  have n2 : ∀ (X : C) {Y Y' : C} (f : of Y ⟶ of Y') (Z : C),
      whiskerRight (whiskerLeft X f) Z ≫ a X Y' Z = a X Y Z ≫ whiskerLeft X (whiskerRight f Z) := by
    intro X Y Y' f Z
    apply series_naturality
    intro i
    have := hnat (𝟙 X) (f i) (𝟙 Z)
    simpa [whiskerRight, whiskerLeft] using this
  have n3 : ∀ (X Y : C) {Z Z' : C} (f : of Z ⟶ of Z'),
      whiskerLeft (X ⊗ Y) f ≫ a X Y Z' = a X Y Z ≫ whiskerLeft X (whiskerLeft Y f) := by
    intro X Y Z Z' f
    apply series_naturality
    intro i
    have := hnat (𝟙 X) (𝟙 Y) (f i)
    simpa [whiskerLeft] using this
  rw [whiskerRight_comp, whiskerLeft_comp]
  calc ((whiskerRight (whiskerRight f₁ X₂) X₃ ≫ whiskerRight (whiskerLeft Y₁ f₂) X₃) ≫
          whiskerLeft (Y₁ ⊗ Y₂) f₃) ≫ a Y₁ Y₂ Y₃
      = whiskerRight (whiskerRight f₁ X₂) X₃ ≫ whiskerRight (whiskerLeft Y₁ f₂) X₃ ≫
          whiskerLeft (Y₁ ⊗ Y₂) f₃ ≫ a Y₁ Y₂ Y₃ := by simp only [Category.assoc]
    _ = whiskerRight (whiskerRight f₁ X₂) X₃ ≫ (whiskerRight (whiskerLeft Y₁ f₂) X₃ ≫
          a Y₁ Y₂ X₃) ≫ whiskerLeft Y₁ (whiskerLeft Y₂ f₃) := by
        rw [n3]
        simp only [Category.assoc]
    _ = (whiskerRight (whiskerRight f₁ X₂) X₃ ≫ a Y₁ X₂ X₃) ≫
          whiskerLeft Y₁ (whiskerRight f₂ X₃) ≫ whiskerLeft Y₁ (whiskerLeft Y₂ f₃) := by
        rw [n2]
        simp only [Category.assoc]
    _ = a X₁ X₂ X₃ ≫ whiskerRight f₁ (X₂ ⊗ X₃) ≫ whiskerLeft Y₁ (whiskerRight f₂ X₃) ≫
          whiskerLeft Y₁ (whiskerLeft Y₂ f₃) := by
        rw [n1]
        simp only [Category.assoc]

end Monoidal

section Gauge

variable [MonoidalCategory C]

/-- A family `μ X Y` that commutes with constant series `f ⊗ g` commutes with right
whiskerings of arbitrary series. -/
theorem natural_whiskerRight (μ : ∀ X Y : C, of (X ⊗ Y) ⟶ of (X ⊗ Y))
    (hnat : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      const (MonoidalCategoryStruct.tensorHom f g) ≫ μ Y₁ Y₂ =
        μ X₁ X₂ ≫ const (MonoidalCategoryStruct.tensorHom f g))
    {X Y : C} (f : of X ⟶ of Y) (Z : C) :
    whiskerRight f Z ≫ μ Y Z = μ X Z ≫ whiskerRight f Z := by
  apply series_naturality
  intro i
  have := hnat (f i) (𝟙 Z)
  simpa [whiskerRight] using this

/-- A family `μ X Y` that commutes with constant series `f ⊗ g` commutes with left
whiskerings of arbitrary series. -/
theorem natural_whiskerLeft (μ : ∀ X Y : C, of (X ⊗ Y) ⟶ of (X ⊗ Y))
    (hnat : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      const (MonoidalCategoryStruct.tensorHom f g) ≫ μ Y₁ Y₂ =
        μ X₁ X₂ ≫ const (MonoidalCategoryStruct.tensorHom f g))
    (X : C) {Y Z : C} (f : of Y ⟶ of Z) :
    whiskerLeft X f ≫ μ X Z = μ X Y ≫ whiskerLeft X f := by
  apply series_naturality
  intro i
  have := hnat (𝟙 X) (f i)
  simpa [whiskerLeft] using this

end Gauge

end FormalExt

end TensorCat
