import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The first two factors of a product

In a braided category the first two factors of `X ⊗ Y ⊗ T` change places, and a monoidal functor
`Ψ` joins the first two factors of `Ψ K ⊗ Ψ A ⊗ T`.  We collect the relations between these maps,
and between them and maps that cut a factor in two.

## Main definitions

* `SatakeTheory.MainEquivalence.swapFirst`: the first two factors change places.
* `SatakeTheory.MainEquivalence.mulFirst`: the first two factors are joined.

## Main results

* `SatakeTheory.MainEquivalence.swapFirst_tensor_left`,
  `SatakeTheory.MainEquivalence.swapFirst_tensor_right`: the hexagons.
* `SatakeTheory.MainEquivalence.mulFirst_mulFirst`: the pentagon.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {𝒟 𝒞 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒞] [MonoidalCategory 𝒞]

/-- Squares with a common factor compose. -/
theorem whiskerLeft_comp_square {X A B D A' B' D' : 𝒞} {f : A ⟶ B} {g : B ⟶ D} {a : X ⊗ A ⟶ A'}
    {b : X ⊗ B ⟶ B'} {d : X ⊗ D ⟶ D'} {f' : A' ⟶ B'} {g' : B' ⟶ D'} (h : X ◁ f ≫ b = a ≫ f')
    (h' : X ◁ g ≫ d = b ≫ g') : X ◁ (f ≫ g) ≫ d = a ≫ f' ≫ g' := by
  rw [whiskerLeft_comp, Category.assoc, h', reassoc_of% h]

section Braided

variable [BraidedCategory 𝒞]

/-- **The first two factors change places.** -/
def swapFirst (X Y T : 𝒞) : X ⊗ Y ⊗ T ⟶ Y ⊗ X ⊗ T :=
  (α_ X Y T).inv ≫ (β_ X Y).hom ▷ T ≫ (α_ Y X T).hom

/-- The exchange before a third factor, in terms of the braiding. -/
@[reassoc]
theorem braiding_whiskerRight_associator (X Y T : 𝒞) :
    (β_ X Y).hom ▷ T ≫ (α_ Y X T).hom = (α_ X Y T).hom ≫ swapFirst X Y T := by
  rw [swapFirst, Iso.hom_inv_id_assoc]

/-- The exchange is natural in the first factor. -/
@[reassoc]
theorem whiskerRight_swapFirst {X X' : 𝒞} (f : X ⟶ X') (Y T : 𝒞) :
    f ▷ (Y ⊗ T) ≫ swapFirst X' Y T = swapFirst X Y T ≫ Y ◁ f ▷ T := by
  rw [swapFirst, swapFirst, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc, associator_naturality_middle,
    Category.assoc, Category.assoc]

/-- The exchange is natural in the second factor. -/
@[reassoc]
theorem whiskerLeft_whiskerRight_swapFirst (X : 𝒞) {Y Y' : 𝒞} (g : Y ⟶ Y') (T : 𝒞) :
    X ◁ g ▷ T ≫ swapFirst X Y' T = swapFirst X Y T ≫ g ▷ (X ⊗ T) := by
  rw [swapFirst, swapFirst, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc, associator_naturality_left,
    Category.assoc, Category.assoc]

/-- The exchange is natural in the third factor. -/
theorem whiskerLeft_whiskerLeft_swapFirst (X Y : 𝒞) {T T' : 𝒞} (h : T ⟶ T') :
    X ◁ Y ◁ h ≫ swapFirst X Y T' = swapFirst X Y T ≫ Y ◁ X ◁ h := by
  rw [swapFirst, swapFirst, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right, Category.assoc, Category.assoc]

/-- The exchange is natural in the last two factors. -/
theorem whiskerLeft_tensorHom_swapFirst (X : 𝒞) {Y Y' T T' : 𝒞} (f : Y ⟶ Y') (t : T ⟶ T') :
    X ◁ (f ⊗ₘ t) ≫ swapFirst X Y' T' = swapFirst X Y T ≫ (f ⊗ₘ X ◁ t) := by
  rw [tensorHom_def, tensorHom_def, whiskerLeft_comp, Category.assoc,
    whiskerLeft_whiskerLeft_swapFirst, whiskerLeft_whiskerRight_swapFirst_assoc]

/-- **The hexagon**, for a second factor that is a product. -/
@[reassoc]
theorem swapFirst_tensor_right (X P I T : 𝒞) :
    swapFirst X (P ⊗ I) T ≫ (α_ P I (X ⊗ T)).hom =
      X ◁ (α_ P I T).hom ≫ swapFirst X P (I ⊗ T) ≫ P ◁ swapFirst X I T := by
  simp [swapFirst, BraidedCategory.braiding_tensor_right_hom]

/-- **The hexagon**, for a first factor that is a product. -/
theorem swapFirst_tensor_left (X Y P T : 𝒞) :
    swapFirst (X ⊗ Y) P T ≫ P ◁ (α_ X Y T).hom =
      (α_ X Y (P ⊗ T)).hom ≫ X ◁ swapFirst Y P T ≫ swapFirst X P (Y ⊗ T) := by
  simp [swapFirst, BraidedCategory.braiding_tensor_left_hom]

/-- A first factor is cut in two, and its parts change places with the second factor. -/
theorem cut_comp_swapFirst {A X Y : 𝒞} (d : A ⟶ X ⊗ Y) (P T : 𝒞) :
    d ▷ (P ⊗ T) ≫ (α_ _ _ _).hom ≫ X ◁ swapFirst Y P T ≫ swapFirst X P (Y ⊗ T) =
      swapFirst A P T ≫ P ◁ (d ▷ T ≫ (α_ _ _ _).hom) := by
  rw [← swapFirst_tensor_left, whiskerRight_swapFirst_assoc, whiskerLeft_comp]

/-- Two factors change places before or after they change places with a third one. -/
theorem braiding_comp_swapFirst (X Y P T : 𝒞) :
    (β_ X Y).hom ▷ (P ⊗ T) ≫ (α_ _ _ _).hom ≫ Y ◁ swapFirst X P T ≫ swapFirst Y P (X ⊗ T) =
      ((α_ _ _ _).hom ≫ X ◁ swapFirst Y P T ≫ swapFirst X P (Y ⊗ T)) ≫ P ◁ swapFirst X Y T := by
  rw [cut_comp_swapFirst, braiding_whiskerRight_associator, whiskerLeft_comp,
    ← swapFirst_tensor_left, Category.assoc]

end Braided

section Symmetric

variable [SymmetricCategory 𝒞]

/-- In a symmetric category the exchange is its own inverse. -/
@[reassoc (attr := simp)]
theorem swapFirst_swapFirst (X Y T : 𝒞) : swapFirst X Y T ≫ swapFirst Y X T = 𝟙 _ := by
  simp [swapFirst, ← comp_whiskerRight_assoc]

/-- A second factor is cut in two before or after it changes places with the first one. -/
theorem whiskerLeft_cut_comp_swapFirst (X : 𝒞) {A P I : 𝒞} (d : A ⟶ P ⊗ I) (T : 𝒞) :
    X ◁ (d ▷ T ≫ (α_ _ _ _).hom) ≫ swapFirst X P (I ⊗ T) =
      swapFirst X A T ≫ (d ▷ (X ⊗ T) ≫ (α_ _ _ _).hom) ≫ P ◁ swapFirst I X T := by
  rw [whiskerLeft_comp, Category.assoc, Category.assoc, ← whiskerLeft_whiskerRight_swapFirst_assoc,
    swapFirst_tensor_right_assoc, ← whiskerLeft_comp, swapFirst_swapFirst, whiskerLeft_id,
    Category.comp_id]

/-- A third factor is cut in two before or after the first one moves over it. -/
theorem whiskerLeft_whiskerLeft_cut_comp_swapFirst (X P : 𝒞) {A I J : 𝒞} (d : A ⟶ I ⊗ J) (T : 𝒞) :
    X ◁ P ◁ (d ▷ T ≫ (α_ _ _ _).hom) ≫ swapFirst X P (I ⊗ J ⊗ T) =
      swapFirst X P (A ⊗ T) ≫ P ◁ swapFirst X A T ≫ P ◁ (d ▷ (X ⊗ T) ≫ (α_ _ _ _).hom) ≫
        P ◁ I ◁ swapFirst J X T ≫ P ◁ swapFirst I X (J ⊗ T) := by
  have h := congrArg (· ≫ swapFirst I X (J ⊗ T)) (whiskerLeft_cut_comp_swapFirst X d T)
  simp only [Category.assoc, swapFirst_swapFirst, Category.comp_id] at h
  rw [whiskerLeft_whiskerLeft_swapFirst, h]
  simp only [whiskerLeft_comp, Category.assoc]

end Symmetric

section Monoidal

variable (Ψ : 𝒟 ⥤ 𝒞) [Ψ.Monoidal]

/-- **The first two factors are joined.** -/
def mulFirst (K A : 𝒟) (T : 𝒞) : Ψ.obj K ⊗ Ψ.obj A ⊗ T ⟶ Ψ.obj (K ⊗ A) ⊗ T :=
  (α_ _ _ _).inv ≫ μ Ψ K A ▷ T

/-- The join is natural in the first factor. -/
theorem whiskerRight_mulFirst {K K' : 𝒟} (f : K ⟶ K') (A : 𝒟) (T : 𝒞) :
    Ψ.map f ▷ (Ψ.obj A ⊗ T) ≫ mulFirst Ψ K' A T = mulFirst Ψ K A T ≫ Ψ.map (f ▷ A) ▷ T := by
  rw [mulFirst, mulFirst, associator_inv_naturality_left_assoc, ← comp_whiskerRight,
    μ_natural_left, comp_whiskerRight, Category.assoc]

/-- The join is natural in the last two factors. -/
theorem whiskerLeft_tensorHom_mulFirst (K : 𝒟) {A A' : 𝒟} (f : A ⟶ A') {T T' : 𝒞} (t : T ⟶ T') :
    Ψ.obj K ◁ (Ψ.map f ⊗ₘ t) ≫ mulFirst Ψ K A' T' =
      mulFirst Ψ K A T ≫ (Ψ.map (K ◁ f) ⊗ₘ t) := by
  rw [mulFirst, mulFirst, ← id_tensorHom, associator_inv_naturality_assoc, id_tensorHom,
    ← tensorHom_id, tensorHom_comp_tensorHom, μ_natural_right, Category.comp_id, Category.assoc,
    ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]

/-- The join is natural in the third factor. -/
theorem whiskerLeft_whiskerLeft_mulFirst (K A : 𝒟) {T T' : 𝒞} (t : T ⟶ T') :
    Ψ.obj K ◁ Ψ.obj A ◁ t ≫ mulFirst Ψ K A T' = mulFirst Ψ K A T ≫ Ψ.obj (K ⊗ A) ◁ t := by
  rw [mulFirst, mulFirst, associator_inv_naturality_right_assoc, whisker_exchange, Category.assoc]

/-- **The pentagon** for the joins. -/
theorem mulFirst_mulFirst (K K' A : 𝒟) (T : 𝒞) :
    (α_ _ _ _).hom ≫ Ψ.obj K ◁ mulFirst Ψ K' A T ≫ mulFirst Ψ K (K' ⊗ A) T =
      μ Ψ K K' ▷ (Ψ.obj A ⊗ T) ≫ mulFirst Ψ (K ⊗ K') A T ≫ Ψ.map (α_ K K' A).hom ▷ T := by
  simp only [mulFirst, whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, whiskerLeft_μ_comp_μ,
    associator_inv_naturality_left_assoc]
  simp only [comp_whiskerRight]
  rw [pentagon_inv_assoc, Iso.hom_inv_id_assoc]

/-- The join with the unit. -/
theorem unit_mulFirst (A : 𝒟) (T : 𝒞) :
    ε Ψ ▷ (Ψ.obj A ⊗ T) ≫ mulFirst Ψ (𝟙_ 𝒟) A T = (λ_ _).hom ≫ Ψ.map (λ_ A).inv ▷ T := by
  rw [mulFirst, associator_inv_naturality_left_assoc, ← comp_whiskerRight, ← left_unitality_inv,
    leftUnitor_tensor_hom, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id_assoc]

/-- A second factor is cut in two before or after it is joined to the first one. -/
theorem whiskerLeft_cut_comp_mulFirst (K A E : 𝒟) {I : 𝒞} (i : Ψ.obj E ⟶ I) (T : 𝒞) :
    Ψ.obj K ◁ ((δ Ψ A E ≫ Ψ.obj A ◁ i) ▷ T ≫ (α_ _ _ _).hom) ≫ mulFirst Ψ K A (I ⊗ T) =
      mulFirst Ψ K (A ⊗ E) T ≫ Ψ.map (α_ K A E).inv ▷ T ≫
        (δ Ψ (K ⊗ A) E ≫ Ψ.obj (K ⊗ A) ◁ i) ▷ T ≫ (α_ _ _ _).hom := by
  have h : μ Ψ K (A ⊗ E) ≫ Ψ.map (α_ K A E).inv ≫ δ Ψ (K ⊗ A) E ≫ Ψ.obj (K ⊗ A) ◁ i =
      Ψ.obj K ◁ (δ Ψ A E ≫ Ψ.obj A ◁ i) ≫ (α_ _ _ _).inv ≫ μ Ψ K A ▷ I := by
    rw [← cancel_epi (Ψ.obj K ◁ μ Ψ A E), Functor.LaxMonoidal.associativity_inv_assoc]
    simp [← whisker_exchange]
  rw [mulFirst, mulFirst, Category.assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    Category.assoc, h]
  simp

end Monoidal

section SymmetricMonoidal

variable [BraidedCategory 𝒟] [SymmetricCategory 𝒞] (Ψ : 𝒟 ⥤ 𝒞) [Ψ.Braided]

/-- A first factor that maps to `I` moves over `Ψ A`, or is joined to it and cut off behind it. -/
theorem whiskerRight_comp_swapFirst (E A : 𝒟) {I : 𝒞} (i : Ψ.obj E ⟶ I) (T : 𝒞) :
    i ▷ (Ψ.obj A ⊗ T) ≫ swapFirst I (Ψ.obj A) T = mulFirst Ψ E A T ≫ Ψ.map (β_ E A).hom ▷ T ≫
      (δ Ψ A E ≫ Ψ.obj A ◁ i) ▷ T ≫ (α_ _ _ _).hom := by
  rw [whiskerRight_swapFirst]
  simp [mulFirst, swapFirst]

/-- A factor moves over two factors before or after they are joined. -/
theorem braiding_comp_mulFirst (K A : 𝒟) (X T : 𝒞) :
    (β_ (Ψ.obj K) X).hom ▷ (Ψ.obj A ⊗ T) ≫ (α_ _ _ _).hom ≫ X ◁ mulFirst Ψ K A T ≫
        swapFirst X (Ψ.obj (K ⊗ A)) T =
      (α_ _ _ _).hom ≫ Ψ.obj K ◁ swapFirst X (Ψ.obj A) T ≫ mulFirst Ψ K A (X ⊗ T) := by
  have h := swapFirst_tensor_right X (Ψ.obj K) (Ψ.obj A) T
  rw [← Iso.eq_comp_inv] at h
  rw [mulFirst, whiskerLeft_comp, Category.assoc, whiskerLeft_whiskerRight_swapFirst, h,
    braiding_whiskerRight_associator_assoc]
  simp [mulFirst, ← whiskerLeft_comp_assoc]

end SymmetricMonoidal

end SatakeTheory.MainEquivalence

end
