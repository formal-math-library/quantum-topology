import Canon.Lemmas.TensorCat.CanonicalAlgebra.Monoid

/-!
# Morphisms into the square of the coend `⨁ᵢ E (X'ᵢ, Xᵢ)`

In the setting of `Canon.Lemmas.TensorCat.CanonicalAlgebra.Monoid`, let `L = ⨁ᵢ E (X' i, X i)`.
A pair of morphisms `a : v₁ ⟶ Z' ⊗ W'` and `g : v₂ ⟶ Z ⊗ W` of `B`, where `Z'` and `W'` are right
duals of `Z` and `W`, gives a morphism

`kl₂ Z Z' W W' a g : E (v₁, v₂) ⟶ E (Z' ⊗ W', Z ⊗ W) ⟶ E (Z', Z) ⊗ E (W', W) ⟶ L ⊗ L`

of `P`.  These morphisms are computed in `B`:

* `kl₂_dinatural_left`, `kl₂_dinatural_right`: a morphism out of `Z`, or out of `W`, may be
  moved from `g` to `a` as its mate;
* `iota_tensorHom_kl₂`, `kl₂_tensorHom_iota`: multiplication by a canonical morphism on the
  left of the first factor, and on the right of the second one;
* `kl₂_comp_mul`: the product of the two factors.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal

universe w v₁ v₂ u₁ u₂ w'

namespace TensorCat

namespace CanonicalAlgebra

variable {k : Type w} [Semiring k]
  {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
  [MonoidalPreadditive B] [Linear k B] [MonoidalLinear k B]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] [Preadditive P] [MonoidalPreadditive P]
  [Linear k P]
  {E : B × B ⥤ P} [E.Monoidal]
  {ι : Type w'} [Fintype ι] {X : ι → B} (X' : ι → B) [∀ i, ExactPairing (X i) (X' i)]
  [HasBiproduct (summand E X X')]

variable (E) in
/-- The morphism `E (v₁, v₂) ⟶ L ⊗ L` of `P` given by morphisms `a : v₁ ⟶ Z' ⊗ W'` and
`g : v₂ ⟶ Z ⊗ W` of `B`, for objects `Z`, `W` with right duals `Z'`, `W'`: apply `E` to the
pair `(a, g)`, split `E (Z' ⊗ W', Z ⊗ W)` into `E (Z', Z) ⊗ E (W', W)` and map both factors to
the coend `L`. -/
noncomputable def kl₂ (h : CenterInduction.IsSplitSemisimple k X) {v₁ v₂ : B} (Z Z' W W' : B)
    [ExactPairing Z Z'] [ExactPairing W W'] (a : v₁ ⟶ Z' ⊗ W') (g : v₂ ⟶ Z ⊗ W) :
    E.obj (v₁, v₂) ⟶ coendObj E X X' ⊗ coendObj E X X' :=
  emap E a g ≫ δ E (Z', Z) (W', W) ≫ (iota E X' h Z Z' ⊗ₘ iota E X' h W W')

variable (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)

omit [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [MonoidalPreadditive P]
  [Linear k P] [Fintype ι] in
/-- A morphism in the image of `E` followed by a morphism `kl₂`. -/
theorem emap_comp_kl₂ {t₁ t₂ v₁ v₂ : B} (Z Z' W W' : B) [ExactPairing Z Z'] [ExactPairing W W']
    (a₀ : t₁ ⟶ v₁) (g₀ : t₂ ⟶ v₂) (a : v₁ ⟶ Z' ⊗ W') (g : v₂ ⟶ Z ⊗ W) :
    emap E a₀ g₀ ≫ kl₂ E X' h Z Z' W W' a g = kl₂ E X' h Z Z' W W' (a₀ ≫ a) (g₀ ≫ g) := by
  rw [kl₂, kl₂, emap_comp_assoc]

omit [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [MonoidalPreadditive P]
  [Fintype ι] in
include hE in
/-- `kl₂` is additive in its second morphism. -/
theorem kl₂_sum_right {v₁ v₂ : B} (Z Z' W W' : B) [ExactPairing Z Z'] [ExactPairing W W']
    {J : Type*} (s : Finset J) (a : v₁ ⟶ Z' ⊗ W') (g : J → (v₂ ⟶ Z ⊗ W)) :
    kl₂ E X' h Z Z' W W' a (∑ j ∈ s, g j) = ∑ j ∈ s, kl₂ E X' h Z Z' W W' a (g j) := by
  simp only [kl₂, emap_sum_right hE, Preadditive.sum_comp]

omit [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [MonoidalPreadditive P]
  [Fintype ι] in
include hE in
/-- `kl₂` is homogeneous in its second morphism. -/
theorem kl₂_smul_right {v₁ v₂ : B} (Z Z' W W' : B) [ExactPairing Z Z'] [ExactPairing W W']
    (c : k) (a : v₁ ⟶ Z' ⊗ W') (g : v₂ ⟶ Z ⊗ W) :
    kl₂ E X' h Z Z' W W' a (c • g) = c • kl₂ E X' h Z Z' W W' a g := by
  simp only [kl₂, emap_smul_right hE, Linear.smul_comp]

omit [BraidedCategory B] [MonoidalPreadditive P] [Fintype ι] in
include hE in
/-- **Dinaturality** of `kl₂` in its first object: a morphism `f : Z₁ ⟶ Z₂` applied to the
second component is its mate applied to the first one. -/
theorem kl₂_dinatural_left {v₁ v₂ : B} (Z₁ Z₁' Z₂ Z₂' W W' : B) [ExactPairing Z₁ Z₁']
    [ExactPairing Z₂ Z₂'] [ExactPairing W W'] (f : Z₁ ⟶ Z₂) (a : v₁ ⟶ Z₂' ⊗ W')
    (g : v₂ ⟶ Z₁ ⊗ W) :
    kl₂ E X' h Z₁ Z₁' W W' (a ≫ rightMate Z₁ Z₁' Z₂ Z₂' f ▷ W') g =
      kl₂ E X' h Z₂ Z₂' W W' a (g ≫ f ▷ W) := by
  have h1 : emap E (rightMate Z₁ Z₁' Z₂ Z₂' f ▷ W') (𝟙 Z₁ ▷ W) ≫ δ E (Z₁', Z₁) (W', W) =
      δ E (Z₂', Z₁) (W', W) ≫ emap E (rightMate Z₁ Z₁' Z₂ Z₂' f) (𝟙 Z₁) ▷ E.obj (W', W) :=
    (δ_natural_left E (Prod.mkHom (rightMate Z₁ Z₁' Z₂ Z₂' f) (𝟙 Z₁)) (W', W)).symm
  have h2 : δ E (Z₂', Z₁) (W', W) ≫ emap E (𝟙 Z₂') f ▷ E.obj (W', W) =
      emap E (𝟙 Z₂' ▷ W') (f ▷ W) ≫ δ E (Z₂', Z₂) (W', W) :=
    δ_natural_left E (Prod.mkHom (𝟙 Z₂') f) (W', W)
  have h3 : emap E (a ≫ rightMate Z₁ Z₁' Z₂ Z₂' f ▷ W') g =
      emap E a g ≫ emap E (rightMate Z₁ Z₁' Z₂ Z₂' f ▷ W') (𝟙 Z₁ ▷ W) := by
    rw [emap_comp, id_whiskerRight, Category.comp_id]
  have h4 : emap E a (g ≫ f ▷ W) = emap E a g ≫ emap E (𝟙 Z₂' ▷ W') (f ▷ W) := by
    rw [emap_comp, id_whiskerRight, Category.comp_id]
  rw [kl₂, kl₂, h3, h4, Category.assoc, Category.assoc, reassoc_of% h1,
    whiskerRight_comp_tensorHom, iota_dinatural X' hE h, ← whiskerRight_comp_tensorHom,
    reassoc_of% h2]

omit [BraidedCategory B] [MonoidalPreadditive P] [Fintype ι] in
include hE in
/-- **Dinaturality** of `kl₂` in its second object: a morphism `f : W₁ ⟶ W₂` applied to the
second component is its mate applied to the first one. -/
theorem kl₂_dinatural_right {v₁ v₂ : B} (Z Z' W₁ W₁' W₂ W₂' : B) [ExactPairing Z Z']
    [ExactPairing W₁ W₁'] [ExactPairing W₂ W₂'] (f : W₁ ⟶ W₂) (a : v₁ ⟶ Z' ⊗ W₂')
    (g : v₂ ⟶ Z ⊗ W₁) :
    kl₂ E X' h Z Z' W₁ W₁' (a ≫ Z' ◁ rightMate W₁ W₁' W₂ W₂' f) g =
      kl₂ E X' h Z Z' W₂ W₂' a (g ≫ Z ◁ f) := by
  have h1 : emap E (Z' ◁ rightMate W₁ W₁' W₂ W₂' f) (Z ◁ 𝟙 W₁) ≫ δ E (Z', Z) (W₁', W₁) =
      δ E (Z', Z) (W₂', W₁) ≫ E.obj (Z', Z) ◁ emap E (rightMate W₁ W₁' W₂ W₂' f) (𝟙 W₁) :=
    (δ_natural_right E (Z', Z) (Prod.mkHom (rightMate W₁ W₁' W₂ W₂' f) (𝟙 W₁))).symm
  have h2 : δ E (Z', Z) (W₂', W₁) ≫ E.obj (Z', Z) ◁ emap E (𝟙 W₂') f =
      emap E (Z' ◁ 𝟙 W₂') (Z ◁ f) ≫ δ E (Z', Z) (W₂', W₂) :=
    δ_natural_right E (Z', Z) (Prod.mkHom (𝟙 W₂') f)
  have h3 : emap E (a ≫ Z' ◁ rightMate W₁ W₁' W₂ W₂' f) g =
      emap E a g ≫ emap E (Z' ◁ rightMate W₁ W₁' W₂ W₂' f) (Z ◁ 𝟙 W₁) := by
    rw [emap_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have h4 : emap E a (g ≫ Z ◁ f) = emap E a g ≫ emap E (Z' ◁ 𝟙 W₂') (Z ◁ f) := by
    rw [emap_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [kl₂, kl₂, h3, h4, Category.assoc, Category.assoc, reassoc_of% h1,
    whiskerLeft_comp_tensorHom, iota_dinatural X' hE h, ← whiskerLeft_comp_tensorHom,
    reassoc_of% h2]

include hE in
/-- The product of the two factors of a morphism `kl₂`. -/
theorem kl₂_comp_mul {v₁ v₂ : B} (Z Z' W W' : B) [ExactPairing Z Z'] [ExactPairing W W']
    (a : v₁ ⟶ Z' ⊗ W') (g : v₂ ⟶ Z ⊗ W) :
    kl₂ E X' h Z Z' W W' a g ≫ mul E X' h =
      emap E a (g ≫ (β_ Z W).hom) ≫ iota E X' h (W ⊗ Z) (Z' ⊗ W') := by
  rw [kl₂, Category.assoc, Category.assoc, iota_tensorHom_iota_mul X' hE h, mulIota,
    Functor.Monoidal.δ_μ_assoc, emap_comp_assoc, Category.comp_id]

include hE in
/-- A canonical morphism multiplied on the left of the first factor of a morphism `kl₂`. -/
theorem iota_tensorHom_kl₂ {v₁ v₂ : B} (U U' Z Z' W W' : B) [ExactPairing U U']
    [ExactPairing Z Z'] [ExactPairing W W'] (a : v₁ ⟶ Z' ⊗ W') (g : v₂ ⟶ Z ⊗ W) :
    (iota E X' h U U' ⊗ₘ kl₂ E X' h Z Z' W W' a g) ≫
        (α_ (coendObj E X X') (coendObj E X X') (coendObj E X X')).inv ≫
        mul E X' h ▷ coendObj E X X' =
      μ E (U', U) (v₁, v₂) ≫ kl₂ E X' h (Z ⊗ U) (U' ⊗ Z') W W' (U' ◁ a ≫ (α_ U' Z' W').inv)
        (U ◁ g ≫ (α_ U Z W).inv ≫ (β_ U Z).hom ▷ W) := by
  have e1 : (iota E X' h U U' ⊗ₘ (iota E X' h Z Z' ⊗ₘ iota E X' h W W')) ≫
      (α_ (coendObj E X X') (coendObj E X X') (coendObj E X X')).inv ≫
      mul E X' h ▷ coendObj E X X' =
      (α_ (E.obj (U', U)) (E.obj (Z', Z)) (E.obj (W', W))).inv ≫
        (mulIota E X' h U U' Z Z' ⊗ₘ iota E X' h W W') := by
    rw [associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.comp_id, iota_tensorHom_iota_mul X' hE h]
  have e2 : μ E (U', U) (v₁, v₂) ≫ emap E (U' ◁ a) (U ◁ g) =
      E.obj (U', U) ◁ emap E a g ≫ μ E (U', U) (Z' ⊗ W', Z ⊗ W) :=
    (μ_natural_right E (U', U) (Prod.mkHom a g)).symm
  have e3 : μ E (U', U) (Z' ⊗ W', Z ⊗ W) ≫ emap E (α_ U' Z' W').inv (α_ U Z W).inv ≫
      δ E (U' ⊗ Z', U ⊗ Z) (W', W) =
      E.obj (U', U) ◁ δ E (Z', Z) (W', W) ≫
        (α_ (E.obj (U', U)) (E.obj (Z', Z)) (E.obj (W', W))).inv ≫
        μ E (U', U) (Z', Z) ▷ E.obj (W', W) := by
    have a1 := Functor.LaxMonoidal.associativity_inv E ((U', U) : B × B) (Z', Z) (W', W)
    have a2 : E.obj (U', U) ◁ μ E (Z', Z) (W', W) ≫ μ E (U', U) (Z' ⊗ W', Z ⊗ W) ≫
        emap E (α_ U' Z' W').inv (α_ U Z W).inv =
        (α_ (E.obj (U', U)) (E.obj (Z', Z)) (E.obj (W', W))).inv ≫
          μ E (U', U) (Z', Z) ▷ E.obj (W', W) ≫ μ E (U' ⊗ Z', U ⊗ Z) (W', W) := a1
    calc _ = E.obj (U', U) ◁ δ E (Z', Z) (W', W) ≫ (E.obj (U', U) ◁ μ E (Z', Z) (W', W) ≫
          μ E (U', U) (Z' ⊗ W', Z ⊗ W) ≫ emap E (α_ U' Z' W').inv (α_ U Z W).inv) ≫
          δ E (U' ⊗ Z', U ⊗ Z) (W', W) := by
          simp only [Category.assoc]
          rw [Functor.Monoidal.whiskerLeft_δ_μ_assoc]
      _ = _ := by
          rw [a2]
          simp only [Category.assoc, Functor.Monoidal.μ_δ]
          erw [Category.comp_id]
  have e4 : emap E (𝟙 (U' ⊗ Z') ▷ W') ((β_ U Z).hom ▷ W) ≫ δ E (U' ⊗ Z', Z ⊗ U) (W', W) =
      δ E (U' ⊗ Z', U ⊗ Z) (W', W) ≫ emap E (𝟙 (U' ⊗ Z')) (β_ U Z).hom ▷ E.obj (W', W) :=
    (δ_natural_left E (Prod.mkHom (𝟙 (U' ⊗ Z')) (β_ U Z).hom) (W', W)).symm
  have e5 : emap E (U' ◁ a ≫ (α_ U' Z' W').inv) (U ◁ g ≫ (α_ U Z W).inv ≫ (β_ U Z).hom ▷ W) =
      emap E (U' ◁ a) (U ◁ g) ≫ emap E (α_ U' Z' W').inv (α_ U Z W).inv ≫
        emap E (𝟙 (U' ⊗ Z') ▷ W') ((β_ U Z).hom ▷ W) := by
    rw [emap_comp, emap_comp, id_whiskerRight, Category.comp_id]
  have e6 : iota E X' h U U' ⊗ₘ kl₂ E X' h Z Z' W W' a g =
      E.obj (U', U) ◁ emap E a g ≫ E.obj (U', U) ◁ δ E (Z', Z) (W', W) ≫
        (iota E X' h U U' ⊗ₘ (iota E X' h Z Z' ⊗ₘ iota E X' h W W')) := by
    rw [kl₂, whiskerLeft_comp_tensorHom, whiskerLeft_comp_tensorHom]
  rw [e6, Category.assoc, Category.assoc, e1, kl₂, e5, Category.assoc, Category.assoc,
    reassoc_of% e2, reassoc_of% e4, reassoc_of% e3, mulIota, ← whiskerRight_comp_tensorHom,
    ← whiskerRight_comp_tensorHom]

include hE in
/-- A canonical morphism multiplied on the right of the second factor of a morphism `kl₂`. -/
theorem kl₂_tensorHom_iota {v₁ v₂ : B} (U U' Z Z' W W' : B) [ExactPairing U U']
    [ExactPairing Z Z'] [ExactPairing W W'] (a : v₁ ⟶ Z' ⊗ W') (g : v₂ ⟶ Z ⊗ W) :
    (kl₂ E X' h Z Z' W W' a g ⊗ₘ iota E X' h U U') ≫
        (α_ (coendObj E X X') (coendObj E X X') (coendObj E X X')).hom ≫
        coendObj E X X' ◁ mul E X' h =
      μ E (v₁, v₂) (U', U) ≫ kl₂ E X' h Z Z' (U ⊗ W) (W' ⊗ U') (a ▷ U' ≫ (α_ Z' W' U').hom)
        (g ▷ U ≫ (α_ Z W U).hom ≫ Z ◁ (β_ W U).hom) := by
  have e1 : ((iota E X' h Z Z' ⊗ₘ iota E X' h W W') ⊗ₘ iota E X' h U U') ≫
      (α_ (coendObj E X X') (coendObj E X X') (coendObj E X X')).hom ≫
      coendObj E X X' ◁ mul E X' h =
      (α_ (E.obj (Z', Z)) (E.obj (W', W)) (E.obj (U', U))).hom ≫
        (iota E X' h Z Z' ⊗ₘ mulIota E X' h W W' U U') := by
    rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, iota_tensorHom_iota_mul X' hE h]
  have e2 : μ E (v₁, v₂) (U', U) ≫ emap E (a ▷ U') (g ▷ U) =
      emap E a g ▷ E.obj (U', U) ≫ μ E (Z' ⊗ W', Z ⊗ W) (U', U) :=
    (μ_natural_left E (Prod.mkHom a g) (U', U)).symm
  have e3 : μ E (Z' ⊗ W', Z ⊗ W) (U', U) ≫ emap E (α_ Z' W' U').hom (α_ Z W U).hom ≫
      δ E (Z', Z) (W' ⊗ U', W ⊗ U) =
      δ E (Z', Z) (W', W) ▷ E.obj (U', U) ≫
        (α_ (E.obj (Z', Z)) (E.obj (W', W)) (E.obj (U', U))).hom ≫
        E.obj (Z', Z) ◁ μ E (W', W) (U', U) := by
    have a1 := Functor.LaxMonoidal.associativity E ((Z', Z) : B × B) (W', W) (U', U)
    have a2 : μ E (Z', Z) (W', W) ▷ E.obj (U', U) ≫ μ E (Z' ⊗ W', Z ⊗ W) (U', U) ≫
        emap E (α_ Z' W' U').hom (α_ Z W U).hom =
        (α_ (E.obj (Z', Z)) (E.obj (W', W)) (E.obj (U', U))).hom ≫
          E.obj (Z', Z) ◁ μ E (W', W) (U', U) ≫ μ E (Z', Z) (W' ⊗ U', W ⊗ U) := a1
    calc _ = δ E (Z', Z) (W', W) ▷ E.obj (U', U) ≫ (μ E (Z', Z) (W', W) ▷ E.obj (U', U) ≫
          μ E (Z' ⊗ W', Z ⊗ W) (U', U) ≫ emap E (α_ Z' W' U').hom (α_ Z W U).hom) ≫
          δ E (Z', Z) (W' ⊗ U', W ⊗ U) := by
          simp only [Category.assoc]
          rw [Functor.Monoidal.whiskerRight_δ_μ_assoc]
      _ = _ := by
          rw [a2]
          simp only [Category.assoc, Functor.Monoidal.μ_δ]
          erw [Category.comp_id]
  have e4 : emap E (Z' ◁ 𝟙 (W' ⊗ U')) (Z ◁ (β_ W U).hom) ≫ δ E (Z', Z) (W' ⊗ U', U ⊗ W) =
      δ E (Z', Z) (W' ⊗ U', W ⊗ U) ≫ E.obj (Z', Z) ◁ emap E (𝟙 (W' ⊗ U')) (β_ W U).hom :=
    (δ_natural_right E (Z', Z) (Prod.mkHom (𝟙 (W' ⊗ U')) (β_ W U).hom)).symm
  have e5 : emap E (a ▷ U' ≫ (α_ Z' W' U').hom) (g ▷ U ≫ (α_ Z W U).hom ≫ Z ◁ (β_ W U).hom) =
      emap E (a ▷ U') (g ▷ U) ≫ emap E (α_ Z' W' U').hom (α_ Z W U).hom ≫
        emap E (Z' ◁ 𝟙 (W' ⊗ U')) (Z ◁ (β_ W U).hom) := by
    rw [emap_comp, emap_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have e6 : kl₂ E X' h Z Z' W W' a g ⊗ₘ iota E X' h U U' =
      emap E a g ▷ E.obj (U', U) ≫ δ E (Z', Z) (W', W) ▷ E.obj (U', U) ≫
        ((iota E X' h Z Z' ⊗ₘ iota E X' h W W') ⊗ₘ iota E X' h U U') := by
    rw [kl₂, whiskerRight_comp_tensorHom, whiskerRight_comp_tensorHom]
  rw [e6, Category.assoc, Category.assoc, e1, kl₂, e5, Category.assoc, Category.assoc,
    reassoc_of% e2, reassoc_of% e4, reassoc_of% e3, mulIota, ← whiskerLeft_comp_tensorHom,
    ← whiskerLeft_comp_tensorHom]

end CanonicalAlgebra

end TensorCat
