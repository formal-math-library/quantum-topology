import Canon.Lemmas.TensorCat.CanonicalAlgebra.Monoid

/-!
# Morphisms into the free modules over the coend `⨁ᵢ E (X'ᵢ, Xᵢ)`

In the setting of `Canon.Lemmas.TensorCat.CanonicalAlgebra.Monoid`, let `L = ⨁ᵢ E (X' i, X i)`.
A pair of morphisms `a : v₁ ⟶ w₁ ⊗ Z'` and `g : v₂ ⟶ w₂ ⊗ Z` of `B`, where `Z'` is a right
dual of `Z`, gives a morphism

`kl Z Z' a g : E (v₁, v₂) ⟶ E (w₁ ⊗ Z', w₂ ⊗ Z) ⟶ E (w₁, w₂) ⊗ E (Z', Z) ⟶ E (w₁, w₂) ⊗ L`

of `P`, that is, a morphism between free `L`-modules.  These morphisms are computed in `B`:

* `kl_dinatural`: a morphism `Z ⟶ W` may be moved from `g` to `a` as its mate;
* `kl_comp`: the composite of two of them as morphisms of free modules is given by the
  composites in `B` and the braiding of the two objects `Z`;
* `kl_unit`: the unit of the free module on `E (w₁, w₂)`;
* `emap_comp_kl`, `kl_comp_whiskerRight_emap`: composition with morphisms in the image of `E`.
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
/-- The morphism `E (v₁, v₂) ⟶ E (w₁, w₂) ⊗ L` of `P` given by morphisms `a : v₁ ⟶ w₁ ⊗ Z'`
and `g : v₂ ⟶ w₂ ⊗ Z` of `B`, for an object `Z` with a right dual `Z'`: apply `E` to the pair
`(a, g)`, split off `E (Z', Z)` and map it to the coend `L`. -/
noncomputable def kl (h : CenterInduction.IsSplitSemisimple k X) {v₁ v₂ w₁ w₂ : B} (Z Z' : B)
    [ExactPairing Z Z'] (a : v₁ ⟶ w₁ ⊗ Z') (g : v₂ ⟶ w₂ ⊗ Z) :
    E.obj (v₁, v₂) ⟶ E.obj (w₁, w₂) ⊗ coendObj E X X' :=
  emap E a g ≫ δ E (w₁, w₂) (Z', Z) ≫ E.obj (w₁, w₂) ◁ iota E X' h Z Z'

variable (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)

omit [BraidedCategory B] [MonoidalPreadditive P] [Fintype ι] [MonoidalPreadditive B]
  [MonoidalLinear k B] [Linear k P] in
/-- A morphism in the image of `E` followed by a morphism `kl`. -/
theorem emap_comp_kl {t₁ t₂ v₁ v₂ w₁ w₂ : B} (Z Z' : B) [ExactPairing Z Z'] (a₀ : t₁ ⟶ v₁)
    (g₀ : t₂ ⟶ v₂) (a : v₁ ⟶ w₁ ⊗ Z') (g : v₂ ⟶ w₂ ⊗ Z) :
    emap E a₀ g₀ ≫ kl E X' h Z Z' a g = kl E X' h Z Z' (a₀ ≫ a) (g₀ ≫ g) := by
  rw [kl, kl, emap_comp_assoc]

omit [BraidedCategory B] [MonoidalPreadditive P] [Fintype ι] [MonoidalPreadditive B]
  [MonoidalLinear k B] [Linear k P] in
/-- A morphism `kl` followed by a morphism in the image of `E`, as morphisms of free
modules. -/
theorem kl_comp_whiskerRight_emap {v₁ v₂ w₁ w₂ u₁ u₂ : B} (Z Z' : B) [ExactPairing Z Z']
    (a : v₁ ⟶ w₁ ⊗ Z') (g : v₂ ⟶ w₂ ⊗ Z) (a₁ : w₁ ⟶ u₁) (g₁ : w₂ ⟶ u₂) :
    kl E X' h Z Z' a g ≫ emap E a₁ g₁ ▷ coendObj E X X' =
      kl E X' h Z Z' (a ≫ a₁ ▷ Z') (g ≫ g₁ ▷ Z) := by
  have h1 : δ E (w₁, w₂) (Z', Z) ≫ emap E a₁ g₁ ▷ E.obj (Z', Z) =
      emap E (a₁ ▷ Z') (g₁ ▷ Z) ≫ δ E (u₁, u₂) (Z', Z) :=
    δ_natural_left E (Prod.mkHom a₁ g₁) (Z', Z)
  rw [kl, kl, Category.assoc, Category.assoc, whisker_exchange, reassoc_of% h1,
    emap_comp_assoc]

omit [BraidedCategory B] [MonoidalPreadditive P] [Fintype ι] in
include hE in
/-- **Dinaturality** of the morphisms `kl`: a morphism `f : Z ⟶ W` applied to the second
component is its mate applied to the first one. -/
theorem kl_dinatural {v₁ v₂ w₁ w₂ : B} (Z Z' W W' : B) [ExactPairing Z Z'] [ExactPairing W W']
    (f : Z ⟶ W) (a : v₁ ⟶ w₁ ⊗ W') (g : v₂ ⟶ w₂ ⊗ Z) :
    kl E X' h Z Z' (a ≫ w₁ ◁ rightMate Z Z' W W' f) g = kl E X' h W W' a (g ≫ w₂ ◁ f) := by
  have h1 : emap E (w₁ ◁ rightMate Z Z' W W' f) (w₂ ◁ 𝟙 Z) ≫ δ E (w₁, w₂) (Z', Z) =
      δ E (w₁, w₂) (W', Z) ≫ E.obj (w₁, w₂) ◁ emap E (rightMate Z Z' W W' f) (𝟙 Z) :=
    (δ_natural_right E (w₁, w₂) (Prod.mkHom (rightMate Z Z' W W' f) (𝟙 Z))).symm
  have h2 : δ E (w₁, w₂) (W', Z) ≫ E.obj (w₁, w₂) ◁ emap E (𝟙 W') f =
      emap E (w₁ ◁ 𝟙 W') (w₂ ◁ f) ≫ δ E (w₁, w₂) (W', W) :=
    δ_natural_right E (w₁, w₂) (Prod.mkHom (𝟙 W') f)
  have h3 : emap E (a ≫ w₁ ◁ rightMate Z Z' W W' f) g =
      emap E a g ≫ emap E (w₁ ◁ rightMate Z Z' W W' f) (w₂ ◁ 𝟙 Z) := by
    rw [emap_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have h4 : emap E a (g ≫ w₂ ◁ f) = emap E a g ≫ emap E (w₁ ◁ 𝟙 W') (w₂ ◁ f) := by
    rw [emap_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [kl, kl, h3, h4, Category.assoc, Category.assoc, reassoc_of% h1,
    ← MonoidalCategory.whiskerLeft_comp, iota_dinatural X' hE h, MonoidalCategory.whiskerLeft_comp,
    reassoc_of% h2]

omit [BraidedCategory B] [MonoidalPreadditive P] [Fintype ι] [MonoidalPreadditive B]
  [MonoidalLinear k B] [Linear k P] in
/-- The unit of the free module on `E (w₁, w₂)` is a morphism `kl`. -/
theorem kl_unit (w₁ w₂ : B) :
    kl E X' h (𝟙_ B) (𝟙_ B) (ρ_ w₁).inv (ρ_ w₂).inv =
      (ρ_ (E.obj (w₁, w₂))).inv ≫ E.obj (w₁, w₂) ◁ one E X' h := by
  have h0 : emap E (ρ_ w₁).inv (ρ_ w₂).inv = E.map (ρ_ ((w₁, w₂) : B × B)).inv := rfl
  have h1 := Functor.OplaxMonoidal.right_unitality E ((w₁, w₂) : B × B)
  rw [kl, h0, one, h1, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    Functor.Monoidal.η_ε_assoc]
  rfl

include hE in
/-- **Composition** of two morphisms `kl` as morphisms of free modules over the coend: the
second morphism whiskered by the coend, followed by the multiplication of the coend. -/
theorem kl_comp {v₁ v₂ w₁ w₂ u₁ u₂ : B} (Z Z' W W' : B) [ExactPairing Z Z'] [ExactPairing W W']
    (a : v₁ ⟶ w₁ ⊗ Z') (g : v₂ ⟶ w₂ ⊗ Z) (a' : w₁ ⟶ u₁ ⊗ W') (g' : w₂ ⟶ u₂ ⊗ W) :
    kl E X' h Z Z' a g ≫ kl E X' h W W' a' g' ▷ coendObj E X X' ≫
        (α_ (E.obj (u₁, u₂)) (coendObj E X X') (coendObj E X X')).hom ≫
        E.obj (u₁, u₂) ◁ mul E X' h =
      kl E X' h (Z ⊗ W) (W' ⊗ Z') (a ≫ a' ▷ Z' ≫ (α_ u₁ W' Z').hom)
        (g ≫ g' ▷ Z ≫ (α_ u₂ W Z).hom ≫ u₂ ◁ (β_ W Z).hom) := by
  have e2 : (E.obj (u₁, u₂) ◁ iota E X' h W W') ▷ E.obj (Z', Z) ≫
      (E.obj (u₁, u₂) ⊗ coendObj E X X') ◁ iota E X' h Z Z' ≫
      (α_ (E.obj (u₁, u₂)) (coendObj E X X') (coendObj E X X')).hom ≫
      E.obj (u₁, u₂) ◁ mul E X' h =
      (α_ (E.obj (u₁, u₂)) (E.obj (W', W)) (E.obj (Z', Z))).hom ≫
        E.obj (u₁, u₂) ◁ mulIota E X' h W W' Z Z' := by
    rw [← iota_tensorHom_iota_mul X' hE h, associator_naturality_right_assoc,
      associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, tensorHom_def, Category.assoc]
  have e3 : δ E (w₁, w₂) (Z', Z) ≫ emap E a' g' ▷ E.obj (Z', Z) =
      emap E (a' ▷ Z') (g' ▷ Z) ≫ δ E (u₁ ⊗ W', u₂ ⊗ W) (Z', Z) :=
    δ_natural_left E (Prod.mkHom a' g') (Z', Z)
  have e4 : δ E (u₁ ⊗ W', u₂ ⊗ W) (Z', Z) ≫ δ E (u₁, u₂) (W', W) ▷ E.obj (Z', Z) ≫
      (α_ (E.obj (u₁, u₂)) (E.obj (W', W)) (E.obj (Z', Z))).hom =
      emap E (α_ u₁ W' Z').hom (α_ u₂ W Z).hom ≫ δ E (u₁, u₂) (W' ⊗ Z', W ⊗ Z) ≫
        E.obj (u₁, u₂) ◁ δ E (W', W) (Z', Z) :=
    Functor.OplaxMonoidal.associativity E (u₁, u₂) (W', W) (Z', Z)
  have e5 : δ E (u₁, u₂) (W' ⊗ Z', W ⊗ Z) ≫
      E.obj (u₁, u₂) ◁ emap E (𝟙 (W' ⊗ Z')) (β_ W Z).hom =
      emap E (u₁ ◁ 𝟙 (W' ⊗ Z')) (u₂ ◁ (β_ W Z).hom) ≫ δ E (u₁, u₂) (W' ⊗ Z', Z ⊗ W) :=
    δ_natural_right E (u₁, u₂) (Prod.mkHom (𝟙 (W' ⊗ Z')) (β_ W Z).hom)
  have e6 : E.obj (u₁, u₂) ◁ δ E (W', W) (Z', Z) ≫ E.obj (u₁, u₂) ◁ mulIota E X' h W W' Z Z' =
      E.obj (u₁, u₂) ◁ emap E (𝟙 (W' ⊗ Z')) (β_ W Z).hom ≫
        E.obj (u₁, u₂) ◁ iota E X' h (Z ⊗ W) (W' ⊗ Z') := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, mulIota,
      Functor.Monoidal.δ_μ_assoc]
  rw [kl, kl, kl, Category.assoc, Category.assoc, whisker_exchange_assoc, comp_whiskerRight,
    comp_whiskerRight, Category.assoc, Category.assoc, e2, reassoc_of% e3, reassoc_of% e4, e6,
    reassoc_of% e5, emap_comp_assoc, emap_comp_assoc, emap_comp_assoc,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]
  simp only [Category.assoc]

end CanonicalAlgebra

end TensorCat
