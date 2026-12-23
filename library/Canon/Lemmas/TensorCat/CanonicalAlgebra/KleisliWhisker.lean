/-
Whiskering the morphisms `kl` into the free modules over the coend by objects of the image.
-/
import Canon.Lemmas.TensorCat.CanonicalAlgebra.Comm
import Canon.Lemmas.TensorCat.CanonicalAlgebra.Kleisli
import Canon.Lemmas.TensorCat.FreeMod.Monoidal

/-!
# Whiskering the morphisms into the free modules over the coend `⨁ᵢ E (X'ᵢ, Xᵢ)`

In the setting of `Canon.Lemmas.TensorCat.CanonicalAlgebra.Kleisli`, let
`L = ⨁ᵢ E (X' i, X i)`.  A morphism `kl Z Z' a g : E (v₁, v₂) ⟶ E (w₁, w₂) ⊗ L` is a morphism
between the free `L`-modules on `E (v₁, v₂)` and on `E (w₁, w₂)`.  The tensor product of such a
morphism with the free module on an object `E (c₁, c₂)`, on either side, is again of this form
after the tensorators of `E`, and it is computed in `B`:

* `whiskerLeft_kl`: on the left, the morphisms `a` and `g` are whiskered by `c₁` and `c₂`;
* `kl_whiskerRight`: on the right, when `P` is braided and `E` is braided for the reverse
  braiding of its first variable and the braiding of its second one, the morphisms `a` and `g`
  are whiskered by `c₁` and `c₂`, the object `Z'` is moved past `c₁` by the braiding and the
  object `Z` past `c₂` by the inverse braiding.  The factor `L` is moved past `E (c₁, c₂)` by
  the inverse braiding of `P` (`TensorCat.FreeMod.slide`), as in the right whiskering of the
  free modules over a commutative algebra.

The two auxiliary identities are `μ_comp_emap_associator_inv_comp_δ`, which splits the last of
three factors off a tensorator, and `braiding_inv_eq`, the inverse braiding of `P` on the image
of `E`.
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
  (h : CenterInduction.IsSplitSemisimple k X)

omit [BraidedCategory B] [Preadditive B] [MonoidalPreadditive B] [Preadditive P]
  [MonoidalPreadditive P] in
/-- Splitting off the last of three factors after the tensorator of the first with the other
two is splitting off the last of the two, then the tensorator. -/
theorem μ_comp_emap_associator_inv_comp_δ (c₁ c₂ w₁ w₂ z₁ z₂ : B) :
    μ E (c₁, c₂) (w₁ ⊗ z₁, w₂ ⊗ z₂) ≫ emap E (α_ c₁ w₁ z₁).inv (α_ c₂ w₂ z₂).inv ≫
        δ E (c₁ ⊗ w₁, c₂ ⊗ w₂) (z₁, z₂) =
      E.obj (c₁, c₂) ◁ δ E (w₁, w₂) (z₁, z₂) ≫
        (α_ (E.obj (c₁, c₂)) (E.obj (w₁, w₂)) (E.obj (z₁, z₂))).inv ≫
        μ E (c₁, c₂) (w₁, w₂) ▷ E.obj (z₁, z₂) := by
  have h2 : E.obj (c₁, c₂) ◁ μ E (w₁, w₂) (z₁, z₂) ≫ μ E (c₁, c₂) (w₁ ⊗ z₁, w₂ ⊗ z₂) ≫
      emap E (α_ c₁ w₁ z₁).inv (α_ c₂ w₂ z₂).inv =
      (α_ (E.obj (c₁, c₂)) (E.obj (w₁, w₂)) (E.obj (z₁, z₂))).inv ≫
        μ E (c₁, c₂) (w₁, w₂) ▷ E.obj (z₁, z₂) ≫ μ E (c₁ ⊗ w₁, c₂ ⊗ w₂) (z₁, z₂) :=
    Functor.LaxMonoidal.associativity_inv E (c₁, c₂) (w₁, w₂) (z₁, z₂)
  calc μ E (c₁, c₂) (w₁ ⊗ z₁, w₂ ⊗ z₂) ≫ emap E (α_ c₁ w₁ z₁).inv (α_ c₂ w₂ z₂).inv ≫
        δ E (c₁ ⊗ w₁, c₂ ⊗ w₂) (z₁, z₂)
      = E.obj (c₁, c₂) ◁ δ E (w₁, w₂) (z₁, z₂) ≫
          (E.obj (c₁, c₂) ◁ μ E (w₁, w₂) (z₁, z₂) ≫ μ E (c₁, c₂) (w₁ ⊗ z₁, w₂ ⊗ z₂) ≫
            emap E (α_ c₁ w₁ z₁).inv (α_ c₂ w₂ z₂).inv) ≫
          δ E (c₁ ⊗ w₁, c₂ ⊗ w₂) (z₁, z₂) := by
        simp only [Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.δ_μ,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = _ := by
        rw [h2, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ]
        erw [Category.comp_id]

omit [BraidedCategory B] [MonoidalPreadditive B] [MonoidalPreadditive P] [MonoidalLinear k B]
  [Linear k P] [Fintype ι] in
/-- **Whiskering a morphism `kl` on the left** by an object `E (c₁, c₂)`, as a morphism of free
modules over the coend: it is the morphism `kl` of the whiskered morphisms of `B`, up to the
tensorators of `E`. -/
theorem whiskerLeft_kl (c₁ c₂ : B) {v₁ v₂ w₁ w₂ : B} (Z Z' : B) [ExactPairing Z Z']
    (a : v₁ ⟶ w₁ ⊗ Z') (g : v₂ ⟶ w₂ ⊗ Z) :
    E.obj (c₁, c₂) ◁ kl E X' h Z Z' a g ≫
        (α_ (E.obj (c₁, c₂)) (E.obj (w₁, w₂)) (coendObj E X X')).inv ≫
        μ E (c₁, c₂) (w₁, w₂) ▷ coendObj E X X' =
      μ E (c₁, c₂) (v₁, v₂) ≫
        kl E X' h Z Z' (c₁ ◁ a ≫ (α_ c₁ w₁ Z').inv) (c₂ ◁ g ≫ (α_ c₂ w₂ Z).inv) := by
  have h1 : μ E (c₁, c₂) (v₁, v₂) ≫ emap E (c₁ ◁ a) (c₂ ◁ g) =
      E.obj (c₁, c₂) ◁ emap E a g ≫ μ E (c₁, c₂) (w₁ ⊗ Z', w₂ ⊗ Z) :=
    (μ_natural_right E (c₁, c₂) (Prod.mkHom a g)).symm
  have h3 := μ_comp_emap_associator_inv_comp_δ (E := E) c₁ c₂ w₁ w₂ Z' Z
  have h4 : emap E (c₁ ◁ a ≫ (α_ c₁ w₁ Z').inv) (c₂ ◁ g ≫ (α_ c₂ w₂ Z).inv) =
      emap E (c₁ ◁ a) (c₂ ◁ g) ≫ emap E (α_ c₁ w₁ Z').inv (α_ c₂ w₂ Z).inv := by
    rw [emap_comp]
  have h5 : μ E (c₁, c₂) (w₁, w₂) ▷ E.obj (Z', Z) ≫
      E.obj (c₁ ⊗ w₁, c₂ ⊗ w₂) ◁ iota E X' h Z Z' =
      (E.obj (c₁, c₂) ⊗ E.obj (w₁, w₂)) ◁ iota E X' h Z Z' ≫
        μ E (c₁, c₂) (w₁, w₂) ▷ coendObj E X X' :=
    (whisker_exchange _ _).symm
  rw [kl, kl, h4, Category.assoc, reassoc_of% h1, reassoc_of% h3, h5,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, associator_inv_naturality_right_assoc]

section Right

variable [BraidedCategory P]
  (hβ : ∀ a a' b b' : B, μ E (a, b) (a', b') ≫ emap E (β_ a' a).inv (β_ b b').hom =
    (β_ (E.obj (a, b)) (E.obj (a', b'))).hom ≫ μ E (a', b') (a, b))

omit [Preadditive B] [MonoidalPreadditive B] [Preadditive P] [MonoidalPreadditive P] in
include hβ in
/-- The inverse braiding of `P` on two objects in the image of `E`, when `E` is braided for the
reverse braiding of its first variable and the braiding of its second variable. -/
theorem braiding_inv_eq (c₁ c₂ z₁ z₂ : B) :
    (β_ (E.obj (c₁, c₂)) (E.obj (z₁, z₂))).inv =
      μ E (z₁, z₂) (c₁, c₂) ≫ emap E (β_ z₁ c₁).hom (β_ c₂ z₂).inv ≫ δ E (c₁, c₂) (z₁, z₂) := by
  rw [← cancel_epi (β_ (E.obj (c₁, c₂)) (E.obj (z₁, z₂))).hom, Iso.hom_inv_id,
    ← reassoc_of% (hβ c₁ z₁ c₂ z₂), emap_comp_assoc, Iso.inv_hom_id, Iso.hom_inv_id, emap_id,
    Category.id_comp, Functor.Monoidal.μ_δ]

omit [MonoidalPreadditive B] [MonoidalLinear k B] [MonoidalPreadditive P] [Linear k P]
  [Fintype ι] in
include hβ in
/-- **Whiskering a morphism `kl` on the right** by an object `E (c₁, c₂)`, as a morphism of
free modules over the coend: the factor `L` is moved to the right by the inverse braiding of
`P`, and the result is the morphism `kl` of the whiskered morphisms of `B`, with the object
`Z'` moved past `c₁` by the braiding and `Z` moved past `c₂` by the inverse braiding. -/
theorem kl_whiskerRight {v₁ v₂ w₁ w₂ : B} (Z Z' : B) [ExactPairing Z Z'] (a : v₁ ⟶ w₁ ⊗ Z')
    (g : v₂ ⟶ w₂ ⊗ Z) (c₁ c₂ : B) :
    kl E X' h Z Z' a g ▷ E.obj (c₁, c₂) ≫
        FreeMod.slide (coendObj E X X') (E.obj (w₁, w₂)) (E.obj (c₁, c₂)) ≫
        μ E (w₁, w₂) (c₁, c₂) ▷ coendObj E X X' =
      μ E (v₁, v₂) (c₁, c₂) ≫ kl E X' h Z Z'
        (a ▷ c₁ ≫ (α_ w₁ Z' c₁).hom ≫ w₁ ◁ (β_ Z' c₁).hom ≫ (α_ w₁ c₁ Z').inv)
        (g ▷ c₂ ≫ (α_ w₂ Z c₂).hom ≫ w₂ ◁ (β_ c₂ Z).inv ≫ (α_ w₂ c₂ Z).inv) := by
  -- the right-hand side
  have r1 : emap E (a ▷ c₁ ≫ (α_ w₁ Z' c₁).hom ≫ w₁ ◁ (β_ Z' c₁).hom ≫ (α_ w₁ c₁ Z').inv)
      (g ▷ c₂ ≫ (α_ w₂ Z c₂).hom ≫ w₂ ◁ (β_ c₂ Z).inv ≫ (α_ w₂ c₂ Z).inv) =
      emap E (a ▷ c₁) (g ▷ c₂) ≫ emap E (α_ w₁ Z' c₁).hom (α_ w₂ Z c₂).hom ≫
        emap E (w₁ ◁ (β_ Z' c₁).hom) (w₂ ◁ (β_ c₂ Z).inv) ≫
        emap E (α_ w₁ c₁ Z').inv (α_ w₂ c₂ Z).inv := by
    rw [emap_comp, emap_comp, emap_comp]
  have r2 : μ E (v₁, v₂) (c₁, c₂) ≫ emap E (a ▷ c₁) (g ▷ c₂) =
      emap E a g ▷ E.obj (c₁, c₂) ≫ μ E (w₁ ⊗ Z', w₂ ⊗ Z) (c₁, c₂) :=
    (μ_natural_left E (Prod.mkHom a g) (c₁, c₂)).symm
  have r3 : μ E (w₁ ⊗ Z', w₂ ⊗ Z) (c₁, c₂) ≫ emap E (α_ w₁ Z' c₁).hom (α_ w₂ Z c₂).hom =
      δ E (w₁, w₂) (Z', Z) ▷ E.obj (c₁, c₂) ≫
        (α_ (E.obj (w₁, w₂)) (E.obj (Z', Z)) (E.obj (c₁, c₂))).hom ≫
        E.obj (w₁, w₂) ◁ μ E (Z', Z) (c₁, c₂) ≫ μ E (w₁, w₂) (Z' ⊗ c₁, Z ⊗ c₂) := by
    have h0 : μ E (w₁, w₂) (Z', Z) ▷ E.obj (c₁, c₂) ≫ μ E (w₁ ⊗ Z', w₂ ⊗ Z) (c₁, c₂) ≫
        emap E (α_ w₁ Z' c₁).hom (α_ w₂ Z c₂).hom =
        (α_ (E.obj (w₁, w₂)) (E.obj (Z', Z)) (E.obj (c₁, c₂))).hom ≫
          E.obj (w₁, w₂) ◁ μ E (Z', Z) (c₁, c₂) ≫ μ E (w₁, w₂) (Z' ⊗ c₁, Z ⊗ c₂) :=
      Functor.LaxMonoidal.associativity E (w₁, w₂) (Z', Z) (c₁, c₂)
    rw [← h0, ← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ, id_whiskerRight,
      Category.id_comp]
  have r4 : μ E (w₁, w₂) (Z' ⊗ c₁, Z ⊗ c₂) ≫
      emap E (w₁ ◁ (β_ Z' c₁).hom) (w₂ ◁ (β_ c₂ Z).inv) =
      E.obj (w₁, w₂) ◁ emap E (β_ Z' c₁).hom (β_ c₂ Z).inv ≫
        μ E (w₁, w₂) (c₁ ⊗ Z', c₂ ⊗ Z) :=
    (μ_natural_right E (w₁, w₂) (Prod.mkHom (β_ Z' c₁).hom (β_ c₂ Z).inv)).symm
  have r5 := μ_comp_emap_associator_inv_comp_δ (E := E) w₁ w₂ c₁ c₂ Z' Z
  have r6 : μ E (w₁, w₂) (c₁, c₂) ▷ E.obj (Z', Z) ≫
      E.obj (w₁ ⊗ c₁, w₂ ⊗ c₂) ◁ iota E X' h Z Z' =
      (E.obj (w₁, w₂) ⊗ E.obj (c₁, c₂)) ◁ iota E X' h Z Z' ≫
        μ E (w₁, w₂) (c₁, c₂) ▷ coendObj E X X' :=
    (whisker_exchange _ _).symm
  -- the left-hand side
  have l1 : (E.obj (w₁, w₂) ◁ iota E X' h Z Z') ▷ E.obj (c₁, c₂) ≫
      (α_ (E.obj (w₁, w₂)) (coendObj E X X') (E.obj (c₁, c₂))).hom =
      (α_ (E.obj (w₁, w₂)) (E.obj (Z', Z)) (E.obj (c₁, c₂))).hom ≫
        E.obj (w₁, w₂) ◁ iota E X' h Z Z' ▷ E.obj (c₁, c₂) :=
    associator_naturality_middle _ _ _
  have l2 : iota E X' h Z Z' ▷ E.obj (c₁, c₂) ≫ (β_ (E.obj (c₁, c₂)) (coendObj E X X')).inv =
      (β_ (E.obj (c₁, c₂)) (E.obj (Z', Z))).inv ≫ E.obj (c₁, c₂) ◁ iota E X' h Z Z' :=
    BraidedCategory.braiding_inv_naturality_left _ _
  have l3 := braiding_inv_eq (E := E) hβ c₁ c₂ Z' Z
  have l4 : E.obj (w₁, w₂) ◁ E.obj (c₁, c₂) ◁ iota E X' h Z Z' ≫
      (α_ (E.obj (w₁, w₂)) (E.obj (c₁, c₂)) (coendObj E X X')).inv =
      (α_ (E.obj (w₁, w₂)) (E.obj (c₁, c₂)) (E.obj (Z', Z))).inv ≫
        (E.obj (w₁, w₂) ⊗ E.obj (c₁, c₂)) ◁ iota E X' h Z Z' :=
    associator_inv_naturality_right _ _ _
  calc kl E X' h Z Z' a g ▷ E.obj (c₁, c₂) ≫
        FreeMod.slide (coendObj E X X') (E.obj (w₁, w₂)) (E.obj (c₁, c₂)) ≫
        μ E (w₁, w₂) (c₁, c₂) ▷ coendObj E X X'
      = emap E a g ▷ E.obj (c₁, c₂) ≫ δ E (w₁, w₂) (Z', Z) ▷ E.obj (c₁, c₂) ≫
          (α_ (E.obj (w₁, w₂)) (E.obj (Z', Z)) (E.obj (c₁, c₂))).hom ≫
          E.obj (w₁, w₂) ◁ (μ E (Z', Z) (c₁, c₂) ≫ emap E (β_ Z' c₁).hom (β_ c₂ Z).inv ≫
            δ E (c₁, c₂) (Z', Z)) ≫
          (α_ (E.obj (w₁, w₂)) (E.obj (c₁, c₂)) (E.obj (Z', Z))).inv ≫
          (E.obj (w₁, w₂) ⊗ E.obj (c₁, c₂)) ◁ iota E X' h Z Z' ≫
          μ E (w₁, w₂) (c₁, c₂) ▷ coendObj E X X' := by
        rw [kl, FreeMod.slide, comp_whiskerRight, comp_whiskerRight, Category.assoc,
          Category.assoc, Category.assoc, Category.assoc, reassoc_of% l1,
          ← MonoidalCategory.whiskerLeft_comp_assoc, l2, l3,
          MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% l4]
    _ = _ := by
        rw [kl, r1, Category.assoc, Category.assoc, Category.assoc, reassoc_of% r2,
          reassoc_of% r3, reassoc_of% r4, reassoc_of% r5, r6,
          MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
          Category.assoc, Category.assoc]

end Right

end CanonicalAlgebra

end TensorCat
