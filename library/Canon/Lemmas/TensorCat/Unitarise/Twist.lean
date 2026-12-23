/-
Monoidal auto-equivalences with underlying identity functor.
-/
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Twists of the tensor product by natural 2-cocycles

A natural family of automorphisms `p X Y` of the objects `X ⊗ Y` with the cocycle identity
`p X Y ▷ Z ≫ p (X ⊗ Y) Z ≫ α = α ≫ X ◁ p Y Z ≫ p X (Y ⊗ Z)` makes the identity functor a
monoidal functor with `μ = p`.  No normalisation of `p` is needed: the cocycle identity
determines `p (𝟙_ D) Z` and `p Z (𝟙_ D)` from `p (𝟙_ D) (𝟙_ D)`, whose inverse is the unit
isomorphism.

* `TensorCat.TensorTwist D`: such a family.
* `TensorCat.TensorTwist.functor`: the identity functor with this monoidal structure.
* `TensorCat.TensorTwist.symm`: the inverse family, again a cocycle.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- A natural family of automorphisms of the tensor products with the 2-cocycle identity. -/
structure TensorTwist (D : Type u) [Category.{v} D] [MonoidalCategory D] where
  /-- The automorphism of `X ⊗ Y`. -/
  iso (X Y : D) : X ⊗ Y ≅ X ⊗ Y
  natural {X₁ X₂ Y₁ Y₂ : D} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) ≫ (iso Y₁ Y₂).hom = (iso X₁ X₂).hom ≫ (f ⊗ₘ g)
  cocycle (X Y Z : D) :
    (iso X Y).hom ▷ Z ≫ (iso (X ⊗ Y) Z).hom ≫ (α_ X Y Z).hom =
      (α_ X Y Z).hom ≫ X ◁ (iso Y Z).hom ≫ (iso X (Y ⊗ Z)).hom

namespace TensorTwist

variable (p : TensorTwist D)

/-- A twist is natural in the first variable. -/
theorem natural_left {X Y : D} (f : X ⟶ Y) (Z : D) :
    f ▷ Z ≫ (p.iso Y Z).hom = (p.iso X Z).hom ≫ f ▷ Z := by
  simpa using p.natural f (𝟙 Z)

/-- A twist is natural in the second variable. -/
theorem natural_right (Z : D) {X Y : D} (f : X ⟶ Y) :
    Z ◁ f ≫ (p.iso Z Y).hom = (p.iso Z X).hom ≫ Z ◁ f := by
  simpa using p.natural (𝟙 Z) f

/-- The inverses of a twist are natural in both variables. -/
theorem inv_natural {X₁ X₂ Y₁ Y₂ : D} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) ≫ (p.iso Y₁ Y₂).inv = (p.iso X₁ X₂).inv ≫ (f ⊗ₘ g) := by
  rw [Iso.comp_inv_eq, Category.assoc, p.natural, Iso.inv_hom_id_assoc]

/-- The inverse of a twist is a twist. -/
@[simps]
def symm : TensorTwist D where
  iso X Y := (p.iso X Y).symm
  natural f g := p.inv_natural f g
  cocycle X Y Z := by
    have hr : (p.iso X Y).inv ▷ Z ≫ (p.iso (X ⊗ Y) Z).inv =
        (p.iso (X ⊗ Y) Z).inv ≫ (p.iso X Y).inv ▷ Z := by
      simpa using p.inv_natural (p.iso X Y).inv (𝟙 Z)
    have hl : X ◁ (p.iso Y Z).inv ≫ (p.iso X (Y ⊗ Z)).inv =
        (p.iso X (Y ⊗ Z)).inv ≫ X ◁ (p.iso Y Z).inv := by
      simpa using p.inv_natural (𝟙 X) (p.iso Y Z).inv
    simp only [Iso.symm_hom]
    rw [reassoc_of% hr, hl]
    rw [← cancel_epi ((p.iso X Y).hom ▷ Z ≫ (p.iso (X ⊗ Y) Z).hom)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
    rw [← cancel_mono (X ◁ (p.iso Y Z).hom ≫ (p.iso X (Y ⊗ Z)).hom)]
    simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]
    exact (p.cocycle X Y Z).symm

/-- The automorphism of the unit object given by a twist. -/
def unitAut : 𝟙_ D ≅ 𝟙_ D :=
  (ρ_ (𝟙_ D)).symm ≪≫ p.iso (𝟙_ D) (𝟙_ D) ≪≫ ρ_ (𝟙_ D)

/-- The value of a twist at the unit object and `Z` is the unit automorphism whiskered. -/
theorem iso_unit_left (Z : D) : (p.iso (𝟙_ D) Z).hom = p.unitAut.hom ▷ Z := by
  have h := congrArg (· ≫ 𝟙_ D ◁ (λ_ Z).hom) (p.cocycle (𝟙_ D) (𝟙_ D) Z)
  simp only [Category.assoc, triangle] at h
  rw [← p.natural_left (ρ_ (𝟙_ D)).hom Z, ← p.natural_right (𝟙_ D) (λ_ Z).hom] at h
  simp only [← Category.assoc, cancel_mono] at h
  rw [← comp_whiskerRight, Category.assoc, ← MonoidalCategory.whiskerLeft_comp] at h
  -- the right hand side is the unit automorphism whiskered on the left
  have hc : (p.iso (𝟙_ D) (𝟙_ D)).hom ≫ (ρ_ (𝟙_ D)).hom =
      (ρ_ (𝟙_ D)).hom ≫ p.unitAut.hom := by
    simp [unitAut]
  rw [hc, comp_whiskerRight, ← triangle, Category.assoc, cancel_epi] at h
  have he : p.unitAut.hom ▷ Z =
      𝟙_ D ◁ ((λ_ Z).inv ≫ p.unitAut.hom ▷ Z ≫ (λ_ Z).hom) := by
    simp [id_whiskerLeft]
  rw [he, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_assoc] at h
  rw [id_whiskerLeft, id_whiskerLeft, cancel_epi, cancel_mono, cancel_mono] at h
  exact h.symm

/-- The value of a twist at `Z` and the unit object is the unit automorphism whiskered. -/
theorem iso_unit_right (Z : D) : (p.iso Z (𝟙_ D)).hom = Z ◁ p.unitAut.hom := by
  have h := congrArg (· ≫ Z ◁ (λ_ (𝟙_ D)).hom) (p.cocycle Z (𝟙_ D) (𝟙_ D))
  simp only [Category.assoc, triangle] at h
  rw [← p.natural_left (ρ_ Z).hom (𝟙_ D), ← p.natural_right Z (λ_ (𝟙_ D)).hom] at h
  simp only [← Category.assoc, cancel_mono] at h
  rw [← comp_whiskerRight, Category.assoc, ← MonoidalCategory.whiskerLeft_comp] at h
  have hc : (p.iso (𝟙_ D) (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom =
      (λ_ (𝟙_ D)).hom ≫ p.unitAut.hom := by
    simp [unitAut, unitors_equal]
  rw [hc, MonoidalCategory.whiskerLeft_comp, triangle_assoc] at h
  have he : Z ◁ p.unitAut.hom =
      ((ρ_ Z).inv ≫ Z ◁ p.unitAut.hom ≫ (ρ_ Z).hom) ▷ 𝟙_ D := by
    simp [whiskerRight_id]
  rw [he, ← comp_whiskerRight, Iso.hom_inv_id_assoc] at h
  rw [whiskerRight_id, whiskerRight_id, cancel_epi, cancel_mono, cancel_mono] at h
  exact h

/-- The unit automorphism of the inverse twist is the inverse of the unit automorphism. -/
theorem symm_unitAut_hom : p.symm.unitAut.hom = p.unitAut.inv := by
  simp [unitAut]

/-- The identity functor, as the underlying functor of the auto-equivalence of a twist. -/
def functor (_p : TensorTwist D) : D ⥤ D :=
  𝟭 D

/-- The twisted identity functor is monoidal, with the twist as tensor isomorphism. -/
instance monoidal : p.functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := p.unitAut.symm
      μIso := fun X Y => p.iso X Y
      μIso_hom_natural_left := fun f Z => p.natural_left f Z
      μIso_hom_natural_right := fun Z f => p.natural_right Z f
      associativity := p.cocycle
      left_unitality := fun X => by
        change (λ_ X).hom = p.unitAut.inv ▷ X ≫ (p.iso (𝟙_ D) X).hom ≫ (λ_ X).hom
        rw [p.iso_unit_left, inv_hom_whiskerRight_assoc]
      right_unitality := fun X => by
        change (ρ_ X).hom = X ◁ p.unitAut.inv ≫ (p.iso X (𝟙_ D)).hom ≫ (ρ_ X).hom
        rw [p.iso_unit_right, whiskerLeft_inv_hom_assoc] }

/-- The twisted identity functor is full. -/
instance : p.functor.Full :=
  inferInstanceAs (𝟭 D).Full

/-- The twisted identity functor is faithful. -/
instance : p.functor.Faithful :=
  inferInstanceAs (𝟭 D).Faithful

/-- The twisted identity functor is an equivalence. -/
instance : p.functor.IsEquivalence :=
  inferInstanceAs (𝟭 D).IsEquivalence

end TensorTwist

end TensorCat
