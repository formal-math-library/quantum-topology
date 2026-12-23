/-
Partial traces along the objects of a monoidal category with a cyclic trace.
-/
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Objects along which a trace can be taken partially

Let `C` be a monoidal preadditive category with a family `tr` of additive maps on the
endomorphisms of its objects that is cyclic, `tr (f ≫ g) = tr (g ≫ f)`.

* `TensorCat.HasRightPartialTrace tr Z`: every `g : Y ⊗ Z ⟶ X ⊗ Z` has a partial trace
  `h : Y ⟶ X` along `Z`, in the sense that `tr (f ▷ Z ≫ g) = tr (f ≫ h)` for all `f : X ⟶ Y`.
* `TensorCat.HasLeftPartialTrace tr W`: the same for `g : W ⊗ Y ⟶ W ⊗ X` and `W ◁ f`.

Both classes of objects contain the unit object and are closed under tensor products, direct
sums and retracts. A morphism `f` with `tr (f ≫ g) = 0` for all `g` keeps this property after
tensoring with such objects (`HasRightPartialTrace.trace_eq_zero`,
`HasLeftPartialTrace.trace_eq_zero`). An object with partial traces on the right and a natural
isomorphism `X ⊗ Z ≅ Z ⊗ X` has partial traces on the left
(`HasRightPartialTrace.hasLeftPartialTrace_of_iso`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {M : Type w} [AddCommMonoid M] (tr : ∀ X : C, (X ⟶ X) → M)

/-- The objects `Z` along which the trace `tr` can be taken partially on the right: every
`g : Y ⊗ Z ⟶ X ⊗ Z` has a partial trace `h : Y ⟶ X`, a morphism with
`tr (f ▷ Z ≫ g) = tr (f ≫ h)` for all `f : X ⟶ Y`. -/
def HasRightPartialTrace : ObjectProperty C := fun Z =>
  ∀ (X Y : C) (g : Y ⊗ Z ⟶ X ⊗ Z), ∃ h : Y ⟶ X, ∀ f : X ⟶ Y,
    tr (X ⊗ Z) (f ▷ Z ≫ g) = tr X (f ≫ h)

/-- The objects `W` along which the trace `tr` can be taken partially on the left: every
`g : W ⊗ Y ⟶ W ⊗ X` has a partial trace `h : Y ⟶ X`, a morphism with
`tr (W ◁ f ≫ g) = tr (f ≫ h)` for all `f : X ⟶ Y`. -/
def HasLeftPartialTrace : ObjectProperty C := fun W =>
  ∀ (X Y : C) (g : W ⊗ Y ⟶ W ⊗ X), ∃ h : Y ⟶ X, ∀ f : X ⟶ Y,
    tr (W ⊗ X) (W ◁ f ≫ g) = tr X (f ≫ h)

variable {tr}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Tensoring on the right with an object that has partial traces keeps the property that
`tr (f ≫ g) = 0` for all `g`. -/
theorem HasRightPartialTrace.trace_eq_zero {Z : C} (hZ : HasRightPartialTrace tr Z) {X Y : C}
    {f : X ⟶ Y} (hf : ∀ g : Y ⟶ X, tr X (f ≫ g) = 0) (g : Y ⊗ Z ⟶ X ⊗ Z) :
    tr (X ⊗ Z) (f ▷ Z ≫ g) = 0 := by
  obtain ⟨h, hh⟩ := hZ X Y g
  rw [hh, hf]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Tensoring on the left with an object that has partial traces keeps the property that
`tr (f ≫ g) = 0` for all `g`. -/
theorem HasLeftPartialTrace.trace_eq_zero {W : C} (hW : HasLeftPartialTrace tr W) {X Y : C}
    {f : X ⟶ Y} (hf : ∀ g : Y ⟶ X, tr X (f ≫ g) = 0) (g : W ⊗ Y ⟶ W ⊗ X) :
    tr (W ⊗ X) (W ◁ f ≫ g) = 0 := by
  obtain ⟨h, hh⟩ := hW X Y g
  rw [hh, hf]

variable (hcyc : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hadd : ∀ {X : C} (f g : X ⟶ X), tr X (f + g) = tr X f + tr X g)

include hcyc

omit [Preadditive C] [MonoidalPreadditive C] [AddCommMonoid M] in
/-- The objects along which a cyclic trace can be taken partially on the right contain the unit
object and are closed under tensor products. -/
theorem hasRightPartialTrace_isMonoidal : (HasRightPartialTrace tr).IsMonoidal where
  prop_unit := fun X Y g => ⟨(ρ_ Y).inv ≫ g ≫ (ρ_ X).hom, fun f => by
    have e : f ▷ 𝟙_ C ≫ g = (ρ_ X).hom ≫ (f ≫ (ρ_ Y).inv ≫ g) := by
      rw [MonoidalCategory.whiskerRight_id, Category.assoc, Category.assoc]
    rw [e, hcyc, Category.assoc, Category.assoc]⟩
  prop_tensor := fun Z₁ Z₂ h₁ h₂ X Y g => by
    obtain ⟨h', hh'⟩ := h₂ (X ⊗ Z₁) (Y ⊗ Z₁) ((α_ Y Z₁ Z₂).hom ≫ g ≫ (α_ X Z₁ Z₂).inv)
    obtain ⟨h, hh⟩ := h₁ X Y h'
    refine ⟨h, fun f => ?_⟩
    have e : f ▷ (Z₁ ⊗ Z₂) ≫ g =
        (α_ X Z₁ Z₂).inv ≫ ((f ▷ Z₁) ▷ Z₂ ≫ (α_ Y Z₁ Z₂).hom ≫ g) := by
      rw [MonoidalCategory.whiskerRight_tensor, Category.assoc, Category.assoc]
    rw [e, hcyc, Category.assoc, Category.assoc, hh' (f ▷ Z₁), hh f]

omit [Preadditive C] [MonoidalPreadditive C] [AddCommMonoid M] in
/-- The objects along which a cyclic trace can be taken partially on the right are closed
under retracts. -/
theorem hasRightPartialTrace_isStableUnderRetracts :
    (HasRightPartialTrace tr).IsStableUnderRetracts where
  of_retract := fun {Z' Z} r hZ X Y g' => by
    obtain ⟨h, hh⟩ := hZ X Y (Y ◁ r.r ≫ g' ≫ X ◁ r.i)
    refine ⟨h, fun f => ?_⟩
    rw [← hh f]
    have e : f ▷ Z ≫ Y ◁ r.r ≫ g' ≫ X ◁ r.i = X ◁ r.r ≫ ((f ▷ Z' ≫ g') ≫ X ◁ r.i) := by
      rw [← Category.assoc, ← whisker_exchange, Category.assoc, Category.assoc]
    rw [e, hcyc (X ◁ r.r), Category.assoc, ← MonoidalCategory.whiskerLeft_comp, r.retract,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]

omit [Preadditive C] [MonoidalPreadditive C] [AddCommMonoid M] in
/-- An object with partial traces on the right and a natural isomorphism `X ⊗ Z ≅ Z ⊗ X` has
partial traces on the left. -/
theorem HasRightPartialTrace.hasLeftPartialTrace_of_iso {Z : C} (hZ : HasRightPartialTrace tr Z)
    (β : ∀ X : C, X ⊗ Z ≅ Z ⊗ X)
    (hβ : ∀ {X Y : C} (f : X ⟶ Y), f ▷ Z ≫ (β Y).hom = (β X).hom ≫ Z ◁ f) :
    HasLeftPartialTrace tr Z := by
  intro X Y g
  obtain ⟨h, hh⟩ := hZ X Y ((β Y).hom ≫ g ≫ (β X).inv)
  refine ⟨h, fun f => ?_⟩
  have e : f ▷ Z ≫ (β Y).hom ≫ g ≫ (β X).inv = (β X).hom ≫ ((Z ◁ f ≫ g) ≫ (β X).inv) := by
    rw [← Category.assoc, hβ f, Category.assoc, Category.assoc]
  rw [← hh, e, hcyc (β X).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

include hadd in
/-- The objects along which a cyclic additive trace can be taken partially on the right are
closed under direct sums. -/
theorem HasRightPartialTrace.biprod {Z₁ Z₂ : C} (b : BinaryBicone Z₁ Z₂) (hb : b.IsBilimit)
    (h₁ : HasRightPartialTrace tr Z₁) (h₂ : HasRightPartialTrace tr Z₂) :
    HasRightPartialTrace tr b.pt := by
  intro X Y g
  obtain ⟨k₁, hk₁⟩ := h₁ X Y (Y ◁ b.inl ≫ g ≫ X ◁ b.fst)
  obtain ⟨k₂, hk₂⟩ := h₂ X Y (Y ◁ b.inr ≫ g ≫ X ◁ b.snd)
  refine ⟨k₁ + k₂, fun f => ?_⟩
  have e : f ▷ b.pt ≫ g = (f ▷ b.pt ≫ g ≫ X ◁ b.fst) ≫ X ◁ b.inl +
      (f ▷ b.pt ≫ g ≫ X ◁ b.snd) ≫ X ◁ b.inr := by
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← Preadditive.comp_add,
      ← MonoidalPreadditive.whiskerLeft_add, IsBilimit.binary_total hb,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have e₁ : X ◁ b.inl ≫ f ▷ b.pt ≫ g ≫ X ◁ b.fst = f ▷ Z₁ ≫ Y ◁ b.inl ≫ g ≫ X ◁ b.fst := by
    rw [← Category.assoc, whisker_exchange, Category.assoc]
  have e₂ : X ◁ b.inr ≫ f ▷ b.pt ≫ g ≫ X ◁ b.snd = f ▷ Z₂ ≫ Y ◁ b.inr ≫ g ≫ X ◁ b.snd := by
    rw [← Category.assoc, whisker_exchange, Category.assoc]
  rw [e, hadd, hcyc _ (X ◁ b.inl), hcyc _ (X ◁ b.inr), e₁, e₂, hk₁, hk₂, ← hadd,
    Preadditive.comp_add]

omit [Preadditive C] [MonoidalPreadditive C] [AddCommMonoid M] in
/-- The objects along which a cyclic trace can be taken partially on the left contain the unit
object and are closed under tensor products. -/
theorem hasLeftPartialTrace_isMonoidal : (HasLeftPartialTrace tr).IsMonoidal where
  prop_unit := fun X Y g => ⟨(λ_ Y).inv ≫ g ≫ (λ_ X).hom, fun f => by
    have e : 𝟙_ C ◁ f ≫ g = (λ_ X).hom ≫ (f ≫ (λ_ Y).inv ≫ g) := by
      rw [MonoidalCategory.id_whiskerLeft, Category.assoc, Category.assoc]
    rw [e, hcyc, Category.assoc, Category.assoc]⟩
  prop_tensor := fun W₁ W₂ h₁ h₂ X Y g => by
    obtain ⟨h', hh'⟩ := h₁ (W₂ ⊗ X) (W₂ ⊗ Y) ((α_ W₁ W₂ Y).inv ≫ g ≫ (α_ W₁ W₂ X).hom)
    obtain ⟨h, hh⟩ := h₂ X Y h'
    refine ⟨h, fun f => ?_⟩
    have e : (W₁ ⊗ W₂) ◁ f ≫ g =
        (α_ W₁ W₂ X).hom ≫ (W₁ ◁ W₂ ◁ f ≫ (α_ W₁ W₂ Y).inv ≫ g) := by
      rw [MonoidalCategory.tensor_whiskerLeft, Category.assoc, Category.assoc]
    rw [e, hcyc, Category.assoc, Category.assoc, hh' (W₂ ◁ f), hh f]

omit [Preadditive C] [MonoidalPreadditive C] [AddCommMonoid M] in
/-- The objects along which a cyclic trace can be taken partially on the left are closed under
retracts. -/
theorem hasLeftPartialTrace_isStableUnderRetracts :
    (HasLeftPartialTrace tr).IsStableUnderRetracts where
  of_retract := fun {W' W} r hW X Y g' => by
    obtain ⟨h, hh⟩ := hW X Y (r.r ▷ Y ≫ g' ≫ r.i ▷ X)
    refine ⟨h, fun f => ?_⟩
    rw [← hh f]
    have e : W ◁ f ≫ r.r ▷ Y ≫ g' ≫ r.i ▷ X = r.r ▷ X ≫ ((W' ◁ f ≫ g') ≫ r.i ▷ X) := by
      rw [← Category.assoc, whisker_exchange, Category.assoc, Category.assoc]
    rw [e, hcyc (r.r ▷ X), Category.assoc, ← MonoidalCategory.comp_whiskerRight, r.retract,
      MonoidalCategory.id_whiskerRight, Category.comp_id]

include hadd in
/-- The objects along which a cyclic additive trace can be taken partially on the left are
closed under direct sums. -/
theorem HasLeftPartialTrace.biprod {W₁ W₂ : C} (b : BinaryBicone W₁ W₂) (hb : b.IsBilimit)
    (h₁ : HasLeftPartialTrace tr W₁) (h₂ : HasLeftPartialTrace tr W₂) :
    HasLeftPartialTrace tr b.pt := by
  intro X Y g
  obtain ⟨k₁, hk₁⟩ := h₁ X Y (b.inl ▷ Y ≫ g ≫ b.fst ▷ X)
  obtain ⟨k₂, hk₂⟩ := h₂ X Y (b.inr ▷ Y ≫ g ≫ b.snd ▷ X)
  refine ⟨k₁ + k₂, fun f => ?_⟩
  have e : b.pt ◁ f ≫ g = (b.pt ◁ f ≫ g ≫ b.fst ▷ X) ≫ b.inl ▷ X +
      (b.pt ◁ f ≫ g ≫ b.snd ▷ X) ≫ b.inr ▷ X := by
    simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight, ← Preadditive.comp_add,
      ← MonoidalPreadditive.add_whiskerRight, IsBilimit.binary_total hb,
      MonoidalCategory.id_whiskerRight, Category.comp_id]
  have e₁ : b.inl ▷ X ≫ b.pt ◁ f ≫ g ≫ b.fst ▷ X = W₁ ◁ f ≫ b.inl ▷ Y ≫ g ≫ b.fst ▷ X := by
    rw [← Category.assoc, ← whisker_exchange, Category.assoc]
  have e₂ : b.inr ▷ X ≫ b.pt ◁ f ≫ g ≫ b.snd ▷ X = W₂ ◁ f ≫ b.inr ▷ Y ≫ g ≫ b.snd ▷ X := by
    rw [← Category.assoc, ← whisker_exchange, Category.assoc]
  rw [e, hadd, hcyc _ (b.inl ▷ X), hcyc _ (b.inr ▷ X), e₁, e₂, hk₁, hk₂, ← hadd,
    Preadditive.comp_add]

end TensorCat
