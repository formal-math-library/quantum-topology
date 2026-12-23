/-
Abelian groups with signs, and homomorphisms modulo signs.
-/
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.CategoryTheory.Endomorphism

/-!
# Abelian groups modulo signs

Floer homology over the integers is natural up to one sign for each spin structure.  So its groups
are objects of a category of abelian groups with some involutions, the *signs*.  The morphisms are
homomorphisms that carry signs to signs, and homomorphisms that differ by a sign are one morphism.

## Main definitions

* `RefinedNotions.SignedNaturality.SignedGroup`: abelian groups with signs.
* `RefinedNotions.SignedNaturality.SignedGroup.homMk`: the morphism of a homomorphism.

## Main results

* `RefinedNotions.SignedNaturality.SignedGroup.homMk_eq_iff`: equality of morphisms.
* `RefinedNotions.SignedNaturality.SignedGroup.mono_homMk`: injective homomorphisms.
-/

open CategoryTheory

universe u

namespace RefinedNotions.SignedNaturality

/-- An abelian group with a monoid of involutions, its *signs*. -/
structure SignedGroup where
  /-- The group. -/
  carrier : Type u
  /-- The addition. -/
  [group : AddCommGroup carrier]
  /-- The signs. -/
  signs : Submonoid (AddMonoid.End carrier)
  apply_apply : ∀ δ ∈ signs, ∀ x, δ (δ x) = x

namespace SignedGroup

instance (A : SignedGroup.{u}) : AddCommGroup A.carrier := A.group

variable {A B D : SignedGroup.{u}}

/-- The homomorphism `f` carries signs to signs. -/
def IsSigned (A B : SignedGroup.{u}) (f : A.carrier →+ B.carrier) : Prop :=
  ∀ ε ∈ B.signs, ∃ δ ∈ A.signs, ∀ x, ε (f x) = f (δ x)

/-- Two homomorphisms differ by a sign. -/
def homSetoid (A B : SignedGroup.{u}) : Setoid {f : A.carrier →+ B.carrier // IsSigned A B f} where
  r f g := ∃ δ ∈ A.signs, ∀ x, g.1 x = f.1 (δ x)
  iseqv :=
    { refl _ := ⟨1, A.signs.one_mem, fun _ => rfl⟩
      symm := fun {f _} ⟨δ, hδ, h⟩ =>
        ⟨δ, hδ, fun x => (congrArg f.1 (A.apply_apply δ hδ x)).symm.trans (h _).symm⟩
      trans := fun ⟨δ, hδ, h⟩ ⟨ε, hε, h'⟩ =>
        ⟨δ * ε, A.signs.mul_mem hδ hε, fun x => (h' x).trans (h _)⟩ }

/-- Composites carry signs to signs. -/
theorem IsSigned.comp {f : A.carrier →+ B.carrier} {g : B.carrier →+ D.carrier}
    (hg : IsSigned B D g) (hf : IsSigned A B f) : IsSigned A D (g.comp f) := fun ε hε =>
  have ⟨δ, hδ, h⟩ := hg ε hε
  have ⟨γ, hγ, h'⟩ := hf δ hδ
  ⟨γ, hγ, fun x => (h _).trans (congrArg g (h' x))⟩

/-- The identity carries signs to signs. -/
theorem isSigned_id (A : SignedGroup.{u}) : IsSigned A A (.id _) :=
  fun ε hε => ⟨ε, hε, fun _ => rfl⟩

instance : Category SignedGroup.{u} where
  Hom A B := Quotient (homSetoid A B)
  id A := Quotient.mk _ ⟨.id _, A.isSigned_id⟩
  comp := Quotient.map₂ (fun f g => ⟨g.1.comp f.1, g.2.comp f.2⟩)
    fun f f' ⟨δ, hδ, h⟩ g g' ⟨ε, hε, h'⟩ =>
      have ⟨γ, hγ, e⟩ := f.2 ε hε
      ⟨γ * δ, Submonoid.mul_mem _ hγ hδ, fun x => (h' _).trans (congrArg g.1
        ((congrArg ε (h x)).trans (e _)))⟩
  id_comp := by
    rintro A B ⟨f⟩
    rfl
  comp_id := by
    rintro A B ⟨f⟩
    rfl
  assoc := by
    rintro A B D E ⟨f⟩ ⟨g⟩ ⟨h⟩
    rfl

/-- The morphism of a homomorphism. -/
def homMk (f : A.carrier →+ B.carrier) (hf : IsSigned A B f) : A ⟶ B :=
  Quotient.mk _ ⟨f, hf⟩

/-- Every morphism is that of a homomorphism. -/
theorem exists_homMk (φ : A ⟶ B) : ∃ f hf, homMk f hf = φ := by
  obtain ⟨f, hf⟩ := φ
  exact ⟨f, hf, rfl⟩

/-- **Equality of morphisms**: the homomorphisms differ by a sign. -/
theorem homMk_eq_iff {f g : A.carrier →+ B.carrier} {hf hg} :
    homMk f hf = homMk g hg ↔ ∃ δ ∈ A.signs, ∀ x, g x = f (δ x) :=
  Quotient.eq (r := homSetoid A B)

/-- Composites. -/
theorem homMk_comp {f : A.carrier →+ B.carrier} {g : B.carrier →+ D.carrier} (hf hg) :
    homMk f hf ≫ homMk g hg = homMk (g.comp f) (hg.comp hf) :=
  rfl

/-- **Injective homomorphisms** are monomorphisms. -/
theorem mono_homMk {f : A.carrier →+ B.carrier} {hf} (h : Function.Injective f) :
    Mono (homMk f hf) where
  right_cancellation := by
    rintro D ⟨g⟩ ⟨g'⟩ e
    obtain ⟨δ, hδ, e⟩ := homMk_eq_iff.1 e
    exact homMk_eq_iff.2 ⟨δ, hδ, fun x => h (e x)⟩

/-- **Inverse homomorphisms** that carry signs to signs are isomorphisms. -/
def isoMk (e : A.carrier ≃+ B.carrier) (h : IsSigned A B e) (h' : IsSigned B A e.symm) : A ≅ B where
  hom := homMk e h
  inv := homMk e.symm h'
  hom_inv_id := homMk_eq_iff.2 ⟨1, A.signs.one_mem, fun x => (e.symm_apply_apply x).symm⟩
  inv_hom_id := homMk_eq_iff.2 ⟨1, B.signs.one_mem, fun x => (e.apply_symm_apply x).symm⟩

end SignedGroup

end RefinedNotions.SignedNaturality
