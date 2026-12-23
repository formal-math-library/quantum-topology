import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Free.Coherence

/-!
# Tensor powers of an object

The tensor powers of an object of a monoidal category are the values of a monoidal functor from the
natural numbers.  No braiding is needed: the isomorphisms come from the free monoidal category on
one object, where all diagrams commute.

## Main definitions

* `MainEquivalence.freePower n`: the power of the generator of the free monoidal category.

## Main results

* `MainEquivalence.exists_powers`: a monoidal functor from `ℕ` with a given value at one.
-/

universe v₁ u₁

open CategoryTheory MonoidalCategory

namespace MainEquivalence

/-- The powers of the generator of the free monoidal category on one object. -/
def freePower : ℕ → FreeMonoidalCategory Unit
  | 0 => 𝟙_ _
  | n + 1 => freePower n ⊗ .of ()

/-- The product of two powers of the generator. -/
def freePowerTensor (m : ℕ) : (n : ℕ) → (freePower m ⊗ freePower n ≅ freePower (m + n))
  | 0 => ρ_ _
  | n + 1 => (α_ _ _ _).symm ≪≫ whiskerRightIso (freePowerTensor m n) _

/-- **A monoidal functor from the natural numbers** with a given value at one. -/
theorem exists_powers {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (X : C) :
    ∃ F : Discrete ℕ ⥤ C, Nonempty F.Monoidal ∧ Nonempty (F.obj ⟨1⟩ ≅ X) := by
  have := (Functor.CoreMonoidal.mk (F := Discrete.functor freePower) (Iso.refl _)
    (fun a b => freePowerTensor a.as b.as) (fun _ _ => Subsingleton.elim _ _)
    (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => Subsingleton.elim _ _) fun _ => Subsingleton.elim _ _).toMonoidal
  exact ⟨Discrete.functor freePower ⋙ FreeMonoidalCategory.project fun _ => X, ⟨inferInstance⟩,
    ⟨λ_ X⟩⟩

end MainEquivalence
