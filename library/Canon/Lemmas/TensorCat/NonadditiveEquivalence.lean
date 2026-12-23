/-
An equivalence of linear categories that respects scalars and is not additive.
-/
import Canon.Lemmas.RingTheory.SameProducts
import Canon.Lemmas.TensorCat.TrivialAction
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.SingleObj

/-!
# Additivity of linear functors

Over the field with two elements the polynomials in one and in two variables have the same products.
As linear categories with one object they are equivalent by a functor that respects scalars, and by no
additive functor.  So additivity is a condition of its own for equivalences of linear categories that
have no direct sums, and for equivalences of module categories, as every monoidal category acts
trivially on the two.

## Main definitions and results

* `TensorCat.linearSingleObj`: an algebra as a linear category with one object.
* `TensorCat.exists_linear_equivalence_polynomial`: the functor that respects scalars.
* `TensorCat.not_exists_additive_equivalence_polynomial`: no functor is additive.
* `TensorCat.leftLinearOfTrivial`, `TensorCat.rightLinearOfTrivial`: functors between trivial actions.
-/

open CategoryTheory MonoidalCategory Polynomial

namespace TensorCat

/-- An algebra as a linear category with one object. -/
@[instance_reducible]
def linearSingleObj (k A : Type*) [CommSemiring k] [Ring A] [Algebra k A] :
    Linear k (SingleObj A) where
  homModule _ _ := inferInstanceAs (Module k A)
  smul_comp _ _ _ r f g := mul_smul_comm r (g : A) f
  comp_smul _ _ _ f r g := smul_mul_assoc r (g : A) f

attribute [local instance] linearSingleObj

/-- The polynomials in one and in two variables over the field with two elements are equivalent by a
functor that respects scalars. -/
theorem exists_linear_equivalence_polynomial :
    ∃ F : SingleObj (ZMod 2)[X] ⥤ SingleObj (ZMod 2)[X][X], F.Linear (ZMod 2) ∧ F.IsEquivalence := by
  obtain ⟨e⟩ := nonempty_mulEquiv_and_isEmpty_ringEquiv.1
  refine ⟨e.toSingleObjEquiv.functor, ⟨fun {_ _} (f : (ZMod 2)[X]) r => ?_⟩, inferInstance⟩
  change e (r • f) = r • e f
  obtain rfl | rfl : r = 0 ∨ r = 1 := by revert r; decide
  · rw [zero_smul, zero_smul, map_zero]
  · rw [one_smul, one_smul]

/-- They are equivalent by no additive functor. -/
theorem not_exists_additive_equivalence_polynomial :
    ¬ ∃ F : SingleObj (ZMod 2)[X] ⥤ SingleObj (ZMod 2)[X][X], F.Additive ∧ F.IsEquivalence := by
  rintro ⟨F, _, _⟩
  let x := SingleObj.star (ZMod 2)[X]
  exact nonempty_mulEquiv_and_isEmpty_ringEquiv.2.false
    { (Functor.FullyFaithful.ofFullyFaithful F).homEquiv (X := x) (Y := x) with
      map_mul' := fun f g => F.map_comp (X := x) (Y := x) (Z := x) g f
      map_add' := fun f g => F.map_add (X := x) (Y := x) (f := f) (g := g) }

section Trivial

variable (C : Type*) [Category* C] [MonoidalCategory C] {M N : Type*} [Category* M] [Category* N]
  (F : M ⥤ N)

/-- A functor is a module functor for the trivial left actions. -/
@[instance_reducible]
def leftLinearOfTrivial :
    letI := trivialLeftAction C M
    letI := trivialLeftAction C N
    F.LeftLinear C :=
  letI := trivialLeftAction C M
  letI := trivialLeftAction C N
  { μₗ := fun _ m => 𝟙 (F.obj m)
    δₗ := fun _ m => 𝟙 (F.obj m)
    μₗ_naturality_left := fun _ m => congrArg _ (F.map_id m).symm
    μₗ_naturality_right := fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
    μₗ_associativity := fun _ _ m => congrArg _ ((F.map_id m).trans (Category.id_comp _).symm)
    μₗ_unitality := fun m => ((Category.id_comp _).trans (F.map_id m)).symm
    δₗ_naturality_left := fun _ m => congrArg (· ≫ _) (F.map_id m)
    δₗ_naturality_right := fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
    δₗ_associativity := fun _ _ m =>
      congrArg₂ (· ≫ ·) (F.map_id m).symm (Category.id_comp _).symm
    δₗ_unitality_inv := fun m => ((Category.comp_id _).trans (F.map_id m)).symm
    μₗ_comp_δₗ := fun _ _ => Category.id_comp _
    δₗ_comp_μₗ := fun _ _ => Category.id_comp _ }

/-- A functor is a module functor for the trivial right actions. -/
@[instance_reducible]
def rightLinearOfTrivial :
    letI := trivialRightAction C M
    letI := trivialRightAction C N
    F.RightLinear C :=
  letI := trivialRightAction C M
  letI := trivialRightAction C N
  { μᵣ := fun m _ => 𝟙 (F.obj m)
    δᵣ := fun m _ => 𝟙 (F.obj m)
    μᵣ_naturality_right := fun m _ _ _ => congrArg _ (F.map_id m).symm
    μᵣ_naturality_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
    μᵣ_associativity := fun m _ _ => congrArg _ ((F.map_id m).trans (Category.id_comp _).symm)
    μᵣ_unitality := fun m => ((Category.id_comp _).trans (F.map_id m)).symm
    δᵣ_naturality_right := fun m _ _ _ => congrArg (· ≫ _) (F.map_id m)
    δᵣ_naturality_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
    δᵣ_associativity := fun m _ _ =>
      congrArg₂ (· ≫ ·) (F.map_id m).symm (Category.id_comp _).symm
    δᵣ_unitality_inv := fun m => ((Category.comp_id _).trans (F.map_id m)).symm
    μᵣ_comp_δᵣ := fun _ _ => Category.id_comp _
    δᵣ_comp_μᵣ := fun _ _ => Category.id_comp _ }

end Trivial

end TensorCat
