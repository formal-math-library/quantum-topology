/-
The functor from vector spaces to the representations of a monoid that lets the monoid act
trivially, and the sign representation of the group with two elements.
-/
import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.RepParity
import Canon.Lemmas.TensorCat.Vec

/-!
# The trivial action functor

For a field `k` and a monoid `G`, `TensorCat.RepParity.trivialActionFunctor k G` sends a
finite-dimensional vector space to the representation of `G` on it in which every element
acts as the identity: the inclusion of the vector spaces in the representations of `G`.  It
is a monoidal functor (`trivialActionFunctorMonoidal`).

For the group `ℤˣ = {1, -1}` with two elements its values are even, so that, when `2 ≠ 0`,
every morphism to a value from the sign representation vanishes; the sign representation is
a simple object.

This file supplies models for tests.
-/

open CategoryTheory MonoidalCategory Limits

universe u v

noncomputable section

namespace TensorCat.RepParity

/-- The functor from the finite-dimensional vector spaces over `k` to the finite-dimensional
representations of the monoid `G` that lets every element of `G` act as the identity. -/
def trivialActionFunctor (k : Type u) [Field k] (G : Type v) [Monoid G] :
    FGModuleCat.{u} k ⥤ FDRep k G where
  obj X := Action.trivial G X
  map f := ⟨f, fun g => by
    change 𝟙 _ ≫ f = f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]⟩

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The trivial action functor is monoidal, with identity structure morphisms. -/
@[instance_reducible]
def trivialActionFunctorMonoidal (k : Type u) [Field k] (G : Type v) [Monoid G] :
    (trivialActionFunctor k G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (Iso.refl _) (fun g => by
        change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
        rw [Category.id_comp, Category.comp_id]
        rfl)
      μIso := fun X Y => Action.mkIso (Iso.refl _) (fun g => by
        change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
        rw [Category.id_comp, Category.comp_id]
        change (𝟙 X ⊗ₘ 𝟙 Y) = 𝟙 _
        simp)
      μIso_hom_natural_left := fun f Z => by
        apply Action.Hom.ext
        change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
        rw [Category.id_comp, Category.comp_id]
        rfl
      μIso_hom_natural_right := fun Z f => by
        apply Action.Hom.ext
        change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
        rw [Category.id_comp, Category.comp_id]
        rfl
      associativity := fun X Y Z => by
        apply Action.Hom.ext
        simp [trivialActionFunctor]
      left_unitality := fun X => by
        apply Action.Hom.ext
        simp [trivialActionFunctor]
      right_unitality := fun X => by
        apply Action.Hom.ext
        simp [trivialActionFunctor] }

variable {k : Type u} [Field k]

/-- In a value of the trivial action functor every element acts as the identity. -/
theorem trivialActionFunctor_ρ_apply (G : Type v) [Monoid G] (X : FGModuleCat.{u} k) (g : G)
    (x : X) : ((trivialActionFunctor k G).obj X).ρ g x = x :=
  rfl

/-- The values of the trivial action functor for the group with two elements are even. -/
theorem parity_trivialActionFunctor (X : FGModuleCat.{u} k) :
    parity k 1 ((trivialActionFunctor k ℤˣ).obj X) := fun v => by
  rw [signChar_one, one_smul]
  rfl

variable (k)

/-- The sign representation of the group with two elements on the line `k`. -/
abbrev signRep : FDRep k ℤˣ := scalarRep k (charOf k (-1)) k

/-- The sign representation is a simple object. -/
theorem simple_signRep : Simple (signRep k) :=
  fdRep_simple_of_simple_forget _
    (fgModuleCat_simple_of_finrank_eq_one (V := (signRep k).V) (Module.finrank_self k))

variable {k}

/-- When `2 ≠ 0`, every morphism from the sign representation to a representation with
trivial action vanishes. -/
theorem hom_signRep_trivialActionFunctor_eq_zero (h2 : (2 : k) ≠ 0) (X : FGModuleCat.{u} k)
    (f : signRep k ⟶ (trivialActionFunctor k ℤˣ).obj X) : f = 0 :=
  hom_eq_zero_of_parity_ne h2 (by decide) (parity_scalarRep k (-1) k)
    (parity_trivialActionFunctor X) f

end TensorCat.RepParity
