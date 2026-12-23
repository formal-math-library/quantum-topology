/-
Transformations of the identity of a commutative monoid.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.SingleObj

/-!
# Elements of a commutative monoid as transformations

A commutative monoid is a bicategory with one object. Its elements are the transformations of the
identity, and the invertible elements are the pseudonatural equivalences.

## Main definitions

* `StatementNotions.CentralTransformation.central x`: an element as a transformation.
* `StatementNotions.CentralTransformation.element f`: the element of a 1-morphism.
* `StatementNotions.CentralTransformation.appIso i X`: the component of an isomorphism of
  transformations.
-/

noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions.CentralTransformation

/-- A monoid as a bicategory with one object, its elements as 1-morphisms and only identities as
2-morphisms. -/
abbrev OneObject (N : Type) [Monoid N] := LocallyDiscrete (SingleObj N)

/-- The component of an isomorphism of transformations. -/
def appIso {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] {F G : B ⥤ᵖ C} {θ θ' : F ⟶ G}
    (i : θ ≅ θ') (X : B) : θ.app X ≅ θ'.app X where
  hom := i.hom.as.app X
  inv := i.inv.as.app X
  hom_inv_id := congrArg (fun m => m.as.app X) i.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app X) i.inv_hom_id

variable {N : Type} [CommMonoid N]

/-- An element of a commutative monoid as a transformation of the identity. -/
def central (x : N) : Pseudofunctor.id (OneObject N) ⟶ Pseudofunctor.id (OneObject N) where
  app _ := ⟨x⟩
  naturality f := eqToIso (congrArg Discrete.mk (mul_comm x f.as))
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- The element of a 1-morphism. -/
def element {a b : OneObject N} (f : a ⟶ b) : N :=
  f.as

/-- The element of a composite. -/
theorem element_comp {a b c : OneObject N} (f : a ⟶ b) (g : b ⟶ c) :
    element (f ≫ g) = element g * element f :=
  rfl

/-- Isomorphic 1-morphisms have the same element. -/
theorem element_eq_of_iso {a b : OneObject N} {f g : a ⟶ b} (i : f ≅ g) : element f = element g :=
  congrArg Discrete.as (LocallyDiscrete.eq_of_hom i.hom)

/-- An element is a pseudonatural equivalence if and only if it is invertible. -/
theorem isPseudonaturalEquivalence_central_iff (x : N) :
    Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence (central x) ↔ IsUnit x := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := h ⟨SingleObj.star N⟩
    have h₁ := element_eq_of_iso e.counit
    rw [he] at h₁
    exact .of_mul_eq_one _ h₁
  · rintro ⟨u, rfl⟩ a
    exact ⟨.mkOfAdjointifyCounit (f := ⟨(u : N)⟩) (g := ⟨((u⁻¹ : Nˣ) : N)⟩)
      (eqToIso (congrArg Discrete.mk u.inv_mul.symm)) (eqToIso (congrArg Discrete.mk u.mul_inv)),
      rfl⟩

end StatementNotions.CentralTransformation
