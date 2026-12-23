import Canon.Other.Proofs.Lemmas.HigherCategory.Codiscrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
# Nerves of codiscrete categories as contractible spaces

The nerve of the codiscrete category is functorial in the set of objects and sends each map out of
a nonempty set to a weak equivalence. So a set with a group action gives a diagram of contractible
spaces, with no fixed vertex when the action has no fixed point.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon

namespace codiscreteSpace

variable {S T : Type}

/-- The map of nerves of codiscrete categories given by a function. -/
def map (f : S → T) : nerve (Codiscrete S) ⟶ nerve (Codiscrete T) :=
  lift fun x ↦ f (Codiscrete.equivFun x 0)

/-- It respects identities. -/
lemma map_id : map (id : S → S) = 𝟙 _ := hom_ext ((vertices_lift _).trans (funext fun _ ↦ rfl))

/-- It respects composition. -/
lemma map_comp {U : Type} (f : S → T) (g : T → U) : map f ≫ map g = map (g ∘ f) :=
  hom_ext (funext fun x ↦ by
    rw [vertices_comp, map, map, map, vertices_lift, vertices_lift]
    exact congrArg g (congrFun (vertices_lift fun x ↦ f (Codiscrete.equivFun x 0)) x))

/-- The nerve of the codiscrete category, as a functor. -/
def functor : Type ⥤ SSet.{0} where
  obj S := nerve (Codiscrete S)
  map f := map f
  map_id _ := map_id
  map_comp f g := (map_comp f g).symm

/-- Two maps into the nerve of a codiscrete category are homotopic. -/
noncomputable def homotopy {X : SSet.{0}} (u v : X ⟶ nerve (Codiscrete T)) : SSet.Homotopy u v where
  h := lift fun p : (X ⊗ Δ[1]) _⦋0⦌ ↦
    if SSet.stdSimplex.obj₀Equiv p.2 = 0 then vertices u p.1 else vertices v p.1
  h₀ := hom_ext (funext fun x ↦ by rw [vertices_comp, vertices_lift]; exact if_pos rfl)
  rel := hom_ext (funext fun ⟨⟨_, h⟩, _⟩ ↦ h.elim)
  h₁ := hom_ext (funext fun x ↦ by
    rw [vertices_comp, vertices_lift]
    exact if_neg (show ¬ (1 : Fin 2) = 0 by decide))

/-- A map of nerves of codiscrete categories out of a nonempty one is a weak equivalence. -/
lemma isWeakEquivalence_map [Nonempty S] (f : S → T) : IsWeakEquivalence (map f) :=
  .of_homotopy_inverse _ (map fun _ ↦ Classical.arbitrary S) (homotopy _ _) (homotopy _ _)

/-- The two points with the action of their permutations, as a diagram of contractible spaces. -/
abbrev swapDiagram : SingleObj (Equiv.Perm Bool) ⥤ SSet.{0} :=
  ({ obj := fun _ ↦ Bool, map := fun g ↦ ↾(⇑(show Equiv.Perm Bool from g)) } :
    SingleObj (Equiv.Perm Bool) ⥤ Type) ⋙ functor

end codiscreteSpace

end Canon
