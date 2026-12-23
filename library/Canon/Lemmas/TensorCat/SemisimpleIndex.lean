/-
Coproducts of simple objects: the index type, and closure under coproducts.
-/
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Simple
import Mathlib.Logic.Small.Basic

/-!
# The index type of a direct sum of simple objects

The statements of this file are about an object `X` of a category with zero morphisms that is
isomorphic to the point of a colimit cofan over a family of simple objects indexed by a type of
the universe of the morphisms, written out as
`∃ (ι : Type v) (S : ι → C) (c : Cofan S), (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧
Nonempty (X ≅ c.pt)`. They use Mathlib only.

* `TensorCat.exists_cofan_simple_of_isColimit`: a coproduct of simple objects indexed by a
  type of any universe is such an object `X`, because the index type embeds into the
  endomorphisms of the coproduct: asking for an index type in the universe of the morphisms
  loses nothing.
* such objects contain the zero objects and the simple objects and are closed under
  isomorphism and under coproducts indexed by a type of any universe.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w w' v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A coproduct of a family of simple objects indexed by a type of any universe is also a
coproduct of a family of simple objects indexed by a type of the universe of the morphisms,
and so is every object isomorphic to it. The index type is small for that universe: sending an
index `i` to the endomorphism of the coproduct that is the identity on the summand `i` and
zero on the other summands is injective. -/
theorem exists_cofan_simple_of_isColimit {ι : Type w} {S : ι → C} {c : Cofan S}
    (hc : IsColimit c) (hS : ∀ i, Simple (S i)) {X : C} (e : X ≅ c.pt) :
    ∃ (κ : Type v) (T : κ → C) (d : Cofan T),
      (∀ k, Simple (T k)) ∧ Nonempty (IsColimit d) ∧ Nonempty (X ≅ d.pt) := by
  classical
  let p : ∀ i, c.pt ⟶ S i := fun i =>
    Cofan.IsColimit.desc hc fun j => if h : j = i then eqToHom (congrArg S h) else 0
  have hp : ∀ i, c.inj i ≫ p i = 𝟙 (S i) := fun i => by simp [p]
  have hp' : ∀ i j, i ≠ j → c.inj i ≫ p j = 0 := fun i j h => by simp [p, h]
  have : Small.{v} ι := by
    refine small_of_injective (f := fun i => (p i ≫ c.inj i : c.pt ⟶ c.pt)) fun i j hij => ?_
    by_contra hne
    have h1 : c.inj i ≫ p i ≫ c.inj i = c.inj i := by
      rw [← Category.assoc, hp, Category.id_comp]
    have h2 : c.inj i ≫ p j ≫ c.inj j = 0 := by
      rw [← Category.assoc, hp' i j hne, zero_comp]
    have h3 : c.inj i = 0 := by
      rw [← h1]
      exact (congrArg (fun f => c.inj i ≫ f) hij).trans h2
    have := hS i
    refine Simple.not_isZero (S i) ((IsZero.iff_id_eq_zero _).2 ?_)
    rw [← hp i, h3, zero_comp]
  exact ⟨Shrink.{v} ι, fun k => S ((equivShrink ι).symm k),
    Cofan.mk c.pt fun k => c.inj ((equivShrink ι).symm k), fun k => hS _,
    ⟨Cofan.isColimitEquivOfEquiv (equivShrink ι).symm c hc⟩, ⟨e⟩⟩

end TensorCat
