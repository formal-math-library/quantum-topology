import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Representations that are trivial on a set of group elements

For a monoid `G` acting on objects of a category `V`, the objects of `Action V G` on which
every element of a given set `N ⊆ G` acts as the identity form a class of objects that
contains the unit, and is closed under tensor products, retracts (direct summands),
isomorphisms and finite direct sums.  For `V` the finite dimensional vector spaces over a
field and `N` a normal subgroup of a group `G` these are the representations of `G / N`
inside the representations of `G`.

This file contains no notions: it supplies a real example for tests of subcategories of
tensor categories, and the sign action of a group of order two as an object outside the
class.
-/

namespace TensorCat.Witnesses

open CategoryTheory Limits MonoidalCategory

universe w v u

variable {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]

/-- The class of objects of `Action V G` on which every element of `N` acts as the
identity. -/
def trivialOn (N : Set G) : ObjectProperty (Action V G) :=
  fun X => ∀ n ∈ N, X.ρ n = 𝟙 X.V

/-- Membership in `trivialOn N`, unfolded. -/
theorem trivialOn_iff (N : Set G) (X : Action V G) :
    trivialOn N X ↔ ∀ n ∈ N, X.ρ n = 𝟙 X.V :=
  Iff.rfl

/-- Nothing is required of the action when the set is empty. -/
theorem trivialOn_empty : trivialOn (V := V) (∅ : Set G) = ⊤ := by
  ext X
  simp [trivialOn_iff]

/-- A larger set of elements acting trivially gives a smaller class of objects. -/
theorem trivialOn_anti {N M : Set G} (h : N ⊆ M) : trivialOn (V := V) M ≤ trivialOn N :=
  fun _ hX n hn => hX n (h hn)

/-- A retract of an object on which `N` acts trivially has the same property. -/
theorem trivialOn_of_retract (N : Set G) {X Y : Action V G} (r : Retract X Y)
    (hY : trivialOn N Y) : trivialOn N X := by
  intro n hn
  have h1 : X.ρ n ≫ r.i.hom = r.i.hom := by
    rw [r.i.comm n, hY n hn, Category.comp_id]
  have h2 : r.i.hom ≫ r.r.hom = 𝟙 X.V := by
    rw [← Action.comp_hom, r.retract, Action.id_hom]
  calc X.ρ n = X.ρ n ≫ r.i.hom ≫ r.r.hom := by rw [h2, Category.comp_id]
    _ = r.i.hom ≫ r.r.hom := by rw [← Category.assoc, h1]
    _ = 𝟙 X.V := h2

/-- The class `trivialOn N` is closed under retracts. -/
instance trivialOn_isStableUnderRetracts (N : Set G) :
    (trivialOn (V := V) N).IsStableUnderRetracts where
  of_retract r hY := trivialOn_of_retract N r hY

/-- The class `trivialOn N` is closed under isomorphisms. -/
theorem trivialOn_of_iso (N : Set G) {X Y : Action V G} (e : X ≅ Y)
    (hX : trivialOn N X) : trivialOn N Y :=
  trivialOn_of_retract N e.symm.retract hX

section Monoidal

variable [MonoidalCategory V]

/-- Every element acts trivially on the unit object. -/
theorem trivialOn_unit (N : Set G) : trivialOn N (𝟙_ (Action V G)) :=
  fun _ _ => Action.tensorUnit_ρ

/-- If `N` acts trivially on two objects, it acts trivially on their tensor product. -/
theorem trivialOn_tensor (N : Set G) {X Y : Action V G} (hX : trivialOn N X)
    (hY : trivialOn N Y) : trivialOn N (X ⊗ Y) := by
  intro n hn
  rw [Action.tensor_ρ, hX n hn, hY n hn]
  exact MonoidalCategory.id_tensorHom_id X.V Y.V

/-- The class `trivialOn N` contains the unit object and is closed under tensor products. -/
instance trivialOn_isMonoidal (N : Set G) : (trivialOn (V := V) N).IsMonoidal where
  prop_unit := trivialOn_unit N
  prop_tensor _ _ hX hY := trivialOn_tensor N hX hY

end Monoidal

section Preadditive

variable [Preadditive V]

/-- If `N` acts trivially on each member of a finite family, it acts trivially on every
direct sum of the family. -/
theorem trivialOn_bicone (N : Set G) {J : Type*} [Fintype J] {X : J → Action V G}
    (b : Bicone X) (hb : b.IsBilimit) (hX : ∀ j, trivialOn N (X j)) : trivialOn N b.pt := by
  classical
  intro n hn
  have total : ∑ j : J, (b.π j).hom ≫ (b.ι j).hom = 𝟙 b.pt.V := by
    have h := congrArg Action.Hom.hom (IsBilimit.total hb)
    rw [Action.sum_hom] at h
    simpa using h
  have key : ∀ j, b.pt.ρ n ≫ (b.π j).hom = (b.π j).hom := by
    intro j
    rw [(b.π j).comm n, hX j n hn, Category.comp_id]
  calc b.pt.ρ n = b.pt.ρ n ≫ ∑ j : J, (b.π j).hom ≫ (b.ι j).hom := by
        rw [total, Category.comp_id]
    _ = ∑ j : J, (b.π j).hom ≫ (b.ι j).hom := by
        rw [Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Category.assoc, key j]
    _ = 𝟙 b.pt.V := total

/-- If `N` acts trivially on two objects, it acts trivially on every direct sum of the two. -/
theorem trivialOn_binaryBicone (N : Set G) {X Y : Action V G} (b : BinaryBicone X Y)
    (hb : b.IsBilimit) (hX : trivialOn N X) (hY : trivialOn N Y) : trivialOn N b.pt := by
  intro n hn
  have total : b.fst.hom ≫ b.inl.hom + b.snd.hom ≫ b.inr.hom = 𝟙 b.pt.V := by
    have h := congrArg Action.Hom.hom (IsBilimit.binary_total hb)
    simpa using h
  have h1 : b.pt.ρ n ≫ b.fst.hom = b.fst.hom := by
    rw [b.fst.comm n, hX n hn, Category.comp_id]
  have h2 : b.pt.ρ n ≫ b.snd.hom = b.snd.hom := by
    rw [b.snd.comm n, hY n hn, Category.comp_id]
  calc b.pt.ρ n = b.pt.ρ n ≫ (b.fst.hom ≫ b.inl.hom + b.snd.hom ≫ b.inr.hom) := by
        rw [total, Category.comp_id]
    _ = b.fst.hom ≫ b.inl.hom + b.snd.hom ≫ b.inr.hom := by
        rw [Preadditive.comp_add, ← Category.assoc, h1, ← Category.assoc, h2]
    _ = 𝟙 b.pt.V := total

/-- The zero objects of `Action V G` are acted on trivially by every set. -/
theorem trivialOn_of_isZero (N : Set G) {X : Action V G} (hX : IsZero X) : trivialOn N X := by
  intro n hn
  have h : IsZero X.V := by
    have := (Action.forget V G).map_isZero hX
    exact this
  exact h.eq_of_src _ _

/-- The sign action of the two units `1`, `-1` of `ℤ` on an object `X` of a preadditive
category: the unit `u` acts as `u • 𝟙 X`, so `-1` acts as `-𝟙 X`. -/
def signAction (X : V) : Action V ℤˣ where
  V := X
  ρ := ((Int.castRingHom (End X) : ℤ →+* End X) : ℤ →* End X).comp (Units.coeHom ℤ)

/-- The unit `-1` acts on the sign action as minus the identity. -/
theorem signAction_ρ_neg_one (X : V) : (signAction X).ρ (-1) = -𝟙 X := by
  change ((Int.castRingHom (End X)) ((-1 : ℤˣ) : ℤ) : End X) = -𝟙 X
  simp

/-- The sign action on `X` is not trivial on `-1` as soon as `𝟙 X + 𝟙 X ≠ 0`, for instance
for a nonzero vector space over a field of characteristic different from two. -/
theorem not_trivialOn_signAction (X : V) (h : 𝟙 X + 𝟙 X ≠ 0) :
    ¬ trivialOn ({-1} : Set ℤˣ) (signAction X) := by
  intro hX
  have h1 : (signAction X).ρ (-1) = 𝟙 X := hX (-1) rfl
  rw [signAction_ρ_neg_one] at h1
  apply h
  calc 𝟙 X + 𝟙 X = 𝟙 X + -𝟙 X := by rw [h1]
    _ = 0 := add_neg_cancel _

end Preadditive

/-- The sign representation of the units of `ℤ` on the rational line is not trivial on `-1`,
while the unit object is: the representations trivial on `-1` are a proper class of objects
of the representations of a group of order two. -/
theorem not_trivialOn_signAction_rat :
    ¬ trivialOn ({-1} : Set ℤˣ) (signAction (FGModuleCat.of ℚ ℚ)) := by
  refine not_trivialOn_signAction _ fun h => ?_
  have h1 := congrArg (fun f : FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ ℚ => f.hom.hom (1 : ℚ)) h
  have h2 : ((1 : ℚ) + 1 : ℚ) = 0 := h1
  norm_num at h2

end TensorCat.Witnesses
