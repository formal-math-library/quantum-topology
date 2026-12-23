/-
Quotients of braided monoidal categories by relations between morphisms.
-/
import Canon.TensorCat.Ribbon
import Canon.Lemmas.CategoryTheory.MonoidalQuotient

/-!
# Quotients of braided monoidal categories

The quotient of a braided monoidal category by relations between morphisms is braided, and a twist
of the category gives a twist of the quotient.

## Main definitions

* `CategoryTheory.MonoidalQuotient.braidedCategory`: the braiding of the quotient.
* `CategoryTheory.MonoidalQuotient.twist`: the twist of the quotient.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalQuotient

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (r : HomRel C)

variable {r} in
/-- Nothing is identified in the quotient by the empty relation. -/
theorem eq_of_functor_map_eq (hr : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), ¬ r f g) {X Y : C} {f g : X ⟶ Y}
    (h : (functor r).map f = (functor r).map g) : f = g := by
  have key : ∀ {X Y : C} {f g : X ⟶ Y}, Closure r f g → f = g := by
    intro X Y f g h
    induction h with
    | of h => exact (hr _ _ h).elim
    | whiskerLeft X _ ih => rw [ih]
    | whiskerRight Z _ ih => rw [ih]
    | comp_left f _ ih => rw [ih]
    | comp_right g _ ih => rw [ih]
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel _ _ h => exact key h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable [BraidedCategory C]

/-- The quotient of a braided category is braided, with the classes of the braidings. -/
instance braidedCategory : BraidedCategory (MonoidalQuotient r) where
  braiding X Y := (functor r).mapIso (β_ X.as Y.as)
  braiding_naturality_right X {Y Z} f := by
    induction f using hom_induction with | _ f =>
    exact congrArg (functor r).map (BraidedCategory.braiding_naturality_right X.as f)
  braiding_naturality_left {X Y} f Z := by
    induction f using hom_induction with | _ f =>
    exact congrArg (functor r).map (BraidedCategory.braiding_naturality_left f Z.as)
  hexagon_forward X Y Z :=
    congrArg (functor r).map (BraidedCategory.hexagon_forward X.as Y.as Z.as)
  hexagon_reverse X Y Z :=
    congrArg (functor r).map (BraidedCategory.hexagon_reverse X.as Y.as Z.as)

/-- A twist of the category gives a twist of the quotient. -/
def twist (θ : 𝟭 C ≅ 𝟭 C) : 𝟭 (MonoidalQuotient r) ≅ 𝟭 (MonoidalQuotient r) :=
  NatIso.ofComponents (fun X => (functor r).mapIso (θ.app X.as)) fun f => by
    induction f using hom_induction with | _ f =>
    exact congrArg (functor r).map (θ.hom.naturality f)

variable {r} in
theorem isTwist_twist {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) :
    TensorCat.IsTwist (twist r θ) := fun X Y => by
  have h := congrArg (functor r).map (hθ X.as Y.as)
  rw [Functor.map_comp, Functor.map_comp, functor_map_tensorHom] at h
  exact h

end CategoryTheory.MonoidalQuotient
