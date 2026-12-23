/-
The endomorphisms of a functor of two variables on a skeletal pointed category.
-/
import Canon.Lemmas.TensorCat.PointedSkel
import Mathlib.Data.ZMod.Basic

/-!
# Endomorphisms of functors of two variables on a pointed category

On the skeletal pointed category of the group `{1, -1}` over the field with two elements, the
identity functor has four endomorphisms, a scalar for every label.  A functor of two variables that
keeps the scalars of morphisms has sixteen, a scalar for every pair of labels.

## Main statement

* `Published3.PointedBifunctor.not_nonempty_end_equiv`: such a functor of two variables has not the
  same endomorphisms as the identity functor.
-/

namespace Published3.PointedBifunctor

open CategoryTheory TensorCat TensorCat.PointedSkel

/-- The endomorphism of a functor of two variables given by a scalar for every pair of labels. -/
def endOfScalars (T : PointedSkel (ZMod 2) ℤˣ ⥤ PointedSkel (ZMod 2) ℤˣ ⥤ PointedSkel (ZMod 2) ℤˣ)
    (hl : ∀ {m m' : PointedSkel (ZMod 2) ℤˣ} (f : m ⟶ m') (n : PointedSkel (ZMod 2) ℤˣ),
      ((T.map f).app n).1 = f.1)
    (hr : ∀ (m : PointedSkel (ZMod 2) ℤˣ) {n n' : PointedSkel (ZMod 2) ℤˣ} (g : n ⟶ n'),
      ((T.obj m).map g).1 = g.1)
    (s : ℤˣ → ℤˣ → ZMod 2) : End T where
  app m :=
    { app := fun n => ofScalar rfl (s m.as n.as)
      naturality := fun n n' g => hom_ext (by
        rw [comp_val, comp_val, ofScalar_val, ofScalar_val, hr]
        by_cases h : n.as = n'.as
        · rw [h, mul_comm]
        · rw [val_eq_zero g h, zero_mul, mul_zero]) }
  naturality m m' f := NatTrans.ext (funext fun n => hom_ext (by
    change ((T.map f).app n).1 * s m'.as n.as = s m.as n.as * ((T.map f).app n).1
    rw [hl]
    by_cases h : m.as = m'.as
    · rw [h, mul_comm]
    · rw [val_eq_zero f h, zero_mul, mul_zero]))

theorem not_nonempty_end_equiv
    (T : PointedSkel (ZMod 2) ℤˣ ⥤ PointedSkel (ZMod 2) ℤˣ ⥤ PointedSkel (ZMod 2) ℤˣ)
    (hl : ∀ {m m' : PointedSkel (ZMod 2) ℤˣ} (f : m ⟶ m') (n : PointedSkel (ZMod 2) ℤˣ),
      ((T.map f).app n).1 = f.1)
    (hr : ∀ (m : PointedSkel (ZMod 2) ℤˣ) {n n' : PointedSkel (ZMod 2) ℤˣ} (g : n ⟶ n'),
      ((T.obj m).map g).1 = g.1) :
    ¬ Nonempty (End T ≃ End (𝟭 (PointedSkel (ZMod 2) ℤˣ))) := by
  rintro ⟨e⟩
  have h₁ : Function.Injective (endOfScalars T hl hr) := fun s s' h => funext₂ fun a b =>
    congrArg (fun θ : End T => ((θ.app ⟨a⟩).app ⟨b⟩).1) h
  have h₂ : Function.Injective fun (θ : End (𝟭 (PointedSkel (ZMod 2) ℤˣ))) (a : ℤˣ) =>
      (θ.app ⟨a⟩).1 := fun θ θ' h =>
    NatTrans.ext (funext fun x => hom_ext (congrFun h x.as))
  have := Fintype.card_le_of_injective _ (h₂.comp (e.injective.comp h₁))
  revert this
  decide

end Published3.PointedBifunctor
