import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Quasi-compact parts with bounded fibre products

A class of points of a prestack is quasi-compact if finitely many smooth charts reach it. Any two of
these charts have a fibre product over the prestack, and its dimension is a measure for the class.

## Main definition

* `DerivedGeometry.ClassicalPrestack.IsBoundedPart`: classes with a bound for this dimension.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- Finitely many smooth charts reach the points over the ground ring that lie in the class `U`, and
the fibre products of any two of them have dimension at most `r`. -/
def IsBoundedPart (r : ℕ) (U : ObjectProperty X.obj) : Prop :=
  ∃ (m : ℕ) (a : Fin m → X.obj),
    (∀ i, Algebra.Smooth k (X.p.obj (a i)) ∧ X.HasInfinitesimalLifting (a i)) ∧
    (∀ i j, ∃ (y : X.obj) (p : a i ⟶ y) (q : a j ⟶ y), Algebra.FiniteType k (X.p.obj y) ∧
      ringKrullDim (X.p.obj y) ≤ r ∧
      ∀ {z : X.obj} (f : a i ⟶ z) (g : a j ⟶ z), ∃! t : y ⟶ z, p ≫ t = f ∧ q ≫ t = g) ∧
    ∀ x : X.obj, Function.Bijective (algebraMap k (X.p.obj x)) → U x → ∃ i, Nonempty (a i ⟶ x)

end DerivedGeometry.ClassicalPrestack

end
