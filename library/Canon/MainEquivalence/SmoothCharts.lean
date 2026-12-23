import Canon.DerivedGeometry.ClassicalStack
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Smooth charts of prestacks in groupoids

Smooth charts of a prestack in groupoids are points over smooth algebras that reach the points over
reduced algebras smooth locally and whose fibre products with points over smooth algebras are smooth
and affine.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.HasSmoothCharts`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k]

/-- A prestack in groupoids *has smooth charts* if points over smooth algebras reach every point
over a reduced algebra smooth locally and have smooth coproducts with all points over smooth
algebras. -/
def HasSmoothCharts (X : ClassicalPrestack k) : Prop :=
  ∃ (Λ : Type (u + 1)) (a : Λ → X.obj), (∀ i, Algebra.Smooth k (X.p.obj (a i))) ∧
    (∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (i : Λ) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom)) ∧
    ∀ (i : Λ) (x : X.obj), Algebra.Smooth k (X.p.obj x) →
      ∃ (c : X.obj) (m : x ⟶ c) (n : a i ⟶ c), (X.p.map m).hom.toRingHom.Smooth ∧
        ∀ {y : X.obj} (f : x ⟶ y) (g : a i ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g

end DerivedGeometry.ClassicalPrestack
