import Canon.ClassicalLanglands.DModule.Linear

/-!
# D-modules along isomorphisms of schemes

An isomorphism of schemes over `k` conjugates differential operators into differential operators.
So it pushes sheaves of left D-modules forward by a `k`-linear equivalence, which carries the
structure sheaf to the structure sheaf.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

/-- The order of a differential operator is invariant under isomorphisms of algebras. -/
theorem IsDifferentialOperatorLE.conj {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) {n : ℕ} {P : Module.End k B}
    (h : IsDifferentialOperatorLE B n P) :
    IsDifferentialOperatorLE A n (e.symm.toLinearEquiv.conj P) := by
  induction n generalizing P with
  | zero =>
    intro a m
    change e.symm (P (e (a * m))) = a * e.symm (P (e m))
    rw [map_mul, show P (e a * e m) = e a * P (e m) from h (e a) (e m), map_mul,
      AlgEquiv.symm_apply_apply]
  | succ n ih =>
    intro a
    refine (?_ : scalarCommutator (e.symm.toLinearEquiv.conj P) a =
      e.symm.toLinearEquiv.conj (scalarCommutator P (e a))) ▸ ih (h (e a))
    ext m
    change e.symm (P (e (a * m))) - a * e.symm (P (e m)) =
      e.symm (P (e a * e m) - e a * P (e m))
    simp only [map_sub, map_mul, AlgEquiv.symm_apply_apply]

attribute [local instance] sectionsAlgebra

end SatakeTheory.RankOne.DerivedGeometry
