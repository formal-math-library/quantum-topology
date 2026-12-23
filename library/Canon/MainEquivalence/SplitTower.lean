import Canon.MainEquivalence.PrincipalStep
import Canon.MainEquivalence.SplitStep

/-!
# Towers of open parts

A prestack in groupoids may be exhausted by a sequence of quasi-compact open parts. Each step adds
the zero sections of contracting charts.

## Main definition

* `DerivedGeometry.ClassicalPrestack.IsSplitTower`: such sequences with the same bounds for all
  steps.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k]

/-- Quasi-compact open parts `U m` that start with the empty part and exhaust the prestack. Each
step adds the zero sections of contracting charts, smooth locally they lie in `N` principal open
sets, and their common points have dimension at most `r`. -/
structure IsSplitTower (X : ClassicalPrestack k) (N r : ℕ) (U : ℕ → ObjectProperty X.obj) :
    Prop where
  isOpenPart (m : ℕ) : X.IsOpenPart (U m)
  isQuasiCompactPart (m : ℕ) : X.IsQuasiCompactPart (U m)
  isSplitStep (m : ℕ) : X.IsSplitStep r (U m) (U (m + 1))
  isPrincipalStep (m : ℕ) : X.IsPrincipalStep N (U m) (U (m + 1))
  not_mem (x : X.obj) (hx : IsField (X.p.obj x)) : ¬U 0 x
  exists_mem (x : X.obj) (hx : Algebra.FiniteType k (X.p.obj x)) : ∃ m, U m x

end DerivedGeometry.ClassicalPrestack

end
