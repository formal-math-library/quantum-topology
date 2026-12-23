/-
The graded Euler characteristic.
-/
import Canon.Algebra.GradedEulerChar
import Canon.Algebra.Homology.MultiGradedEuler

/-!
# Graded Euler characteristics

The Euler characteristic of a family of modules graded by an integer and by a monoid is written for
modules over a semiring and for complexes of modules over a ring.

## Main results

* `SharedLemmasB.GradedCharacteristics.eulerChar_eq`: the two are the same.
-/

universe u v w

namespace SharedLemmasB.GradedCharacteristics

/-- The two graded Euler characteristics are the same. -/
theorem eulerChar_eq {Γ : Type w} [AddCommMonoid Γ] (k : Type u) [Ring k] (C : ℤ → Γ → Type v)
    [∀ i s, AddCommGroup (C i s)] [∀ i s, Module k (C i s)] :
    MultiGraded.eulerChar k C = Module.gradedEulerChar k C :=
  rfl

end SharedLemmasB.GradedCharacteristics
