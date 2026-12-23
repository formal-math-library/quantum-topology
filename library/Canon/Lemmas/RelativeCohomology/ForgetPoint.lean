/-
Classes relative to a point.
-/
import Canon.Lemmas.RelativeCohomology.Forget

/-!
# Classes relative to a point

## Main results

* `AlgebraicTopology.relativeCohomology.forget_singleton_bijective`: from degree two on the
  cohomology of a space is its cohomology relative to a point.
-/

namespace AlgebraicTopology.relativeCohomology

/-- From degree two on a class of a space comes from exactly one class relative to a point. -/
theorem forget_singleton_bijective (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    {X : Type*} [TopologicalSpace X] (x : X) (n : ℕ) :
    Function.Bijective (forget R X A {x} (n + 2)) := by
  have := subsingleton_singularCohomology_of_subsingleton R ↥({x} : Set X) A (n := n + 1) (by simp)
  have := subsingleton_singularCohomology_of_subsingleton R ↥({x} : Set X) A (n := n + 2) (by simp)
  exact forget_bijective_of_subsingleton R A

end AlgebraicTopology.relativeCohomology
