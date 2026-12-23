import Canon.Other.Proofs.FiniteType.CircleChordAlgebra

/-!
# Series of chord diagrams on the circle through their homogeneous parts

A series is determined by its parts, and one that starts with the empty circle is invertible.
-/

noncomputable section

namespace Canon.FiniteType.CircleChordSeries

open FramedChordSpace

variable {R : Type*} [CommRing R]

theorem lof_component (x : CircleChordSeries R) (n : ℕ) :
    DirectSum.lof R ℕ _ n (component R n x) = GradedCompletion.component n x := by
  obtain ⟨a, ha⟩ := GradedCompletion.component_mem n x
  simp [component, ← ha]

@[simp] theorem component_mk (a : ∀ n, FramedChordSpace R Skeleton.circle n) (n : ℕ) :
    component R n (mk a) = a n := by
  rw [component, mk, LinearMap.comp_apply, GradedCompletion.component_mk]
  exact DirectSum.component.lof_self R (M := FramedChordSpace R Skeleton.circle) n (a n)

@[ext] theorem ext {x y : CircleChordSeries R} (h : ∀ n, component R n x = component R n y) :
    x = y :=
  GradedCompletion.ext fun n => by rw [← lof_component, ← lof_component, h]

/-- A series that starts with the empty circle is invertible. -/
theorem isUnit_of_component_zero {x : CircleChordSeries R} (h : component R 0 x = circleOne) :
    IsUnit x :=
  GradedCompletion.isUnit_of_component_zero_eq_one (by rw [← lof_component, h]; rfl)

end Canon.FiniteType.CircleChordSeries
