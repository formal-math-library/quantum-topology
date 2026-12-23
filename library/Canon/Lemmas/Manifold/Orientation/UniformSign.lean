/-
How a local diffeomorphism acts on orientations along a connected set.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Uniform sign of a local diffeomorphism

A map between oriented manifolds that is a local diffeomorphism at every point of a preconnected
set has one sign on the whole set: either it preserves orientation at each of the points, or it
reverses orientation at each of them.

## Main results

* `Manifold.Orientation.forall_preservesAt_or_forall_neg`: the sign is the same at all points.
-/

open scoped Manifold

namespace Manifold

-- The source manifold, with finite-dimensional model space.
variable {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {A : Type*} [TopologicalSpace A]
  {J : ModelWithCorners ℝ V A}
variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace A X] [IsManifold J 1 X]

-- The target manifold.
variable {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W]
variable {B : Type*} [TopologicalSpace B]
  {K : ModelWithCorners ℝ W B}
variable {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace B Y] [IsManifold K 1 Y]

/-- If `f` is a local diffeomorphism at the points of a preconnected set `U`, then either it
preserves the given orientations at every point of `U`, or it reverses them at every point. -/
theorem Orientation.forall_preservesAt_or_forall_neg
    (σ : Orientation J X) (τ : Orientation K Y)
    {f : X → Y} {n : WithTop ℕ∞} (hk : 1 ≤ n)
    {U : Set X} (hS : IsPreconnected U)
    (hg : ∀ x ∈ U, IsLocalDiffeomorphAt J K n f x) :
    (∀ x ∈ U, σ.PreservesAt τ f x) ∨
      ∀ x ∈ U, σ.PreservesAt (-τ) f x := by
  rcases U.eq_empty_or_nonempty with hempty | ⟨a, ha⟩
  · left
    intro x hx
    rw [hempty] at hx
    exact False.elim hx
  · -- Read off the sign at the base point `a`, then carry it along `U`.
    have k_ne : n ≠ 0 := by
      rintro rfl
      simp at hk
    have sign_a : σ.PreservesAt τ f a ∨ σ.PreservesAt (-τ) f a :=
      Orientation.preservesAt_or_neg σ τ
        ((hg a ha).mfderivToContinuousLinearEquiv k_ne).bijective
    rcases sign_a with pos | neg
    · left
      intro x hx
      exact pos.of_isPreconnected_of_isLocalDiffeomorphAt hk hS hg ha hx
    · right
      intro x hx
      exact neg.of_isPreconnected_of_isLocalDiffeomorphAt hk hS hg ha hx

end Manifold
