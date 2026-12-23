/-
How a diffeomorphism between manifolds acts on orientations, when its source is connected.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# The sign of a diffeomorphism

* `Manifold.Orientation.preserves_or_neg_of_diffeomorph`: a diffeomorphism out of a connected
  manifold is orientation preserving at all points, or orientation reversing at all points.
-/

open Set
open scoped Topology ContDiff Manifold

noncomputable section

namespace Manifold

-- the source manifold `M`, modelled by `J`
variable {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {A : Type*} [TopologicalSpace A]
  {J : ModelWithCorners ℝ V A}
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace A M] [IsManifold J 1 M]

-- the target manifold `M'`, modelled by `K`
variable {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W]
variable {B : Type*} [TopologicalSpace B]
  {K : ModelWithCorners ℝ W B}
variable {M' : Type*} [TopologicalSpace M']
  [ChartedSpace B M'] [IsManifold K 1 M']

/-- A diffeomorphism `f` between oriented manifolds, with connected source, is either orientation
preserving or orientation reversing. At a single point one of the two holds, because the
differential there is invertible, and the sign found at that point is carried to all others
by connectedness. -/
theorem Orientation.preserves_or_neg_of_diffeomorph
    [PreconnectedSpace M]
    (s : Orientation J M) (t : Orientation K M')
    (f : M ≃ₘ^∞⟮J, K⟯ M') :
    s.Preserves t f ∨ s.Preserves (-t) f := by
  rcases isEmpty_or_nonempty M with noPts | ⟨⟨x⟩⟩
  · -- both alternatives hold vacuously
    exact Or.inl fun y => False.elim (noPts.false y)
  have hf := f.isLocalDiffeomorph
  have hle : (1 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- compare the orientations at `x`, then transport the answer along `M`
  have atBase := Orientation.preservesAt_or_neg s t
    ((hf x).mfderivToContinuousLinearEquiv hne).bijective
  exact atBase.imp
    (fun h y => h.of_isPreconnected_of_isLocalDiffeomorphAt hle
      isPreconnected_univ (fun w _ => hf w) (mem_univ x) (mem_univ y))
    (fun h y => h.of_isPreconnected_of_isLocalDiffeomorphAt hle
      isPreconnected_univ (fun w _ => hf w) (mem_univ x) (mem_univ y))

end Manifold
