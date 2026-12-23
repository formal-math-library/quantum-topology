/-
Orientation-preserving smooth maps of manifolds without boundary are local diffeomorphisms.
-/
import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Orientation-preserving maps as local diffeomorphisms

A map of manifolds which is smooth near an interior point and preserves orientation there has a
bijective differential at it, so that it is a local diffeomorphism at it.
-/

open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- A map that is smooth near an interior point and preserves orientation at it is a local
diffeomorphism there. -/
theorem Orientation.PreservesAt.isLocalDiffeomorphAt {o : Orientation I M}
    {o' : Orientation I' M'} {f : M → M'} {x : M} (h : o.PreservesAt o' f x)
    (hx : I.IsInteriorPoint x) (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I I' ∞ f y) :
    IsLocalDiffeomorphAt I I' ∞ f x := by
  obtain ⟨A, hA, -⟩ := h
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx hf ?_
  rw [show (⇑(mfderiv I I' f x)) = A from funext fun v => (hA v).symm]
  exact A.bijective

/-- A smooth map of a manifold without boundary that preserves orientation everywhere is a local
diffeomorphism. -/
theorem Orientation.Preserves.isLocalDiffeomorph [I.Boundaryless] {o : Orientation I M}
    {o' : Orientation I' M'} {f : M → M'} (h : o.Preserves o' f) (hf : ContMDiff I I' ∞ f) :
    IsLocalDiffeomorph I I' ∞ f := fun x =>
  (h x).isLocalDiffeomorphAt (BoundarylessManifold.isInteriorPoint' x)
    (Filter.Eventually.of_forall fun y => hf y)

end Manifold
