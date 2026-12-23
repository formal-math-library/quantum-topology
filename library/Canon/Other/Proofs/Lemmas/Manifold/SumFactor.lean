import Canon.Other.Proofs.Lemmas.Manifold.SumCollar
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.Manifold.Oriented

/-!
# Maps into one part of a disjoint union

A map into a disjoint union that lands in one part, when a local diffeomorphism or orientation
preserving, is so as a map into that part.
-/

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff

namespace Canon.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  {Q' : Type*} [TopologicalSpace Q'] [ChartedSpace H' Q'] [IsManifold J ∞ Q']

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] [IsManifold J ∞ Q'] in
theorem isLocalDiffeomorphAt_of_comp_inl {f : N → Q} {x : N} (hf : ContinuousAt f x)
    (h : IsLocalDiffeomorphAt I J ∞ (Sum.inl ∘ f : N → Q ⊕ Q') x) :
    IsLocalDiffeomorphAt I J ∞ f x := by
  have hj : IsLocalDiffeomorphAt J J ∞ (@Sum.inl Q Q') (f x) := isLocalDiffeomorph_inl (f x)
  refine (IsLocalDiffeomorphAt.comp (K := J) (P := Q) h hj.localInverse_isLocalDiffeomorphAt
    ).congr_of_eventuallyEq ?_
  filter_upwards [hf.preimage_mem_nhds
    (hj.localInverse.open_target.mem_nhds hj.localInverse_mem_target)] with p hp
  exact (hj.localInverse_left_inv hp).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] [IsManifold J ∞ Q'] in
theorem isLocalDiffeomorphAt_of_comp_inr {f : N → Q'} {x : N} (hf : ContinuousAt f x)
    (h : IsLocalDiffeomorphAt I J ∞ (Sum.inr ∘ f : N → Q ⊕ Q') x) :
    IsLocalDiffeomorphAt I J ∞ f x := by
  have hj : IsLocalDiffeomorphAt J J ∞ (@Sum.inr Q Q') (f x) := isLocalDiffeomorph_inr (f x)
  refine (IsLocalDiffeomorphAt.comp (K := J) (P := Q') h hj.localInverse_isLocalDiffeomorphAt
    ).congr_of_eventuallyEq ?_
  filter_upwards [hf.preimage_mem_nhds
    (hj.localInverse.open_target.mem_nhds hj.localInverse_mem_target)] with p hp
  exact (hj.localInverse_left_inv hp).symm

variable [IsManifold I 1 N] [IsManifold J 1 Q] [IsManifold J 1 Q'] {o : ManifoldOrientation I N}
  {o₁ : ManifoldOrientation J Q} {o₂ : ManifoldOrientation J Q'}

omit [IsManifold J ∞ Q] [IsManifold J ∞ Q'] in
theorem preservesOrientationAt_of_comp_inl {f : N → Q} {x : N} (hf : MDifferentiableAt I J f x)
    (h : PreservesOrientation (differential I J (Sum.inl ∘ f : N → Q ⊕ Q') x).toLinearMap
      (o.orient x) ((o₁.sum o₂).orient (Sum.inl (f x)))) :
    PreservesOrientation (differential I J f x).toLinearMap (o.orient x) (o₁.orient (f x)) := by
  rwa [show differential I J (Sum.inl ∘ f : N → Q ⊕ Q') x =
      (differential J J (@Sum.inl Q Q') (f x)).comp (differential I J f x) from
      mfderiv_comp x (mdifferentiableAt_inl _) hf, differential_inl,
    ContinuousLinearMap.id_comp] at h

omit [IsManifold J ∞ Q] [IsManifold J ∞ Q'] in
theorem preservesOrientationAt_of_comp_inr {f : N → Q'} {x : N} (hf : MDifferentiableAt I J f x)
    (h : PreservesOrientation (differential I J (Sum.inr ∘ f : N → Q ⊕ Q') x).toLinearMap
      (o.orient x) ((o₁.sum o₂).orient (Sum.inr (f x)))) :
    PreservesOrientation (differential I J f x).toLinearMap (o.orient x) (o₂.orient (f x)) := by
  rwa [show differential I J (Sum.inr ∘ f : N → Q ⊕ Q') x =
      (differential J J (@Sum.inr Q Q') (f x)).comp (differential I J f x) from
      mfderiv_comp x (mdifferentiableAt_inr _) hf, differential_inr,
    ContinuousLinearMap.id_comp] at h

end Canon.Manifold

end
