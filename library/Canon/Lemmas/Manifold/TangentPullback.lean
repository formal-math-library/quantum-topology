/-
Continuity of the pull-back of tangent vectors along a map into the source of a local
diffeomorphism.
-/
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Pulling back tangent vectors along a map

Let `f` be a map of manifolds which is `C¹` with invertible differential at the points `γ a` of a
family of points of its source.  A continuous family of tangent vectors at the points `f (γ a)`
pulls back through the differentials to a continuous family of tangent vectors at the points
`γ a`.  Mathlib has this for a vector field of the target (`VectorField.mpullback`) and
differentiable regularity; here the vectors may depend on a parameter.

## Main results

* `Manifold.isInvertible_mfderiv_of_bijective`: a bijective differential between finite
  dimensional spaces is invertible.
* `Manifold.continuousWithinAt_inverse_mfderiv`: continuity of the pulled-back family.
-/

open Bundle Filter Topology ContinuousLinearMap
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {f : M → M'}

/-- A bijective differential of a map from a finite dimensional manifold is invertible. -/
theorem isInvertible_mfderiv_of_bijective {x : M}
    (h : Function.Bijective (mfderiv I I' f x)) : (mfderiv I I' f x).IsInvertible := by
  let A : E →L[ℝ] E' := mfderiv I I' f x
  have hA : Function.Bijective A := h
  refine ⟨(LinearEquiv.ofBijective A.toLinearMap hA).toContinuousLinearEquiv, ?_⟩
  exact ContinuousLinearMap.ext fun v => rfl

variable [IsManifold I 1 M] [IsManifold I' 1 M'] {X : Type*} [TopologicalSpace X] {s : Set X}
  {γ : X → M} {σ : ∀ a, TangentSpace I' (f (γ a))}

/-- If `f` is `C¹` with invertible differential at `γ a₀`, the pull-back by the differentials of a
continuous family of tangent vectors at the points `f (γ a)` is continuous at `a₀`. -/
theorem continuousWithinAt_inverse_mfderiv {a₀ : X}
    (hf : ContMDiffAt I I' 1 f (γ a₀)) (hinv : (mfderiv I I' f (γ a₀)).IsInvertible)
    (hγ : ContinuousWithinAt γ s a₀)
    (hσ : ContinuousWithinAt (fun a => (⟨f (γ a), σ a⟩ : TangentBundle I' M')) s a₀) :
    ContinuousWithinAt
      (fun a => (⟨γ a, (mfderiv I I' f (γ a)).inverse (σ a)⟩ : TangentBundle I M)) s a₀ := by
  rw [FiberBundle.continuousWithinAt_totalSpace] at hσ ⊢
  refine ⟨hγ, ?_⟩
  obtain ⟨hfγ, hσ2⟩ := hσ
  set D : M → E →L[ℝ] E' := fun x => inCoordinates E (TangentSpace I) E' (TangentSpace I')
    (γ a₀) x (f (γ a₀)) (f x) (mfderiv I I' f x)
  have hD : ContinuousAt D (γ a₀) :=
    (hf.mfderiv_const (m := 0) (by simp)).continuousAt
  have hD0 : (D (γ a₀)).IsInvertible := by
    change (inCoordinates _ _ _ _ _ _ _ _ _).IsInvertible
    rw [inCoordinates_eq (FiberBundle.mem_baseSet_trivializationAt' _)
      (FiberBundle.mem_baseSet_trivializationAt' _)]
    exact isInvertible_equiv.comp (hinv.comp isInvertible_equiv)
  have hI : ContinuousWithinAt (fun a => ContinuousLinearMap.inverse (D (γ a))) s a₀ :=
    ((hD0.contDiffAt_map_inverse (n := 0)).continuousAt.comp hD).comp_continuousWithinAt hγ
  refine (hI.clm_apply hσ2).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hγ ((trivializationAt E (TangentSpace I) (γ a₀)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' _)),
      hfγ ((trivializationAt E' (TangentSpace I') (f (γ a₀))).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' _))] with a ha ha'
    rw [Set.mem_preimage] at ha ha'
    simp only [D, inCoordinates_eq ha ha', inverse_equiv_comp, inverse_comp_equiv]
    simp [Trivialization.continuousLinearEquivAt_apply, Trivialization.symm_apply_apply_mk _ ha']
  · simp only [D, inCoordinates_eq (FiberBundle.mem_baseSet_trivializationAt' (γ a₀))
      (FiberBundle.mem_baseSet_trivializationAt' (f (γ a₀))), inverse_equiv_comp,
      inverse_comp_equiv]
    simp [Trivialization.continuousLinearEquivAt_apply,
      Trivialization.symm_apply_apply_mk _ (FiberBundle.mem_baseSet_trivializationAt' (f (γ a₀)))]

/-- If `f` is `C¹` with invertible differential at the points `γ a`, `a ∈ s`, the pull-back of a
continuous family of tangent vectors at the points `f (γ a)` is continuous on `s`. -/
theorem continuousOn_inverse_mfderiv (hf : ∀ a ∈ s, ContMDiffAt I I' 1 f (γ a))
    (hinv : ∀ a ∈ s, (mfderiv I I' f (γ a)).IsInvertible) (hγ : ContinuousOn γ s)
    (hσ : ContinuousOn (fun a => (⟨f (γ a), σ a⟩ : TangentBundle I' M')) s) :
    ContinuousOn
      (fun a => (⟨γ a, (mfderiv I I' f (γ a)).inverse (σ a)⟩ : TangentBundle I M)) s :=
  fun a ha => continuousWithinAt_inverse_mfderiv (hf a ha) (hinv a ha) (hγ a ha) (hσ a ha)

end Manifold
