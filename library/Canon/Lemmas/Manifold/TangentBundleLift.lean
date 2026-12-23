/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Continuous families of tangent vectors: combinations and lifts

Linear combinations, with continuous coefficients, of continuous families of tangent vectors over
one map are continuous, and a family of tangent vectors over a continuous map is continuous when
its image under the differential of an immersion between manifolds of one dimension is.

## Main statements

* `Manifold.continuousWithinAt_smul_add_smul`: linear combinations.
* `Manifold.continuousWithinAt_of_tangentMap`: lifts through an immersion.
-/

open scoped Manifold ContDiff Topology
open Set Bundle

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {X : Type*} [TopologicalSpace X] {s : Set X} {x₀ : X}

/-- Two continuous families of tangent vectors over one map, combined with continuous
coefficients, form a continuous family. -/
theorem continuousWithinAt_smul_add_smul {p : X → M} {v w : ∀ x, TangentSpace I (p x)}
    {a b : X → ℝ}
    (hv : ContinuousWithinAt (fun x => (⟨p x, v x⟩ : TangentBundle I M)) s x₀)
    (hw : ContinuousWithinAt (fun x => (⟨p x, w x⟩ : TangentBundle I M)) s x₀)
    (ha : ContinuousWithinAt a s x₀) (hb : ContinuousWithinAt b s x₀) :
    ContinuousWithinAt (fun x => (⟨p x, a x • v x + b x • w x⟩ : TangentBundle I M)) s x₀ := by
  rw [FiberBundle.continuousWithinAt_totalSpace] at hv hw ⊢
  refine ⟨hv.1, ?_⟩
  set e := trivializationAt E (TangentSpace I : M → Type _) (p x₀) with he
  have hev : ∀ᶠ x in 𝓝[insert x₀ s] x₀, p x ∈ e.baseSet :=
    hv.1.insert.eventually_mem
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (p x₀)))
  refine ((ha.smul hv.2).add (hb.smul hw.2)).congr_of_eventuallyEq_insert ?_
  filter_upwards [hev] with x hx
  simp only [Pi.add_apply, Pi.smul_apply',
    ← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hx, map_add, map_smul]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [CompleteSpace E] [CompleteSpace E']

/-- **Lifts of tangent vectors through an immersion.**  Let `f` be smooth with bijective
differentials, and let the tangent vectors `F` be the images of the tangent vectors `G` under the
differential of `f`.  If `F` is continuous and so are the base points of `G`, then `G` is
continuous. -/
theorem continuousWithinAt_of_tangentMap {f : M → N} (hf : ContMDiff I J ∞ f)
    (hd : ∀ y, Function.Bijective (mfderiv I J f y)) {G : X → TangentBundle I M}
    {F : X → TangentBundle J N} (hGF : ∀ x ∈ insert x₀ s, tangentMap I J f (G x) = F x)
    (hG : ContinuousWithinAt (fun x => (G x).proj) s x₀) (hF : ContinuousWithinAt F s x₀) :
    ContinuousWithinAt G s x₀ := by
  rw [FiberBundle.continuousWithinAt_totalSpace]
  refine ⟨hG, ?_⟩
  set y₀ := (G x₀).proj with hy₀
  set e := trivializationAt E (TangentSpace I : M → Type _) y₀ with he
  set e' := trivializationAt E' (TangentSpace J : N → Type _) (f y₀) with he'
  -- the differential in the two trivialisations
  set A : M → E →L[ℝ] E' := inTangentCoordinates I J id f (mfderiv I J f) y₀ with hA
  have hAc : ContinuousAt A y₀ :=
    ((hf.contMDiffAt).mfderiv_const (m := 0) (by simp)).continuousAt
  have hey : ∀ᶠ x in 𝓝[insert x₀ s] x₀, (G x).proj ∈ e.baseSet ∧ f (G x).proj ∈ e'.baseSet := by
    refine hG.insert.eventually_mem (s := e.baseSet ∩ f ⁻¹' e'.baseSet) (Filter.inter_mem
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' y₀)) ?_)
    exact hf.continuous.continuousAt.preimage_mem_nhds
      (e'.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (f y₀)))
  have hy₀e : y₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y₀
  have hy₀e' : f y₀ ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f y₀)
  have hinv : (A y₀).IsInvertible := by
    have hB : Function.Bijective (A y₀) := by
      rw [show A y₀ = ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace J) y₀
        y₀ (f y₀) (f y₀) (mfderiv I J f y₀) from rfl, ContinuousLinearMap.inCoordinates_eq hy₀e hy₀e']
      simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
      exact (ContinuousLinearEquiv.bijective _).comp
        ((hd y₀).comp (ContinuousLinearEquiv.bijective _))
    exact ⟨ContinuousLinearEquiv.ofBijective (A y₀) (LinearMap.ker_eq_bot.2 hB.1)
      (LinearMap.range_eq_top.2 hB.2), rfl⟩
  have hev : ∀ᶠ M' in 𝓝 (A y₀), M'.IsInvertible := by
    obtain ⟨B, hB⟩ := hinv
    rw [← hB]
    exact Filter.mem_of_superset (ContinuousLinearEquiv.isOpen.mem_nhds ⟨B, rfl⟩)
      (by rintro _ ⟨B', rfl⟩; exact ⟨B', rfl⟩)
  have hAi : ∀ᶠ x in 𝓝[insert x₀ s] x₀, (A (G x).proj).IsInvertible :=
    ((hAc.comp_continuousWithinAt hG.insert).eventually hev)
  have hFc : ContinuousWithinAt (fun x => (e' (F x)).2) s x₀ := by
    have h := ((FiberBundle.continuousWithinAt_totalSpace _ F).1 hF).2
    rwa [← hGF x₀ (mem_insert _ _)] at h
  have hAG : ContinuousWithinAt (fun x => A (G x).proj) s x₀ :=
    ContinuousAt.comp_continuousWithinAt (f := fun x => (G x).proj) (g := A) hAc hG
  have hsol : ContinuousWithinAt (fun x => (A (G x).proj).inverse (e' (F x)).2) s x₀ :=
    (ContinuousAt.comp_continuousWithinAt (f := fun x => A (G x).proj)
      (g := ContinuousLinearMap.inverse) (hinv.contDiffAt_map_inverse (n := 0)).continuousAt
      hAG).clm_apply hFc
  refine hsol.congr_of_eventuallyEq_insert ?_
  filter_upwards [hey, hAi, self_mem_nhdsWithin] with x ⟨hx, hx'⟩ hxi hxs
  obtain ⟨B, hB⟩ := hxi
  have key : A (G x).proj (e (G x)).2 = (e' (F x)).2 := by
    rw [← hGF x hxs, ← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hx (G x).2]
    show (e'.continuousLinearMapAt ℝ (f (G x).proj))
      (mfderiv I J f (G x).proj ((e.symmL ℝ (G x).proj) (e.continuousLinearMapAt ℝ _ (G x).2))) = _
    rw [e.symmL_continuousLinearMapAt hx,
      Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e' hx']
    rfl
  rw [← key, ← hB, ContinuousLinearMap.inverse_equiv]
  simp

end Manifold
