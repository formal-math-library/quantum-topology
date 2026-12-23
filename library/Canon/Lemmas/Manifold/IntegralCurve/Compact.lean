/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/IntegralCurve/ExistUnique.lean
  Copyright (c) 2023 Winston Yin. Authors: Winston Yin
-/
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.GroupTheory.Archimedean
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Integral curves of vector fields on manifolds: completeness, smoothness, closed orbits

Three complements to Mathlib's theory of integral curves of vector fields on manifolds.

**Completeness.**  A `C¹` vector field on a compact Hausdorff manifold without boundary has a
global integral curve through every point.  The proof follows Lee, *Introduction to Smooth
Manifolds*, Lemma 9.15 and Corollary 9.17: near every point the integral curves exist for a
uniform time (the Picard–Lindelöf theorem gives a continuous local flow, which stays in a chart
for a short time), compactness makes this time uniform on the whole manifold, and Mathlib's
uniform time lemma `exists_isMIntegralCurve_of_isMIntegralCurveOn` concludes.

**Smoothness.**  An integral curve of a `C^n` vector field on a manifold modelled on a complete
space is a `C^n` curve, for `n` a natural number or `∞`.  This is the manifold version of
Mathlib's `contDiffOn_enat_Icc_of_hasDerivWithinAt` for ordinary differential equations in a
normed space: read in a chart, the curve solves the differential equation given by the local
expression of the vector field.

**Closed orbits.**  A global integral curve of a `C¹` vector field which is not injective and
passes through a point where the field does not vanish is periodic with a least positive period
`T`: it takes the same value at two times exactly when they differ by an integer multiple of `T`.

## Main results

* `Manifold.exists_forall_mem_closedBall_exists_hasDerivAt_mem`: integral curves of a `C¹` vector
  field on a Banach space starting near `x₀` exist for a uniform time and stay in a given
  neighbourhood of `x₀`.
* `Manifold.exists_nhds_isMIntegralCurveOn`: integral curves starting near an interior point of a
  manifold exist for a uniform time.
* `Manifold.exists_isMIntegralCurve_of_compactSpace`: completeness on compact manifolds without
  boundary.
* `Manifold.contMDiffAt_of_isMIntegralCurveAt`: a local integral curve at `t₀` of a vector field
  that is `C^n` at the point reached at time `t₀` is `C^n` at `t₀`.
* `Manifold.contMDiff_of_isMIntegralCurve`: a global integral curve of a `C^n` vector field is
  `C^n`.
* `Manifold.mfderiv_apply_one_of_isMIntegralCurve`: the velocity of an integral curve is the
  vector field.
* `Manifold.eventually_ne_of_isMIntegralCurveAt`: an integral curve does not return to a point
  where the field does not vanish for a short time.
* `Manifold.exists_pos_forall_eq_iff_of_isMIntegralCurve`: the least positive period of a closed
  orbit.
-/

open scoped Topology Manifold NNReal ContDiff
open Set Metric Function

namespace Manifold

section Complete

/-- Integral curves of a vector field `f` that is `C¹` at `x₀` exist for a uniform time for all
initial points in a ball around `x₀`, and during that time they stay in a prescribed
neighbourhood `O` of `x₀`. -/
theorem exists_forall_mem_closedBall_exists_hasDerivAt_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {x₀ : E} (hf : ContDiffAt ℝ 1 f x₀) {O : Set E} (hO : O ∈ 𝓝 x₀) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ x ∈ closedBall x₀ r, ∃ α : ℝ → E, α 0 = x ∧
      ∀ t ∈ Ioo (-ε) ε, HasDerivAt α (f (α t)) t ∧ α t ∈ O := by
  obtain ⟨ε₀, hε₀, a, r₀, L, K, hr₀, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨α, hα1, hα2⟩ :=
    (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hr₀' : (0 : ℝ) < r₀ := by exact_mod_cast hr₀
  have hmem : ((x₀, (0 : ℝ)) : E × ℝ) ∈ closedBall x₀ (r₀ : ℝ) ×ˢ Icc (0 - ε₀) (0 + ε₀) :=
    ⟨mem_closedBall_self hr₀'.le, by constructor <;> linarith⟩
  have h0 : α (x₀, 0) = x₀ := (hα1 x₀ (mem_closedBall_self hr₀'.le)).1
  have hpre : α ⁻¹' O ∈ 𝓝[closedBall x₀ (r₀ : ℝ) ×ˢ Icc (0 - ε₀) (0 + ε₀)] (x₀, (0 : ℝ)) :=
    (hα2 _ hmem) (by rw [h0]; exact hO)
  obtain ⟨u, hu, hxu, hsub⟩ := mem_nhdsWithin.1 hpre
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hu _ hxu
  refine ⟨min r₀ (δ / 2), lt_min hr₀' (half_pos hδ), min ε₀ (δ / 2),
    lt_min hε₀ (half_pos hδ), fun x hx => ?_⟩
  have hxr : x ∈ closedBall x₀ (r₀ : ℝ) :=
    closedBall_subset_closedBall (min_le_left _ _) hx
  refine ⟨fun t => α (x, t), (hα1 x hxr).1, fun t ht => ?_⟩
  have htε : t ∈ Ioo (0 - ε₀) (0 + ε₀) := by
    constructor
    · have := ht.1
      have := min_le_left ε₀ (δ / 2)
      linarith
    · have := ht.2
      have := min_le_left ε₀ (δ / 2)
      linarith
  refine ⟨((hα1 x hxr).2 t (Ioo_subset_Icc_self htε)).hasDerivAt (Icc_mem_nhds htε.1 htε.2), ?_⟩
  have hxt : ((x, t) : E × ℝ) ∈ ball ((x₀, (0 : ℝ)) : E × ℝ) δ := by
    rw [← ball_prod_same]
    refine ⟨?_, ?_⟩
    · have h1 : dist x x₀ ≤ min (r₀ : ℝ) (δ / 2) := mem_closedBall.1 hx
      have h2 := min_le_right (r₀ : ℝ) (δ / 2)
      rw [mem_ball]
      linarith
    · rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have h1 := ht.1
      have h2 := ht.2
      have h3 := min_le_right ε₀ (δ / 2)
      constructor <;> linarith
  exact hsub ⟨hball hxt, hxr, Ioo_subset_Icc_self htε⟩

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x}

set_option backward.isDefEq.respectTransparency false in
/-- Near an interior point `x₀` at which the vector field `v` is `C¹`, integral curves exist for
a uniform time: there are a neighbourhood `U` of `x₀` and `ε > 0` such that every point of `U` is
the starting point of an integral curve of `v` defined on `(-ε, ε)`. -/
theorem exists_nhds_isMIntegralCurveOn [CompleteSpace E] {x₀ : M}
    (hv : ContMDiffAt I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I M)) x₀)
    (hx : I.IsInteriorPoint x₀) :
    ∃ U ∈ 𝓝 x₀, ∃ ε > (0 : ℝ), ∀ x ∈ U, ∃ γ : ℝ → M, γ 0 = x ∧
      IsMIntegralCurveOn γ v (Ioo (-ε) ε) := by
  rw [contMDiffAt_iff] at hv
  obtain ⟨_, hv⟩ := hv
  have hf := (hv.contDiffAt (range_mem_nhds_isInteriorPoint hx)).snd
  have hO : interior (extChartAt I x₀).target ∈ 𝓝 (extChartAt I x₀ x₀) :=
    isOpen_interior.mem_nhds ((I.isInteriorPoint_iff).mp hx)
  obtain ⟨r, hr, ε, hε, hflow⟩ := exists_forall_mem_closedBall_exists_hasDerivAt_mem hf hO
  refine ⟨(extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' closedBall (extChartAt I x₀ x₀) r,
    Filter.inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt x₀).preimage_mem_nhds (closedBall_mem_nhds _ hr)), ε, hε, ?_⟩
  rintro x ⟨hxs, hxb⟩
  obtain ⟨f, hf0, hf1⟩ := hflow _ hxb
  refine ⟨(extChartAt I x₀).symm ∘ f, by
    rw [Function.comp_apply, hf0, PartialEquiv.left_inv _ hxs], ?_⟩
  intro t ht
  -- collect useful terms in convenient forms
  let xₜ : M := (extChartAt I x₀).symm (f t)
  have h : HasDerivAt f (x := t) <| fderivWithin ℝ (extChartAt I x₀ ∘ (extChartAt I xₜ).symm)
    (range I) (extChartAt I xₜ xₜ) (v xₜ) := (hf1 t ht).1
  rw [← tangentCoordChange_def] at h
  have hf3 : f t ∈ interior (extChartAt I x₀).target := (hf1 t ht).2
  have hf3' := mem_of_mem_of_subset hf3 interior_subset
  have hft1 := mem_preimage.mp <|
    mem_of_mem_of_subset hf3' (extChartAt I x₀).target_subset_preimage_source
  have hft2 := mem_extChartAt_source (I := I) xₜ
  -- express the derivative of the integral curve in the local chart
  apply HasMFDerivAt.hasMFDerivWithinAt
  refine ⟨(continuousAt_extChartAt_symm'' hf3').comp h.continuousAt,
    HasDerivWithinAt.hasFDerivWithinAt ?_⟩
  simp only [mfld_simps, hasDerivWithinAt_univ]
  change HasDerivAt ((extChartAt I xₜ ∘ (extChartAt I x₀).symm) ∘ f) (v xₜ) t
  -- express `v (γ t)` as `D⁻¹ D (v (γ t))`, where `D` is a change of coordinates
  rw [← tangentCoordChange_self (I := I) (x := xₜ) (z := xₜ) (v := v xₜ) hft2,
    ← tangentCoordChange_comp (x := x₀) ⟨⟨hft2, hft1⟩, hft2⟩]
  apply HasFDerivAt.comp_hasDerivAt _ _ h
  apply HasFDerivWithinAt.hasFDerivAt (s := range I) _ <|
    mem_nhds_iff.mpr ⟨interior (extChartAt I x₀).target,
      subset_trans interior_subset (extChartAt_target_subset_range ..),
      isOpen_interior, hf3⟩
  rw [← (extChartAt I x₀).right_inv hf3']
  exact hasFDerivWithinAt_tangentCoordChange ⟨hft1, hft2⟩

/-- A `C¹` vector field on a compact Hausdorff manifold without boundary is complete: through
every point there is an integral curve defined for all times. -/
theorem exists_isMIntegralCurve_of_compactSpace [CompleteSpace E] [T2Space M] [CompactSpace M]
    [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I M))) (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v := by
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ ε > (0 : ℝ), ∀ x ∈ U, ∃ γ : ℝ → M, γ 0 = x ∧
      IsMIntegralCurveOn γ v (Ioo (-ε) ε) := fun x₀ =>
    exists_nhds_isMIntegralCurveOn (hv x₀) BoundarylessManifold.isInteriorPoint
  choose U hU ε hε hUε using hloc
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  have htne : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have hx : x ∈ (⊤ : Set M) := mem_univ x
    rw [← ht] at hx
    simp at hx
  have hε' : 0 < t.inf' htne ε := (Finset.lt_inf'_iff htne).2 fun i _ => hε i
  refine exists_isMIntegralCurve_of_isMIntegralCurveOn hv hε' (fun y => ?_) x
  have hy : y ∈ ⋃ x ∈ t, U x := by rw [ht]; exact mem_univ y
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
  obtain ⟨γ, hγ0, hγ⟩ := hUε i y hyi
  have hle : t.inf' htne ε ≤ ε i := Finset.inf'_le ε hi
  exact ⟨γ, hγ0, hγ.mono (Ioo_subset_Ioo (by linarith) hle)⟩

end Complete

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {t₀ : ℝ}

set_option backward.isDefEq.respectTransparency false in
/-- A local integral curve at `t₀` of a vector field that is `C^m` at the point reached at time
`t₀` is `C^m` at `t₀` when read in the preferred chart at that point; here `m` is a natural
number. -/
theorem contDiffAt_extChartAt_comp_of_isMIntegralCurveAt {m : ℕ}
    (hγ : IsMIntegralCurveAt γ v t₀)
    (hv : ContMDiffAt I I.tangent m (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t₀)) :
    ContDiffAt ℝ m (extChartAt I (γ t₀) ∘ γ) t₀ := by
  set v' : E → E := fun x ↦
    tangentCoordChange I ((extChartAt I (γ t₀)).symm x) (γ t₀) ((extChartAt I (γ t₀)).symm x)
      (v ((extChartAt I (γ t₀)).symm x)) with hv'
  rw [contMDiffAt_iff] at hv
  obtain ⟨_, hv⟩ := hv
  have hv2 : ContDiffWithinAt ℝ m v' (range I) (extChartAt I (γ t₀) (γ t₀)) := hv.snd
  obtain ⟨u, hu, hyu, hvu⟩ := hv2.contDiffOn' le_rfl (by simp)
  rw [insert_eq_of_mem (extChartAt_target_subset_range (γ t₀) (mem_extChartAt_target (γ t₀)))]
    at hvu
  have hcont : ContinuousAt (extChartAt I (γ t₀) ∘ γ) t₀ :=
    (continuousAt_extChartAt (γ t₀)).comp hγ.continuousAt
  have h1 : ∀ᶠ t in 𝓝 t₀, γ t ∈ (extChartAt I (γ t₀)).source :=
    hγ.continuousAt (extChartAt_source_mem_nhds (γ t₀))
  have h2 := hγ.eventually_hasDerivAt
  have h3 : ∀ᶠ t in 𝓝 t₀, (extChartAt I (γ t₀) ∘ γ) t ∈ u := hcont (hu.mem_nhds hyu)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and h3))
  have hsub : Icc (t₀ - ε / 2) (t₀ + ε / 2) ⊆ Metric.ball t₀ ε := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have key : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (extChartAt I (γ t₀) ∘ γ)
      (Icc (t₀ - ε / 2) (t₀ + ε / 2)) := by
    refine ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (f := fun _ => v') (u := range I ∩ u)
      ?_ ?_ ?_
    · have hvu' : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) v' (range I ∩ u) := by
        exact_mod_cast hvu
      exact hvu'.comp contDiff_snd.contDiffOn (fun p hp => hp.2)
    · intro t ht
      obtain ⟨ht1, ht2, -⟩ := hball t (hsub ht)
      have hl : (extChartAt I (γ t₀)).symm ((extChartAt I (γ t₀) ∘ γ) t) = γ t :=
        PartialEquiv.left_inv _ ht1
      have e : v' ((extChartAt I (γ t₀) ∘ γ) t) =
          tangentCoordChange I (γ t) (γ t₀) (γ t) (v (γ t)) := by
        rw [hv']
        dsimp only
        rw [hl]
      rw [e]
      exact ht2.hasDerivWithinAt
    · intro t ht
      obtain ⟨-, -, ht3⟩ := hball t (hsub ht)
      exact ⟨mem_range_self _, ht3⟩
  have h := key.contDiffAt
    (Icc_mem_nhds (show t₀ - ε / 2 < t₀ by linarith) (show t₀ < t₀ + ε / 2 by linarith))
  exact_mod_cast h

/-- A local integral curve at `t₀` of a vector field that is `C^n` at the point reached at time
`t₀` is `C^n` at `t₀`, for `n` a natural number or `∞`. -/
theorem contMDiffAt_of_isMIntegralCurveAt {n : ℕ∞} (hγ : IsMIntegralCurveAt γ v t₀)
    (hv : ContMDiffAt I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t₀)) :
    ContMDiffAt 𝓘(ℝ, ℝ) I n γ t₀ := by
  rw [contMDiffAt_iff_target]
  refine ⟨hγ.continuousAt, ?_⟩
  rw [contMDiffAt_iff_contDiffAt, ← contDiffWithinAt_univ, contDiffWithinAt_iff_forall_nat_le]
  intro m hm
  rw [contDiffWithinAt_univ]
  exact contDiffAt_extChartAt_comp_of_isMIntegralCurveAt hγ (hv.of_le (mod_cast hm))

/-- A global integral curve of a `C^n` vector field is a `C^n` curve, for `n` a natural number
or `∞`. -/
theorem contMDiff_of_isMIntegralCurve {n : ℕ∞} (hγ : IsMIntegralCurve γ v)
    (hv : ContMDiff I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    ContMDiff 𝓘(ℝ, ℝ) I n γ :=
  fun t => contMDiffAt_of_isMIntegralCurveAt (hγ.isMIntegralCurveAt t) (hv (γ t))

end Smooth

section Periodic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : ℝ → M} {v : (x : M) → TangentSpace I x}

/-- The velocity of an integral curve at time `t` is the value of the vector field at the point
reached at time `t`. -/
theorem mfderiv_apply_one_of_isMIntegralCurve (hγ : IsMIntegralCurve γ v) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) = v (γ t) := by
  rw [(hγ t).mfderiv]
  exact one_smul ℝ (v (γ t))

variable [IsManifold I 1 M]

/-- An integral curve does not return for a short time to a point where the vector field does
not vanish. -/
theorem eventually_ne_of_isMIntegralCurveAt {t₀ : ℝ} (hγ : IsMIntegralCurveAt γ v t₀)
    (hv0 : v (γ t₀) ≠ 0) : ∀ᶠ t in 𝓝[≠] t₀, γ t ≠ γ t₀ := by
  have h := hγ.eventually_hasDerivAt.self_of_nhds
  have e : tangentCoordChange I (γ t₀) (γ t₀) (γ t₀) (v (γ t₀)) = v (γ t₀) :=
    tangentCoordChange_self (mem_extChartAt_source (γ t₀))
  have h2 := (h.congr_deriv e).eventually_ne (c := extChartAt I (γ t₀) (γ t₀)) hv0
  filter_upwards [h2] with t ht hEq
  exact ht (by rw [Function.comp_apply, hEq])

variable [T2Space M] [BoundarylessManifold I M]

/-- **The least period of a closed orbit.**  A global integral curve of a `C¹` vector field on a
Hausdorff manifold without boundary which is not injective, and which at time `0` is at a point
where the field does not vanish, has a least positive period `T`: two times have the same image
exactly when they differ by an integer multiple of `T`. -/
theorem exists_pos_forall_eq_iff_of_isMIntegralCurve (hγ : IsMIntegralCurve γ v)
    (hv : ContMDiff I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (hv0 : v (γ 0) ≠ 0) (hinj : ¬ Injective γ) :
    ∃ T > (0 : ℝ), ∀ s t, γ s = γ t ↔ ∃ k : ℤ, s - t = k * T := by
  -- the group of periods
  let P : AddSubgroup ℝ :=
    { carrier := {T | Periodic γ T}
      add_mem' := fun ha hb => ha.add_period hb
      zero_mem' := fun x => by rw [add_zero]
      neg_mem' := fun ha => ha.neg }
  have hPeq : ∀ s t, γ s = γ t ↔ s - t ∈ P := by
    intro s t
    constructor
    · exact fun h => hγ.periodic_of_eq hv h
    · intro h
      have h1 : γ (t + (s - t)) = γ t := h t
      rwa [add_sub_cancel] at h1
  -- zero is isolated among the periods
  have hev := eventually_ne_of_isMIntegralCurveAt (hγ.isMIntegralCurveAt 0) hv0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hd : Disjoint (P : Set ℝ) (Ioo 0 ε) := by
    rw [Set.disjoint_left]
    intro T hT hTI
    have h1 : γ T ≠ γ 0 := by
      refine hball ⟨?_, hTI.1.ne'⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hTI.1]
      exact hTI.2
    have h2 : γ (0 + T) = γ 0 := hT 0
    rw [zero_add] at h2
    exact h1 h2
  obtain ⟨b, hb⟩ := AddSubgroup.cyclic_of_isolated_zero hε hd
  have hmem : ∀ x, x ∈ P ↔ ∃ k : ℤ, (k : ℝ) * b = x := by
    intro x
    rw [hb, AddSubgroup.mem_closure_singleton]
    simp only [zsmul_eq_mul]
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hinj
    intro s t hst
    obtain ⟨k, hk⟩ := (hmem _).1 ((hPeq s t).1 hst)
    rw [mul_zero] at hk
    linarith
  refine ⟨|b|, abs_pos.2 hb0, fun s t => ?_⟩
  rw [hPeq, hmem]
  constructor
  · rintro ⟨k, hk⟩
    rcases abs_choice b with h | h
    · exact ⟨k, by rw [h, ← hk]⟩
    · exact ⟨-k, by rw [h, ← hk]; push_cast; ring⟩
  · rintro ⟨k, hk⟩
    rcases abs_choice b with h | h
    · exact ⟨k, by rw [hk, h]⟩
    · exact ⟨-k, by rw [hk, h]; push_cast; ring⟩

end Periodic

end Manifold
