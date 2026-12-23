/-
Local time functions of a nowhere vanishing vector field on a curve with boundary.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Time functions on one-manifolds with boundary

Let `v` be a smooth nowhere vanishing vector field on a manifold `M` charted over the half line.
A time function of `v` on an open set `U` is a smooth injective function `τ` on `U` with
`dτ (v) = 1`: the integral curves of `v` are the maps `t ↦ τ⁻¹ (t + c)`.  Every point has one,
found by integrating the reciprocal of the coordinate of `v`, also at the boundary, where the
local existence theorem for integral curves does not apply; two of them differ by a locally
constant function.

## Main definitions

* `Manifold.IsTimeFunction`: a time function, with a continuous inverse on an interval of values.

## Main results

* `Manifold.exists_isTimeFunction`: every point has a time function; the values around it fill
  a neighbourhood of its value at an interior point, a one-sided one at a boundary point.
* `Manifold.IsTimeFunction.eventually_sub_eq`: two time functions differ by a constant near
  every common point.
-/

open Set Filter Function Bundle Topology
open scoped Manifold Topology ContDiff

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
  {v : (x : M) → TangentSpace (𝓡∂ 1) x}

/-- A function `τ` which is a time of the vector field `v` on the open set `U`: it is smooth,
its derivative along `v` is `1`, and it is injective with an interval as image and a continuous
inverse there.  Its values on `U` differ by less than `1 / 2`. -/
structure IsTimeFunction (v : (x : M) → TangentSpace (𝓡∂ 1) x) (U : Set M) (τ : M → ℝ) :
    Prop where
  isOpen : IsOpen U
  contMDiffOn : ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ τ U
  mfderiv_apply : ∀ y ∈ U, mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) τ y (v y) = (1 : ℝ)
  ordConnected : (τ '' U).OrdConnected
  exists_inverse : ∃ σ : ℝ → M, ContinuousOn σ (τ '' U) ∧ ∀ y ∈ U, σ (τ y) = y
  abs_sub_lt : ∀ y ∈ U, ∀ z ∈ U, |τ y - τ z| < 1 / 2

namespace IsTimeFunction

variable {U : Set M} {τ : M → ℝ}

/-- A time function is injective. -/
theorem injOn (h : IsTimeFunction v U τ) : InjOn τ U := by
  obtain ⟨σ, -, hσ⟩ := h.exists_inverse
  exact LeftInvOn.injOn hσ

end IsTimeFunction

variable [IsManifold (𝓡∂ 1) ∞ M]

/-- A function with differentiable values whose derivative along a nowhere vanishing field is
zero on an open set is locally constant there. -/
theorem eventually_eq_of_mfderiv_apply_eq_zero {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : ∀ y ∈ U, MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) f y) (hv0 : ∀ y ∈ U, v y ≠ 0)
    (hfv : ∀ y ∈ U, mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) f y (v y) = (0 : ℝ)) {x : M} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  have hzero : ∀ y ∈ U, mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) f y = 0 := by
    intro y hy
    have key : ∀ (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin 1)),
        w ≠ 0 → A w = 0 → A = 0 := by
      intro A w hw hA
      refine ContinuousLinearMap.ext fun u => ?_
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) hw u
      rw [map_smul, hA, smul_zero, zero_apply]
    exact key _ (v y) (hv0 y hy) (hfv y hy)
  set e := extChartAt (𝓡∂ 1) x with he
  have hS : e.target ∩ e.symm ⁻¹' U ∈ 𝓝[range (𝓡∂ 1)] (e x) := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin x) ?_
    exact mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds (hU.mem_nhds hx))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hS
  set B := Metric.ball (e x) r ∩ range (𝓡∂ 1) with hB
  have hconv : Convex ℝ B :=
    (convex_ball _ _).inter (ModelWithCorners.convex_range (𝓡∂ 1))
  have hdiff : ∀ u ∈ B, HasFDerivWithinAt (f ∘ e.symm) (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
      B u := by
    intro u hu
    obtain ⟨hut, huU⟩ := hball hu
    have h1 := (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ 1) hut).hasMFDerivWithinAt
    have h2 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) f (e.symm u) 0 := by
      rw [← hzero _ huU]
      exact (hf _ huU).hasMFDerivAt
    have h3 := (h2.comp_hasMFDerivWithinAt u h1).mono (inter_subset_right (s := Metric.ball (e x) r))
    have h4 := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h3
    rw [ContinuousLinearMap.zero_comp] at h4
    exact h4
  have hconst : ∀ u ∈ B, (f ∘ e.symm) u = (f ∘ e.symm) (e x) := by
    intro u hu
    refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) hconv
      (fun z hz => (hdiff z hz).differentiableWithinAt) (fun z hz => ?_) hu
      ⟨Metric.mem_ball_self hr, extChartAt_target_subset_range x (mem_extChartAt_target x)⟩
    refine (hdiff z hz).fderivWithin ?_
    rw [hB, inter_comm]
    exact ((𝓡∂ 1).uniqueDiffOn.inter Metric.isOpen_ball) z ⟨hz.2, hz.1⟩
  have hsrc : e.source ∈ 𝓝 x := extChartAt_source_mem_nhds x
  have hpre : e ⁻¹' Metric.ball (e x) r ∈ 𝓝 x :=
    (continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  filter_upwards [hsrc, hpre] with y hys hyb
  have h := hconst (e y) ⟨hyb, extChartAt_target_subset_range x (e.map_source hys)⟩
  simpa only [comp_apply, e.left_inv hys, e.left_inv (mem_extChartAt_source x)] using h

/-- Two time functions of one field differ by a constant near every common point. -/
theorem IsTimeFunction.eventually_sub_eq {U U' : Set M} {τ τ' : M → ℝ}
    (h : IsTimeFunction v U τ) (h' : IsTimeFunction v U' τ') (hv0 : ∀ y, v y ≠ 0) {x : M}
    (hx : x ∈ U) (hx' : x ∈ U') : ∀ᶠ y in 𝓝 x, τ' y - τ' x = τ y - τ x := by
  have hd : ∀ y ∈ U ∩ U', MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) τ y ∧
      MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) τ' y := fun y hy =>
    ⟨(h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hy.1)).mdifferentiableAt (by simp),
      (h'.contMDiffOn.contMDiffAt (h'.isOpen.mem_nhds hy.2)).mdifferentiableAt (by simp)⟩
  have hev : ∀ᶠ y in 𝓝 x, τ' y - τ y = τ' x - τ x := by
    refine eventually_eq_of_mfderiv_apply_eq_zero (v := v) (f := τ' - τ)
      (h.isOpen.inter h'.isOpen) (fun y hy => (hd y hy).2.sub (hd y hy).1) (fun y _ => hv0 y)
      (fun y hy => ?_) ⟨hx, hx'⟩
    have hsub := ((hd y hy).2.hasMFDerivAt.sub (hd y hy).1.hasMFDerivAt).mfderiv
    rw [hsub]
    refine sub_eq_zero.2 ?_
    exact (h'.mfderiv_apply y hy.2).trans (h.mfderiv_apply y hy.1).symm
  filter_upwards [hev] with y hy
  linarith

/-- The coordinate of a vector field in the preferred chart at `x`. -/
def fieldCoord (v : (x : M) → TangentSpace (𝓡∂ 1) x) (x y : M) : ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (extChartAt (𝓡∂ 1) x) y (v y))

/-- The coordinate of a smooth field is smooth on the chart. -/
theorem contMDiffOn_fieldCoord
    (hv : ContMDiff (𝓡∂ 1) (𝓡∂ 1).tangent ∞
      (fun y => (⟨y, v y⟩ : TangentBundle (𝓡∂ 1) M))) (x : M) :
    ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fieldCoord v x)
      (chartAt (EuclideanHalfSpace 1) x).source := by
  set e := trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡∂ 1)) x with he
  have hb : e.baseSet = (chartAt (EuclideanHalfSpace 1) x).source :=
    TangentBundle.trivializationAt_baseSet x
  have h1 : ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
      (fun y => (e ⟨y, v y⟩).2) e.baseSet :=
    (e.contMDiffOn_section_baseSet_iff).1 hv.contMDiffOn
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contMDiff.comp_contMDiffOn h1
  rw [hb] at h2
  refine h2.congr fun y hy => ?_
  have h3 : e.continuousLinearMapAt ℝ y (v y) = (e ⟨y, v y⟩).2 := by
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem]
    rw [hb]
    exact hy
  have h4 : fieldCoord v x y =
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (e.continuousLinearMapAt ℝ y (v y)) := by
    simp only [he, TangentBundle.continuousLinearMapAt_trivializationAt hy]
    rfl
  rw [comp_apply, ← h3]
  exact h4

omit [IsManifold (𝓡∂ 1) ∞ M] in
/-- A vector of the line is its coordinate times the basis vector. -/
theorem single_proj_zero (u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace.single (0 : Fin 1) (u 0) = u := by
  ext i
  simp [Subsingleton.elim i 0]

/-- The coordinate of a nonzero vector is nonzero. -/
theorem fieldCoord_ne_zero {x y : M} (hy : y ∈ (extChartAt (𝓡∂ 1) x).source) (hv : v y ≠ 0) :
    fieldCoord v x y ≠ 0 := by
  intro h
  obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡∂ 1) hy
  refine hv (A.injective ?_)
  rw [map_zero, ← ContinuousLinearEquiv.coe_coe, hA]
  have key : ∀ w : EuclideanSpace ℝ (Fin 1), w 0 = 0 → w = 0 := fun w hw => by
    rw [← single_proj_zero w, hw]
    ext i
    simp
  exact key _ h

/-- A primitive of a continuous nowhere vanishing function is an open embedding of the line. -/
theorem isOpenEmbedding_of_hasStrictDerivAt {G g : ℝ → ℝ}
    (hG : ∀ s, HasStrictDerivAt G (g s) s) (hg : Continuous g) (hg0 : ∀ s, g s ≠ 0) :
    IsOpenEmbedding G ∧ (StrictMono G ∨ StrictAnti G) := by
  have hc : Continuous G := continuous_iff_continuousAt.2 fun s => (hG s).hasDerivAt.continuousAt
  have hmono : StrictMono G ∨ StrictAnti G := by
    rcases lt_or_gt_of_ne (hg0 0) with h0 | h0
    · refine Or.inr (strictAnti_of_hasDerivAt_neg (fun s => (hG s).hasDerivAt) fun s => ?_)
      by_contra hs
      obtain ⟨t, -, ht⟩ : (0 : ℝ) ∈ g '' univ :=
        isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ s) hg.continuousOn
          ⟨h0.le, not_lt.1 hs⟩
      exact hg0 t ht
    · refine Or.inl (strictMono_of_hasDerivAt_pos (fun s => (hG s).hasDerivAt) fun s => ?_)
      by_contra hs
      obtain ⟨t, -, ht⟩ : (0 : ℝ) ∈ g '' univ :=
        isPreconnected_univ.intermediate_value (mem_univ s) (mem_univ 0) hg.continuousOn
          ⟨not_lt.1 hs, h0.le⟩
      exact hg0 t ht
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hc
    (hmono.elim StrictMono.injective StrictAnti.injective) ?_, hmono⟩
  exact isOpenMap_of_hasStrictDerivAt hG hg0

/-- Every point has a time function.  Its values fill a neighbourhood of the value at the point
or, at a boundary point, a one-sided neighbourhood. -/
theorem exists_isTimeFunction
    (hv : ContMDiff (𝓡∂ 1) (𝓡∂ 1).tangent ∞
      (fun y => (⟨y, v y⟩ : TangentBundle (𝓡∂ 1) M)))
    (hv0 : ∀ y, v y ≠ 0) (x : M) :
    ∃ (U : Set M) (τ : M → ℝ), IsTimeFunction v U τ ∧ x ∈ U ∧ τ x = 0 ∧
      ((¬ (𝓡∂ 1).IsBoundaryPoint x ∧ τ '' U ∈ 𝓝 0) ∨
        (τ '' U ⊆ Ici 0 ∧ τ '' U ∈ 𝓝[≥] 0) ∨ (τ '' U ⊆ Iic 0 ∧ τ '' U ∈ 𝓝[≤] 0)) := by
  set e := extChartAt (𝓡∂ 1) x with he
  set pr : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1) with hpr
  set s₀ : ℝ := e x 0 with hs₀
  have hrange : ∀ u : EuclideanSpace ℝ (Fin 1), u ∈ range (𝓡∂ 1) ↔ 0 ≤ u 0 := by
    intro u
    rw [range_modelWithCornersEuclideanHalfSpace]
    rfl
  have hs₀0 : 0 ≤ s₀ := (hrange _).1 (extChartAt_target_subset_range (I := 𝓡∂ 1) x (mem_extChartAt_target (I := 𝓡∂ 1) x))
  have hsingle : Continuous fun s : ℝ => EuclideanSpace.single (0 : Fin 1) s := by
    have h : (fun s : ℝ => EuclideanSpace.single (0 : Fin 1) s) =
        fun s => s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      funext s
      ext i
      simp [Subsingleton.elim i 0]
    rw [h]
    exact continuous_id.smul continuous_const
  obtain ⟨r, hr, hrtarget⟩ : ∃ r > 0, ∀ s ∈ Icc (s₀ - r) (s₀ + r), 0 ≤ s →
      EuclideanSpace.single (0 : Fin 1) s ∈ e.target := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 1) x)
    have hpre : (fun s : ℝ => EuclideanSpace.single (0 : Fin 1) s) ⁻¹' Metric.ball (e x) δ ∈
        𝓝 s₀ := by
      refine hsingle.continuousAt.preimage_mem_nhds ?_
      rw [hs₀, single_proj_zero]
      exact Metric.ball_mem_nhds _ hδ
    obtain ⟨r, hr, hrsub⟩ := (Metric.nhds_basis_closedBall.mem_iff).1 hpre
    refine ⟨r, hr, fun s hs h0 => hball ⟨?_, (hrange _).2 (by simpa using h0)⟩⟩
    exact hrsub (by rwa [Real.closedBall_eq_Icc])
  -- the coordinate interval and the reciprocal of the field
  set lo := max (s₀ - r) 0 with hlo
  set hi := s₀ + r with hhi
  have hlohi : lo < hi := max_lt (by linarith) (by linarith)
  have hmemI : ∀ s ∈ Icc lo hi, EuclideanSpace.single (0 : Fin 1) s ∈ e.target := fun s hs =>
    hrtarget s ⟨(le_max_left _ _).trans hs.1, hs.2⟩ ((le_max_right _ _).trans hs.1)
  set g : ℝ → ℝ := fun s => (fieldCoord v x (e.symm (EuclideanSpace.single (0 : Fin 1) s)))⁻¹
    with hg
  have hcoord0 : ∀ s ∈ Icc lo hi,
      fieldCoord v x (e.symm (EuclideanSpace.single (0 : Fin 1) s)) ≠ 0 := fun s hs =>
    fieldCoord_ne_zero (e.map_target (hmemI s hs)) (hv0 _)
  have hgsm : ContDiffOn ℝ ∞ g (Icc lo hi) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
        (fun s : ℝ => EuclideanSpace.single (0 : Fin 1) s) (Icc lo hi) := by
      refine (ContDiff.contMDiff ?_).contMDiffOn
      exact contDiff_piLp' 2 fun i => by
        simp only [Subsingleton.elim i 0, PiLp.single_eq_same]
        exact contDiff_id
    have h2 := (contMDiffOn_fieldCoord hv x).comp
      ((contMDiffOn_extChartAt_symm (I := 𝓡∂ 1) (n := ∞) x).comp h1 fun s hs => hmemI s hs)
      (fun s hs => by
        rw [mem_preimage, ← extChartAt_source (I := 𝓡∂ 1)]
        exact e.map_target (hmemI s hs))
    exact (contMDiffOn_iff_contDiffOn.1 h2).inv hcoord0
  set gext : ℝ → ℝ := IccExtend hlohi.le ((Icc lo hi).domRestrict g) with hgext
  have hgc : Continuous gext := (hgsm.continuousOn.domRestrict).Icc_extend'
  have hgext0 : ∀ s, gext s ≠ 0 := fun s =>
    inv_ne_zero (hcoord0 _ (projIcc lo hi hlohi.le s).2)
  have hgeq : ∀ s ∈ Icc lo hi, gext s = g s := fun s hs => by
    rw [hgext, IccExtend_of_mem _ _ hs]
    rfl
  set G : ℝ → ℝ := fun s => ∫ t in s₀..s, gext t with hG
  have hGd : ∀ s, HasStrictDerivAt G (gext s) s := fun s => hgc.integral_hasStrictDerivAt s₀ s
  have hGsm : ContDiffOn ℝ ∞ G (Icc lo hi) := by
    refine (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hlohi)).2
      ⟨fun s _ => (hGd s).hasDerivAt.differentiableAt.differentiableWithinAt, ?_⟩
    refine hgsm.congr fun s hs => ?_
    rw [(hGd s).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlohi s hs), hgeq s hs]
  obtain ⟨hemb, hmono⟩ := isOpenEmbedding_of_hasStrictDerivAt hGd hgc hgext0
  have hG0 : G s₀ = 0 := intervalIntegral.integral_same
  -- the radius
  obtain ⟨ρ, hρ, hρr, hρG, hρint⟩ : ∃ ρ > 0, ρ ≤ r ∧
      (∀ s ∈ Ioo (s₀ - ρ) (s₀ + ρ), |G s| < 1 / 4) ∧ (0 < s₀ → ρ ≤ s₀) := by
    have h : ∀ᶠ s in 𝓝 s₀, |G s| < 1 / 4 := by
      have hc : Continuous fun s => |G s| := hemb.continuous.abs
      exact hc.continuousAt.eventually_lt continuousAt_const (by rw [hG0]; norm_num)
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨min (min ρ r) (if 0 < s₀ then s₀ else 1), ?_, ?_, ?_, ?_⟩
    · refine lt_min (lt_min hρ hr) ?_
      split
      · assumption
      · exact one_pos
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · intro s hs
      refine hρsub (abs_sub_lt_iff.2 ⟨?_, ?_⟩)
      all_goals
        have := (min_le_left (min ρ r) (if 0 < s₀ then s₀ else 1)).trans (min_le_left ρ r)
        linarith [hs.1, hs.2]
    · intro h
      rw [if_pos h]
      exact min_le_right _ _
  set K := Ioo (s₀ - ρ) (s₀ + ρ) ∩ Ici 0 with hK
  have hKI : K ⊆ Icc lo hi := fun s hs =>
    ⟨max_le (by linarith [hs.1.1]) hs.2, by linarith [hs.1.2]⟩
  set U := e.source ∩ e ⁻¹' (pr ⁻¹' Ioo (s₀ - ρ) (s₀ + ρ)) with hU
  have hUo : IsOpen U :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      (isOpen_Ioo.preimage pr.continuous)
  have hxU : x ∈ U := ⟨mem_extChartAt_source x, by
    change s₀ ∈ Ioo (s₀ - ρ) (s₀ + ρ)
    constructor <;> linarith⟩
  have hUK : ∀ y ∈ U, pr (e y) ∈ K := fun y hy =>
    ⟨hy.2, (hrange _).1 (extChartAt_target_subset_range x (e.map_source hy.1))⟩
  set τ : M → ℝ := fun y => G (pr (e y)) with hτ
  have himg : τ '' U = G '' K := by
    refine Subset.antisymm (image_subset_iff.2 fun y hy => mem_image_of_mem G (hUK y hy)) ?_
    rintro _ ⟨s, hs, rfl⟩
    have ht := hmemI s (hKI hs)
    have hpe : pr (e (e.symm (EuclideanSpace.single (0 : Fin 1) s))) = s := by
      rw [e.right_inv ht]
      simp [hpr]
    refine ⟨_, ⟨e.map_target ht, ?_⟩, ?_⟩
    · rw [mem_preimage, mem_preimage, hpe]
      exact hs.1
    · rw [hτ]
      dsimp only
      rw [hpe]
  have hback : ∀ y ∈ U, e.symm (EuclideanSpace.single (0 : Fin 1) (pr (e y))) = y := fun y hy => by
    rw [show EuclideanSpace.single (0 : Fin 1) (pr (e y)) = e y from single_proj_zero (e y)]
    exact e.left_inv hy.1
  refine ⟨U, τ, ⟨hUo, ?_, ?_, ?_, ?_, ?_⟩, hxU, hG0, ?_⟩
  · have h1 : ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun y => pr (e y)) U :=
      pr.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt.mono fun y hy => by
        rw [← extChartAt_source (I := 𝓡∂ 1)]
        exact hy.1)
    exact hGsm.contMDiffOn.comp h1 fun y hy => hKI (hUK y hy)
  · intro y hy
    have hys : y ∈ (chartAt (EuclideanHalfSpace 1) x).source := by
      rw [← extChartAt_source (I := 𝓡∂ 1)]
      exact hy.1
    have h1 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) e y
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) e y) :=
      (mdifferentiableAt_extChartAt hys).hasMFDerivAt
    have h2 := ((hGd (pr (e y))).hasDerivAt.comp_hasFDerivAt (e y) pr.hasFDerivAt).hasMFDerivAt
    have h3 := (h2.comp y h1).mfderiv
    change mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) ((G ∘ pr) ∘ e) y (v y) = (1 : ℝ)
    rw [h3]
    change gext (pr (e y)) • fieldCoord v x y = (1 : ℝ)
    rw [hgeq _ (hKI (hUK y hy)), hg]
    dsimp only
    rw [hback y hy, smul_eq_mul, inv_mul_cancel₀ (fieldCoord_ne_zero hy.1 (hv0 y))]
  · rw [himg]
    exact ((isPreconnected_Ioo.ordConnected.inter ordConnected_Ici).isPreconnected.image G
      hemb.continuous.continuousOn).ordConnected
  · refine ⟨fun t => e.symm (EuclideanSpace.single (0 : Fin 1)
      ((hemb.toOpenPartialHomeomorph G).symm t)), ?_, fun y hy => ?_⟩
    · rw [himg]
      have h1 : ContinuousOn (hemb.toOpenPartialHomeomorph G).symm (range G) := by
        simpa using (hemb.toOpenPartialHomeomorph G).continuousOn_symm
      refine (continuousOn_extChartAt_symm x).comp
        (hsingle.comp_continuousOn (h1.mono (image_subset_range G K))) ?_
      rintro _ ⟨s, hs, rfl⟩
      dsimp only
      rw [hemb.toOpenPartialHomeomorph_left_inv]
      exact hmemI s (hKI hs)
    · rw [hτ]
      dsimp only
      rw [hemb.toOpenPartialHomeomorph_left_inv, hback y hy]
  · intro y hy z hz
    have hy' := hρG _ (hUK y hy).1
    have hz' := hρG _ (hUK z hz).1
    rw [abs_lt] at hy' hz' ⊢
    rw [hτ]
    constructor <;> linarith
  · rw [himg]
    rcases hs₀0.eq_or_lt with h | h
    · -- a boundary point
      have hKeq : K = Ico 0 ρ := by
        ext s
        simp only [hK, ← h, mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
        constructor
        · intro hs
          exact ⟨hs.2, by linarith [hs.1.2]⟩
        · intro hs
          exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hs.1⟩
      have hG00 : G 0 = 0 := h.symm ▸ hG0
      refine Or.inr ?_
      rcases hmono with hm | hm
      · refine Or.inl ⟨?_, ?_⟩
        · rintro _ ⟨s, hs, rfl⟩
          rw [mem_Ici, ← hG00]
          exact hm.monotone hs.2
        · rw [hKeq]
          have hsub := intermediate_value_Ico hρ.le hemb.continuous.continuousOn
          refine mem_of_superset (Ico_mem_nhdsGE ?_) (hG00 ▸ hsub)
          rw [← hG00]
          exact hm hρ
      · refine Or.inr ⟨?_, ?_⟩
        · rintro _ ⟨s, hs, rfl⟩
          rw [mem_Iic, ← hG00]
          exact hm.antitone hs.2
        · rw [hKeq]
          have hsub := intermediate_value_Ico' hρ.le hemb.continuous.continuousOn
          refine mem_of_superset (Ioc_mem_nhdsLE ?_) (hG00 ▸ hsub)
          rw [← hG00]
          exact hm hρ
    · refine Or.inl ⟨?_, ?_⟩
      · intro hb
        have hfr := (ModelWithCorners.isBoundaryPoint_iff (I := 𝓡∂ 1)).1 hb
        rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hfr
        exact h.ne hfr
      · have hnhds : G '' Ioo (s₀ - ρ) (s₀ + ρ) ∈ 𝓝 (0 : ℝ) := by
          rw [← hG0]
          exact hemb.isOpenMap.image_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
        refine mem_of_superset hnhds (image_mono fun s hs => ⟨hs, ?_⟩)
        have := hρint h
        exact (by linarith [hs.1] : (0 : ℝ) ≤ s)

end Manifold
