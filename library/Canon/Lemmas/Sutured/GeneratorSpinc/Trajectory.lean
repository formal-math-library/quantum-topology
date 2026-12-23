/-
The trajectories through the crossings of a balanced diagram.
-/
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Sutured.Diagram

/-!
# Trajectories through crossings

Through a crossing of the `i`-th lower and the `j`-th upper circle of a balanced diagram runs an
integral curve of the field defined for all times, from the `i`-th zero of index one to the `j`-th
zero of index two.  The height increases strictly along it and it stays in the interior of the
manifold: at a point of the boundary of height strictly between `-1` and `1` the field is tangent
to the boundary, so a curve through such a point would stay in the boundary.

## Main results

* `Sutured.BalancedDiagram.exists_trajectory`: the trajectory through a crossing.
* `Sutured.BalancedDiagram.trajectory_unique`: trajectories with one common point at time `0`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- Integral curves of the field defined for all times are determined by their value at `0`. -/
theorem trajectory_unique {c c' : ℝ → M} (hc : IsMIntegralCurve c D.field)
    (hc' : IsMIntegralCurve c' D.field) {t₀ : ℝ} (h : c t₀ = c' t₀) : c = c' := by
  funext t
  exact eqOn_Ioo_of_isMIntegralCurveOn (D.isGradientLike.1.of_le (by simp))
    (a := -(|t| + |t₀| + 1)) (b := |t| + |t₀| + 1)
    ⟨by linarith [neg_abs_le t₀, abs_nonneg t], by linarith [le_abs_self t₀, abs_nonneg t]⟩
    (hc.isMIntegralCurveOn _) (hc'.isMIntegralCurveOn _) h
    ⟨by linarith [neg_abs_le t, abs_nonneg t₀], by linarith [le_abs_self t, abs_nonneg t₀]⟩

/-- The derivative of the height along an integral curve. -/
theorem hasDerivAt_height_comp {c : ℝ → M} (hc : IsMIntegralCurve c D.field) (t : ℝ) :
    HasDerivAt (D.height ∘ c)
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (c t) (D.field (c t))) t := by
  have h := (((D.isGradientLike.2.1 (c t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (hc t))
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  refine hasDerivAt_iff_hasFDerivAt.2 (h.congr_fderiv (ContinuousLinearMap.ext_ring ?_))
  show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (c t) ((1 : ℝ) • D.field (c t)) = _
  rw [one_smul]
  exact (one_smul ℝ _).symm

/-- The height increases at the interior points where the field has no zero. -/
theorem height_deriv_pos {q : M} (hq : q ∈ (𝓡∂ 3).interior M) (h0 : D.field q ≠ 0) :
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q (D.field q)) := by
  refine D.isGradientLike.2.2.2.2.2.2.2.1 q ?_ h0
  rintro ⟨i, z, he | he⟩ <;>
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1 hq
      (γ.collar_subset i ⟨_, he.symm⟩)

/-- The height does not decrease along an integral curve. -/
theorem monotone_height_comp {c : ℝ → M} (hc : IsMIntegralCurve c D.field) :
    Monotone (D.height ∘ c) := by
  refine monotone_of_deriv_nonneg (fun t => (D.hasDerivAt_height_comp hc t).differentiableAt)
    fun t => ?_
  by_cases h0 : D.field (c t) = 0
  · rw [(D.hasDerivAt_height_comp hc t).deriv]
    show (0 : ℝ) ≤ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (c t) (D.field (c t))
    rw [h0, map_zero]
    exact le_rfl
  by_cases he : ∃ i z, c t = γ.collar i (z, -1) ∨ c t = γ.collar i (z, 1)
  swap
  · rw [(D.hasDerivAt_height_comp hc t).deriv]
    exact (D.isGradientLike.2.2.2.2.2.2.2.1 _ he h0).le
  obtain ⟨hI, hm, hp, -⟩ := D.isGradientLike.2.2.2.2.2.2.1
  obtain ⟨i, z, he | he⟩ := he
  · refine (IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)).ge
    show D.height (c t) ≤ D.height (c s)
    rw [he, hm _ ((γ.mem_rMinus_iff i _).2 le_rfl)]
    exact (hI _).1
  · refine (IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => ?_)).ge
    show D.height (c s) ≤ D.height (c t)
    rw [he, hp _ ((γ.mem_rPlus_iff i _).2 le_rfl)]
    exact (hI _).2

/-- At a boundary point of height strictly between `-1` and `1` the field is tangent to the
boundary. -/
theorem field_apply_zero_of_mem_boundary {q : M} (hq : q ∈ (𝓡∂ 3).boundary M)
    (hf : D.height q ∈ Ioo (-1 : ℝ) 1) :
    @id (EuclideanSpace ℝ (Fin 3)) (D.field q) 0 = 0 := by
  obtain ⟨-, hm, hp, -⟩ := D.isGradientLike.2.2.2.2.2.2.1
  have hq' := hq
  rw [γ.boundary_eq, D.tori_eq_empty, union_empty] at hq'
  obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ : ∃ i, q ∈ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
    rcases hq' with (h | h) | h
    · exact absurd (hp q h) hf.2.ne
    · exact absurd (hm q h) hf.1.ne'
    · exact mem_iUnion.1 h
  obtain ⟨a, -, hav⟩ := (D.isGradientLike.2.2.2.2.2.2.2.2 _).2.2 i z t (Ioo_subset_Icc_self ht) rfl
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t :=
    (((γ.collar i).contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id)) t).mdifferentiableAt (by simp)
  show (show EuclideanSpace ℝ (Fin 3) from D.field (γ.collar i (z, t))) 0 = 0
  rw [hav]
  show a * @id (EuclideanSpace ℝ (Fin 3))
    (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ)) 0 = 0
  rw [mfderiv_apply_zero_eq_zero hc BoundarylessManifold.isInteriorPoint
    (γ.collar_subset i ⟨_, rfl⟩) (1 : ℝ), mul_zero]

/-- An integral curve through a boundary point of height strictly between `-1` and `1` is in the
boundary at all nearby times. -/
theorem eventually_mem_boundary {c : ℝ → M} (hc : IsMIntegralCurve c D.field) {t₀ : ℝ}
    (hb : c t₀ ∈ (𝓡∂ 3).boundary M) (hf : D.height (c t₀) ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ t in 𝓝 t₀, c t ∈ (𝓡∂ 3).boundary M := by
  set φ := extChartAt (𝓡∂ 3) (c t₀) with hφ
  obtain ⟨K, S, hS, hST, hlip⟩ :=
    exists_lipschitzOnWith_chartField (D.isGradientLike.1.of_le (by simp)) (c t₀)
  have hfS : ∀ᶠ y in 𝓝[range (𝓡∂ 3)] (φ (c t₀)), y ∈ S ∧ D.height (φ.symm y) ∈ Ioo (-1 : ℝ) 1 := by
    refine Filter.Eventually.and hS ?_
    have h1 : ContinuousWithinAt φ.symm φ.target (φ (c t₀)) :=
      continuousOn_extChartAt_symm (c t₀) _ (φ.map_source (mem_extChartAt_source _))
    have h2 : ∀ᶠ y in 𝓝[φ.target] (φ (c t₀)), D.height (φ.symm y) ∈ Ioo (-1 : ℝ) 1 :=
      (D.isGradientLike.2.1.continuous.continuousAt.comp_continuousWithinAt
        h1).preimage_mem_nhdsWithin (isOpen_Ioo.mem_nhds (by
          rw [Function.comp_apply, hφ, extChartAt_to_inv]; exact hf))
    exact h2.filter_mono (nhdsWithin_le_iff.2 (extChartAt_target_mem_nhdsWithin (c t₀)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hfS
  have hcc : ContinuousAt c t₀ := (hc t₀).continuousAt
  have hnear : ∀ᶠ t in 𝓝 t₀, c t ∈ φ.source ∧ φ (c t) ∈ Metric.ball (φ (c t₀)) r ∧
      HasDerivAt (φ ∘ c) (chartField D.field (c t₀) (φ (c t))) t := by
    have hd := (hc.isMIntegralCurveAt t₀).eventually_hasDerivAt
    have h1 : ∀ᶠ t in 𝓝 t₀, c t ∈ φ.source :=
      hcc.preimage_mem_nhds (extChartAt_source_mem_nhds (c t₀))
    have h2 : ∀ᶠ t in 𝓝 t₀, φ (c t) ∈ Metric.ball (φ (c t₀)) r :=
      ((continuousAt_extChartAt (c t₀)).comp hcc).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
    filter_upwards [h1, h2, hd] with t ht1 ht2 ht3
    refine ⟨ht1, ht2, ?_⟩
    rw [chartField, φ.left_inv ht1]
    exact ht3
  obtain ⟨δ, hδ, hIoo⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  rw [Real.ball_eq_Ioo] at hIoo
  set I : Set ℝ := Ioo (t₀ - δ) (t₀ + δ)
  let y : ℝ → ℝ := fun t => φ (c t) 0
  let y' : ℝ → ℝ := fun t => chartField D.field (c t₀) (φ (c t)) 0
  have hy0 : y t₀ = 0 :=
    (isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source _)).1 hb
  have hyd : ∀ t ∈ I, HasDerivAt y (y' t) t := fun t ht =>
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t (hIoo t ht).2.2
  -- on the plane the field is tangent, so its normal part is at most `K` times the distance
  have hbound : ∀ t ∈ I, |y' t| ≤ K * y t := by
    intro t ht
    obtain ⟨hsrc, hmem, -⟩ := hIoo t ht
    set z := φ (c t)
    have hz0 : 0 ≤ z 0 := zero_le_extChartAt_apply_zero (c t₀) (c t)
    set z' := z - EuclideanSpace.single (0 : Fin 3) (z 0)
    have hz'0 : z' 0 = 0 := by simp [z']
    have hzr : z ∈ range (𝓡∂ 3) := by
      rw [range_modelWithCornersEuclideanHalfSpace]; exact hz0
    have hz'r : z' ∈ range (𝓡∂ 3) := by
      rw [range_modelWithCornersEuclideanHalfSpace]; exact hz'0.ge
    have hz'm : z' ∈ Metric.ball (φ (c t₀)) r := by
      rw [Metric.mem_ball, EuclideanSpace.dist_eq] at hmem ⊢
      refine lt_of_le_of_lt (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)) hmem
      rcases eq_or_ne i 0 with rfl | hi
      · rw [hz'0, show φ (c t₀) 0 = 0 from hy0, dist_self]
        simpa using sq_nonneg _
      · simp [z', hi]
    obtain ⟨hzS, -⟩ := hball ⟨hmem, hzr⟩
    obtain ⟨hz'S, hz'f⟩ := hball ⟨hz'm, hz'r⟩
    have hb' : φ.symm z' ∈ (𝓡∂ 3).boundary M :=
      (isBoundaryPoint_iff_extChartAt_apply_zero (φ.map_target (hST hz'S))).2
        (by rw [φ.right_inv (hST hz'S)]; exact hz'0)
    have h0 : chartField D.field (c t₀) z' 0 = 0 :=
      tangentCoordChange_apply_zero (φ.map_target (hST hz'S)) hb'
        (D.field_apply_zero_of_mem_boundary hb' hz'f)
    have hdist : dist z z' = z 0 := by
      rw [dist_eq_norm, show z - z' = EuclideanSpace.single (0 : Fin 3) (z 0) from sub_sub_self z _,
        PiLp.norm_single, Real.norm_of_nonneg hz0]
    calc |y' t| = ‖(chartField D.field (c t₀) z - chartField D.field (c t₀) z') 0‖ := by
          rw [PiLp.sub_apply, h0, sub_zero, Real.norm_eq_abs]
      _ ≤ ‖chartField D.field (c t₀) z - chartField D.field (c t₀) z'‖ := PiLp.norm_apply_le _ _
      _ ≤ K * dist z z' := by rw [← dist_eq_norm]; exact hlip.dist_le_mul z hzS z' hz'S
      _ = K * y t := by rw [hdist]
  have hy_nonneg : ∀ t, 0 ≤ y t := fun t => zero_le_extChartAt_apply_zero (c t₀) (c t)
  -- hence it stays zero
  have hexp : ∀ σ : ℝ, ∀ t ∈ I, HasDerivAt (fun t => Real.exp (σ * t) * y t)
      (Real.exp (σ * t) * (σ * y t + y' t)) t := fun σ t ht => by
    refine ((((hasDerivAt_id t).const_mul σ).exp).mul (hyd t ht)).congr_deriv ?_
    simp only [id]
    ring
  have hzero : ∀ t ∈ I, y t = 0 := by
    intro t ht
    have ht0 : t₀ ∈ I := ⟨by linarith, by linarith⟩
    refine le_antisymm ?_ (hy_nonneg t)
    rcases le_total t₀ t with hle | hle
    · have hanti : AntitoneOn (fun t => Real.exp (-K * t) * y t) I :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo _ _)
          (fun s hs => (hexp _ s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hexp _ s (interior_subset hs)).hasDerivWithinAt) fun s hs => by
            have := (abs_le.1 (hbound s (interior_subset hs))).2
            exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      have h := hanti ht0 ht hle
      simp only [hy0, mul_zero] at h
      exact nonpos_of_mul_nonpos_right h (Real.exp_pos _)
    · have hmono : MonotoneOn (fun t => Real.exp (K * t) * y t) I :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
          (fun s hs => (hexp _ s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hexp _ s (interior_subset hs)).hasDerivWithinAt) fun s hs => by
            have := (abs_le.1 (hbound s (interior_subset hs))).1
            exact mul_nonneg (Real.exp_pos _).le (by linarith)
      have h := hmono ht ht0 hle
      simp only [hy0, mul_zero] at h
      exact nonpos_of_mul_nonpos_right h (Real.exp_pos _)
  filter_upwards [Ioo_mem_nhds (show t₀ - δ < t₀ by linarith) (show t₀ < t₀ + δ by linarith)]
    with t ht
  exact (isBoundaryPoint_iff_extChartAt_apply_zero (hIoo t ht).1).2 (hzero t ht)

/-- The trajectory through a crossing of the `i`-th lower and the `j`-th upper circle runs in the
interior from the `i`-th zero of index one to the `j`-th zero of index two, without zeros of the
field and with strictly increasing height. -/
theorem exists_trajectory {p : D.Surface} {i j : Fin D.size} (hi : p ∈ range (D.lower i))
    (hj : p ∈ range (D.upper j)) :
    ∃ c : ℝ → M, IsMIntegralCurve c D.field ∧ c 0 = D.inclusion p ∧
      Tendsto c atBot (𝓝 (D.lowerZero i)) ∧ Tendsto c atTop (𝓝 (D.upperZero j)) ∧
      (∀ t, c t ∈ (𝓡∂ 3).interior M) ∧ (∀ t, D.field (c t) ≠ 0) ∧
      StrictMono (D.height ∘ c) := by
  classical
  obtain ⟨hqs, c₁, hc₁, hc₁0, hlim₁⟩ := (D.range_lower i).subset (mem_image_of_mem D.inclusion hi)
  obtain ⟨-, c₂, hc₂, hc₂0, hlim₂⟩ := (D.range_upper j).subset (mem_image_of_mem D.inclusion hj)
  obtain ⟨hint, hh0⟩ := D.range_inclusion.subset hqs
  let c : ℝ → M := fun t => if t ≤ 0 then c₁ t else c₂ t
  have h₁ : EqOn c c₁ (Iic 0) := fun t (ht : t ≤ 0) => if_pos ht
  have h₂ : EqOn c c₂ (Ici 0) := fun t (ht : 0 ≤ t) => by
    rcases ht.eq_or_lt with rfl | ht'
    · simp [c, hc₁0, hc₂0]
    · exact if_neg (not_le.2 ht')
  have hd₁ : ∀ t ∈ Iic (0 : ℝ), HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c (Iic 0) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (D.field (c t))) := fun t ht => by
    rw [h₁ ht]
    exact (hc₁ t ht).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall h₁) (h₁ ht)
  have hd₂ : ∀ t ∈ Ici (0 : ℝ), HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c (Ici 0) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (D.field (c t))) := fun t ht => by
    rw [h₂ ht]
    exact (hc₂ t ht).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall h₂) (h₂ ht)
  have hc : IsMIntegralCurve c D.field := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact (hd₁ t ht.le).hasMFDerivAt (Iic_mem_nhds ht)
    · have h := (hd₁ 0 self_mem_Iic).union (hd₂ 0 self_mem_Ici)
      rw [Iic_union_Ici] at h
      exact hasMFDerivWithinAt_univ.1 h
    · exact (hd₂ t ht.le).hasMFDerivAt (Ici_mem_nhds ht)
  have hlimBot : Tendsto c atBot (𝓝 (D.lowerZero i)) :=
    hlim₁.congr' ((eventually_le_atBot 0).mono fun t ht => (h₁ ht).symm)
  have hlimTop : Tendsto c atTop (𝓝 (D.upperZero j)) :=
    hlim₂.congr' ((eventually_ge_atTop 0).mono fun t ht => (h₂ ht).symm)
  have hc0 : c 0 = D.inclusion p := by rw [h₁ self_mem_Iic, hc₁0]
  obtain ⟨-, hsm, -, hzero, hlow, hup, ⟨hI, -⟩, -, -⟩ := D.isGradientLike
  -- no zero is on the curve
  have hne : ∀ t, D.field (c t) ≠ 0 := by
    intro t h0
    have hconst : IsMIntegralCurve (fun _ : ℝ => c t) D.field := fun s => by
      show HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun _ : ℝ => c t) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (D.field (c t)))
      rw [h0, ContinuousLinearMap.smulRight_zero]
      exact hasMFDerivAt_const (c t) s
    have heq := D.trajectory_unique hc hconst (t₀ := t) rfl
    have hf0 : D.height (c t) = 0 := by rw [← congrFun heq 0, hc0]; exact hh0
    rcases (hzero _).1 h0 with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact (hlow k).2.ne (hk.symm ▸ hf0)
    · exact (hup k).2.ne' (hk.symm ▸ hf0)
  -- the height stays strictly between `-1` and `1`
  have hmono := D.monotone_height_comp hc
  have hfI : ∀ t, D.height (c t) ∈ Ioo (-1 : ℝ) 1 := by
    intro t
    refine ⟨(hI _).1.lt_of_ne fun h => ?_, (hI _).2.lt_of_ne fun h => ?_⟩
    · obtain ⟨s, hs, hsi⟩ := ((eventually_lt_atBot t).and (hlimBot.eventually
        (((𝓡∂ 3).isOpen_interior (M := M) (n := ∞) (by simp)).mem_nhds (hlow i).1.1))).exists
      have hev : D.height ∘ c =ᶠ[𝓝 s] fun _ => (-1 : ℝ) := by
        filter_upwards [Iio_mem_nhds hs] with u hu
        exact le_antisymm ((hmono (le_of_lt hu)).trans h.symm.le) (hI _).1
      have h0 := (D.hasDerivAt_height_comp hc s).unique
        ((hasDerivAt_const s (-1 : ℝ)).congr_of_eventuallyEq hev)
      exact (D.height_deriv_pos hsi (hne s)).ne' h0
    · obtain ⟨s, hs, hsi⟩ := ((eventually_gt_atTop t).and (hlimTop.eventually
        (((𝓡∂ 3).isOpen_interior (M := M) (n := ∞) (by simp)).mem_nhds (hup j).1.1))).exists
      have hev : D.height ∘ c =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hs] with u hu
        exact le_antisymm (hI _).2 (h.symm.le.trans (hmono (le_of_lt hu)))
      have h0 := (D.hasDerivAt_height_comp hc s).unique
        ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev)
      exact (D.height_deriv_pos hsi (hne s)).ne' h0
  have hinterior : ∀ t, c t ∈ (𝓡∂ 3).interior M := by
    have hcont : Continuous c := continuous_iff_continuousAt.2 fun t => (hc t).continuousAt
    have hempty : {t | c t ∈ (𝓡∂ 3).boundary M} = ∅ := by
      refine (isClopen_iff.1 ⟨((𝓡∂ 3).isClosed_boundary (M := M) (n := ∞) (by simp)).preimage hcont,
        isOpen_iff_mem_nhds.2 fun t ht => D.eventually_mem_boundary hc ht (hfI t)⟩).resolve_right
        fun h => ?_
      have h0 : (0 : ℝ) ∈ {t | c t ∈ (𝓡∂ 3).boundary M} := h.ge (mem_univ _)
      exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 hint (hc0 ▸ h0)
    exact fun t => ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb =>
      (eq_empty_iff_forall_notMem.1 hempty t) hb
  refine ⟨c, hc, hc0, hlimBot, hlimTop, hinterior, hne, strictMono_of_deriv_pos fun t => ?_⟩
  rw [(D.hasDerivAt_height_comp hc t).deriv]
  exact D.height_deriv_pos (hinterior t) (hne t)

end Sutured.BalancedDiagram
