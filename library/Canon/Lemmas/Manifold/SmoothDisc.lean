import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Small smooth discs in a surface

Every point of a smooth surface, on the boundary too, has arbitrarily small neighbourhoods that are
diffeomorphic to the closed disc.

## Main results

* `exists_smoothDisc_halfPlane`: the discs in a half-plane.
* `Manifold.exists_smoothDisc`: the discs in a surface.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold

/-- A smooth function on the line that lies above the upper half of the unit circle and agrees with
it near the origin. -/
theorem exists_contDiff_sqrt_le : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, √(1 - x ^ 2) ≤ g x) ∧
    (∀ x, g x ≤ 1) ∧ ∀ᶠ x in 𝓝 0, g x = √(1 - x ^ 2) := by
  let ρ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hs : ∀ x : ℝ, √(1 - x ^ 2) ≤ 1 := fun x =>
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])).trans_eq Real.sqrt_one
  refine ⟨fun x => 1 - ρ x * (1 - √(1 - x ^ 2)), ?_, fun x => ?_, fun x => ?_, ?_⟩
  · refine contDiff_const.sub (contDiff_iff_contDiffAt.2 fun x => ?_)
    rcases lt_or_ge |x| 1 with hx | hx
    · refine ρ.contDiff.contDiffAt.mul (contDiffAt_const.sub (ContDiffAt.sqrt (by fun_prop) ?_))
      have := (sq_lt_one_iff_abs_lt_one x).2 hx
      linarith
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
        (show (3 / 4 : ℝ) < |x| by linarith)] with y hy
      rw [ρ.zero_of_le_dist (by simpa using le_of_lt hy), zero_mul]
  · nlinarith [ρ.le_one (x := x), ρ.nonneg (x := x), hs x]
  · nlinarith [ρ.nonneg (x := x), hs x]
  · filter_upwards [ρ.eventuallyEq_one] with x hx
    rw [hx]
    simp

/-- A point of a half-plane has arbitrarily small neighbourhoods there that are smooth closed
discs. -/
theorem exists_smoothDisc_halfPlane {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 ≤ y 0)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : W ∈ 𝓝[{v | 0 ≤ v 0}] y) :
    ∃ (Δ : ℂ → EuclideanSpace ℝ (Fin 2)) (Δ' : EuclideanSpace ℝ (Fin 2) → ℂ),
      ContDiff ℝ ∞ Δ ∧ ContDiff ℝ ∞ Δ' ∧ Function.LeftInverse Δ' Δ ∧
      Function.RightInverse Δ' Δ ∧ MapsTo Δ (closedBall 0 1) W ∧
      Δ '' closedBall 0 1 ∈ 𝓝[{v | 0 ≤ v 0}] y := by
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhdsWithin_iff.1 hW
  obtain ⟨g, ε, hg, hε, hεε, h1, h2⟩ : ∃ (g : ℝ → ℝ) (ε : ℝ), ContDiff ℝ ∞ g ∧ 0 < ε ∧ 4 * ε ≤ ε₀ ∧
      (∀ x s : ℝ, x ^ 2 + s ^ 2 ≤ 1 → |s + g x| ≤ 2 ∧ 0 ≤ y 0 + ε * (s + g x)) ∧
      ∀ᶠ v : ℝ × ℝ in 𝓝 0, 0 ≤ y 0 + ε * v.2 → v.1 ^ 2 + (v.2 - g v.1) ^ 2 ≤ 1 := by
    rcases hy.eq_or_lt with hy | hy
    · obtain ⟨g, hg, hg1, hg2, hg3⟩ := exists_contDiff_sqrt_le
      refine ⟨g, ε₀ / 4, hg, by positivity, by linarith, fun x s hxs => ?_, ?_⟩
      · have hs : |s| ≤ √(1 - x ^ 2) := Real.abs_le_sqrt (by linarith)
        have := hg1 x
        have := hg2 x
        rw [abs_le] at hs ⊢
        refine ⟨⟨by linarith [Real.sqrt_nonneg (1 - x ^ 2)], by linarith⟩, ?_⟩
        rw [← hy, zero_add]
        exact mul_nonneg (by positivity) (by linarith)
      · have hx : Tendsto (fun v : ℝ × ℝ => v.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
        have hs : Tendsto (fun v : ℝ × ℝ => v.2 ^ 2 + v.1 ^ 2) (𝓝 0) (𝓝 0) :=
          Continuous.tendsto' (by fun_prop) _ _ (by simp)
        filter_upwards [hx.eventually hg3, hs.eventually (gt_mem_nhds one_pos)] with v hv hv1 hv2
        have h0 : 0 ≤ v.2 := by
          rw [← hy, zero_add] at hv2
          exact nonneg_of_mul_nonneg_right hv2 (by positivity)
        have h3 : v.2 ≤ √(1 - v.1 ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
        have h4 := Real.sq_sqrt (show 0 ≤ 1 - v.1 ^ 2 by nlinarith [sq_nonneg v.2])
        rw [hv]
        nlinarith
    · refine ⟨0, min (ε₀ / 4) (y 0), contDiff_const, by positivity,
        by linarith [min_le_left (ε₀ / 4) (y 0)], fun x s hxs => ?_, ?_⟩
      · have hs : |s| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg x])
        simp only [Pi.zero_apply, add_zero]
        refine ⟨by linarith, ?_⟩
        have hm : 0 < min (ε₀ / 4) (y 0) := by positivity
        nlinarith [min_le_right (ε₀ / 4) (y 0), (abs_le.1 hs).1]
      · have hs : Tendsto (fun v : ℝ × ℝ => v.1 ^ 2 + v.2 ^ 2) (𝓝 0) (𝓝 0) :=
          Continuous.tendsto' (by fun_prop) _ _ (by simp)
        filter_upwards [hs.eventually (gt_mem_nhds one_pos)] with v hv _
        simpa using hv.le
  let Δ : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => y + ε • !₂[z.im + g z.re, z.re]
  let Δ' : EuclideanSpace ℝ (Fin 2) → ℂ := fun v =>
    ⟨(v 1 - y 1) / ε, (v 0 - y 0) / ε - g ((v 1 - y 1) / ε)⟩
  have hl : Function.LeftInverse Δ' Δ := fun z => by
    simp [Δ, Δ', hε.ne']
  have hr : Function.RightInverse Δ' Δ := fun v => by
    ext i
    fin_cases i <;> simp [Δ, Δ', mul_div_cancel₀ _ hε.ne']
  have hsq : ∀ z ∈ closedBall (0 : ℂ) 1, z.re ^ 2 + z.im ^ 2 ≤ 1 := fun z hz => by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg z), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply] at hz
    linarith
  refine ⟨Δ, Δ', ?_, ?_, hl, hr, fun z hz => hball ⟨?_, ?_⟩, ?_⟩
  · refine contDiff_const.add (ContDiff.const_smul ε (contDiff_euclidean.2 fun i => ?_))
    fin_cases i
    · exact Complex.imCLM.contDiff.add (hg.comp Complex.reCLM.contDiff)
    · exact Complex.reCLM.contDiff
  · have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
        ((v 1 - y 1) / ε, (v 0 - y 0) / ε - g ((v 1 - y 1) / ε)) := by fun_prop
    exact Complex.equivRealProdCLM.symm.contDiff.comp h
  · have hz' := hsq z hz
    have h3 := (h1 _ _ hz').1
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    have : ‖(!₂[z.im + g z.re, z.re] : EuclideanSpace ℝ (Fin 2))‖ < 4 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num)]
      simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
      simp
      nlinarith [sq_abs (z.im + g z.re), abs_nonneg (z.im + g z.re), sq_nonneg z.im]
    nlinarith
  · have hz' : z.re ^ 2 + z.im ^ 2 ≤ 1 := hsq z hz
    simpa [Δ] using (h1 _ _ hz').2
  · have himg : Δ '' closedBall 0 1 = Δ' ⁻¹' closedBall 0 1 :=
      congrFun (image_eq_preimage_of_inverse hl hr) _
    have ht : Tendsto (fun v : EuclideanSpace ℝ (Fin 2) => ((v 1 - y 1) / ε, (v 0 - y 0) / ε))
        (𝓝 y) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    rw [himg]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ht.eventually h2), self_mem_nhdsWithin] with v hv h0
    have := hv (by rwa [mul_div_cancel₀ _ hε.ne', add_sub_cancel])
    rw [mem_preimage, mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _),
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith

/-- A point of a smooth surface, possibly on the boundary, has arbitrarily small neighbourhoods that
are smooth closed discs. -/
theorem Manifold.exists_smoothDisc {B : Type*} [TopologicalSpace B]
    [ChartedSpace (EuclideanHalfSpace 2) B] [IsManifold (𝓡∂ 2) ∞ B] {b : B} {U : Set B}
    (hU : U ∈ 𝓝 b) :
    ∃ (d : ℂ → B) (g : B → ℂ), ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ d (closedBall 0 1) ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ g (d '' closedBall 0 1) ∧ LeftInvOn g d (closedBall 0 1) ∧
      MapsTo d (closedBall 0 1) U ∧ d '' closedBall 0 1 ∈ 𝓝 b := by
  have hr : range (𝓡∂ 2) = {v | 0 ≤ v 0} := range_modelWithCornersEuclideanHalfSpace 2
  have hW : (extChartAt (𝓡∂ 2) b).target ∩ (extChartAt (𝓡∂ 2) b).symm ⁻¹' U ∈
      𝓝[{v | 0 ≤ v 0}] extChartAt (𝓡∂ 2) b b := by
    rw [← hr]
    refine inter_mem (extChartAt_target_mem_nhdsWithin b) ?_
    rw [← mem_map, map_extChartAt_symm_nhdsWithin_range]
    exact hU
  obtain ⟨Δ, Δ', hΔ, hΔ', hl, hr', hm, hn⟩ := exists_smoothDisc_halfPlane
    (hr.subset (extChartAt_target_subset_range b (mem_extChartAt_target b))) hW
  have hgd : LeftInvOn (Δ' ∘ extChartAt (𝓡∂ 2) b) ((extChartAt (𝓡∂ 2) b).symm ∘ Δ)
      (closedBall 0 1) := fun z hz => by
    rw [Function.comp_apply, Function.comp_apply, (extChartAt (𝓡∂ 2) b).right_inv (hm hz).1, hl]
  refine ⟨(extChartAt (𝓡∂ 2) b).symm ∘ Δ, Δ' ∘ extChartAt (𝓡∂ 2) b,
    (contMDiffOn_extChartAt_symm b).comp hΔ.contMDiff.contMDiffOn fun z hz => (hm hz).1,
    hΔ'.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (x := b)).mono ?_), hgd,
    fun z hz => (hm hz).2, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have := (extChartAt (𝓡∂ 2) b).map_target (hm hz).1
    rwa [extChartAt_source] at this
  · rw [image_comp, ← map_extChartAt_symm_nhdsWithin_range (I := 𝓡∂ 2) b, hr]
    exact image_mem_map hn
