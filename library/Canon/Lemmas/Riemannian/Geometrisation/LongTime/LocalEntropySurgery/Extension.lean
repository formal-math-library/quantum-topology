/-
Extension of functions over surgery caps without losing the bound of the gradient.
-/
import Canon.Lemmas.Riemannian.Cutoff.Gradient
import Canon.Lemmas.Riemannian.Cutoff.Slope
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.CapCoordinates
import Canon.Lemmas.Riemannian.Surgery.Existence.CapGeometry

/-!
# Extension over surgery caps

At a surgery a function is known outside the caps only.  On the shell `2 < |x| < capRadius` of a cap
the height `log (|x| / 2) / √Q` has slope at most one and climbs by `8 / √Q`, more than a function
of slope one can vary on the outer sphere.  So clamped between a value on that sphere plus and
minus the height, such a function goes on as a constant over the cap, with slope one and the same
range.  Smoothing loses as little of the slope as wanted.

* `Riemannian.Surgery.capRadius`, `capHeight`.
* `Riemannian.Surgery.exists_extension_over_cap`: one cap.
* `Riemannian.Surgery.exists_contMDiff_extension_of_surgeryCaps`: a smooth extension over all caps
  with the same range and squared gradient at most `1 + ζ`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Bundle Set Filter Metric
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)

/-- The radius beyond which an extension over a cap changes nothing. -/
def capRadius : ℝ := 2 * Real.exp 8

/-- The height on a cap of scale `Q`: zero inside the ball of radius `2`, then
`log (|x| / 2) / √Q`. -/
def capHeight (Q : ℝ) (z : Space 3) : ℝ :=
  max ((Real.log (‖z‖ ^ 2) / 2 - Real.log 2) / √Q) 0

theorem two_lt_capRadius : 2 < capRadius := by
  have := Real.one_lt_exp_iff.2 (show (0 : ℝ) < 8 by norm_num)
  rw [capRadius]
  linarith

theorem capRadius_lt_exp {δ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10) :
    capRadius < Real.exp δ⁻¹ := by
  have h10 : (10 : ℝ) ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ, inv_eq_one_div]
    exact hδ10
  have h2 : (2 : ℝ) < Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  refine lt_of_lt_of_le ?_ (Real.exp_le_exp.2 h10)
  rw [capRadius, show (10 : ℝ) = 2 + 8 by norm_num, Real.exp_add]
  exact mul_lt_mul_of_pos_right h2 (Real.exp_pos 8)

theorem continuousOn_capHeight (Q : ℝ) : ContinuousOn (capHeight Q) {0}ᶜ := by
  have h1 : ContinuousOn (fun z : Space 3 => Real.log (‖z‖ ^ 2)) {0}ᶜ :=
    (continuous_norm.pow 2).continuousOn.log fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  exact (((h1.div_const 2).sub continuousOn_const).div_const _).sup continuousOn_const

theorem capHeight_of_norm_le_two {Q : ℝ} {z : Space 3} (hz : ‖z‖ ≤ 2) : capHeight Q z = 0 := by
  refine max_eq_right (div_nonpos_of_nonpos_of_nonneg ?_ (Real.sqrt_nonneg Q))
  rcases eq_or_ne z 0 with rfl | h0
  · simp [Real.log_nonneg]
  · rw [Real.log_pow]
    have := Real.log_le_log (norm_pos_iff.2 h0) hz
    push_cast
    linarith

theorem capHeight_of_norm_eq {Q : ℝ} {z : Space 3} (hz : ‖z‖ = capRadius) :
    capHeight Q z = 8 / √Q := by
  rw [capHeight, hz, Real.log_pow, capRadius, Real.log_mul two_ne_zero (Real.exp_pos 8).ne',
    Real.log_exp]
  push_cast
  rw [show (2 * (Real.log 2 + 8) / 2 - Real.log 2) = (8 : ℝ) by ring]
  exact max_eq_left (by positivity)

/-- Some point of every sphere is orthogonal to two given vectors of `Space 3`. -/
theorem exists_norm_eq_inner_eq_zero (y z : Space 3) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ p : Space 3, ‖p‖ = ρ ∧ ⟪y, p⟫ = 0 ∧ ⟪z, p⟫ = 0 := by
  let L : Space 3 →ₗ[ℝ] ℝ × ℝ := (innerSL ℝ y).toLinearMap.prod (innerSL ℝ z).toLinearMap
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp))
  have hp' : ⟪y, p⟫ = 0 ∧ ⟪z, p⟫ = 0 := by
    simpa [L] using LinearMap.mem_ker.1 hp
  refine ⟨(ρ / ‖p‖) • p, ?_, by simp [real_inner_smul_right, hp'.1],
    by simp [real_inner_smul_right, hp'.2]⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hp0)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {δ Q a b : ℝ} {ψ : Space 3 → M} {f : M → ℝ} {U : Set M}
  {Φ : OpenPartialHomeomorph (Space 3) M}

/-- Outside the unit ball of a cap the height has slope at most one. -/
theorem hasSlopeLE_capHeight (hcap : IsSurgeryCap g δ Q ψ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hQ : 0 < Q)
    (hΦs : Φ.source = Metric.ball 0 (Real.exp δ⁻¹)) (hΦ : ⇑Φ = ψ)
    (hΦ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target) {z : Space 3}
    (hz : z ∈ Metric.ball 0 (Real.exp δ⁻¹)) (hz1 : 1 ≤ ‖z‖) :
    HasSlopeLE g (fun q => capHeight Q (Φ.symm q)) (ψ z) := by
  have hz0 : z ≠ 0 := fun h => by
    rw [h, norm_zero] at hz1
    linarith
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hzs : z ∈ Φ.source := hΦs ▸ hz
  have hinv : Φ.symm (ψ z) = z := by rw [← hΦ]; exact Φ.left_inv hzs
  have htgt : ψ z ∈ Φ.target := by rw [← hΦ]; exact Φ.map_source hzs
  set l : Space 3 → ℝ := fun w => (Real.log (‖w‖ ^ 2) / 2 - Real.log 2) / √Q
  have hl : ContDiffAt ℝ ∞ l z :=
    ((((contDiff_norm_sq ℝ).contDiffAt).log (pow_ne_zero 2 hn.ne')).div_const 2
      |>.sub contDiffAt_const).div_const _
  refine (HasSlopeLE.of_abs_fderiv_le (f := fun q => l (Φ.symm q)) fun e he hpe => ?_).max
    (HasSlopeLE.const 0)
  have hy : e (ψ z) ∈ e.target := e.map_source hpe
  have hL : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun q => l (Φ.symm q)) (ψ z) :=
    (contMDiffAt_iff_contDiffAt.2 (hinv.symm ▸ hl)).comp (ψ z)
      (hΦ'.contMDiffAt (Φ.open_target.mem_nhds htgt))
  have hF := (contDiffAt_comp_chart_symm he hy (f := fun q => l (Φ.symm q))
    (by rwa [e.left_inv hpe])).differentiableAt (by simp)
  refine ⟨hF, fun v => ?_⟩
  obtain ⟨hτ, hp⟩ := hcap.pullsBackNear_chart hz he hpe
  have hpz := hp.self_of_nhds
  have hlow := hcap.norm_sq_div_le hδ hδ1 hz hz1
  set τ := e ∘ ψ
  have hsurj : Function.Surjective (fderiv ℝ τ z) := by
    refine (LinearMap.injective_iff_surjective (f := (fderiv ℝ τ z : Space 3 →ₗ[ℝ] Space 3))).1
      ((injective_iff_map_eq_zero _).2 fun u hu => by_contra fun h0 => ?_)
    have := hlow u
    rw [hpz u u, show fderiv ℝ τ z u = 0 from hu] at this
    simp only [map_zero, mul_zero] at this
    exact absurd this (not_le.2 (div_pos (pow_pos (norm_pos_iff.2 h0) 2) (by positivity)))
  obtain ⟨u, rfl⟩ := hsurj v
  have hev : ((fun q => l (Φ.symm q)) ∘ e.symm) ∘ τ =ᶠ[𝓝 z] l := by
    filter_upwards [Φ.open_source.mem_nhds hzs, (hΦ ▸ Φ.continuousAt hzs :
      ContinuousAt ψ z).preimage_mem_nhds (e.open_source.mem_nhds hpe)] with w hw hwe
    simp only [τ, Function.comp_apply, e.left_inv hwe]
    rw [← hΦ, Φ.left_inv hw]
  have hchain : fderiv ℝ ((fun q => l (Φ.symm q)) ∘ e.symm) (e (ψ z)) (fderiv ℝ τ z u) =
      fderiv ℝ l z u := by
    rw [← hev.fderiv_eq, fderiv_comp z (show DifferentiableAt ℝ _ (τ z) from hF)
      (hτ.differentiableAt (by simp))]
    rfl
  rw [hchain, show chartMetric g.inner e (e (ψ z)) (fderiv ℝ τ z u) (fderiv ℝ τ z u) =
    pullback g ψ z u u from (hpz u u).symm]
  have hd : fderiv ℝ l z u = ⟪z, u⟫ / (‖z‖ ^ 2 * √Q) := by
    have h := ((((hasStrictFDerivAt_norm_sq z).hasFDerivAt.log (pow_ne_zero 2 hn.ne')).mul_const
      (2⁻¹ : ℝ)).sub_const (Real.log 2)).mul_const (√Q)⁻¹
    rw [show l = fun w => (Real.log (‖w‖ ^ 2) * 2⁻¹ - Real.log 2) * (√Q)⁻¹ from
      funext fun w => by simp [l, div_eq_mul_inv], h.fderiv]
    simp [innerSL_apply_apply]
    field_simp
  refine Real.abs_le_sqrt ?_
  rw [hd, div_pow, mul_pow, Real.sq_sqrt hQ.le]
  have h1 : ⟪z, u⟫ ^ 2 / ((‖z‖ ^ 2) ^ 2 * Q) ≤ ‖u‖ ^ 2 / ‖z‖ ^ 2 / Q := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h := real_inner_mul_inner_self_le z u
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    nlinarith [mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg ‖z‖) hQ.le)]
  refine h1.trans ?_
  rw [div_le_iff₀ hQ, mul_comm]
  exact hlow u

/-- **The variation on the outer sphere.** A function of slope at most one on the shell of a cap
varies by at most `7 / √Q` on the sphere of radius `capRadius`. -/
theorem abs_sub_le_on_capSphere (hcap : IsSurgeryCap g δ Q ψ) (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10)
    (hQ : 0 < Q) (hf : ∀ w : Space 3, 1 < ‖w‖ → ‖w‖ < Real.exp δ⁻¹ → HasSlopeLE g f (ψ w))
    {y z : Space 3} (hy : ‖y‖ = capRadius) (hz : ‖z‖ = capRadius) :
    |f (ψ z) - f (ψ y)| ≤ 7 / √Q := by
  have hρ2 := two_lt_capRadius
  have hρe := capRadius_lt_exp hδ hδ10
  obtain ⟨p, hp, hyp, hzp⟩ := exists_norm_eq_inner_eq_zero y z (zero_le_two.trans hρ2.le)
  have hseg : ∀ q : Space 3, ‖q‖ = capRadius → ⟪q, p⟫ = 0 →
      |f (ψ p) - f (ψ q)| ≤ 7 / 2 / √Q := fun q hq hqp => by
    set η : ℝ → Space 3 := fun t => q + t • (p - q) with hη
    have hd : ∀ t : ℝ, HasDerivAt η (p - q) t := fun t => by
      simpa [hη] using ((hasDerivAt_id t).smul_const (p - q)).const_add q
    have hnd : ‖p - q‖ ^ 2 = 2 * capRadius ^ 2 := by
      rw [norm_sub_sq_real, hp, hq, real_inner_comm, hqp]
      ring
    have hmain := abs_sub_le_of_hasSlopeLE (g := g) (f := f) (γ := fun t => ψ (η t))
      (C := 7 / 2 / √Q) fun t ht => by
        have hn2 : ‖η t‖ ^ 2 = ((1 - t) ^ 2 + t ^ 2) * capRadius ^ 2 := by
          rw [show η t = (1 - t) • q + t • p by simp only [hη]; module, norm_add_sq_real,
            real_inner_smul_left, real_inner_smul_right, hqp, norm_smul, norm_smul, hp, hq,
            Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
          ring
        have hlow : capRadius ^ 2 / 2 ≤ ‖η t‖ ^ 2 := by
          rw [hn2]
          nlinarith [sq_nonneg (2 * t - 1), sq_nonneg capRadius]
        have h1 : 1 < ‖η t‖ := by
          nlinarith [norm_nonneg (η t)]
        have h2 : ‖η t‖ ≤ capRadius := by
          refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith) ?_
          rw [hn2]
          nlinarith [mul_nonneg ht.1 (sub_nonneg.2 ht.2), sq_nonneg capRadius]
        have hm : η t ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹) :=
          mem_ball_zero_iff.2 (h2.trans_lt hρe)
        have hψc : ContinuousAt ψ (η t) :=
          (hcap.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds hm)).continuousAt
        set e := chartAt (Space 3) (ψ (η t))
        obtain ⟨hτ, hpb⟩ := hcap.pullsBackNear_chart hm (chart_mem_atlas _ _)
          (mem_chart_source (Space 3) (ψ (η t)))
        refine ⟨hf _ h1 (h2.trans_lt hρe), hψc.comp (hd t).continuousAt, e, chart_mem_atlas _ _,
          mem_chart_source _ _, fderiv ℝ (e ∘ ψ) (η t) (p - q),
          (hτ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hd t), ?_⟩
        rw [show chartMetric g.inner e (e (ψ (η t))) _ _ = pullback g ψ (η t) (p - q) (p - q) from
          (hpb.self_of_nhds _ _).symm]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have h12 : 3 * ‖p - q‖ ^ 2 / ‖η t‖ ^ 2 ≤ (7 / 2) ^ 2 := by
          rw [div_le_iff₀ (by positivity), hnd]
          nlinarith [sq_nonneg capRadius]
        rw [div_pow, Real.sq_sqrt hQ.le, le_div_iff₀ hQ, mul_comm]
        exact (hcap.le_norm_sq_div hδ (by linarith) hm h1.le _).trans h12
    simpa [hη] using hmain
  calc |f (ψ z) - f (ψ y)| ≤ |f (ψ z) - f (ψ p)| + |f (ψ p) - f (ψ y)| := abs_sub_le _ _ _
    _ ≤ 7 / 2 / √Q + 7 / 2 / √Q := by
        refine add_le_add ?_ (hseg y hy hyp)
        rw [abs_sub_comm]
        exact hseg z hz hzp
    _ = 7 / √Q := by ring

open Classical in
/-- **One cap.** A function of slope at most one with values in `[a, b]` on an open set containing
the shell of a cap has such an extension over the ball of radius `capRadius` of the cap, unchanged
outside it. -/
theorem exists_extension_over_cap [T2Space M] (hcap : IsSurgeryCap g δ Q ψ) (hδ : 0 < δ)
    (hδ10 : δ ≤ 1 / 10) (hQ : 0 < Q) (hΦs : Φ.source = Metric.ball 0 (Real.exp δ⁻¹)) (hΦ : ⇑Φ = ψ)
    (hΦ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target)
    (hshell : ∀ z : Space 3, 1 < ‖z‖ → ‖z‖ < Real.exp δ⁻¹ → ψ z ∈ U)
    (hf : ∀ x ∈ U, HasSlopeLE g f x ∧ f x ∈ Icc a b) :
    ∃ f' : M → ℝ, (∀ x ∈ U ∪ ψ '' Metric.ball 0 capRadius, HasSlopeLE g f' x ∧ f' x ∈ Icc a b) ∧
      ∀ x ∉ ψ '' Metric.ball 0 capRadius, f' x = f x := by
  have hρ2 := two_lt_capRadius
  have hρe := capRadius_lt_exp hδ hδ10
  have hρs : closedBall (0 : Space 3) capRadius ⊆ Φ.source :=
    hΦs ▸ closedBall_subset_ball hρe
  set B := ψ '' Metric.ball 0 capRadius
  have hB : IsOpen B := by
    simp only [B, ← hΦ]
    exact Φ.isOpen_image_of_subset_source Metric.isOpen_ball (ball_subset_closedBall.trans hρs)
  have hK : IsClosed (ψ '' closedBall 0 capRadius) := by
    rw [← hΦ]
    exact ((isCompact_closedBall _ _).image_of_continuousOn (Φ.continuousOn.mono hρs)).isClosed
  set z₀ : Space 3 := EuclideanSpace.single 0 capRadius
  have hz₀ : ‖z₀‖ = capRadius := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
  set c := f (ψ z₀)
  have hc : c ∈ Icc a b := (hf _ (hshell z₀ (by linarith) (by linarith))).2
  set G : M → ℝ := fun q =>
    max (c - capHeight Q (Φ.symm q)) (min (f q) (c + capHeight Q (Φ.symm q)))
  set f' : M → ℝ := fun q => if q ∈ B then G q else f q with hf'
  refine ⟨f', fun x hx => ?_, fun x hx => if_neg hx⟩
  by_cases hxB : x ∈ B
  · have hev : f' =ᶠ[𝓝 x] G := eventually_of_mem (hB.mem_nhds hxB) fun q hq => if_pos hq
    obtain ⟨z, hz, rfl⟩ := id hxB
    have hzρ : ‖z‖ < capRadius := mem_ball_zero_iff.1 hz
    have hzs : z ∈ Φ.source := hρs (ball_subset_closedBall hz)
    have hinv : Φ.symm (ψ z) = z := by rw [← hΦ]; exact Φ.left_inv hzs
    rw [show f' (ψ z) = G (ψ z) from hev.self_of_nhds]
    rcases lt_or_ge 1 ‖z‖ with h1 | h1
    · obtain ⟨hsl, hfab⟩ := hf _ (hshell z h1 (hzρ.trans hρe))
      have hH : HasSlopeLE g (fun q => capHeight Q (Φ.symm q)) (ψ z) :=
        hasSlopeLE_capHeight hcap hδ (by linarith) hQ hΦs hΦ hΦ' (hΦs ▸ hzs) h1.le
      refine ⟨((hH.const_sub c).max (hsl.min (hH.const_add c))).congr hev, ?_⟩
      have h0 : 0 ≤ capHeight Q (Φ.symm (ψ z)) := le_max_right _ _
      refine ⟨?_, max_le (by linarith [hc.2]) ((min_le_left _ _).trans hfab.2)⟩
      exact le_max_of_le_right (le_min hfab.1 (by linarith [hc.1]))
    · have hconst : G =ᶠ[𝓝 (ψ z)] fun _ => c := by
        have htgt : ψ z ∈ Φ.target := by rw [← hΦ]; exact Φ.map_source hzs
        have h2 : ∀ᶠ q in 𝓝 (ψ z), Φ.symm q ∈ Metric.ball (0 : Space 3) 2 :=
          (Φ.symm.continuousAt htgt).preimage_mem_nhds
            (hinv.symm ▸ Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith)))
        filter_upwards [h2] with q hq
        simp only [G, capHeight_of_norm_le_two (mem_ball_zero_iff.1 hq).le, sub_zero, add_zero]
        exact max_eq_left (min_le_right _ _)
      exact ⟨(HasSlopeLE.const c).congr (hev.trans hconst), hconst.self_of_nhds ▸ hc⟩
  · have hxU : x ∈ U := hx.resolve_right hxB
    have hev : f' =ᶠ[𝓝 x] f := by
      by_cases hxK : x ∈ ψ '' closedBall 0 capRadius
      swap
      · exact eventually_of_mem (hK.isOpen_compl.mem_nhds hxK) fun q hq =>
          if_neg fun hq' => hq (image_mono ball_subset_closedBall hq')
      obtain ⟨z, hz, rfl⟩ := hxK
      have hzn : ‖z‖ = capRadius := le_antisymm (mem_closedBall_zero_iff.1 hz)
        (not_lt.1 fun h => hxB ⟨z, mem_ball_zero_iff.2 h, rfl⟩)
      have hzs : z ∈ Φ.source := hρs hz
      have hinv : Φ.symm (ψ z) = z := by rw [← hΦ]; exact Φ.left_inv hzs
      have htgt : ψ z ∈ Φ.target := by rw [← hΦ]; exact Φ.map_source hzs
      have hlt : |f (ψ z) - c| < capHeight Q (Φ.symm (ψ z)) := by
        rw [hinv, capHeight_of_norm_eq hzn]
        refine (abs_sub_le_on_capSphere hcap hδ hδ10 hQ (fun w h1 h2 => (hf _ (hshell w h1 h2)).1)
          hz₀ hzn).trans_lt ?_
        exact div_lt_div_of_pos_right (by norm_num) (Real.sqrt_pos.2 hQ)
      have hcH : ContinuousAt (fun q => capHeight Q (Φ.symm q)) (ψ z) := by
        refine ((continuousOn_capHeight Q).continuousAt ?_).comp (Φ.symm.continuousAt htgt)
        rw [hinv]
        exact isOpen_compl_singleton.mem_nhds fun h0 => by
          rw [h0, norm_zero] at hzn
          linarith
      filter_upwards [((hf _ hxU).1.continuousAt.sub continuousAt_const).abs.eventually_lt hcH hlt]
        with q hq
      simp only [hf']
      split_ifs
      · simp only [G]
        obtain ⟨h1, h2⟩ := abs_lt.1 hq
        rw [Pi.sub_apply] at h1 h2
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      · rfl
    exact ⟨(hf x hxU).1.congr hev, by rw [hev.self_of_nhds]; exact (hf x hxU).2⟩

/-- **Extension over surgery caps.** There is a quality `δ₀` such that a smooth function on an
open set `U` of a closed three-manifold whose complement lies in the cores of surgery caps of
quality at most `δ₀`, with `|dv|² ≤ 1` and values in `[a, b]`, has for every `ζ > 0` a smooth
extension from near a closed set `F ⊆ U` clear of the caps with values in `[a, b]` and
`|dw|² ≤ 1 + ζ`. -/
theorem exists_contMDiff_extension_of_surgeryCaps :
    ∃ δ₀ > (0 : ℝ), ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {δ : ℝ}, 0 < δ → δ ≤ δ₀ → ∀ (U F : Set M), IsOpen U → IsClosed F → F ⊆ U →
      (∀ x ∉ U, ∃ (Q : ℝ) (ψ : Space 3 → M), 0 < Q ∧ IsSurgeryCap g δ Q ψ ∧
        x ∈ ψ '' closedBall 0 1 ∧ (∀ z ∈ shell 3 δ⁻¹, 1 < ‖z‖ → ψ z ∈ U) ∧
        Disjoint F (ψ '' closedBall 0 capRadius)) →
      ∀ (v : M → ℝ) (a b : ℝ), a ≤ b → ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ v U →
        (∀ x ∈ U, Global.gradInner g v v x ≤ 1) → (∀ x ∈ U, v x ∈ Icc a b) →
        ∀ ζ > 0, ∃ w : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ x ∈ F, w =ᶠ[𝓝 x] v) ∧
          (∀ x, w x ∈ Icc a b) ∧ ∀ x, Global.gradInner g w w x ≤ 1 + ζ := by
  refine ⟨1 / 10, by norm_num, fun {M} _ _ _ _ _ g {δ} hδ hδ10 U F hU hF hFU
    hcaps v a b hab hv hdv hvab ζ hζ => ?_⟩
  have hρ2 := two_lt_capRadius
  have hρe := capRadius_lt_exp hδ hδ10
  choose Q ψ hQ hcap hcore hshell hFd using fun x : ↥Uᶜ => hcaps x x.2
  choose Φ hΦs hΦ hΦd hΦd' using fun x : ↥Uᶜ =>
    (hcap x).exists_openPartialHomeomorph hδ (hδ10.trans (by norm_num)) (hQ x)
  have hsrc : ∀ i, closedBall (0 : Space 3) capRadius ⊆ (Φ i).source := fun i =>
    hΦs i ▸ closedBall_subset_ball hρe
  have hopen : ∀ i, IsOpen (ψ i '' Metric.ball 0 capRadius) := fun i => by
    rw [← hΦ i]
    exact (Φ i).isOpen_image_of_subset_source Metric.isOpen_ball
      (ball_subset_closedBall.trans (hsrc i))
  obtain ⟨t, ht⟩ := hU.isClosed_compl.isCompact.elim_finite_subcover
    (fun i => ψ i '' Metric.ball 0 capRadius) hopen fun x hx => by
      obtain ⟨z, hz, hzx⟩ := hcore ⟨x, hx⟩
      exact mem_iUnion.2 ⟨⟨x, hx⟩, z,
        mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt (by linarith)), hzx⟩
  classical
  have hind : ∀ s : Finset ↥Uᶜ, ∃ f : M → ℝ,
      (∀ x ∈ U ∪ ⋃ i ∈ s, ψ i '' Metric.ball 0 capRadius,
        HasSlopeLE g f x ∧ f x ∈ Icc a b) ∧
      ∀ x ∈ U, x ∉ ⋃ i ∈ s, ψ i '' Metric.ball 0 capRadius → f x = v x := by
    intro s
    induction s using Finset.induction with
    | empty =>
      refine ⟨v, fun x hx => ?_, fun _ _ _ => rfl⟩
      replace hx : x ∈ U := by simpa using hx
      exact ⟨.of_gradInner_le (hv.contMDiffAt (hU.mem_nhds hx)) (hdv x hx), hvab x hx⟩
    | @insert i s _ ih =>
      obtain ⟨f, hf, hfv⟩ := ih
      obtain ⟨f', hf'1, hf'2⟩ := exists_extension_over_cap (hcap i) hδ hδ10 (hQ i) (hΦs i) (hΦ i)
        (hΦd' i) (fun z h1 h2 => Or.inl (hshell i z
          ⟨(Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 hδ.le))).trans_lt h1, h2⟩ h1)) hf
      simp only [Finset.set_biUnion_insert]
      refine ⟨f', fun x hx => hf'1 x ?_, fun x hxU hx => ?_⟩
      · rcases hx with hx | hx | hx
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx
        · exact Or.inl (Or.inr hx)
      · rw [mem_union, not_or] at hx
        rw [hf'2 x hx.1, hfv x hxU hx.2]
  obtain ⟨f, hf, hfv⟩ := hind t
  have hcover : ∀ x, x ∈ U ∪ ⋃ i ∈ t, ψ i '' Metric.ball 0 capRadius := fun x => by
    by_cases hx : x ∈ U
    · exact Or.inl hx
    · exact Or.inr (ht hx)
  set K : Set M := ⋃ i ∈ t, ψ i '' closedBall 0 capRadius
  have hK : IsCompact K := t.finite_toSet.isCompact_biUnion fun i _ => by
    rw [← hΦ i]
    exact (isCompact_closedBall _ _).image_of_continuousOn ((Φ i).continuousOn.mono (hsrc i))
  have hFK : F ⊆ U \ K := fun x hx => ⟨hFU hx, fun hxK => by
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hxK
    exact disjoint_left.1 (hFd i) hx hi⟩
  have hfv' : ∀ x ∈ U \ K, f x = v x := fun x hx => hfv x hx.1 fun h => hx.2 <| by
    obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.1 h
    exact mem_iUnion₂.2 ⟨i, hi, image_mono ball_subset_closedBall hx'⟩
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    (hU.sdiff hK.isClosed).isClosed_compl hF (disjoint_left.2 fun x hx hxF => hx (hFK hxF))
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  obtain ⟨B, hB0, hB⟩ :=
    exists_abs_fderiv_le_mul_sqrt_chartMetric g χ.contMDiff (HasCompactSupport.of_compactSpace _)
  set ζ' := min ζ 1
  have hζ' : 0 < ζ' := lt_min hζ one_pos
  set Λ := 1 + ζ' / 8
  have hΛ : 1 < Λ := by simp only [Λ]; linarith
  set η := ζ' / (16 * (B + 1))
  have hη : 0 < η := div_pos hζ' (by positivity)
  have hηB : 2 * η * B ≤ ζ' / 8 := by
    simp only [η]
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [mul_nonneg hζ'.le hB0]
  obtain ⟨h, hh, hhf, hdh⟩ :=
    exists_contMDiff_approx_of_hasSlopeLE (fun x => (hf x (hcover x)).1) hΛ hη
  -- press the approximation into `[a, b]`
  set k := (b - a) / (b - a + 2 * η) with hkdef
  have hD : 0 < b - a + 2 * η := by linarith
  have hk0 : 0 ≤ k := div_nonneg (sub_nonneg.2 hab) hD.le
  have hk1 : k ≤ 1 := (div_le_one hD).2 (by linarith)
  have hkD : k * (b - a + 2 * η) = b - a := div_mul_cancel₀ _ hD.ne'
  set h' : M → ℝ := fun x => a + k * (h x - a + η)
  have hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h' :=
    contMDiff_const.add (contMDiff_const.mul ((hh.sub contMDiff_const).add contMDiff_const))
  have hh'ab : ∀ x, h' x ∈ Icc a b ∧ |h' x - f x| ≤ 2 * η := fun x => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hhf x)
    have h3 := (hf x (hcover x)).2
    have hs0 : 0 ≤ h x - a + η := by linarith [h3.1]
    have hsD : h x - a + η ≤ b - a + 2 * η := by linarith [h3.2]
    have h4 : 0 ≤ k * (h x - a + η) := mul_nonneg hk0 hs0
    have h5 : k * (h x - a + η) ≤ b - a := (mul_le_mul_of_nonneg_left hsD hk0).trans hkD.le
    have h6 : (1 - k) * (h x - a + η) ≤ 2 * η := by
      calc (1 - k) * (h x - a + η) ≤ (1 - k) * (b - a + 2 * η) :=
            mul_le_mul_of_nonneg_left hsD (by linarith)
        _ = 2 * η := by rw [sub_mul, hkD]; ring
    have h7 : 0 ≤ (1 - k) * (h x - a + η) := mul_nonneg (by linarith) hs0
    refine ⟨⟨by simp only [h']; linarith, by simp only [h']; linarith⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
      simp only [h'] <;> linarith
  set w : M → ℝ := fun x => χ x * v x + (1 - χ x) * h' x
  have hout : ∀ x ∉ U \ K, w =ᶠ[𝓝 x] h' := fun x hx =>
    (hχ0 x hx).mono fun q hq => by simp [w, hq]
  refine ⟨w, fun x => ?_, fun x hx => (hχ1 x hx).mono fun q hq => by simp [w, hq], fun x => ?_,
    fun x => ?_⟩
  · by_cases hx : x ∈ U \ K
    · exact ((χ.contMDiff x).mul (hv.contMDiffAt (hU.mem_nhds hx.1))).add
        ((contMDiffAt_const.sub (χ.contMDiff x)).mul (hh' x))
    · exact (hh' x).congr_of_eventuallyEq (hout x hx)
  · by_cases hx : x ∈ U \ K
    · exact convex_Icc a b (hvab x hx.1) (hh'ab x).1 (hχI x).1 (sub_nonneg.2 (hχI x).2)
        (add_sub_cancel _ _)
    · rw [(hout x hx).self_of_nhds]
      exact (hh'ab x).1
  set e := chartAt (Space 3) x with he_def
  have he : e ∈ atlas (Space 3) M := chart_mem_atlas _ x
  have hy : e x ∈ e.target := e.map_source (mem_chart_source _ x)
  have hxe : e.symm (e x) = x := e.left_inv (mem_chart_source _ x)
  have hsq : (Λ + ζ' / 8) ^ 2 ≤ 1 + ζ := by
    simp only [Λ]
    nlinarith [min_le_left ζ 1, min_le_right ζ 1]
  refine le_trans (Coord.gradInner_self_le_sq_of_abs_fderiv_le
    (isMetricOn_chartMetric g he) hy (c := Λ + ζ' / 8) fun u => ?_) hsq
  set S := √(chartMetric g.inner e (e x) u u)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hdh' : |fderiv ℝ (h' ∘ e.symm) (e x) u| ≤ Λ * S := by
    have hd : DifferentiableAt ℝ (h ∘ e.symm) (e x) :=
      (contDiffAt_comp_chart_symm he hy (hh _)).differentiableAt (by simp)
    rw [show h' ∘ e.symm = fun z => a + k * ((h ∘ e.symm) z - a + η) from rfl, fderiv_const_add,
      fderiv_const_mul ((hd.sub_const a).add_const η), fderiv_add_const, fderiv_sub_const]
    rw [smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hk0]
    exact (mul_le_mul_of_nonneg_left (hdh e he _ hy u) hk0).trans
      (mul_le_of_le_one_left (mul_nonneg (by linarith) hS) hk1)
  by_cases hx : x ∈ U \ K
  swap
  · have hev : w ∘ e.symm =ᶠ[𝓝 (e x)] h' ∘ e.symm := by
      have h0 := hout x hx
      rw [← hxe] at h0
      exact h0.comp_tendsto (e.symm.continuousAt hy)
    rw [hev.fderiv_eq]
    refine hdh'.trans (mul_le_mul_of_nonneg_right ?_ hS)
    linarith
  have hvd : DifferentiableAt ℝ (v ∘ e.symm) (e x) :=
    (contDiffAt_comp_chart_symm he hy (hxe.symm ▸ hv.contMDiffAt (hU.mem_nhds hx.1))).differentiableAt
      (by simp)
  have hχd : DifferentiableAt ℝ (χ ∘ e.symm) (e x) :=
    (contDiffAt_comp_chart_symm he hy (χ.contMDiff _)).differentiableAt (by simp)
  have hhd : DifferentiableAt ℝ (h' ∘ e.symm) (e x) :=
    (contDiffAt_comp_chart_symm he hy (hh' _)).differentiableAt (by simp)
  have hdv' : |fderiv ℝ (v ∘ e.symm) (e x) u| ≤ S := by
    refine Real.abs_le_sqrt ((Coord.fderiv_sq_le_gradInner_mul (isMetricOn_chartMetric g he) hy _
      u).trans (mul_le_of_le_one_left ?_ (hdv x hx.1)))
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · exact ((isMetricOn_chartMetric g he).pos _ hy u hu).le
  have hsplit : fderiv ℝ (w ∘ e.symm) (e x) u = χ x * fderiv ℝ (v ∘ e.symm) (e x) u +
      (1 - χ x) * fderiv ℝ (h' ∘ e.symm) (e x) u +
      (v x - h' x) * fderiv ℝ (χ ∘ e.symm) (e x) u := by
    rw [show w ∘ e.symm = fun z => (χ ∘ e.symm) z * (v ∘ e.symm) z +
      (1 - (χ ∘ e.symm) z) * (h' ∘ e.symm) z from rfl, fderiv_fun_add (hχd.fun_mul hvd)
      ((hχd.const_sub 1).fun_mul hhd), fderiv_fun_mul hχd hvd,
      fderiv_fun_mul (hχd.const_sub 1) hhd, fderiv_const_sub]
    simp [Function.comp_apply, hxe]
    ring
  rw [hsplit]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hχI x).1, abs_of_nonneg (sub_nonneg.2 (hχI x).2)]
  have h1 : |v x - h' x| * |fderiv ℝ (χ ∘ e.symm) (e x) u| ≤ 2 * η * (B * S) := by
    refine mul_le_mul ?_ (hB e he _ hy u) (abs_nonneg _) (by linarith)
    rw [← hfv' x hx, abs_sub_comm]
    exact (hh'ab x).2
  have h2 : χ x * |fderiv ℝ (v ∘ e.symm) (e x) u| +
      (1 - χ x) * |fderiv ℝ (h' ∘ e.symm) (e x) u| ≤ Λ * S := by
    have := mul_le_mul_of_nonneg_left hdv' (hχI x).1
    have := mul_le_mul_of_nonneg_left hdh' (sub_nonneg.2 (hχI x).2)
    have := mul_le_mul_of_nonneg_right hΛ.le (mul_nonneg (hχI x).1 hS)
    linarith
  have h3 : 2 * η * (B * S) ≤ ζ' / 8 * S := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hηB hS
  rw [add_mul]
  linarith

end Riemannian.Surgery

end
