/-
Functions holomorphic in almost conformal coordinates, near the identity.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Square
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Transfer
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Functions holomorphic in almost conformal coordinates

Such a function obeys the maximum principle and, unless constant, is open.  Hence a bound in
`L¹` for its difference from the identity and the derivatives gives a uniform one, and when it
is uniformly close to the identity its image covers a slightly smaller disc.

## Main definitions

* `StableMappingClass.Moduli.IsHolomorphicInCoordinates`: near each point of a set, a holomorphic
  function of a `C¹` coordinate with positive Jacobian.

## Main statements

* `StableMappingClass.Moduli.IsHolomorphicInCoordinates.mul_norm_sub_le`: the uniform bound.
* `StableMappingClass.Moduli.IsHolomorphicInCoordinates.image_mem_nhds`: openness.
* `StableMappingClass.Moduli.IsHolomorphicInCoordinates.ball_subset_image`: the image.
-/

open Complex Filter Function MeasureTheory Metric Set Topology

noncomputable section

namespace StableMappingClass.Moduli

/-- Near every point of `U` the function `F` is a holomorphic function of a `C¹` coordinate with
positive Jacobian. -/
def IsHolomorphicInCoordinates (F : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ p ∈ U, ∃ (g : ℂ → ℂ) (V : Set ℂ) (k : ℂ → ℂ), IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
    ContDiffOn ℝ 1 g V ∧ (∀ z ∈ V, normSq (wirtingerBar g z) < normSq (wirtinger g z)) ∧
    DifferentiableOn ℂ k (g '' V) ∧ EqOn F (k ∘ g) V

namespace IsHolomorphicInCoordinates

variable {F : ℂ → ℂ} {U : Set ℂ}

/-- A map with positive Jacobian takes open sets to open sets. -/
theorem isOpen_image_of_normSq_lt {g : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hg : ContDiffOn ℝ 1 g V)
    (hpos : ∀ z ∈ V, normSq (wirtingerBar g z) < normSq (wirtinger g z)) : IsOpen (g '' V) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro w ⟨z, hz, rfl⟩
  rw [← map_nhds_eq_of_normSq_lt (hg.contDiffAt (hV.mem_nhds hz)) (hpos z hz)]
  exact image_mem_map (hV.mem_nhds hz)

/-- The function is continuously differentiable. -/
theorem contDiffOn (hF : IsHolomorphicInCoordinates F U) : ContDiffOn ℝ 1 F U := fun p hp => by
  obtain ⟨g, V, k, hV, hpV, -, hg, hpos, hk, he⟩ := hF p hp
  have hW := isOpen_image_of_normSq_lt hV hg hpos
  exact ((((hk.contDiffOn hW).contDiffAt
    (hW.mem_nhds (mem_image_of_mem _ hpV))).restrict_scalars ℝ).comp p
      (hg.contDiffAt (hV.mem_nhds hpV)) |>.congr_of_eventuallyEq
        (he.eventuallyEq_of_mem (hV.mem_nhds hpV))).contDiffWithinAt

/-- The Jacobian is nonnegative. -/
theorem det_fderiv_nonneg (hF : IsHolomorphicInCoordinates F U) {z : ℂ} (hz : z ∈ U) :
    0 ≤ (fderiv ℝ F z).det := by
  obtain ⟨g, V, k, hV, hzV, -, hg, hpos, hk, he⟩ := hF z hz
  have hW := isOpen_image_of_normSq_lt hV hg hpos
  have hkd : DifferentiableAt ℂ k (g z) :=
    hk.differentiableAt (hW.mem_nhds (mem_image_of_mem _ hzV))
  obtain ⟨e1, e2⟩ := wirtinger_congr (he.eventuallyEq_of_mem (hV.mem_nhds hzV))
  obtain ⟨c1, c2⟩ := wirtinger_comp (hkd.restrictScalars ℝ)
    ((hg.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hzV))
  obtain ⟨k1, k2⟩ := wirtinger_of_differentiableAt hkd
  rw [det_fderiv, e1, e2, c1, c2, k1, k2, zero_mul, zero_mul, add_zero, add_zero, normSq_mul,
    normSq_mul, ← mul_sub]
  exact mul_nonneg (normSq_nonneg _) (sub_nonneg.2 (hpos z hzV).le)

/-- At a local maximum of the distance to a point the function is locally constant. -/
theorem eventually_eq_of_isLocalMax (hF : IsHolomorphicInCoordinates F U) {p c : ℂ} (hp : p ∈ U)
    (h : IsLocalMax (fun z => ‖F z - c‖) p) : ∀ᶠ z in 𝓝 p, F z = F p := by
  obtain ⟨g, V, k, hV, hpV, -, hg, hpos, hk, he⟩ := hF p hp
  have hmap := map_nhds_eq_of_normSq_lt (hg.contDiffAt (hV.mem_nhds hpV)) (hpos p hpV)
  have hW : g '' V ∈ 𝓝 (g p) := hmap ▸ image_mem_map (hV.mem_nhds hpV)
  have hd : ∀ᶠ w in 𝓝 (g p), DifferentiableAt ℂ (fun w => k w - c) w :=
    ((isOpen_image_of_normSq_lt hV hg hpos).eventually_mem
      (mem_image_of_mem _ hpV)).mono fun w hw => (hk.differentiableAt
        ((isOpen_image_of_normSq_lt hV hg hpos).mem_nhds hw)).sub_const c
  have hmax : IsLocalMax (norm ∘ fun w => k w - c) (g p) := by
    rw [IsLocalMax, IsMaxFilter, ← hmap, eventually_map]
    filter_upwards [h, hV.mem_nhds hpV] with z hz hzV
    simpa [he hzV, he hpV] using hz
  have hconst : ∀ᶠ w in Filter.map g (𝓝 p), k w - c = k (g p) - c :=
    hmap ▸ Complex.eventually_eq_of_isLocalMax_norm hd hmax
  filter_upwards [eventually_map.1 hconst, hV.mem_nhds hpV] with z hz hzV
  rw [he hzV, he hpV, comp_apply, comp_apply, sub_left_inj.1 hz]

/-- **The maximum principle** on a square. -/
theorem exists_mem_frontier_norm_le (hF : IsHolomorphicInCoordinates F U) {z₀ : ℂ} {t : ℝ}
    (hsub : centredSquare z₀ t ⊆ U) {z : ℂ} (hz : z ∈ centredSquare z₀ t) (c : ℂ) :
    ∃ w ∈ frontier (centredSquare z₀ t), ‖F z - c‖ ≤ ‖F w - c‖ := by
  set K := centredSquare z₀ t
  have hK : IsCompact K := isCompact_centredSquare z₀ t
  have hc : ContinuousOn (fun z => ‖F z - c‖) K :=
    ((hF.contDiffOn.continuousOn.mono hsub).sub continuousOn_const).norm
  obtain ⟨p, hpK, hp⟩ := hK.exists_isMaxOn ⟨z, hz⟩ hc
  set M := {x ∈ K | ‖F p - c‖ ≤ ‖F x - c‖}
  by_contra hno
  push Not at hno
  have hMint : M ⊆ interior K := by
    rintro x ⟨hxK, hx⟩
    by_contra h
    exact not_le_of_gt (hno x ⟨subset_closure hxK, h⟩) ((hp hz).trans hx)
  have hMc : IsClosed M := hK.isClosed.isClosed_le continuousOn_const hc
  have hMo : IsOpen M := isOpen_iff_mem_nhds.2 fun x hx => by
    have hnhds : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 (hMint hx)
    have hmax : IsLocalMax (fun z => ‖F z - c‖) x := by
      filter_upwards [hnhds] with y hy
      exact (hp hy).trans hx.2
    filter_upwards [hF.eventually_eq_of_isLocalMax (hsub hx.1) hmax, hnhds] with y hy hyK
    exact ⟨hyK, by rw [hy]; exact hx.2⟩
  have huniv : M = univ := IsClopen.eq_univ ⟨hMc, hMo⟩ ⟨p, hpK, le_rfl⟩
  exact noncompact_univ ℂ (hK.of_isClosed_subset isClosed_univ (huniv ▸ fun x hx => hx.1))

/-- **The uniform bound** for the difference from the identity: at the centre of a square in `U`
it is at most four times the scale plus what the averaged boundary bound gives. -/
theorem mul_norm_sub_le (hF : IsHolomorphicInCoordinates F U) (hU : IsOpen U) {z₀ : ℂ} {a : ℝ}
    (ha : 0 < a) (hsub : centredSquare z₀ (2 * a) ⊆ U) :
    a * (‖F z₀ - z₀‖ - 4 * a) ≤ a⁻¹ * (∫ z in centredSquare z₀ (2 * a), ‖F z - z‖) +
      2 * ((∫ z in centredSquare z₀ (2 * a), ‖fderiv ℝ (fun w => F w - w) z 1‖) +
        ∫ z in centredSquare z₀ (2 * a), ‖fderiv ℝ (fun w => F w - w) z I‖) := by
  refine mul_le_of_le_norm_on_frontier hU (hF.contDiffOn.sub contDiffOn_id) ha hsub fun t ht => ?_
  have ht0 : 0 ≤ t := ha.le.trans ht.1
  have hsubt : centredSquare z₀ t ⊆ U := fun z hz => hsub
    ⟨Icc_subset_Icc (by linarith [ht.2]) (by linarith [ht.2]) hz.1,
      Icc_subset_Icc (by linarith [ht.2]) (by linarith [ht.2]) hz.2⟩
  obtain ⟨w, hw, hle⟩ := hF.exists_mem_frontier_norm_le hsubt
    (z := z₀) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ z₀
  refine ⟨w, hw, ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (isCompact_centredSquare z₀ t).isClosed.frontier_subset hw
  have hwz : ‖w - z₀‖ ≤ 2 * t := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : |(w - z₀).re| ≤ t := by rw [sub_re, abs_le]; constructor <;> linarith
    have e2 : |(w - z₀).im| ≤ t := by rw [sub_im, abs_le]; constructor <;> linarith
    linarith
  have := norm_sub_le_norm_sub_add_norm_sub (F w) w z₀
  linarith [ht.2]

/-- **Openness**: a function which is not constant takes neighbourhoods to neighbourhoods. -/
theorem image_mem_nhds (hF : IsHolomorphicInCoordinates F U) (hU : IsOpen U)
    (hc : IsPreconnected U) (hne : ∃ x ∈ U, ∃ y ∈ U, F x ≠ F y) {p : ℂ} (hp : p ∈ U) {s : Set ℂ}
    (hs : s ∈ 𝓝 p) : F '' s ∈ 𝓝 (F p) := by
  set S := {x ∈ U | ∀ᶠ y in 𝓝 x, F y = F x}
  have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [hU.mem_nhds hx.1, eventually_eventually_nhds.2 hx.2, hx.2] with y hy h1 h2
    exact ⟨hy, h1.mono fun z hz => hz.trans h2.symm⟩
  have hSc : closure S ∩ U ⊆ S := by
    rintro x ⟨hx, hxU⟩
    obtain ⟨g, V, k, hV, hxV, hVU, hg, hpos, hk, he⟩ := hF x hxU
    have hW := isOpen_image_of_normSq_lt hV hg hpos
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hW (g x) (mem_image_of_mem _ hxV)
    set V' := V ∩ g ⁻¹' ball (g x) ρ
    have hV'o : IsOpen V' := hg.continuousOn.isOpen_inter_preimage hV isOpen_ball
    obtain ⟨y, ⟨hyV, hyb⟩, hyS⟩ :=
      mem_closure_iff.1 hx V' hV'o ⟨hxV, mem_ball_self hρ⟩
    have hmap := map_nhds_eq_of_normSq_lt (hg.contDiffAt (hV.mem_nhds hyV)) (hpos y hyV)
    have hky : k =ᶠ[𝓝 (g y)] fun _ => k (g y) := by
      rw [EventuallyEq, ← hmap, eventually_map]
      filter_upwards [hyS.2, hV.mem_nhds hyV] with z hz hzV
      simpa [he hzV, he hyV] using hz
    have hconst : EqOn k (fun _ => k (g y)) (ball (g x) ρ) :=
      ((hk.mono hball).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const (convex_ball _ _).isPreconnected hyb hky
    refine ⟨hxU, ?_⟩
    filter_upwards [hV'o.mem_nhds ⟨hxV, mem_ball_self hρ⟩] with z hz
    rw [he hz.1, he hxV, comp_apply, comp_apply, hconst hz.2, hconst (mem_ball_self hρ)]
  have hSe : S = ∅ := by
    by_contra h
    have hUS : U ⊆ S := hc.subset_of_closure_inter_subset hSo
      (let ⟨x, hx⟩ := nonempty_iff_ne_empty.2 h; ⟨x, hx.1, hx⟩) hSc
    obtain ⟨x, hx, y, hy, hxy⟩ := hne
    refine hxy (hU.is_const_of_fderiv_eq_zero hc (hF.contDiffOn.differentiableOn one_ne_zero)
      (fun z hz => ?_) hx hy)
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => F z) (hUS hz).2, fderiv_fun_const]
  obtain ⟨g, V, k, hV, hpV, -, hg, hpos, hk, he⟩ := hF p hp
  have hW := isOpen_image_of_normSq_lt hV hg hpos
  have hmap := map_nhds_eq_of_normSq_lt (hg.contDiffAt (hV.mem_nhds hpV)) (hpos p hpV)
  have han : AnalyticAt ℂ k (g p) :=
    hk.analyticAt (hW.mem_nhds (mem_image_of_mem _ hpV))
  rcases han.eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    have hpS : p ∈ S := by
      rw [← hmap, eventually_map] at h
      refine ⟨hp, ?_⟩
      filter_upwards [h, hV.mem_nhds hpV] with z hz hzV
      rw [he hzV, he hpV, comp_apply, comp_apply, hz]
    rw [hSe] at hpS
    exact hpS
  · have h2 : Filter.map F (𝓝 p) = Filter.map k (𝓝 (g p)) := by
      rw [← hmap, Filter.map_map]
      exact Filter.map_congr (he.eventuallyEq_of_mem (hV.mem_nhds hpV))
    rw [he hpV, comp_apply]
    exact h (h2 ▸ image_mem_map hs)

/-- **The image**: if `F` is uniformly `δ`-close to the identity on a closed disc, the image of
the open disc contains the disc of radius smaller by `δ`. -/
theorem ball_subset_image (hF : IsHolomorphicInCoordinates F U) (hU : IsOpen U)
    (hc : IsPreconnected U) (hne : ∃ x ∈ U, ∃ y ∈ U, F x ≠ F y) {R δ : ℝ} (hδ : 0 ≤ δ)
    (hR : 2 * δ < R) (hsub : closedBall 0 R ⊆ U)
    (hnear : ∀ z ∈ closedBall (0 : ℂ) R, ‖F z - z‖ ≤ δ) :
    ball 0 (R - δ) ⊆ F '' ball 0 R := by
  have hopen : IsOpen (F '' ball 0 R) := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨z, hz, rfl⟩
    exact hF.image_mem_nhds hU hc hne (hsub (ball_subset_closedBall hz)) (isOpen_ball.mem_nhds hz))
  have hR0 : 0 < R := by linarith
  refine (convex_ball _ _).isPreconnected.subset_of_closure_inter_subset hopen
    ⟨F 0, ?_, mem_image_of_mem F (mem_ball_self hR0)⟩ ?_
  · have := hnear 0 (mem_closedBall_self hR0.le)
    rw [sub_zero] at this
    rw [mem_ball_zero_iff]
    linarith
  · rintro w ⟨hw, hwb⟩
    have hcl : IsClosed (F '' closedBall 0 R) :=
      ((isCompact_closedBall 0 R).image_of_continuousOn
        (hF.contDiffOn.continuousOn.mono hsub)).isClosed
    obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) hcl hw
    refine mem_image_of_mem F (mem_ball_zero_iff.2 ?_)
    have h1 := mem_ball_zero_iff.1 hwb
    have h2 := norm_le_norm_add_norm_sub' z (F z)
    rw [norm_sub_rev] at h2
    linarith [hnear z hz]

end IsHolomorphicInCoordinates

end StableMappingClass.Moduli
