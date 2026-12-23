/-
Engulfing in the unit ball: pushing the complement of an embedded ball towards the unit sphere.
-/
import Canon.Lemmas.Analysis.BallGauge
import Canon.Lemmas.Analysis.RayMap
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Skein.WideStrip
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Engulfing in the unit ball

Let `h` be a smooth embedding into the open unit ball of a real inner product space of finite
dimension, defined on a ball of radius `ρ > 1` about the origin, and let `K` be a compact set
which misses the image of the closed unit ball.  This file constructs a smooth family of
diffeomorphisms of the space, starting at the identity, which are the identity near the unit
sphere and outside it and on the image of a ball of radius greater than one, and whose last map
carries `K` into any prescribed neighbourhood of the complement of the open unit ball
(`BallEngulf.exists_family`).

The family is `S⁻¹ ∘ R u ∘ S`.  The map `S` squeezes the embedded ball radially, in the chart
`h`, into so small a neighbourhood of the point `h 0` that its image is squeezed between two
ellipsoids centred at `h 0`.  The maps `R u` move the points along the rays from `h 0`: they fix
the inner ellipsoid and push the complement of the outer one towards the unit sphere.  Maps that
increase along the rays from a point are injective local diffeomorphisms (`RayMap`), so no flow of
a vector field is used.

## Main definitions and statements

* `BallEngulf.radial φ`: the radial map `x ↦ (φ ‖x‖ / ‖x‖) • x`.
* `BallEngulf.chartMap h ρ T`: the self-map `T` of the ball of radius `ρ` read through the chart
  `h`, and the identity off the image of `h`.
* `BallEngulf.exists_forall_ellipsoid`: the images of small balls under `h` are squeezed between
  ellipsoids.
* `BallEngulf.exists_family`: the engulfing family.
-/

open Set Function Metric
open scoped Topology ContDiff Manifold

noncomputable section

namespace BallEngulf

/-! ### Maps read through a chart of a ball -/

section ChartMap

variable {V : Type*} [NormedAddCommGroup V] {h : V → V} {ρ : ℝ}

open Classical in
/-- The self-map `T` of the ball of radius `ρ` read through the chart `h` of the ball: the point
`h x` goes to `h (T x)`, and the points off the image of the ball stay. -/
def chartMap (h : V → V) (ρ : ℝ) (T : V → V) (y : V) : V :=
  if y ∈ h '' ball 0 ρ then h (T (invFunOn h (ball 0 ρ) y)) else y

/-- The map read through the chart, at a point of the image of the chart. -/
theorem chartMap_apply (hinj : InjOn h (ball 0 ρ)) (T : V → V) {x : V} (hx : x ∈ ball 0 ρ) :
    chartMap h ρ T (h x) = h (T x) := by
  rw [chartMap, if_pos (mem_image_of_mem h hx), hinj.leftInvOn_invFunOn hx]

/-- The map read through the chart, off the image of the chart. -/
theorem chartMap_of_notMem (T : V → V) {y : V} (hy : y ∉ h '' ball 0 ρ) :
    chartMap h ρ T y = y :=
  if_neg hy

/-- The map read through the chart fixes the points that are not images of points moved by
the map. -/
theorem chartMap_of_forall (hinj : InjOn h (ball 0 ρ)) {T : V → V} {y : V}
    (hy : ∀ x ∈ ball 0 ρ, h x = y → T x = x) : chartMap h ρ T y = y := by
  by_cases hyi : y ∈ h '' ball 0 ρ
  · obtain ⟨x, hx, rfl⟩ := hyi
    rw [chartMap_apply hinj T hx, hy x hx rfl]
  · exact chartMap_of_notMem T hyi

/-- Reading a map through the chart and then a left inverse of it gives the identity. -/
theorem chartMap_chartMap (hinj : InjOn h (ball 0 ρ)) {T T' : V → V}
    (hT : MapsTo T (ball 0 ρ) (ball 0 ρ)) (hT' : ∀ x ∈ ball 0 ρ, T' (T x) = x) (y : V) :
    chartMap h ρ T' (chartMap h ρ T y) = y := by
  by_cases hy : y ∈ h '' ball 0 ρ
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [chartMap_apply hinj T hx, chartMap_apply hinj T' (hT hx), hT' x hx]
  · rw [chartMap_of_notMem T hy, chartMap_of_notMem T' hy]

end ChartMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Radial maps -/

/-- The radial map with profile `φ`: the point at distance `r` from the origin moves along its
ray to distance `φ r`. -/
def radial (φ : ℝ → ℝ) (x : V) : V :=
  (φ ‖x‖ / ‖x‖) • x

/-- A radial map fixes the origin. -/
@[simp]
theorem radial_zero (φ : ℝ → ℝ) : radial φ (0 : V) = 0 := by
  simp [radial]

/-- Where the profile is linear the radial map is a homothety. -/
theorem radial_of_eq {φ : ℝ → ℝ} {c : ℝ} {x : V} (h : φ ‖x‖ = c * ‖x‖) : radial φ x = c • x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [radial, h, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hx)]

/-- Where the profile is the identity the radial map fixes the point. -/
theorem radial_of_eq_self {φ : ℝ → ℝ} {x : V} (h : φ ‖x‖ = ‖x‖) : radial φ x = x := by
  rw [radial_of_eq (c := 1) (by rw [h, one_mul]), one_smul]

/-- The norm of the image of a point under a radial map with nonnegative profile. -/
theorem norm_radial {φ : ℝ → ℝ} (h0 : φ 0 = 0) {x : V} (hφ : 0 ≤ φ ‖x‖) :
    ‖radial φ x‖ = φ ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, h0]
  · rw [radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hφ (norm_nonneg x)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]

/-- The composite of two radial maps is the radial map of the composite profile. -/
theorem radial_radial {φ ψ : ℝ → ℝ} (h0 : φ 0 = 0) (hφ : ∀ t, 0 < t → 0 < φ t) (x : V) :
    radial ψ (radial φ x) = radial (ψ ∘ φ) x := by
  by_cases hx : x = 0
  · simp [hx]
  have hpos := hφ ‖x‖ (norm_pos_iff.2 hx)
  have hn := norm_radial (V := V) h0 (x := x) hpos.le
  rw [radial, hn, radial, radial, smul_smul, comp_apply, div_mul_div_cancel₀ hpos.ne']

/-- A radial map whose profile is smooth, and linear near the origin, is smooth. -/
theorem contDiff_radial {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {r₀ c : ℝ} (hr₀ : 0 < r₀)
    (h : ∀ t, t ≤ r₀ → φ t = c * t) : ContDiff ℝ ∞ (radial φ : V → V) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · have h1 : ContDiffAt ℝ ∞ (fun y : V => c • y) x := contDiffAt_const.smul contDiffAt_id
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds x hr₀] with y hy
    rw [hx, mem_ball_zero_iff] at hy
    exact radial_of_eq (h _ hy.le)
  · have h1 : ContDiffAt ℝ ∞ (fun y : V => ‖y‖) x := contDiffAt_norm ℝ hx
    exact ((hφ.contDiffAt.comp x h1).div h1 (norm_ne_zero_iff.2 hx)).smul contDiffAt_id

/-! ### Smoothness of maps read through a chart -/

section ChartMapSmooth

variable {h : V → V} {ρ : ℝ}

/-- The image of an open subset of the ball under the chart is open. -/
theorem isOpen_image_of_isLocalDiffeomorphOn
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ h (ball 0 ρ)) {O : Set V} (hO : IsOpen O)
    (hOρ : O ⊆ ball 0 ρ) : IsOpen (h '' O) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  rw [← hloc.isLocalHomeomorphOn.map_nhds_eq (hOρ hx)]
  exact Filter.image_mem_map (hO.mem_nhds hx)

/-- A map which is injective on an open set and a local diffeomorphism at a point `x` of it has a
smooth inverse near the image of `x`. -/
private theorem contMDiffAt_invFunOn {f : V → V} {O : Set V} (hO : IsOpen O) (hinj : InjOn f O)
    {x : V} (hx : x ∈ O) (hf : IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ f x) :
    ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (invFunOn f O) (f x) := by
  have hc : ContinuousAt hf.localInverse (f x) := hf.localInverse_contMDiffAt.continuousAt
  have hx' : hf.localInverse (f x) = x := hf.localInverse_left_inv hf.localInverse_mem_target
  refine hf.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source,
    hc.preimage_mem_nhds (by rw [hx']; exact hO.mem_nhds hx)] with y hy1 hy2
  have h2 : f (hf.localInverse y) = y := hf.localInverse_right_inv hy1
  calc invFunOn f O y = invFunOn f O (f (hf.localInverse y)) := by rw [h2]
    _ = hf.localInverse y := hinj.leftInvOn_invFunOn hy2

variable [FiniteDimensional ℝ V]

/-- **A map read through a chart is smooth.**  If `T` is a smooth self-map of the space which
preserves the ball of radius `ρ` and is the identity outside a smaller closed ball, then `T` read
through the chart `h` of the ball is smooth. -/
theorem contDiff_chartMap (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ h (ball 0 ρ))
    (hinj : InjOn h (ball 0 ρ)) {T : V → V} (hT : ContDiff ℝ ∞ T)
    (hTm : MapsTo T (ball 0 ρ) (ball 0 ρ)) {r : ℝ} (hr : r < ρ)
    (hTid : ∀ x, r ≤ ‖x‖ → T x = x) : ContDiff ℝ ∞ (chartMap h ρ T) := by
  have hsub : closedBall (0 : V) r ⊆ ball 0 ρ := closedBall_subset_ball hr
  have hcont : ContinuousOn h (closedBall 0 r) :=
    (hloc.contMDiffOn.continuousOn).mono hsub
  have hC : IsClosed (h '' closedBall 0 r) :=
    ((isCompact_closedBall 0 r).image_of_continuousOn hcont).isClosed
  have hU : IsOpen (h '' ball 0 ρ) := isOpen_image_of_isLocalDiffeomorphOn hloc isOpen_ball
    Subset.rfl
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ h '' ball 0 ρ
  · obtain ⟨x, hx, rfl⟩ := hy
    have h1 : ContDiffAt ℝ ∞ (invFunOn h (ball 0 ρ)) (h x) :=
      contMDiffAt_iff_contDiffAt.1
        (contMDiffAt_invFunOn isOpen_ball hinj hx (hloc ⟨x, hx⟩))
    have h2 : invFunOn h (ball 0 ρ) (h x) = x := hinj.leftInvOn_invFunOn hx
    have h3 : ContDiffAt ℝ ∞ h (T (invFunOn h (ball 0 ρ) (h x))) := by
      rw [h2]
      exact contMDiffAt_iff_contDiffAt.1 (hloc ⟨T x, hTm hx⟩).contMDiffAt
    have h4 : ContDiffAt ℝ ∞ (fun z => h (T (invFunOn h (ball 0 ρ) z))) (h x) :=
      h3.comp (h x) (hT.contDiffAt.comp (h x) h1)
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds (mem_image_of_mem h hx)] with z hz
    exact if_pos hz
  · have hy' : y ∉ h '' closedBall 0 r := fun ⟨x, hx, hxy⟩ => hy ⟨x, hsub hx, hxy⟩
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hy'] with z hz
    refine chartMap_of_forall hinj fun x _ hxz => hTid x ?_
    by_contra hlt
    exact hz ⟨x, mem_closedBall_zero_iff.2 (not_le.1 hlt).le, hxz⟩

end ChartMapSmooth

/-! ### Small balls in a chart are squeezed between ellipsoids -/

omit [InnerProductSpace ℝ V] in
/-- **Images of small balls are squeezed between ellipsoids.**  Let `h` have the invertible
strict derivative `L` at the origin, and let `r₁ < r₁'` and `r₂' < r₂` be positive radii.  For
every small `μ > 0` the image of the ball of radius `μ * r₁` lies in the ellipsoid
`h 0 + L (ball 0 (μ * r₁'))`, and the ellipsoid `h 0 + L (ball 0 (μ * r₂'))` lies in the image of
the ball of radius `μ * r₂`. -/
theorem exists_forall_ellipsoid [NormedSpace ℝ V] [CompleteSpace V] {h : V → V} {L : V ≃L[ℝ] V}
    (hL : HasStrictFDerivAt h (L : V →L[ℝ] V) 0) {r₁ r₁' r₂' r₂ : ℝ} (h1 : 0 < r₁)
    (h11 : r₁ < r₁') (h22 : 0 < r₂') (h2 : r₂' < r₂) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
      (∀ x : V, ‖x‖ < μ * r₁ → ‖L.symm (h x - h 0)‖ < μ * r₁') ∧
      ∀ y : V, ‖L.symm (y - h 0)‖ < μ * r₂' → y ∈ h '' ball 0 (μ * r₂) := by
  have hr₂ : 0 < r₂ := h22.trans h2
  set η' : ℝ := min ((r₁' - r₁) / r₁) ((r₂ - r₂') / r₂) with hη'
  have hη'pos : 0 < η' := lt_min (div_pos (by linarith) h1) (div_pos (by linarith) hr₂)
  have hη'1 : (1 + η') * r₁ ≤ r₁' := by
    have : η' ≤ (r₁' - r₁) / r₁ := min_le_left _ _
    rw [le_div_iff₀ h1] at this
    linarith
  have hη'2 : r₂' ≤ (1 - η') * r₂ := by
    have : η' ≤ (r₂ - r₂') / r₂ := min_le_right _ _
    rw [le_div_iff₀ hr₂] at this
    linarith
  have hη'lt : η' < 1 := by
    have : η' ≤ (r₂ - r₂') / r₂ := min_le_right _ _
    have h3 : (r₂ - r₂') / r₂ < 1 := by
      rw [div_lt_one hr₂]
      linarith
    linarith
  set N : ℝ := ‖(L.symm : V →L[ℝ] V)‖ + 1 with hN
  have hNpos : 0 < N := by positivity
  set M : ℝ := ‖(L : V →L[ℝ] V)‖ + 1 with hM
  have hMpos : 0 < M := by positivity
  -- the linear approximation near the origin
  have hbound := hL.hasFDerivAt.isLittleO.bound (div_pos hη'pos hNpos)
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 hbound
  have key : ∀ x : V, ‖x‖ < δ → ‖L.symm (h x - h 0) - x‖ ≤ η' * ‖x‖ := by
    intro x hx
    have hb := hδb (by rwa [dist_zero_right] : dist x 0 < δ)
    rw [sub_zero] at hb
    have e : L.symm (h x - h 0) - x = L.symm (h x - h 0 - L x) := by
      rw [map_sub L.symm (h x - h 0) (L x), L.symm_apply_apply]
    rw [e]
    calc ‖L.symm (h x - h 0 - L x)‖ ≤ ‖(L.symm : V →L[ℝ] V)‖ * ‖h x - h 0 - L x‖ :=
          (L.symm : V →L[ℝ] V).le_opNorm _
      _ ≤ N * (η' / N * ‖x‖) := by
          refine mul_le_mul (by rw [hN]; linarith) hb (norm_nonneg _) hNpos.le
      _ = η' * ‖x‖ := by field_simp
  -- the image of a small ball is a neighbourhood of `h 0`
  have hnhds : h '' ball 0 δ ∈ 𝓝 (h 0) := by
    rw [← hL.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map (ball_mem_nhds 0 hδ)
  obtain ⟨d₀, hd₀, hd₀b⟩ := Metric.mem_nhds_iff.1 hnhds
  refine ⟨min (δ / r₁) (d₀ / (M * r₂')), lt_min (div_pos hδ h1) (div_pos hd₀ (by positivity)),
    fun μ hμ hμ₀ => ⟨fun x hx => ?_, fun y hy => ?_⟩⟩
  · have hμ1 : μ * r₁ ≤ δ := by
      have := hμ₀.trans (min_le_left _ _)
      rwa [le_div_iff₀ h1] at this
    have hk := key x (hx.trans_le hμ1)
    have h3 : ‖L.symm (h x - h 0)‖ ≤ ‖x‖ + η' * ‖x‖ := by
      have := norm_add_le (L.symm (h x - h 0) - x) x
      rw [sub_add_cancel] at this
      linarith
    calc ‖L.symm (h x - h 0)‖ ≤ (1 + η') * ‖x‖ := by linarith
      _ < (1 + η') * (μ * r₁) := by
          exact mul_lt_mul_of_pos_left hx (by linarith)
      _ = μ * ((1 + η') * r₁) := by ring
      _ ≤ μ * r₁' := mul_le_mul_of_nonneg_left hη'1 hμ.le
  · have hμ2 : M * (μ * r₂') ≤ d₀ := by
      have := hμ₀.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have h3 : ‖y - h 0‖ < d₀ := by
      have h4 : ‖y - h 0‖ ≤ ‖(L : V →L[ℝ] V)‖ * ‖L.symm (y - h 0)‖ := by
        have := (L : V →L[ℝ] V).le_opNorm (L.symm (y - h 0))
        rwa [ContinuousLinearEquiv.coe_coe, L.apply_symm_apply] at this
      have h5 : ‖(L : V →L[ℝ] V)‖ * ‖L.symm (y - h 0)‖ ≤ ‖(L : V →L[ℝ] V)‖ * (μ * r₂') :=
        mul_le_mul_of_nonneg_left hy.le (norm_nonneg _)
      have h6 : ‖(L : V →L[ℝ] V)‖ * (μ * r₂') < M * (μ * r₂') := by
        rw [hM]
        nlinarith [mul_pos hμ h22]
      linarith
    obtain ⟨x, hx, rfl⟩ := hd₀b (by rwa [mem_ball, dist_eq_norm] : y ∈ ball (h 0) d₀)
    rw [mem_ball_zero_iff] at hx
    have hk := key x hx
    have h7 : ‖x‖ - η' * ‖x‖ ≤ ‖L.symm (h x - h 0)‖ := by
      have := norm_sub_norm_le x (x - L.symm (h x - h 0))
      rw [sub_sub_cancel, ← norm_neg (x - L.symm (h x - h 0)), neg_sub] at this
      linarith
    refine ⟨x, mem_ball_zero_iff.2 ?_, rfl⟩
    have h8 : (1 - η') * ‖x‖ < (1 - η') * (μ * r₂) := by
      calc (1 - η') * ‖x‖ = ‖x‖ - η' * ‖x‖ := by ring
        _ ≤ ‖L.symm (h x - h 0)‖ := h7
        _ < μ * r₂' := hy
        _ ≤ μ * ((1 - η') * r₂) := mul_le_mul_of_nonneg_left hη'2 hμ.le
        _ = (1 - η') * (μ * r₂) := by ring
    exact lt_of_mul_lt_mul_left h8 (by linarith)

/-! ### Pushing along the rays from a point of the ball -/

open BallGauge RayMap SmoothReparam

/-- The factor of the push: for the parameter `u` and the vector `w` from the centre `a`, the
number `g` such that the push carries `a + w` to `a + (1 + g) • w`.  It vanishes in the
ellipsoid `‖L⁻¹ w‖ ≤ α₁`; outside the ellipsoid `‖L⁻¹ w‖ ≤ α₂`, and for `u = 1`, the point of
gauge `s` moves to the point of gauge `κ s` of the same ray. -/
def pushFactor (a : V) (L : V ≃L[ℝ] V) (α₁ α₂ : ℝ) (κ : ℝ → ℝ) (u : ℝ) (w : V) : ℝ :=
  u * (step α₁ α₂ ‖L.symm w‖ * (κ (ballGauge a w) / ballGauge a w - 1))

section Push

variable {a : V} {L : V ≃L[ℝ] V} {α₁ α₂ : ℝ} {κ : ℝ → ℝ}

/-- The factor of the push vanishes in the inner ellipsoid. -/
theorem pushFactor_of_le (hα : α₁ < α₂) (u : ℝ) {w : V} (hw : ‖L.symm w‖ ≤ α₁) :
    pushFactor a L α₁ α₂ κ u w = 0 := by
  rw [pushFactor, step_of_le hα hw, zero_mul, mul_zero]

/-- The factor of the push vanishes at the parameter `0`. -/
@[simp]
theorem pushFactor_zero (a : V) (L : V ≃L[ℝ] V) (α₁ α₂ : ℝ) (κ : ℝ → ℝ) (w : V) :
    pushFactor a L α₁ α₂ κ 0 w = 0 := by
  rw [pushFactor, zero_mul]

/-- The factor of the push vanishes where the profile `κ` is the identity. -/
theorem pushFactor_of_eq (ha : ‖a‖ < 1) (hα₁ : 0 < α₁) (hα : α₁ < α₂) (u : ℝ) {w : V}
    (hw : κ (ballGauge a w) = ballGauge a w) : pushFactor a L α₁ α₂ κ u w = 0 := by
  by_cases hw0 : w = 0
  · exact pushFactor_of_le hα u (by rw [hw0, map_zero, norm_zero]; exact hα₁.le)
  · rw [pushFactor, hw, div_self (ballGauge_pos ha hw0).ne', sub_self, mul_zero, mul_zero]

/-- The factor of the push outside the outer ellipsoid, at the parameter `1`. -/
theorem pushFactor_one_of_ge (hα : α₁ < α₂) {w : V} (hw : α₂ ≤ ‖L.symm w‖) :
    pushFactor a L α₁ α₂ κ 1 w = κ (ballGauge a w) / ballGauge a w - 1 := by
  rw [pushFactor, step_of_ge hα hw, one_mul, one_mul]

/-- The factor of the push is smooth in the parameter and the vector together. -/
theorem contDiff_pushFactor (ha : ‖a‖ < 1) (hα₁ : 0 < α₁) (hα : α₁ < α₂)
    (hκ : ContDiff ℝ ∞ κ) :
    ContDiff ℝ ∞ fun p : ℝ × V => pushFactor a L α₁ α₂ κ p.1 p.2 := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : ‖L.symm p.2‖ < α₁
  · have hopen : IsOpen {q : ℝ × V | ‖L.symm q.2‖ < α₁} :=
      isOpen_lt (by fun_prop) continuous_const
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact pushFactor_of_le hα q.1 (le_of_lt hq)
  · have hw : p.2 ≠ 0 := by
      intro h0
      rw [h0, map_zero, norm_zero] at hp
      exact hp hα₁
    have hLw : L.symm p.2 ≠ 0 := fun h0 => hw (by simpa using h0)
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × V => ‖L.symm q.2‖) p :=
      (contDiffAt_norm ℝ hLw).comp p
        ((L.symm : V →L[ℝ] V).contDiff.contDiffAt.comp p contDiffAt_snd)
    have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × V => ballGauge a q.2) p :=
      (contDiffAt_ballGauge ha hw).comp p contDiffAt_snd
    have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × V => step α₁ α₂ ‖L.symm q.2‖) p :=
      (contDiff_step α₁ α₂).contDiffAt.comp p h1
    have h4 : ContDiffAt ℝ ∞ (fun q : ℝ × V => κ (ballGauge a q.2) / ballGauge a q.2 - 1) p :=
      ((hκ.contDiffAt.comp p h2).div h2 (ballGauge_pos ha hw).ne').sub contDiffAt_const
    exact contDiffAt_fst.mul (h3.mul h4)

/-- **The push increases along the rays.**  Let `κ` have positive derivative and satisfy
`s ≤ κ s` at the gauges `s` of the vectors of the outer ellipsoid.  Then for every parameter
`u` in `[0, 1]` the push with factor `pushFactor a L α₁ α₂ κ u` increases along the rays. -/
theorem isRayIncreasing_pushFactor (ha : ‖a‖ < 1) (hα₁ : 0 < α₁) (hα : α₁ < α₂)
    (hκ : ContDiff ℝ ∞ κ) (hκ' : ∀ t, 0 < deriv κ t)
    (hshell : ∀ w : V, ‖L.symm w‖ ≤ α₂ → ballGauge a w ≤ κ (ballGauge a w)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsRayIncreasing (pushFactor a L α₁ α₂ κ u) := by
  intro x
  by_cases hx : x = 0
  · refine ⟨1, one_pos, ?_⟩
    have e : (fun s : ℝ => s * (1 + pushFactor a L α₁ α₂ κ u (s • x))) = fun s => s := by
      funext s
      rw [hx, smul_zero, pushFactor_of_le hα u (by rw [map_zero, norm_zero]; exact hα₁.le),
        add_zero, mul_one]
    rw [e]
    exact hasDerivAt_id 1
  -- the two gauges of `x`
  set a' : ℝ := ‖L.symm x‖ with ha'
  set b : ℝ := ballGauge a x with hb
  have ha'pos : 0 < a' := norm_pos_iff.2 fun h0 => hx (by simpa using h0)
  have hbpos : 0 < b := ballGauge_pos ha hx
  set θ : ℝ := step α₁ α₂ a' with hθ
  set e : ℝ := deriv (step α₁ α₂) a' with he
  set k' : ℝ := deriv κ b with hk'
  set m : ℝ := κ b / b - 1 with hm
  have hθ0 : 0 ≤ θ := step_nonneg _ _ _
  have hθ1 : θ ≤ 1 := step_le_one _ _ _
  have he0 : 0 ≤ e := deriv_step_nonneg hα _
  have hk'pos : 0 < k' := hκ' b
  have hem : 0 ≤ e * m := by
    rcases le_or_gt a' α₂ with h | h
    · have h1 : b ≤ κ b := hshell x h
      have h2 : 0 ≤ m := by
        rw [hm, sub_nonneg, le_div_iff₀ hbpos, one_mul]
        exact h1
      exact mul_nonneg he0 h2
    · rw [he, deriv_step_of_ge hα h.le, zero_mul]
  refine ⟨1 + u * (e * a' * m + θ * (k' - 1)), ?_, ?_⟩
  · obtain ⟨hu0, hu1⟩ := hu
    have h1 : 0 ≤ u * (e * a' * m) := by
      have : e * a' * m = a' * (e * m) := by ring
      rw [this]
      exact mul_nonneg hu0 (mul_nonneg ha'pos.le hem)
    have h2 : 0 < 1 + u * (θ * (k' - 1)) := by
      have h3 : 0 ≤ u * θ := mul_nonneg hu0 hθ0
      have h4 : u * θ ≤ 1 := by nlinarith
      have h5 : 1 + u * (θ * (k' - 1)) = (1 - u * θ) + u * θ * k' := by ring
      rw [h5]
      rcases le_or_gt (u * θ) (1 / 2) with h6 | h6
      · nlinarith [mul_nonneg h3 hk'pos.le]
      · nlinarith [mul_pos (by linarith : (0 : ℝ) < u * θ) hk'pos]
    nlinarith
  · -- the map along the ray, near the parameter `1`
    have hs1 : HasDerivAt (fun s : ℝ => step α₁ α₂ (s * a')) (e * a') 1 := by
      have h1 : HasDerivAt (fun s : ℝ => s * a') a' 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const a'
      have h2 : HasDerivAt (step α₁ α₂) e ((1 : ℝ) * a') := by
        rw [one_mul]
        exact hasDerivAt_step _ _ _
      exact HasDerivAt.comp (h₂ := step α₁ α₂) (h := fun s : ℝ => s * a') 1 h2 h1
    have hs2 : HasDerivAt (fun s : ℝ => κ (s * b) / b - s) (k' - 1) 1 := by
      have h1 : HasDerivAt (fun s : ℝ => s * b) b 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const b
      have h2 : HasDerivAt κ k' ((1 : ℝ) * b) := by
        rw [one_mul]
        exact (hκ.differentiable (by simp)).differentiableAt.hasDerivAt
      have h3 : HasDerivAt (fun s : ℝ => κ (s * b) / b) (k' * b / b) 1 :=
        (HasDerivAt.comp (h₂ := κ) (h := fun s : ℝ => s * b) 1 h2 h1).div_const b
      rw [mul_div_cancel_right₀ _ hbpos.ne'] at h3
      exact h3.sub (hasDerivAt_id 1)
    have hF : HasDerivAt (fun s : ℝ => s + u * (step α₁ α₂ (s * a') * (κ (s * b) / b - s)))
        (1 + u * (e * a' * m + θ * (k' - 1))) 1 := by
      have h1 := (hasDerivAt_id (1 : ℝ)).add ((hs1.mul hs2).const_mul u)
      simp only [one_mul] at h1
      have e1 : κ b / b - 1 = m := rfl
      rw [e1] at h1
      exact h1
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with s hs
    rw [pushFactor, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
      ballGauge_smul a x hs.le, ← ha', ← hb]
    field_simp

end Push

/-! ### Auxiliary choices -/

section Choices

variable [FiniteDimensional ℝ V] {h : V → V} {ρ : ℝ}

/-- A compact set which misses the image of the closed unit ball under the chart misses the image
of a slightly larger ball. -/
theorem exists_forall_notMem (hρ : 1 < ρ) (hcont : ContinuousOn h (ball 0 ρ)) {K : Set V}
    (hK : IsCompact K) (hKd : Disjoint K (h '' closedBall 0 1)) :
    ∃ d : ℝ, 0 < d ∧ 1 + 4 * d < ρ ∧ ∀ x : V, ‖x‖ < 1 + 4 * d → h x ∉ K := by
  set ρm : ℝ := (1 + ρ) / 2 with hρm
  have hsub : closedBall (0 : V) ρm ⊆ ball 0 ρ := closedBall_subset_ball (by rw [hρm]; linarith)
  have hT : IsClosed (closedBall (0 : V) ρm ∩ h ⁻¹' K) :=
    (hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_closedBall hK.isClosed
  have hsubT : closedBall (0 : V) 1 ⊆ (closedBall (0 : V) ρm ∩ h ⁻¹' K)ᶜ := by
    intro x hx hxT
    exact hKd.le_bot ⟨hxT.2, mem_image_of_mem h hx⟩
  obtain ⟨δ₀, hδ₀, hδ₀s⟩ := (isCompact_closedBall (0 : V) 1).exists_thickening_subset_open
    hT.isOpen_compl hsubT
  rw [thickening_closedBall hδ₀ zero_le_one] at hδ₀s
  refine ⟨min δ₀ ((ρ - 1) / 2) / 4, by positivity, ?_, fun x hx hxK => ?_⟩
  · have := min_le_right δ₀ ((ρ - 1) / 2)
    linarith
  · have h1 : ‖x‖ < δ₀ + 1 := by
      have := min_le_left δ₀ ((ρ - 1) / 2)
      linarith
    have h2 : ‖x‖ ≤ ρm := by
      have := min_le_right δ₀ ((ρ - 1) / 2)
      rw [hρm]
      linarith
    exact hδ₀s (mem_ball_zero_iff.2 h1) ⟨mem_closedBall_zero_iff.2 h2, hxK⟩

/-- The image of a closed ball under a chart into the open unit ball stays away from the unit
sphere. -/
theorem exists_forall_norm_le (hcont : ContinuousOn h (ball 0 ρ))
    (hsub : h '' ball 0 ρ ⊆ ball 0 1) {r : ℝ} (hr : r < ρ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x : V, ‖x‖ ≤ r → ‖h x‖ ≤ 1 - ε₀ := by
  have hsubr : closedBall (0 : V) r ⊆ ball 0 ρ := closedBall_subset_ball hr
  by_cases hr0 : 0 ≤ r
  · obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall (0 : V) r).exists_isMaxOn
      ⟨0, mem_closedBall_self hr0⟩ ((hcont.mono hsubr).norm)
    have h1 : ‖h x₀‖ < 1 := mem_ball_zero_iff.1 (hsub (mem_image_of_mem h (hsubr hx₀)))
    refine ⟨1 - ‖h x₀‖, by linarith, fun x hx => ?_⟩
    have := hmax (mem_closedBall_zero_iff.2 hx)
    have h2 : ‖h x‖ ≤ ‖h x₀‖ := this
    linarith
  · exact ⟨1, one_pos, fun x hx => absurd ((norm_nonneg x).trans hx) hr0⟩

end Choices

/-- A profile for the push: for `0 < s₁ ≤ 1 - ε₁` there is a smooth function with positive
derivative which is the identity from `1 - ε₁ / 2` on, takes values at least `1 - ε₁` from `s₁`
on, and lies above the identity on `[0, 1 - ε₁]`. -/
theorem exists_profile {s₁ ε₁ : ℝ} (hs₁ : 0 < s₁) (hε₁ : 0 < ε₁) (hs : s₁ ≤ 1 - ε₁) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ t, 0 < deriv κ t) ∧ (∀ t, 1 - ε₁ / 2 ≤ t → κ t = t) ∧
      (∀ t, s₁ ≤ t → 1 - ε₁ ≤ κ t) ∧ ∀ t, 0 ≤ t → t ≤ 1 - ε₁ → t ≤ κ t := by
  have hc₀ : 0 < (1 - ε₁) / s₁ := div_pos (by linarith) hs₁
  obtain ⟨κ, hκ, hκ', hκ0, hκ1⟩ := exists_contDiff_deriv_pos_eq_affine
    (a := s₁) (b := 1 - ε₁ / 2) (α₀ := (1 - ε₁) / s₁) (β₀ := 0) (α₁ := 1) (β₁ := 0)
    (by linarith) hc₀ one_pos (by rw [div_mul_cancel₀ _ hs₁.ne']; linarith)
  have hmono : StrictMono κ := strictMono_of_deriv_pos hκ'
  have hκs₁ : κ s₁ = 1 - ε₁ := by
    rw [hκ0 s₁ le_rfl, add_zero, div_mul_cancel₀ _ hs₁.ne']
  have hge : ∀ t, s₁ ≤ t → 1 - ε₁ ≤ κ t := fun t ht => by
    rw [← hκs₁]
    exact hmono.monotone ht
  refine ⟨κ, hκ, hκ', fun t ht => ?_, hge, fun t ht0 ht1 => ?_⟩
  · rw [hκ1 t ht, one_mul, add_zero]
  · rcases le_or_gt t s₁ with h | h
    · rw [hκ0 t h, add_zero]
      have h1 : 1 ≤ (1 - ε₁) / s₁ := by
        rw [le_div_iff₀ hs₁]
        linarith
      nlinarith
    · exact ht1.trans (hge t h.le)

/-- A pair of mutually inverse radial squeezes: for `0 < μ < 1` and `0 < r₂ < r₃ < ρ` there are
smooth maps `σ`, `σ'`, inverse to each other, which preserve the ball of radius `ρ`, are the
identity outside the ball of radius `r₃`, and such that `σ` is the homothety of ratio `μ` on the
ball of radius `r₂`. -/
theorem exists_squeeze {μ r₂ r₃ ρ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hr₂ : 0 < r₂) (h23 : r₂ < r₃)
    (h3 : r₃ < ρ) :
    ∃ σ σ' : V → V, ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ σ' ∧ MapsTo σ (ball 0 ρ) (ball 0 ρ) ∧
      MapsTo σ' (ball 0 ρ) (ball 0 ρ) ∧ (∀ x, σ' (σ x) = x) ∧ (∀ x, σ (σ' x) = x) ∧
      (∀ x, r₃ ≤ ‖x‖ → σ x = x) ∧ (∀ x, r₃ ≤ ‖x‖ → σ' x = x) ∧
      (∀ x, ‖x‖ ≤ r₂ → σ x = μ • x) ∧ ∀ x, ‖x‖ ≤ μ * r₂ → σ' x = μ⁻¹ • x := by
  obtain ⟨ς, hmono, -, hς0, hς1, hς0', hς1'⟩ := exists_diffeomorph_eq_affine
    (a := r₂) (b := r₃) (α₀ := μ) (β₀ := 0) (α₁ := 1) (β₁ := 0) h23 hμ one_pos (by nlinarith)
  have hς : ContDiff ℝ ∞ ς := contMDiff_iff_contDiff.1 ς.contMDiff
  have hς' : ContDiff ℝ ∞ ς.symm := contMDiff_iff_contDiff.1 ς.symm.contMDiff
  have hmono' : StrictMono ς.symm := fun s t hst => by
    rw [← hmono.lt_iff_lt, ς.apply_symm_apply, ς.apply_symm_apply]
    exact hst
  have hz : ς 0 = 0 := by rw [hς0 0 hr₂.le]; ring
  have hz' : ς.symm 0 = 0 := by rw [hς0' 0 (by nlinarith)]; ring
  have hpos : ∀ t, 0 < t → 0 < ς t := fun t ht => by rw [← hz]; exact hmono ht
  have hpos' : ∀ t, 0 < t → 0 < ς.symm t := fun t ht => by rw [← hz']; exact hmono' ht
  have hρ : ς ρ = ρ := by rw [hς1 ρ h3.le]; ring
  have hρ' : ς.symm ρ = ρ := by rw [hς1' ρ (by linarith)]; ring
  refine ⟨radial ς, radial ς.symm, contDiff_radial hς hr₂ fun t ht => by rw [hς0 t ht, add_zero],
    contDiff_radial hς' (mul_pos hμ hr₂) (c := μ⁻¹) fun t ht => by
      rw [hς0' t (by linarith), sub_zero, div_eq_inv_mul],
    fun x hx => ?_, fun x hx => ?_, fun x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_radial hz (hmono.monotone (norm_nonneg x) |>.trans_eq' hz), ← hρ]
    exact hmono hx
  · rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_radial hz' (hmono'.monotone (norm_nonneg x) |>.trans_eq' hz'), ← hρ']
    exact hmono' hx
  · rw [radial_radial hz hpos]
    exact radial_of_eq_self (ς.symm_apply_apply _)
  · rw [radial_radial hz' hpos']
    exact radial_of_eq_self (ς.apply_symm_apply _)
  · exact radial_of_eq_self (by rw [hς1 _ hx]; ring)
  · exact radial_of_eq_self (by rw [hς1' _ (by linarith)]; ring)
  · exact radial_of_eq (by rw [hς0 _ hx, add_zero])
  · exact radial_of_eq (by rw [hς0' _ (by linarith), sub_zero, div_eq_inv_mul])

omit [InnerProductSpace ℝ V] in
/-- A differentiable map with a differentiable inverse has invertible derivatives. -/
theorem exists_hasFDerivAt_of_inverse [NormedSpace ℝ V] {f g : V → V} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) (x : V) :
    ∃ D : V ≃L[ℝ] V, HasFDerivAt f (D : V →L[ℝ] V) x := by
  have h1 : HasFDerivAt f (fderiv ℝ f x) x := (hf x).hasFDerivAt
  have h2 : HasFDerivAt g (fderiv ℝ g (f x)) (f x) := (hg (f x)).hasFDerivAt
  have h3 : HasFDerivAt f (fderiv ℝ f x) (g (f x)) := by rw [hgf]; exact h1
  have e1 : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ V := by
    have h4 : HasFDerivAt (g ∘ f) ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x := h2.comp x h1
    have h5 : g ∘ f = id := funext hgf
    rw [h5] at h4
    exact h4.unique (hasFDerivAt_id x)
  have e2 : (fderiv ℝ f x).comp (fderiv ℝ g (f x)) = ContinuousLinearMap.id ℝ V := by
    have h4 : HasFDerivAt (f ∘ g) ((fderiv ℝ f x).comp (fderiv ℝ g (f x))) (f x) := h3.comp (f x) h2
    have h5 : f ∘ g = id := funext hfg
    rw [h5] at h4
    exact h4.unique (hasFDerivAt_id (f x))
  exact ⟨ContinuousLinearEquiv.equivOfInverse (fderiv ℝ f x) (fderiv ℝ g (f x))
    (fun v => congrArg (fun A : V →L[ℝ] V => A v) e1)
    (fun v => congrArg (fun A : V →L[ℝ] V => A v) e2), h1⟩

/-! ### The two factors of the engulfing family -/

omit [InnerProductSpace ℝ V] in
/-- A local diffeomorphism of a normed space has an invertible strict derivative. -/
theorem exists_hasStrictFDerivAt [NormedSpace ℝ V] {h : V → V} {x : V}
    (hat : IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ h x) :
    ∃ L : V ≃L[ℝ] V, HasStrictFDerivAt h (L : V →L[ℝ] V) x := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hcd : ContDiffAt ℝ ∞ h x := contMDiffAt_iff_contDiffAt.1 hat.contMDiffAt
  let L' : V ≃L[ℝ] V := hat.mfderivToContinuousLinearEquiv hn
  have e : (L' : V →L[ℝ] V) = fderiv ℝ h x := by
    rw [← mfderiv_eq_fderiv]
    exact hat.mfderivToContinuousLinearEquiv_coe hn
  refine ⟨L', ?_⟩
  rw [e]
  exact hcd.hasStrictFDerivAt (by simp)

/-- **The squeeze in the chart.**  Let `h` be an injective local diffeomorphism of the ball of
radius `ρ` whose values on the closed ball of radius `r₃ < ρ` have norm at most `1 - ε₀`.  For
`0 < μ < 1` and `0 < r₂ < r₃` there are smooth maps `S`, `S'` of the space, inverse to each
other, which are the identity at the points of norm greater than `1 - ε₀` and such that `S`
carries `h x` to `h (μ • x)` for `‖x‖ ≤ r₂`. -/
theorem exists_chartSqueeze [FiniteDimensional ℝ V] {h : V → V} {ρ : ℝ}
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ h (ball 0 ρ)) (hinj : InjOn h (ball 0 ρ))
    {μ r₂ r₃ ε₀ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hr₂ : 0 < r₂) (h23 : r₂ < r₃) (h3 : r₃ < ρ)
    (hε₀ : ∀ x : V, ‖x‖ ≤ r₃ → ‖h x‖ ≤ 1 - ε₀) :
    ∃ S S' : V → V, ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ S' ∧ (∀ y, S' (S y) = y) ∧
      (∀ y, S (S' y) = y) ∧ (∀ y, 1 - ε₀ < ‖y‖ → S y = y) ∧ (∀ y, 1 - ε₀ < ‖y‖ → S' y = y) ∧
      (∀ x, ‖x‖ ≤ r₂ → S (h x) = h (μ • x)) ∧ ∀ x, ‖x‖ ≤ μ * r₂ → S' (h x) = h (μ⁻¹ • x) := by
  obtain ⟨σ, σ', hσ, hσ', hσm, hσ'm, hσ'σ, hσσ', hσid, hσ'id, hσμ, hσ'μ⟩ :=
    exists_squeeze (V := V) hμ hμ1 hr₂ h23 h3
  have hfix : ∀ T : V → V, (∀ x, r₃ ≤ ‖x‖ → T x = x) → ∀ y : V, 1 - ε₀ < ‖y‖ →
      chartMap h ρ T y = y := by
    intro T hT y hy
    refine chartMap_of_forall hinj fun x _ hxy => hT x ?_
    by_contra hlt
    have := hε₀ x (not_le.1 hlt).le
    rw [hxy] at this
    linarith
  refine ⟨chartMap h ρ σ, chartMap h ρ σ', contDiff_chartMap hloc hinj hσ hσm h3 hσid,
    contDiff_chartMap hloc hinj hσ' hσ'm h3 hσ'id,
    chartMap_chartMap hinj hσm fun x _ => hσ'σ x, chartMap_chartMap hinj hσ'm fun x _ => hσσ' x,
    hfix σ hσid, hfix σ' hσ'id, fun x hx => ?_, fun x hx => ?_⟩
  · rw [chartMap_apply hinj σ (mem_ball_zero_iff.2 (by linarith)), hσμ x hx]
  · rw [chartMap_apply hinj σ' (mem_ball_zero_iff.2 (by nlinarith)), hσ'μ x hx]

/-- **The push.**  Let `a` be a point of the open unit ball, `L` a linear automorphism and
`0 < α₁ < α₂ ≤ 1 - ε₁` radii such that the ellipsoid `‖L⁻¹ w‖ ≤ α₂` of vectors from `a` has
gauge at most `1 - ε₁`.  Then there is a smooth family `R u` of injective local diffeomorphisms of the space,
starting at the identity, which fix the points of the ellipsoid `a + {‖L⁻¹ w‖ ≤ α₁}` and the
points of norm greater than `1 - ε₁ / 2 * (1 - ‖a‖)`, and such that `R 1` carries the
complement of the ellipsoid `a + {‖L⁻¹ w‖ < α₂}` into the points of norm at least
`1 - 2 * ε₁`. -/
theorem exists_push {a : V} (ha : ‖a‖ < 1) (L : V ≃L[ℝ] V) {α₁ α₂ ε₁ : ℝ} (hα₁ : 0 < α₁)
    (hα : α₁ < α₂) (hα₂ : α₂ ≤ 1 - ε₁) (hε₁ : 0 < ε₁)
    (hle : ∀ w : V, ‖L.symm w‖ ≤ α₂ → ballGauge a w ≤ 1 - ε₁) :
    ∃ R : ℝ → V → V, ContDiff ℝ ∞ (fun p : ℝ × V => R p.1 p.2) ∧ (∀ y, R 0 y = y) ∧
      (∀ u, Injective (R u)) ∧
      (∀ u y, ∃ D : V ≃L[ℝ] V, HasFDerivAt (R u) (D : V →L[ℝ] V) y) ∧
      (∀ u y, ‖L.symm (y - a)‖ ≤ α₁ → R u y = y) ∧
      (∀ u y, 1 - ε₁ / 2 * (1 - ‖a‖) < ‖y‖ → R u y = y) ∧
      ∀ y, α₂ ≤ ‖L.symm (y - a)‖ → 1 - 2 * ε₁ ≤ ‖R 1 y‖ := by
  have ha0 := norm_nonneg a
  have hα₂pos : 0 < α₂ := hα₁.trans hα
  set N' : ℝ := ‖(L.symm : V →L[ℝ] V)‖ + 1 with hN'
  have hN'pos : 0 < N' := by positivity
  set s₁ : ℝ := α₂ / (2 * N') with hs₁
  have hs₁pos : 0 < s₁ := div_pos hα₂pos (by positivity)
  have hgauge_ge : ∀ w : V, α₂ ≤ ‖L.symm w‖ → s₁ ≤ ballGauge a w := by
    intro w hw
    have h1 : ‖L.symm w‖ ≤ N' * ‖w‖ :=
      ((L.symm : V →L[ℝ] V).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (by rw [hN']; linarith) (norm_nonneg w))
    have h2 := norm_le_ballGauge_mul ha w
    have h3 := ballGauge_nonneg ha w
    have h4 : α₂ ≤ 2 * N' * ballGauge a w := by nlinarith
    rw [hs₁, div_le_iff₀ (by positivity)]
    linarith
  have hs₁le : s₁ ≤ 1 - ε₁ := by
    have h1 : s₁ ≤ α₂ := by
      rw [hs₁, div_le_iff₀ (by positivity)]
      have : 1 ≤ N' := by rw [hN']; linarith [norm_nonneg (L.symm : V →L[ℝ] V)]
      nlinarith
    linarith
  obtain ⟨κ, hκ, hκ', hκid, hκge, hκle⟩ := exists_profile hs₁pos hε₁ hs₁le
  have hshell : ∀ w : V, ‖L.symm w‖ ≤ α₂ → ballGauge a w ≤ κ (ballGauge a w) := fun w hw =>
    hκle _ (ballGauge_nonneg ha w) (hle w hw)
  have hGs : ContDiff ℝ ∞ fun p : ℝ × V => pushFactor a L α₁ α₂ κ p.1 p.2 :=
    contDiff_pushFactor ha hα₁ hα hκ
  have hc01 : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hGu : ∀ u, ContDiff ℝ ∞ (pushFactor a L α₁ α₂ κ u) := fun u =>
    hGs.comp (contDiff_const.prodMk contDiff_id)
  have hray : ∀ u, IsRayIncreasing (pushFactor a L α₁ α₂ κ (Real.smoothTransition u)) :=
    fun u => isRayIncreasing_pushFactor ha hα₁ hα hκ hκ' hshell (hc01 u)
  refine ⟨fun u y => a + rayMap (pushFactor a L α₁ α₂ κ (Real.smoothTransition u)) (y - a),
    ?_, fun y => ?_, fun u x y hxy => ?_, fun u y => ?_, fun u y hy => ?_, fun u y hy => ?_,
    fun y hy => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × V => p.2 - a := contDiff_snd.sub contDiff_const
    have h2 : ContDiff ℝ ∞ fun p : ℝ × V =>
        pushFactor a L α₁ α₂ κ (Real.smoothTransition p.1) (p.2 - a) :=
      hGs.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk h1)
    exact contDiff_const.add ((contDiff_const.add h2).smul h1)
  · change a + rayMap (pushFactor a L α₁ α₂ κ (Real.smoothTransition 0)) (y - a) = y
    rw [Real.smoothTransition.zero_of_nonpos le_rfl,
      rayMap_of_eq_zero (pushFactor_zero _ _ _ _ _ _), add_sub_cancel]
  · have h2 : x - a = y - a :=
      (hray u).injective (hGu _).continuous (add_left_cancel hxy)
    exact sub_left_injective h2
  · obtain ⟨D, hD⟩ := (hray u).exists_hasFDerivAt (hGu _).continuous (x := y - a)
      ((hGu _).differentiable (by simp)).differentiableAt
    refine ⟨D, ?_⟩
    have h1 : HasFDerivAt (fun z : V => z - a) (ContinuousLinearMap.id ℝ V) y :=
      (hasFDerivAt_id y).sub_const a
    have h2 := (hD.comp y h1).const_add a
    rwa [ContinuousLinearMap.comp_id] at h2
  · change a + rayMap (pushFactor a L α₁ α₂ κ (Real.smoothTransition u)) (y - a) = y
    rw [rayMap_of_eq_zero (pushFactor_of_le hα _ hy), add_sub_cancel]
  · have hg : 1 - ε₁ / 2 ≤ ballGauge a (y - a) := by
      by_contra hlt
      rw [not_le] at hlt
      have h1 := norm_add_le_of_le_one ha (w := y - a) (by linarith)
      rw [add_sub_cancel] at h1
      nlinarith
    change a + rayMap (pushFactor a L α₁ α₂ κ (Real.smoothTransition u)) (y - a) = y
    rw [rayMap_of_eq_zero (pushFactor_of_eq ha hα₁ hα _ (hκid _ hg)), add_sub_cancel]
  · set w : V := y - a with hw
    have hwg : s₁ ≤ ballGauge a w := hgauge_ge w hy
    have hgpos : 0 < ballGauge a w := hs₁pos.trans_le hwg
    have hκw : 1 - ε₁ ≤ κ (ballGauge a w) := hκge _ hwg
    have hRy : a + rayMap (pushFactor a L α₁ α₂ κ (Real.smoothTransition 1)) w =
        a + (κ (ballGauge a w) / ballGauge a w) • w := by
      rw [Real.smoothTransition.one_of_one_le le_rfl, rayMap, pushFactor_one_of_ge hα hy,
        add_sub_cancel]
    have hg' : ballGauge a ((κ (ballGauge a w) / ballGauge a w) • w) = κ (ballGauge a w) := by
      rw [ballGauge_smul a w (div_nonneg (by linarith) hgpos.le), div_mul_cancel₀ _ hgpos.ne']
    change 1 - 2 * ε₁ ≤ ‖a + rayMap (pushFactor a L α₁ α₂ κ (Real.smoothTransition 1)) w‖
    rw [hRy]
    have h1 := le_norm_add ha ((κ (ballGauge a w) / ballGauge a w) • w)
    rw [hg'] at h1
    rcases le_or_gt 1 (κ (ballGauge a w)) with h2 | h2
    · rw [abs_of_nonpos (by linarith)] at h1
      linarith
    · rw [abs_of_pos (by linarith)] at h1
      linarith

/-! ### The engulfing family -/

/-- **Engulfing in the unit ball.**  Let `h` be an injective local diffeomorphism of the ball of
radius `ρ > 1` into the open unit ball, and let `K` be a compact set which misses the image of
the closed unit ball.  Then there is a smooth family `Φ u` of injective local diffeomorphisms of
the space, starting at the identity, which are the identity near the unit sphere and outside it,
and on the image of a ball of radius greater than one, and such that `Φ 1` carries `K` into the
set of the points of norm greater than `1 - ε`. -/
theorem exists_family [FiniteDimensional ℝ V] {h : V → V} {ρ : ℝ} (hρ : 1 < ρ)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ h (ball 0 ρ)) (hinj : InjOn h (ball 0 ρ))
    (hsub : h '' ball 0 ρ ⊆ ball 0 1) {K : Set V} (hK : IsCompact K)
    (hKd : Disjoint K (h '' closedBall 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : ℝ → V → V, ContDiff ℝ ∞ (fun p : ℝ × V => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ u, Injective (Φ u)) ∧
      (∀ u x, ∃ D : V ≃L[ℝ] V, HasFDerivAt (Φ u) (D : V →L[ℝ] V) x) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ u x, 1 - δ < ‖x‖ → Φ u x = x) ∧
      (∃ ρ' : ℝ, 1 < ρ' ∧ ρ' < ρ ∧ ∀ u, ∀ x ∈ ball (0 : V) ρ', Φ u (h x) = h x) ∧
      ∀ x ∈ K, 1 - ε < ‖Φ 1 x‖ := by
  have hcont : ContinuousOn h (ball 0 ρ) := hloc.contMDiffOn.continuousOn
  have hρ0 : 0 < ρ := by linarith
  have h0mem : (0 : V) ∈ ball (0 : V) ρ := mem_ball_self hρ0
  have ha : ‖h 0‖ < 1 := mem_ball_zero_iff.1 (hsub (mem_image_of_mem h h0mem))
  have ha0 := norm_nonneg (h 0)
  obtain ⟨L, hL⟩ := exists_hasStrictFDerivAt (hloc ⟨0, h0mem⟩)
  -- the radii
  obtain ⟨d, hd, hdρ, hdK⟩ := exists_forall_notMem hρ hcont hK hKd
  have h23 : 1 + 4 * d < (1 + 4 * d + ρ) / 2 := by linarith
  have h3ρ : (1 + 4 * d + ρ) / 2 < ρ := by linarith
  obtain ⟨ε₀, hε₀, hε₀b⟩ := exists_forall_norm_le hcont hsub h3ρ
  have hε₀1 : ε₀ ≤ 1 := by
    have := hε₀b 0 (by rw [norm_zero]; linarith)
    linarith
  obtain ⟨ε₁, hε₁pos, hε₁ε, hε₁ε₀⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ 3 * ε₁ ≤ ε ∧ 3 * ε₁ ≤ ε₀ :=
    ⟨min ε ε₀ / 3, by have := lt_min hε hε₀; linarith, by linarith [min_le_left ε ε₀],
      by linarith [min_le_right ε ε₀]⟩
  -- the ellipsoids
  obtain ⟨μ₀, hμ₀, hμ₀b⟩ := exists_forall_ellipsoid hL (r₁ := 1 + d) (r₁' := 1 + 2 * d)
    (r₂' := 1 + 3 * d) (r₂ := 1 + 4 * d) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨M, hM1, hMb⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ w : V, ‖w‖ ≤ M * ‖L.symm w‖ := by
    refine ⟨‖(L : V →L[ℝ] V)‖ + 1, by linarith [norm_nonneg (L : V →L[ℝ] V)], fun w => ?_⟩
    have h1 := (L : V →L[ℝ] V).le_opNorm (L.symm w)
    rw [ContinuousLinearEquiv.coe_coe, L.apply_symm_apply] at h1
    nlinarith [norm_nonneg (L.symm w)]
  have hMpos : 0 < M := by linarith
  have hr₂'pos : (0 : ℝ) < 1 + 3 * d := by linarith
  have hquot : 0 < (1 - ε₁) * (1 - ‖h 0‖) / (M * (1 + 3 * d)) :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hMpos hr₂'pos)
  obtain ⟨μ, hμpos, hμle, hμ1, hμM⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ μ₀ ∧ μ < 1 ∧
      M * (μ * (1 + 3 * d)) ≤ (1 - ε₁) * (1 - ‖h 0‖) := by
    refine ⟨min μ₀ (min (1 / 2) ((1 - ε₁) * (1 - ‖h 0‖) / (M * (1 + 3 * d)))),
      lt_min hμ₀ (lt_min (by norm_num) hquot), min_le_left _ _, ?_, ?_⟩
    · have : min μ₀ (min (1 / 2) ((1 - ε₁) * (1 - ‖h 0‖) / (M * (1 + 3 * d)))) ≤ 1 / 2 :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith
    · have h1 : min μ₀ (min (1 / 2) ((1 - ε₁) * (1 - ‖h 0‖) / (M * (1 + 3 * d)))) ≤
          (1 - ε₁) * (1 - ‖h 0‖) / (M * (1 + 3 * d)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (mul_pos hMpos hr₂'pos)] at h1
      linarith
  obtain ⟨hell₁, hell₂⟩ := hμ₀b μ hμpos hμle
  have hα₁pos : 0 < μ * (1 + 2 * d) := mul_pos hμpos (by linarith)
  have hα : μ * (1 + 2 * d) < μ * (1 + 3 * d) := mul_lt_mul_of_pos_left (by linarith) hμpos
  have hMα : M * (μ * (1 + 3 * d)) ≤ 1 - ε₁ := by nlinarith
  have hα₂ : μ * (1 + 3 * d) ≤ 1 - ε₁ := by nlinarith
  have hgauge_le : ∀ w : V, ‖L.symm w‖ ≤ μ * (1 + 3 * d) → ballGauge (h 0) w ≤ 1 - ε₁ := by
    intro w hw
    have h2 : ‖w‖ ≤ M * (μ * (1 + 3 * d)) :=
      (hMb w).trans (mul_le_mul_of_nonneg_left hw hMpos.le)
    have h3 := ballGauge_mul_le_norm ha w
    have h4 : (1 - ‖h 0‖) * ballGauge (h 0) w ≤ (1 - ‖h 0‖) * (1 - ε₁) := by linarith
    exact le_of_mul_le_mul_left h4 (by linarith)
  -- the two factors
  obtain ⟨R, hRs, hR0, hRinj, hRd, hRin, hRout, hRpush⟩ :=
    exists_push ha L hα₁pos hα hα₂ hε₁pos hgauge_le
  obtain ⟨S, S', hSs, hS's, hS'S, hSS', hSfix, hS'fix, hSμ, hS'μ⟩ :=
    exists_chartSqueeze hloc hinj hμpos hμ1 (by linarith : (0 : ℝ) < 1 + 4 * d) h23 h3ρ hε₀b
  refine ⟨fun u y => S' (R u (S y)), ?_, fun x => ?_, fun u x y hxy => ?_, fun u x => ?_,
    ?_, ?_, fun x hxK => ?_⟩
  · exact hS's.comp (hRs.comp (contDiff_fst.prodMk (hSs.comp contDiff_snd)))
  · change S' (R 0 (S x)) = x
    rw [hR0, hS'S]
  · have h1 : R u (S x) = R u (S y) := by
      have := congrArg S hxy
      simpa only [hSS'] using this
    have h3 : S x = S y := hRinj u h1
    have := congrArg S' h3
    simpa only [hS'S] using this
  · obtain ⟨D₁, hD₁⟩ := exists_hasFDerivAt_of_inverse (hSs.differentiable (by simp))
      (hS's.differentiable (by simp)) hS'S hSS' x
    obtain ⟨D₃, hD₃⟩ := exists_hasFDerivAt_of_inverse (hS's.differentiable (by simp))
      (hSs.differentiable (by simp)) hSS' hS'S (R u (S x))
    obtain ⟨D₂, hD₂⟩ := hRd u (S x)
    exact ⟨(D₁.trans D₂).trans D₃, (hD₃.comp x (hD₂.comp x hD₁)).congr_fderiv rfl⟩
  · have hpos : 0 < ε₁ / 2 * (1 - ‖h 0‖) := mul_pos (by linarith) (by linarith)
    refine ⟨min ε₀ (ε₁ / 2 * (1 - ‖h 0‖)), lt_min hε₀ hpos, fun u x hx => ?_⟩
    have hx0 : 1 - ε₀ < ‖x‖ := by linarith [min_le_left ε₀ (ε₁ / 2 * (1 - ‖h 0‖))]
    have hx1 : 1 - ε₁ / 2 * (1 - ‖h 0‖) < ‖x‖ := by
      linarith [min_le_right ε₀ (ε₁ / 2 * (1 - ‖h 0‖))]
    change S' (R u (S x)) = x
    rw [hSfix x hx0, hRout u x hx1, hS'fix x hx0]
  · refine ⟨1 + d, by linarith, by linarith, fun u x hx => ?_⟩
    rw [mem_ball_zero_iff] at hx
    have hμx : ‖μ • x‖ = μ * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμpos]
    have h1 : ‖L.symm (h (μ • x) - h 0)‖ < μ * (1 + 2 * d) :=
      hell₁ (μ • x) (by rw [hμx]; exact mul_lt_mul_of_pos_left hx hμpos)
    change S' (R u (S (h x))) = h x
    rw [hSμ x (by linarith), hRin u _ h1.le, hS'μ (μ • x) (by
      rw [hμx]
      exact mul_le_mul_of_nonneg_left (by linarith) hμpos.le),
      smul_smul, inv_mul_cancel₀ hμpos.ne', one_smul]
  · have hyα : μ * (1 + 3 * d) ≤ ‖L.symm (S x - h 0)‖ := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨z, hz, hzy⟩ := hell₂ (S x) hlt
      rw [mem_ball_zero_iff] at hz
      have hx' : x = h (μ⁻¹ • z) := by
        rw [← hS'S x, ← hzy, hS'μ z hz.le]
      have hnorm : ‖μ⁻¹ • z‖ < 1 + 4 * d := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hμpos, inv_mul_lt_iff₀ hμpos]
        exact hz
      exact hdK _ hnorm (hx' ▸ hxK)
    have hnorm := hRpush (S x) hyα
    change 1 - ε < ‖S' (R 1 (S x))‖
    rw [hS'fix _ (by linarith)]
    linarith

end BallEngulf
