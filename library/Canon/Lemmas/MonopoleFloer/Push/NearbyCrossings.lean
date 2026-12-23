/-
Linearised equations along trajectories over a hill near a constant path.
-/
import Canon.Lemmas.MonopoleFloer.Push.HillRate
import Canon.Lemmas.MonopoleFloer.Push.NearbyRadii
import Canon.Lemmas.MonopoleFloer.Push.NormalTerms
import Canon.Lemmas.MonopoleFloer.Push.PathProducts
import Canon.Lemmas.MonopoleFloer.Push.TermLimits
import Canon.Lemmas.MonopoleFloer.Push.TurnedPaths

/-!
# Crossings of a hill near a constant path

Let `x₀` represent an unstable class, where the radius is zero. For a small hill, its first lift is
outside the top of the hill, and its second lift on the inner slope.
`FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_norm_le_of_const` treats trajectories from the
first lift to the second one which are near `x₀` up to gauge transformations.

The linearised equations along them differ from the one at `x₀` by functions times the normal
direction, and the coefficient in this direction grows from negative numbers to positive ones. Hence
the equations are bounded below up to one number, a mean over time of the component in this
direction. For the velocity of the trajectory, this number is negative: the radius decreases where
the weight of the mean is positive.
-/

open scoped Manifold ContDiff BoundedContinuousFunction Quaternion Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory MonopoleFloer UniformSpace

noncomputable section

private theorem integrable_sq_of_hasCompactSupport {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) : Integrable fun t => χ t ^ 2 := by
  simp only [sq]
  exact (hχ.mul hχ).integrable_of_hasCompactSupport hχc.mul_right

/-- Smooth functions with support near zero. -/
private theorem exists_bump {r : ℝ} (hr : 0 < r) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    HasCompactSupport χ ∧ (∀ t, 0 ≤ χ t) ∧ 0 < χ 0 ∧ ∀ t, χ t ≠ 0 → |t| ≤ r := by
  let χ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, half_lt_self hr⟩
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, fun _ => χ.nonneg, ?_, fun t ht => ?_⟩
  · rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)]
    exact one_pos
  · have h1 : t ∈ Function.support χ := ht
    rw [χ.support_eq, mem_ball_zero_iff] at h1
    exact h1.le

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

variable {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ}

private theorem rate_neg_of_mem {a : D.BlownUpClass} (ha : a ∈ unstableClasses _ _ _)
    {c₀ : BlownUp D.Slice} (hc₀ : a.IsRepresentedBy _ _ _ c₀) :
    rate D.isLocalFrameOn D.field D.perturbation c₀ < 0 := by
  obtain ⟨c₁, hc₁, -, h1⟩ := ha
  rwa [(hc₀.rate_eq D.contMDiff_field D.field_ne_zero D.isTame hc₁).2] at h1

/-- The rates of unstable classes which have lifts outside the top of the hill. -/
private theorem neg_rate_mem_Ioo {C K : ℝ} (hk' : IsHillProfile k C K) (hk : D.IsHillFor 0 k)
    {P : D.Push p σ k} {x : ∀ n, (P.datum n).BlownUpClass} {a : D.BlownUpClass}
    {c₀ : BlownUp D.Slice} (h0 : c₀.radius = 0) (ha : a ∈ unstableClasses _ _ _)
    (hc₀ : a.IsRepresentedBy _ _ _ c₀) (hx : P.IsFirstLift x a) :
    -rate D.isLocalFrameOn D.field D.perturbation c₀ ∈ Ioo 0 K := by
  have h1 := rate_neg_of_mem ha hc₀
  have hr {c : BlownUp D.Slice} (h : a.IsRepresentedBy _ _ _ c) :=
    (hc₀.rate_eq D.contMDiff_field D.field_ne_zero D.isTame h).2
  have h2 : a ∉ stableClasses _ _ _ := fun ⟨c, hc, _, h⟩ => h.not_gt (hr hc ▸ h1)
  rw [Push.IsFirstLift, if_neg h2] at hx
  obtain ⟨c, c', hc', hc, hx⟩ := hx
  have h3 := ge_of_tendsto (hc.tendsto_rate D.contMDiff_field D.field_ne_zero D.isTame
    (hx.mono fun n hn => hn.1.1.1) hc'.1.1) (b := -K) (hx.mono fun n hn => ?_)
  · rw [hr hc'] at h3
    refine ⟨neg_pos.2 h1, (neg_le.1 h3).lt_of_ne fun h4 =>
      hk.rate_ne c₀ hc₀.1 h0 (1 / 2) (by simp) ?_⟩
    rw [hk'.apply_half, ← h4, neg_neg]
  · have h4 := (P.isCriticalPoint_iff n _).1 hn.1.1
    have h5 : rate D.isLocalFrameOn D.field (P.hill n) (c n) * (c n).radius = 0 :=
      congrArg (fun v => v.2.1) h4.2
    have h6 : (c n).radius ≠ 0 := fun h => by
      have := hn.2
      rw [h] at this
      norm_num at this
    have h7 := (mul_eq_zero.1 h5).resolve_right h6
    rw [P.isPush.eq_add, (blownGradient_add_radialTerm D.contMDiff_field D.field_ne_zero D.isTame
      (κ := fun x => k (x / P.radius n ^ 2)) (hk'.contDiff.comp (contDiff_id.div_const _)) h4.1).1]
      at h7
    linarith [hk'.apply_le ((c n).radius ^ 2 / P.radius n ^ 2)]

/-- Functions which are constant far out are bounded. -/
private theorem exists_abs_le {f : ℝ → ℝ} (hf : Continuous f) {b b' : ℝ}
    (h₀ : ∀ᶠ t in atBot, f t = b) (h₁ : ∀ᶠ t in atTop, f t = b') :
    ∃ M T, (∀ t, |f t| ≤ M) ∧ (∀ t, t ≤ -T → f t = b) ∧ ∀ t, T ≤ t → f t = b' := by
  obtain ⟨r, hr⟩ := eventually_atBot.1 h₀
  obtain ⟨R, hR⟩ := eventually_atTop.1 h₁
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := r) (b := R)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C (max |b| |b'|), max (-r) R, fun t => ?_, fun t ht => hr t ?_, fun t ht => hR t ?_⟩
  · rcases le_total t r with h | h
    · rw [hr t h]
      exact (le_max_left _ _).trans (le_max_right _ _)
    rcases le_total R t with h' | h'
    · rw [hR t h']
      exact (le_max_right _ _).trans (le_max_right _ _)
    · exact (hC t ⟨h, h'⟩).trans (le_max_left _ _)
  · linarith [le_max_left (-r) R]
  · exact (le_max_right _ _).trans ht

/-- Means of multiples of a vector. -/
private theorem mean_sub_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (p N c : E) (f m z : ℝ) :
    (1 - z) • (p + f • N) + z • c - (p + ((1 - z) * f + z * m) • N) = z • (c - p - m • N) := by
  module

private theorem mean_one {E : Type*} [AddCommGroup E] [Module ℝ E] (c c' : E) :
    (1 - 1 : ℝ) • c + (1 : ℝ) • c' = c' := by
  simp

private theorem norm_eq_abs (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  simp [Pi.norm_def]

/-- The equation at a point is bounded below. -/
private theorem exists_norm_le_line_point
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (x : D.Point) :
    ∃ K, 0 ≤ K ∧ ∀ v, ‖v‖ ≤ K * ‖D.line (.const ℝ (D.pointTerm x.1)) v‖ := by
  obtain ⟨L, hL⟩ := isInvertible_line_point hD (.inl x)
  refine ⟨‖(L.symm : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] D.spinc.pairs.jets)‖,
    norm_nonneg _, fun v => ?_⟩
  have h1 := L.symm.toContinuousLinearMap.le_opNorm (L v)
  have h2 : L v = D.line (.const ℝ (D.pointTerm x.1)) v := congrArg (· v) hL
  rwa [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply, h2] at h1

/-- **Equations whose coefficient in the normal direction becomes positive** are bounded below up
to one number. -/
private theorem exists_norm_le_of_normal_rate
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (x : D.Point)
    (h0 : x.1.radius = 0) (hr : rate D.isLocalFrameOn D.field D.perturbation x.1 < 0)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ t, 0 ≤ χ t)
    (hχ1 : χ ≠ 0) {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : ∀ᶠ t in atBot, f t = 0)
    (hf₁ : ∀ᶠ t in atTop, f t = 1 - rate D.isLocalFrameOn D.field D.perturbation x.1)
    {c₀ : ℝ →ᵇ D.ZeroTerm} (hc₀ : ∀ t, c₀ t = D.pointTerm x.1 + f t • D.normalTerm x.1)
    {ε : ℝ} (hε : 0 < ε) (M T : ℝ) :
    ∃ κ > 0, ∃ K, ∀ {m : ℝ → ℝ} {c' : ℝ →ᵇ D.ZeroTerm}, Continuous m → (∀ t, |m t| ≤ M) →
      (∀ t, T ≤ t → ε ≤ rate D.isLocalFrameOn D.field D.perturbation x.1 + m t) →
      (∀ t, t ≤ -T → rate D.isLocalFrameOn D.field D.perturbation x.1 + m t ≤ -ε) →
      (∀ t, ‖c' t - D.pointTerm x.1 - m t • D.normalTerm x.1‖ ≤ κ) → ∀ z ∈ Icc (0 : ℝ) 1, ∀ v,
        ‖v‖ ≤ K * (‖D.line ((1 - z) • c₀ + z • c') v‖ + |⟪D.pathLp fun t =>
          (0, (0, fun y => χ t • x.1.spinor y)), D.spinc.pairs.jetValue v⟫|) := by
  set ρ := rate D.isLocalFrameOn D.field D.perturbation x.1
  obtain ⟨M', T', hM, hT₀, hT₁⟩ := exists_abs_le hf hf₀ hf₁
  obtain ⟨K₀, hK₀, h3⟩ := exists_norm_le_line_point hD x
  obtain ⟨K₁, h1⟩ := exists_norm_line_sub_le_add x h0 hχ hχc hχ0 hχ1
    (lt_min hε (lt_min one_pos (neg_pos.2 hr))) (max M M') (max T T')
  obtain ⟨κ, hκ, K, h2⟩ := exists_norm_le_of_normal (b₀ := .const ℝ (D.pointTerm x.1))
    (N := .const ℝ (D.normalTerm x.1)) (c₀ := .const ℝ (D.pointTerm x.1)) (f := 0)
    (M := max M M') (fun t => by simpa using .inr ((abs_nonneg _).trans (hM 0)))
    (fun t => by simp) (g := fun v => |⟪D.pathLp fun t =>
      (0, (0, fun y => χ t • x.1.spinor y)), D.spinc.pairs.jetValue v⟫|) (fun v => abs_nonneg _)
    (fun v => (h3 v).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hK₀))
    K₁
  refine ⟨κ, hκ, K, fun {m c'} hm hmM hm₁ hm₀ hc' z hz v => ?_⟩
  let m' (t : ℝ) : ℝ := (1 - z) * f t + z * m t
  have hz1 : 0 ≤ 1 - z := sub_nonneg.2 hz.2
  have hm' (t : ℝ) : |m' t| ≤ max M M' := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hz1, abs_of_nonneg hz.1]
    calc (1 - z) * |f t| + z * |m t| ≤ (1 - z) * max M M' + z * max M M' :=
          add_le_add (mul_le_mul_of_nonneg_left ((hM t).trans (le_max_right _ _)) hz1)
            (mul_le_mul_of_nonneg_left ((hmM t).trans (le_max_left _ _)) hz.1)
      _ = max M M' := by ring
  have hmc : Continuous m' := by fun_prop
  let b : ℝ →ᵇ D.ZeroTerm := .ofNormedAddCommGroup
    (fun t => D.pointTerm x.1 + m' t • D.normalTerm x.1) (by fun_prop)
      (‖D.pointTerm x.1‖ + max M M' * ‖D.normalTerm x.1‖) fun t => by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hm' t) (norm_nonneg _)
  refine h2 (m := m') (b := b) hm' (fun _ => rfl) (fun t => ?_) v
    (h1 (m := m') (c' := b) hmc hm' (fun t ht => ?_) (fun t ht => ?_) (fun _ => rfl) v)
  · have h4 : ((1 - z) • c₀ + z • c') t - b t =
        z • (c' t - D.pointTerm x.1 - m t • D.normalTerm x.1) :=
      (congrArg (fun y => (1 - z) • y + z • c' t - b t) (hc₀ t)).trans (mean_sub_eq _ _ _ _ _ _)
    rw [h4, norm_smul, Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz.2).trans (hc' t)
  · have h3 := hm₁ t ((le_max_left _ _).trans ht)
    have h4 := hT₁ t ((le_max_right _ _).trans ht)
    have h5 := min_le_left ε (min 1 (-ρ))
    have h6 := (min_le_right ε (min 1 (-ρ))).trans (min_le_left _ _)
    show _ ≤ ρ + ((1 - z) * f t + z * m t)
    rw [h4]
    nlinarith [hz.1]
  · have h3 := hm₀ t (by linarith [le_max_left T T'])
    have h4 := hT₀ t (by linarith [le_max_right T T'])
    have h5 := min_le_left ε (min 1 (-ρ))
    have h6 := (min_le_right ε (min 1 (-ρ))).trans (min_le_right _ _)
    show ρ + ((1 - z) * f t + z * m t) ≤ _
    rw [h4]
    nlinarith [hz.1]

/-- The distance of two spinors over the cylinder. -/
private theorem norm_pathLp_sub_le {φ : D.Slice → ℍ[ℝ]} {ψ : ℝ → D.Slice → ℍ[ℝ]} {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hφ : (fun t => (0, (0, fun y => χ t • φ y))) ∈ decayingPaths D.Slice)
    (hψ : (fun t => (0, (0, fun y => χ t • ψ t y))) ∈ decayingPaths D.Slice) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ t, ∫ y, ‖φ y - ψ t y‖ ^ 2 ∂frameVolume D.frame ≤ κ ^ 2) :
    ‖(D.pathLp fun t => (0, (0, fun y => χ t • φ y))) -
      D.pathLp fun t => (0, (0, fun y => χ t • ψ t y))‖ ≤ κ * √(∫ t, χ t ^ 2) := by
  have h1 : (fun t => (0, (0, fun y => χ t • φ y))) - (fun t => (0, (0, fun y => χ t • ψ t y))) =
      (fun t => (0, (0, fun y => χ t • (φ y - ψ t y))) : ExtendedPath D.Slice) :=
    funext fun t => Prod.ext (sub_zero _) (Prod.ext (sub_zero _)
      (funext fun y => (smul_sub _ _ _).symm))
  have h2 := sub_mem hφ hψ
  rw [h1] at h2
  have h3 := inner_pathLp h2 h2 fun _ => rfl
  rw [real_inner_self_eq_norm_sq] at h3
  have h4 (t : ℝ) : fieldInner D.frame (0, fun y => χ t • (φ y - ψ t y))
      (0, fun y => χ t • (φ y - ψ t y)) =
        χ t ^ 2 * ∫ y, ‖φ y - ψ t y‖ ^ 2 ∂frameVolume D.frame := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [mul_pow, norm_smul]
  simp only [h4] at h3
  rw [← pathLp_sub hφ hψ, h1]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h3.trans_le ?_)
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun t => sq_nonneg _), ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => ?_)
    ((integrable_sq_of_hasCompactSupport hχ hχc).const_mul _) (ae_of_all _ fun t => ?_)
  · exact mul_nonneg (sq_nonneg _) (integral_nonneg fun y => sq_nonneg _)
  · exact (mul_le_mul_of_nonneg_left (h t) (sq_nonneg _)).trans_eq (mul_comm _ _)

/-- **The velocity in the direction normal to the boundary**, for a path near a point up to gauge
transformations: it is the change of the radius. -/
private theorem abs_inner_velocity_sub_le {γ : ℝ → BlownUp D.Slice}
    (hγ : IsSmoothTangentPath (coordinates γ)) (hc : ∀ t, IsConfiguration D.frame (γ t))
    (hv : velocity γ ∈ decayingPaths D.Slice) (η : D.Phase) {c₀ : BlownUp D.Slice}
    (hc₀ : IsConfiguration D.frame c₀) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {κ : ℝ}
    (hκ : ∀ t, MonopoleFloer.IsNear D.frame 0 κ c₀ (turnPhase (η.toFun t) (γ t))) :
    |⟪D.pathLp fun t => (0, (0, fun y => χ t • c₀.spinor y)),
        turnLp η.gauge (D.pathLp (velocity γ))⟫ - ∫ t, χ t * deriv (fun t => (γ t).radius) t| ≤
      κ * √(∫ t, χ t ^ 2) * ‖turnLp η.gauge (D.pathLp (velocity γ))‖ := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have hg (t : ℝ) : (fun y => Complex.exp (η.toFun t y * Complex.I)) ∈ gaugeGroup D.Slice := by
    simpa only [one_mul] using exp_mem_gaugeGroup (η.contMDiff_slice t) 1
  have h0 (t : ℝ) (φ : D.Slice → ℍ[ℝ]) : (χ t • ((0, (0, φ)) : Extended D.Slice)) =
      (0, (0, fun y => χ t • φ y)) := Prod.ext (smul_zero _) (Prod.ext (smul_zero _) rfl)
  -- the spinors of both paths
  have hu := smul_mem_decayingPaths hχ hχc (v := fun _ => (0, (0, c₀.spinor))) contMDiff_const
    ⟨contMDiff_const, hc₀.1.2.comp contMDiff_snd⟩
  have hw := smul_mem_decayingPaths hχ hχc (v := fun t => (0, (0, (γ t).spinor))) contMDiff_const
    ⟨contMDiff_const, hγ.1.2⟩
  simp only [h0] at hu hw
  have hw' := η.turnedPath_mem_decayingPaths hw
  have h1 := inner_pathLp hw' (η.turnedPath_mem_decayingPaths hv) fun _ => rfl
  rw [← η.turnLp_pathLp hv] at h1
  have h2 (t : ℝ) : ∫ y, ⟪(γ t).spinor y, (velocity γ t).2.2 y⟫ ∂frameVolume D.frame =
      deriv (fun t => (γ t).radius) t :=
    congrArg (fun v : Tangent D.Slice => v.2.1) (toTangent_of_isTangent D.isLocalFrameOn (hc t)
      (isTangent_tangentTimeDeriv D.isLocalFrameOn hγ hc t))
  have h3 := h1.trans (integral_congr_ae (ae_of_all _ fun t =>
    (fieldInner_turnField D.field_ne_zero (hg t) _ _).trans (show _ = χ t *
      deriv (fun t => (γ t).radius) t by
        simp [fieldInner, real_inner_smul_left, integral_const_mul, h2])))
  -- they are near each other
  have h4 : (fun t => (0, turnField D.isLocalFrameOn D.field
      (fun y => Complex.exp (η.toFun t y * Complex.I)) (0, fun y => χ t • (γ t).spinor y))) =
      fun t => ((0, (0, fun y => χ t • (turnPhase (η.toFun t) (γ t)).spinor y)) :
        Extended D.Slice) := funext fun t => Prod.ext rfl (Prod.ext rfl
          (funext fun y => SeibergWitten.spinorSMul_smul _ _ _ _))
  simp only [h4] at h3 hw'
  rw [← h3, ← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_pathLp_sub_le
    hχ.continuous hχc hu hw' ((Real.sqrt_nonneg _).trans (hκ 0).1.le) fun t => ?_) (norm_nonneg _))
  have h5 := ((hc t).gauge hn (hg t) D.field_ne_zero).1
  have h6 : fieldNorm D.frame 0 (0, (turnPhase (η.toFun t) (γ t)).spinor - c₀.spinor) ^ 2 ≤ κ ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) ((fieldNorm_snd_le D.isLocalFrameOn
      (x := ((turnPhase (η.toFun t) (γ t)).form - c₀.form,
        (turnPhase (η.toFun t) (γ t)).spinor - c₀.spinor))
      ⟨h5.1.sub hc₀.1.1, h5.2.sub hc₀.1.2⟩).trans (hκ t).1.le) 2
  rw [fieldNorm_zero_sq] at h6
  refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans_le h6
  simp [norm_sub_rev (c₀.spinor y)]

variable (hk : D.IsHillFor 0 k) {P : D.Push p σ k} {a : D.BlownUpClass}
  {x y : ∀ n, (P.datum n).BlownUpClass} {γ' : ℕ → ℝ → BlownUp D.Slice}
  (hγ' : ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n)) {η : ℕ → D.Phase} {x₀ : D.Point}
  (hη : ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
    fieldNorm D.frame m (fun y _ => deriv (fun s => (η n).toFun s y) t, 0) < r ∧
    MonopoleFloer.IsNear D.frame m r x₀.1 (turnPhase ((η n).toFun t) (γ' n t)))

include hk hγ' hη

/-- The radii of trajectories over the hill. -/
private theorem exists_eventually_hillRate (h₀ : x₀.1.radius = 0) (ha : a ∈ unstableClasses _ _ _)
    (hx₀ : a.IsRepresentedBy _ _ _ x₀.1) (hx : P.IsFirstLift x a)
    (h1 : ∀ᶠ n in atTop, (γ' n 0).radius ^ 2 / P.radius n ^ 2 = 1 / 2) :
    ∃ ε > 0, ∃ T > 0, (∀ᶠ n in atTop,
      (∀ t, T ≤ t → ε ≤ rate D.isLocalFrameOn D.field D.perturbation x₀.1 +
        hillRate k ((γ' n t).radius ^ 2 / P.radius n ^ 2)) ∧
      ∀ t, t ≤ -T → rate D.isLocalFrameOn D.field D.perturbation x₀.1 +
        hillRate k ((γ' n t).radius ^ 2 / P.radius n ^ 2) ≤ -ε) ∧
      ∀ᶠ n in atTop, ∀ t, |t| ≤ T⁻¹ → deriv (fun t => (γ' n t).radius) t < 0 := by
  obtain ⟨C, K, hC, -, hk'⟩ := hk.exists_isHillProfile
  obtain ⟨η₀, hη₀, ε, hε, T, hT, key⟩ :=
    exists_forall_hillRate hk' (neg_rate_mem_Ioo hk' hk h₀ ha hx₀ hx) hC
  have hr : ∀ᶠ n in atTop, ∀ t, 0 < (γ' n t).radius := by
    filter_upwards [h1, hγ'] with n h2 h3
    refine h3.radius_pos D.contMDiff_field D.field_ne_zero (P.isTame n) (t₀ := 0)
      ((h3.2.1 0).2.1.lt_of_ne' fun h => ?_)
    rw [h] at h2
    norm_num at h2
  refine ⟨ε, hε, T, hT, eventually_and.1 ?_⟩
  filter_upwards [Push.eventually_isRadiusOn hk P hx₀.isTrajectory_const hγ' hη hr hη₀, h1]
    with n ⟨Λ, hΛ, hrad, h2⟩ h3
  obtain ⟨h4, h5, h6⟩ := key _ (P.isPush.pos n) hΛ hrad h3 fun t => (h2 t).1
  exact ⟨⟨fun t ht => by linarith [h4 t ht], fun t ht => by linarith [h5 t ht]⟩, h6⟩

omit hk in
/-- The velocities of paths over the hill point to the boundary. -/
private theorem eventually_inner_velocity_neg {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : 0 < χ 0)
    (hr : ∀ᶠ n in atTop, ∀ t, χ t ≠ 0 → deriv (fun t => (γ' n t).radius) t < 0) (K : ℝ)
    {ℓ : D.spinc.pairs.jets →L[ℝ] Fin 1 → ℝ} (hℓ : ∀ v i, ℓ v i =
      ⟪D.pathLp fun t => (0, (0, fun y => χ t • x₀.1.spinor y)), D.spinc.pairs.jetValue v⟫) :
    ∀ᶠ n in atTop, ∀ v, D.spinc.pairs.jetValue v = turnLp (η n).gauge
      (D.pathLp (velocity (γ' n))) → ‖v‖ ≤ K * ‖ℓ v‖ → ℓ v 0 < 0 := by
  set J : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume :=
    D.spinc.pairs.jetValue
  set B := √(∫ t, χ t ^ 2) * ‖J‖ * |K|
  have hB : 0 ≤ B := by positivity
  filter_upwards [hr, hγ', hη 0 (2 * (B + 1))⁻¹ (by positivity)] with n h1 h2 h3 v hv hK
  obtain ⟨d, hd, hd'⟩ := h2.2.2.2.1
  obtain ⟨e, he, he'⟩ := h2.2.2.2.2
  have h4 := abs_inner_velocity_sub_le h2.1 h2.2.1 (velocity_mem_decayingPaths D.contMDiff_field
    D.field_ne_zero (P.isTame n) h2 ((P.isAdmissiblePerturbation n).1 _ hd.1)
      ((P.isAdmissiblePerturbation n).1 _ he.1) hd' he') (η n) x₀.2.1 hχ hχc fun t => (h3 t).2
  rw [← hv] at h4
  rw [norm_eq_abs, hℓ] at hK
  rw [hℓ]
  set s := ⟪D.pathLp fun t => (0, (0, fun y => χ t • x₀.1.spinor y)), J v⟫
  have h5 : 0 < ∫ t, χ t * -deriv (fun t => (γ' n t).radius) t := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
      (hχ.continuous.mul (h2.1.2.continuous_deriv (by simp)).neg) hχc.mul_right (fun t => ?_)
        (mul_pos hχ1 (neg_pos.2 (h1 0 hχ1.ne'))).ne'
    by_cases ht : χ t = 0
    · simp [ht]
    · exact mul_nonneg (hχ0 t) (neg_pos.2 (h1 t ht)).le
  simp only [mul_neg, integral_neg, neg_pos] at h5
  have h6 : ‖J v‖ ≤ ‖J‖ * (|K| * |s|) := (J.le_opNorm v).trans (mul_le_mul_of_nonneg_left
    (hK.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _))) (norm_nonneg _))
  have h7 : |s - ∫ t, χ t * deriv (fun t => (γ' n t).radius) t| ≤ |s| / 2 := by
    refine h4.trans ((mul_le_mul_of_nonneg_left h6 (by positivity)).trans ?_)
    rw [show (2 * (B + 1))⁻¹ * √(∫ t, χ t ^ 2) * (‖J‖ * (|K| * |s|)) = B / (2 * (B + 1)) * |s| by
      simp only [B]
      ring, div_eq_inv_mul |s|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg s)
    rw [div_le_iff₀ (by positivity)]
    linarith
  by_contra! h8
  rw [abs_of_nonneg h8] at h7
  linarith [(abs_le.1 h7).2]

omit hη in
/-- The equations along trajectories over the hill are bounded below up to one number. -/
private theorem exists_eventually_norm_le
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (h₀ : x₀.1.radius = 0) (hr : rate D.isLocalFrameOn D.field D.perturbation x₀.1 < 0)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ t, 0 ≤ χ t)
    (hχ1 : χ ≠ 0) {ε : ℝ} (hε : 0 < ε) {T : ℝ} (hT : ∀ᶠ n in atTop,
      (∀ t, T ≤ t → ε ≤ rate D.isLocalFrameOn D.field D.perturbation x₀.1 +
        hillRate k ((γ' n t).radius ^ 2 / P.radius n ^ 2)) ∧
      ∀ t, t ≤ -T → rate D.isLocalFrameOn D.field D.perturbation x₀.1 +
        hillRate k ((γ' n t).radius ^ 2 / P.radius n ^ 2) ≤ -ε)
    {c' : ℕ → ℝ →ᵇ D.ZeroTerm} (hc' : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, ‖c' n t - D.pointTerm x₀.1 -
      hillRate k ((γ' n t).radius ^ 2 / P.radius n ^ 2) • D.normalTerm x₀.1‖ ≤ ε)
    {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : ∀ᶠ t in atBot, f t = 0)
    (hf₁ : ∀ᶠ t in atTop, f t = 1 - rate D.isLocalFrameOn D.field D.perturbation x₀.1)
    {c₀ : ℝ →ᵇ D.ZeroTerm} (hc₀ : ∀ t, c₀ t = D.pointTerm x₀.1 + f t • D.normalTerm x₀.1)
    {ℓ : D.spinc.pairs.jets →L[ℝ] Fin 1 → ℝ} (hℓ : ∀ v i, ℓ v i =
      ⟪D.pathLp fun t => (0, (0, fun y => χ t • x₀.1.spinor y)), D.spinc.pairs.jetValue v⟫) :
    ∃ K, ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v,
      ‖v‖ ≤ K * (‖D.line ((1 - z) • c₀ + z • c' n) v‖ + ‖ℓ v‖) := by
  obtain ⟨C, K, -, -, hk'⟩ := hk.exists_isHillProfile
  obtain ⟨M, hM⟩ := exists_norm_hillRate_le hk'
  obtain ⟨κ, hκ, K₁, key⟩ := exists_norm_le_of_normal_rate hD x₀ h₀ hr hχ hχc hχ0 hχ1 hf hf₀ hf₁
    hc₀ hε M T
  refine ⟨K₁, ?_⟩
  filter_upwards [hT, hc' κ hκ, hγ'] with n h4 h5 h6 z hz v
  rw [norm_eq_abs (ℓ v), hℓ]
  exact key (m := fun t => hillRate k ((γ' n t).radius ^ 2 / P.radius n ^ 2))
    ((continuous_hillRate hk'.contDiff).comp ((h6.1.2.continuous.pow 2).div_const _))
    (fun t => hM _ (by positivity)) h4.1 h4.2 h5 z hz v

omit hη in
/-- **Trajectories over the hill**, from the first lift of an unstable class to the second one: the
equations along them are bounded below, and their velocities point to the boundary. -/
theorem Push.exists_norm_le_of_const
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    {γ : ℝ → BlownUp D.Slice} (hη : ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
      fieldNorm D.frame m (fun y _ => deriv (fun s => (η n).toFun s y) t, 0) < r ∧
      MonopoleFloer.IsNear D.frame m r (γ t) (turnPhase ((η n).toFun t) (γ' n t)))
    {c : ℝ →ᵇ D.ZeroTerm} (hc : ∀ t, D.IsPointTerm (γ t) (c t)) {c' : ℕ → ℝ →ᵇ D.ZeroTerm}
    (hc' : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, ‖c' n t - c t -
      hillRate k ((γ' n t).radius ^ 2 / P.radius n ^ 2) • D.normalTerm (γ t)‖ ≤ ε)
    (h₀ : x₀.1.radius = 0) (ha : a ∈ unstableClasses _ _ _) (hx₀ : a.IsRepresentedBy _ _ _ x₀.1)
    (hx : P.IsFirstLift x a) (hγ : ∀ t, γ t = x₀.1)
    (h1 : ∀ᶠ n in atTop, (γ' n 0).radius ^ 2 / P.radius n ^ 2 = 1 / 2)
    {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : ∀ᶠ t in atBot, f t = 0)
    (hf₁ : ∀ᶠ t in atTop, f t = 1 - rate D.isLocalFrameOn D.field D.perturbation x₀.1)
    {c₀ : ℝ →ᵇ D.ZeroTerm} (hc₀ : ∀ t, c₀ t = D.pointTerm x₀.1 + f t • D.normalTerm x₀.1) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ t, 0 ≤ χ t) ∧ χ ≠ 0 ∧
      ∀ {ℓ : D.spinc.pairs.jets →L[ℝ] Fin 1 → ℝ},
        (∀ v i, ℓ v i = ⟪D.pathLp fun t => (0, (0, fun y => χ t • x₀.1.spinor y)),
          D.spinc.pairs.jetValue v⟫) →
        (∃ K, ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v,
          ‖v‖ ≤ K * (‖D.line ((1 - z) • c₀ + z • c' n) v‖ + ‖ℓ v‖)) ∧
        ∀ᶠ n in atTop, ∀ v, D.line (c' n) v = 0 →
          D.spinc.pairs.jetValue v = turnLp (η n).gauge (D.pathLp (velocity (γ' n))) →
            ℓ v 0 < 0 := by
  simp only [hγ] at hη hc hc'
  obtain ⟨ε, hε, T, hT, h2, h3⟩ := exists_eventually_hillRate hk hγ' hη h₀ ha hx₀ hx h1
  obtain ⟨χ, hχ, hχc, hχ0, hχ1, hχT⟩ := exists_bump (inv_pos.2 hT)
  have hχ2 : χ ≠ 0 := fun h => hχ1.ne' (congrFun h 0)
  refine ⟨χ, hχ, hχc, hχ0, hχ2, fun {ℓ} hℓ => ?_⟩
  obtain ⟨K, h4⟩ := exists_eventually_norm_le hk hγ' hD h₀ (rate_neg_of_mem ha hx₀) hχ hχc hχ0 hχ2
    hε h2 (fun ε hε => (hc' ε hε).mono fun n hn t => (hc t).eq (isPointTerm_pointTerm x₀) ▸ hn t)
    hf hf₀ hf₁ hc₀ hℓ
  refine ⟨⟨K, h4⟩, ?_⟩
  filter_upwards [h4, eventually_inner_velocity_neg hγ' hη hχ hχc hχ0 hχ1
    (h3.mono fun n hn t ht => hn t (hχT t ht)) K hℓ] with n h5 h6 v hv hv'
  have h7 := h5 1 ⟨zero_le_one, le_rfl⟩ v
  rw [show (1 - 1 : ℝ) • c₀ + (1 : ℝ) • c' n = c' n from mean_one _ _, hv, norm_zero,
    zero_add] at h7
  exact h6 v hv' h7

end FurtherProofs.MonopoleKnot.SliceDatum
