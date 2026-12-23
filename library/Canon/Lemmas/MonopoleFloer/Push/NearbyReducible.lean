/-
Nearby trajectories on the inner slope of a hill.
-/
import Canon.Lemmas.MonopoleFloer.Push.HillRate
import Canon.Lemmas.MonopoleFloer.Push.NearbyRadii
import Canon.Lemmas.MonopoleFloer.Push.NormalTerms

/-!
# Nearby equations in the boundary

Trajectories on the inner slopes of smaller and smaller hills may converge to one in the boundary of
the blow-up.  Their linearised equations do not converge, as the hills change the rate normal to the
boundary.  But this rate is positive, up to the derivative of a bounded function, and so is that of
the equations between them and an equation with a positive rate along the limit.  So these are
bounded below together.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_mem_Icc`: trajectories on the inner slope.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_norm_le_of_radius_eq_zero`: the common bound.
-/

open scoped ContDiff Topology BoundedContinuousFunction
open Set Filter MonopoleFloer MeasureTheory
open SemilinearFlow (IsRadiusOn)

noncomputable section

/-- A function which falls at a given speed in an interval lies below it, unless it was above it at
early times. -/
private theorem le_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) {b c l : ℝ}
    (hbc : b ≤ c) (hl : 0 < l) (h0 : ∀ᶠ t in atBot, f t ≤ c)
    (h1 : ∀ t, f t ∈ Icc b c → f' t < -l) (t : ℝ) : f t ≤ b := by
  have key {m : ℝ} (hm : m ∈ Icc 0 l) {s t : ℝ} (hst : s ≤ t) (hs : f s ≤ c)
      (hb : b ≤ c - m * (t - s)) : f t ≤ c - m * (t - s) := by
    refine image_le_of_deriv_right_lt_deriv_boundary (f := f) (a := s) (b := t)
      (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => (hf x).hasDerivWithinAt)
      (B := fun x => c - m * (x - s)) (B' := fun _ => -m) (by simpa using hs) (fun x => ?_)
      (fun x hx h => (h1 x ?_).trans_le (neg_le_neg hm.2)) ⟨hst, le_rfl⟩
    · simpa using (((hasDerivAt_id x).sub_const s).const_mul m).const_sub c
    · rw [h]
      exact ⟨hb.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hm.1) c),
        sub_le_self c (mul_nonneg hm.1 (by linarith [hx.1]))⟩
  have h2 (t : ℝ) : f t ≤ c := by
    obtain ⟨s, hs, hst⟩ := (h0.and (eventually_le_atBot t)).exists
    simpa using key ⟨le_rfl, hl.le⟩ hst hs (by simpa using hbc)
  have h3 : c - l * (t - (t - (c - b) / l)) = b := by field_simp; ring
  exact (key ⟨hl.le, le_rfl⟩ (sub_le_self t (div_nonneg (sub_nonneg.2 hbc) hl.le)) (h2 _)
    h3.ge).trans_eq h3

/-- **Radii with rates in the range of the inner slope** stay there. -/
private theorem mem_Icc_of_isRadiusOn {k : ℝ → ℝ} {C K : ℝ} (hk : IsHillProfile k C K) {δ : ℝ}
    {Λ r : ℝ → ℝ} (hr : IsRadiusOn k δ Λ univ r) {s₁ s₂ l : ℝ} (h₁ : 1 / 4 ≤ s₁)
    (h₁₂ : s₁ ≤ s₂) (h₂ : s₂ ≤ 1 / 2) (hl : 0 < l)
    (hΛ : ∀ t, -Λ t ∈ Icc (k s₁ + l) (k s₂ - l))
    (h0 : ∀ᶠ t in atBot, r t ^ 2 / δ ^ 2 ∈ Icc (1 / 4) (1 / 2)) (t : ℝ) :
    r t ^ 2 / δ ^ 2 ∈ Icc s₁ s₂ := by
  have hd (t : ℝ) : HasDerivAt (fun t => r t ^ 2 / δ ^ 2)
      (-(2 * (r t ^ 2 / δ ^ 2) * (Λ t + k (r t ^ 2 / δ ^ 2)))) t :=
    (((hasDerivWithinAt_univ.1 (hr.hasDerivWithinAt t (mem_univ t))).pow 2).div_const
      (δ ^ 2)).congr_deriv (by push_cast; ring)
  have hm := hk.strictMonoOn.monotoneOn
  constructor
  · refine neg_le_neg_iff.1 (le_of_hasDerivAt (fun t => (hd t).neg) (neg_le_neg h₁)
      (by positivity : 0 < l / 4) (h0.mono fun t h => neg_le_neg h.1) (fun t h => ?_) t)
    replace h : r t ^ 2 / δ ^ 2 ∈ Icc (1 / 4) s₁ := ⟨neg_le_neg_iff.1 h.2, neg_le_neg_iff.1 h.1⟩
    have h3 := hm (h.2.trans (h₁₂.trans h₂)) (h₁₂.trans h₂) h.2
    have h4 := mul_le_mul h.1 (by linarith [(hΛ t).1] : l ≤ -(Λ t + k (r t ^ 2 / δ ^ 2))) hl.le
      (by linarith [h.1])
    linarith
  · refine le_of_hasDerivAt hd h₂ (by positivity : 0 < l / 4) (h0.mono fun t h => h.2)
      (fun t h => ?_) t
    have h3 := hm h₂ h.2 h.1
    have h4 := mul_le_mul (h₁.trans (h₁₂.trans h.1))
      (by linarith [(hΛ t).2] : l ≤ Λ t + k (r t ^ 2 / δ ^ 2)) hl.le (by linarith [h.1])
    linarith

/-- Positive functions with positive limits at both ends have a positive lower bound. -/
private theorem exists_pos_le {h : ℝ → ℝ} (hc : Continuous h) (h0 : ∀ t, 0 < h t) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h₀ : Tendsto h atBot (𝓝 a)) (h₁ : Tendsto h atTop (𝓝 b)) :
    ∃ l > 0, ∀ t, l ≤ h t := by
  obtain ⟨S, hS⟩ := eventually_atBot.1 (h₀.eventually_const_le (half_lt_self ha))
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h₁.eventually_const_le (half_lt_self hb))
  obtain ⟨m, hm, h2⟩ := isCompact_Icc.exists_forall_le' (s := Icc S T) hc.continuousOn
    fun t _ => h0 t
  refine ⟨min m (min (a / 2) (b / 2)), lt_min hm (lt_min (half_pos ha) (half_pos hb)), fun t => ?_⟩
  rcases le_total t S with h3 | h3
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (hS t h3))
  rcases le_total T t with h4 | h4
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (hT t h4))
  · exact (min_le_left _ _).trans (h2 t ⟨h3, h4⟩)

/-- A function whose derivative makes up for the places where another one is small. -/
private theorem exists_le_add_deriv {g : ℝ → ℝ} (hg : Continuous g) {ε : ℝ}
    (h₀ : ∀ᶠ t in atBot, ε ≤ g t) (h₁ : ∀ᶠ t in atTop, ε ≤ g t) :
    ∃ A : ℝ → ℝ, ContDiff ℝ 1 A ∧ (∃ M, ∀ t, |A t| ≤ M) ∧ ∀ t, ε ≤ g t + deriv A t := by
  have hf : Continuous fun t => max (ε - g t) 0 := by fun_prop
  have hs : HasCompactSupport fun t => max (ε - g t) 0 := by
    rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact, cocompact_eq_atBot_atTop]
    exact eventually_sup.2 ⟨h₀.mono fun t h => max_eq_right (sub_nonpos.2 h),
      h₁.mono fun t h => max_eq_right (sub_nonpos.2 h)⟩
  have hd (t : ℝ) := hf.integral_hasStrictDerivAt 0 t
  refine ⟨fun t => ∫ x in (0 : ℝ)..t, max (ε - g x) 0, contDiff_one_iff_deriv.2
    ⟨fun t => (hd t).hasDerivAt.differentiableAt, ?_⟩,
    ⟨∫ x, ‖max (ε - g x) 0‖, fun t => ?_⟩, fun t => ?_⟩
  · rwa [funext fun t => (hd t).hasDerivAt.deriv]
  · exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (setIntegral_le_integral (hf.integrable_of_hasCompactSupport hs).norm
        (.of_forall fun _ => norm_nonneg _))
  · rw [(hd t).hasDerivAt.deriv]
    linarith [le_max_left (ε - g t) 0]

/-- The multiples of unit vectors by which two bounded paths differ are bounded. -/
private theorem abs_le_norm_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c c₀ : ℝ →ᵇ E} {N : ℝ → E} {f : ℝ → ℝ} (hN : ∀ t, ‖N t‖ = 1)
    (h : ∀ t, c₀ t = c t + f t • N t) (t : ℝ) : |f t| ≤ ‖c₀ - c‖ := by
  have h1 := (c₀ - c).norm_coe_le_norm t
  rwa [BoundedContinuousFunction.sub_apply, h, add_sub_cancel_left, norm_smul, hN, mul_one] at h1

/-- Multiples of bounded paths. -/
private theorem exists_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c N : ℝ →ᵇ E) {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ t, |f t| ≤ M) :
    ∃ b : ℝ →ᵇ E, ∀ t, b t = c t + f t • N t :=
  ⟨c + BoundedContinuousFunction.ofNormedAddCommGroup f hf M hM • N, fun _ => rfl⟩

/-- Convex combinations of paths which differ in one direction. -/
private theorem norm_mix_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b c c₀ c' N : ℝ →ᵇ E} {f g : ℝ → ℝ} {κ z : ℝ} (hz : z ∈ Icc 0 1)
    (hb : ∀ t, b t = c t + ((1 - z) * f t + z * g t) • N t) (hc₀ : ∀ t, c₀ t = c t + f t • N t)
    (hc' : ∀ t, ‖c' t - c t - g t • N t‖ ≤ κ) (t : ℝ) :
    ‖((1 - z) • c₀ + z • c') t - b t‖ ≤ κ := by
  have h1 : (1 - z) • c₀ t + z • c' t - b t = z • (c' t - c t - g t • N t) := by
    rw [hb, hc₀]
    module
  refine (congrArg norm h1).trans_le ?_
  rw [norm_smul, Real.norm_of_nonneg hz.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz.2).trans (hc' t)

/-- Convex combinations of rates which are positive up to derivatives. -/
private theorem exists_le_add_deriv_mix {ρ f g A B : ℝ → ℝ} {ε M z : ℝ} (hz : z ∈ Icc 0 1)
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hf : ∀ t, |f t| ≤ M ∧ |A t| ≤ M)
    (hg : ∀ t, |g t| ≤ M ∧ |B t| ≤ M) (h : ∀ t, ε ≤ ρ t + f t + deriv A t)
    (h' : ∀ t, ε ≤ ρ t + g t + deriv B t) : ∃ G : ℝ → ℝ, ContDiff ℝ 1 G ∧
      (∀ t, |(1 - z) * f t + z * g t| ≤ M ∧ |G t| ≤ M) ∧
        ∀ t, ε ≤ ρ t + ((1 - z) * f t + z * g t) + deriv G t := by
  have h1 {x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) : |(1 - z) * x + z * y| ≤ M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hz.1, abs_of_nonneg (sub_nonneg.2 hz.2)]
    linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hz.2), mul_le_mul_of_nonneg_left hy hz.1]
  refine ⟨fun t => (1 - z) * A t + z * B t, by fun_prop,
    fun t => ⟨h1 (hf t).1 (hg t).1, h1 (hf t).2 (hg t).2⟩, fun t => ?_⟩
  have hd {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) := (hF.differentiable one_ne_zero t).hasDerivAt
  rw [(((hd hA).const_mul (1 - z)).fun_add ((hd hB).const_mul z)).deriv]
  linarith [mul_le_mul_of_nonneg_left (h t) (sub_nonneg.2 hz.2),
    mul_le_mul_of_nonneg_left (h' t) hz.1]

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

section Rate

variable {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ)
  (h0 : ∀ t, (γ t).radius = 0) {c c₀ : ℝ →ᵇ D.ZeroTerm} (hc : ∀ t, D.IsPointTerm (γ t) (c t))
  {f A : ℝ → ℝ} {ε M : ℝ} (hε : 0 < ε) (hf : Continuous f) (hA : ContDiff ℝ 1 A)
  (hM : ∀ t, |f t| ≤ M ∧ |A t| ≤ M)
  (hr : ∀ t, ε ≤ rate D.isLocalFrameOn D.field D.perturbation (γ t) + f t + deriv A t)
  (hc₀ : ∀ t, c₀ t = c t + f t • D.normalTerm (γ t))

include hγ h0 hc hε hf hA hM hr hc₀

/-- **Equations with a positive rate** normal to the boundary, up to the derivative of a bounded
function, and those between them and one which is invertible. -/
private theorem exists_norm_le_of_rate {l : ℕ} {ℓ : D.spinc.pairs.jets →L[ℝ] Fin l → ℝ}
    (hi : (withForms (D.line c₀) ℓ).IsInvertible) :
    ∃ κ > 0, ∃ K, ∀ {g B : ℝ → ℝ} {c' : ℝ →ᵇ D.ZeroTerm}, Continuous g → ContDiff ℝ 1 B →
      (∀ t, |g t| ≤ M ∧ |B t| ≤ M) →
      (∀ t, ε ≤ rate D.isLocalFrameOn D.field D.perturbation (γ t) + g t + deriv B t) →
      (∀ t, ‖c' t - c t - g t • D.normalTerm (γ t)‖ ≤ κ) → ∀ z ∈ Icc (0 : ℝ) 1, ∀ v,
        ‖v‖ ≤ K * (‖D.line ((1 - z) • c₀ + z • c') v‖ + ‖ℓ v‖) := by
  obtain ⟨N, hN⟩ := exists_forall_normalTerm hγ
  obtain ⟨K, hK⟩ := exists_norm_line_sub_le hγ h0 hc hN (one_mul 1) hε M
  simp only [← hN] at hc₀ ⊢
  obtain ⟨K₀, -, h0'⟩ := exists_norm_le_of_withForms hi
  obtain ⟨κ, hκ, K', h1⟩ := exists_norm_le_of_normal (fun t => (hM t).1) hc₀
    (fun v => norm_nonneg (ℓ v)) h0' |K|
  refine ⟨κ, hκ, K', fun {g B c'} hg hB hgM hr' hc' z hz v => ?_⟩
  obtain ⟨G, hG, hGM, hG'⟩ := exists_le_add_deriv_mix hz hA hB hM hgM hr hr'
  have h2 : Continuous fun t => (1 - z) * f t + z * g t := by fun_prop
  obtain ⟨b, hb⟩ := exists_add_smul c N h2 fun t => (hGM t).1
  refine h1 (fun t => (hGM t).1) hb (norm_mix_sub_le hz hb hc₀ hc') v
    ((hK h2 hG (fun t => (hGM t).2) (fun t => (hG' t).trans_eq (one_mul _).symm) hb v).trans ?_)
  exact (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (abs_nonneg K))

/-- Solutions of an equation with a positive rate have no component normal to the boundary, so they
solve the equations with other rates. -/
private theorem exists_line_eq_zero {v : D.spinc.pairs.jets} (hv : D.line c₀ v = 0) {g : ℝ → ℝ}
    (hg : Continuous g) {M' : ℝ} (hg' : ∀ t, |g t| ≤ M') {c' : ℝ →ᵇ D.ZeroTerm} {κ : ℝ}
    (hc' : ∀ t, ‖c' t - c t - g t • D.normalTerm (γ t)‖ ≤ κ) :
    ∃ b : ℝ →ᵇ D.ZeroTerm, D.line b v = 0 ∧ ∀ t, ‖c' t - b t‖ ≤ κ := by
  obtain ⟨N, hN⟩ := exists_forall_normalTerm hγ
  obtain ⟨K, hK⟩ := exists_norm_line_sub_le hγ h0 hc hN (one_mul 1) hε M
  simp only [← hN] at hc₀ hc'
  have h1 := hK hf hA (fun t => (hM t).2) (fun t => (hr t).trans_eq (one_mul _).symm) hc₀ v
  rw [hv, norm_zero, mul_zero] at h1
  have h2 {g : ℝ → ℝ} {M : ℝ} {b : ℝ →ᵇ D.ZeroTerm} (hg : ∀ t, |g t| ≤ M)
      (hb : ∀ t, b t = c t + g t • N t) : D.line b v = D.line c v := by
    have h3 := norm_line_sub_le hg hb v
    rw [(norm_nonneg _).antisymm' h1, mul_zero] at h3
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)
  obtain ⟨b, hb⟩ := exists_add_smul c N hg hg'
  refine ⟨b, by rw [h2 hg' hb, ← h2 (fun t => (hM t).1) hc₀, hv], fun t => ?_⟩
  rw [hb, ← sub_sub]
  exact hc' t

end Rate

/-- The rates along a trajectory in the boundary keep away from the ends of the inner slope. -/
private theorem exists_rate_mem_Icc {k : ℝ → ℝ} (hk : D.IsHillFor 0 k) {a b : D.BlownUpClass}
    {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ) (h0 : ∀ t, (γ t).radius = 0)
    (hr : ∀ t, -rate D.isLocalFrameOn D.field D.perturbation (γ t) ∈ Ioo (k (1 / 4)) (k (1 / 2))) :
    ∃ l > 0, ∀ t, -rate D.isLocalFrameOn D.field D.perturbation (γ t) ∈
      Icc (k (1 / 4) + l) (k (1 / 2) - l) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  set g : ℝ → ℝ := fun t => -rate D.isLocalFrameOn D.field D.perturbation (γ t)
  have hg : Continuous g := (contDiff_rate hu hu0 D.isTame hγ.1).continuous.neg
  have key {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] {a : D.BlownUpClass}
      (h : ∃ c, a.IsRepresentedBy _ _ _ c ∧ TendsToPoint D.frame l γ c) :
      ∃ x > 0, Tendsto (fun t => min (g t - k (1 / 4)) (k (1 / 2) - g t)) l (𝓝 x) := by
    obtain ⟨c, hc, h1⟩ := h
    have h2 : c.radius = 0 := (tendsto_const_nhds_iff.1 (h1.2.1.congr h0)).symm
    have h3 : Tendsto g l _ := (tendsto_rate hu hu0 D.isTame (fun t => (hγ.2.1 t).1)
      (fun t => (h0 t).ge) hc.1.1.1 h2 h1).neg
    refine ⟨_, lt_min (sub_pos.2 ?_) (sub_pos.2 ?_), (h3.sub_const _).min (h3.const_sub _)⟩
    · exact (ge_of_tendsto' h3 fun t => (hr t).1.le).lt_of_ne fun h =>
        hk.rate_ne c hc.1 h2 (1 / 4) (by simp) (by rw [h, neg_neg])
    · exact (le_of_tendsto' h3 fun t => (hr t).2.le).lt_of_ne fun h =>
        hk.rate_ne c hc.1 h2 (1 / 2) (by simp) (by rw [← h, neg_neg])
  obtain ⟨x, hx, h1⟩ := key hγ.2.2.2.1
  obtain ⟨y, hy, h2⟩ := key hγ.2.2.2.2
  obtain ⟨l, hl, h⟩ := exists_pos_le ((hg.sub continuous_const).min (continuous_const.sub hg))
    (fun t => lt_min (sub_pos.2 (hr t).1) (sub_pos.2 (hr t).2)) hx hy h1 h2
  exact ⟨l, hl, fun t => (le_min_iff.1 (h t)).imp le_sub_iff_add_le'.1 le_sub_comm.1⟩

variable {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} (hk : D.IsHillFor 0 k)
  (P : D.Push p σ k) {a b : D.BlownUpClass} {x y : ∀ n, (P.datum n).BlownUpClass}
  {γ : ℝ → BlownUp D.Slice} {γ' : ℕ → ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ)
  (hγ' : ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n)) {η : ℕ → D.Phase}
  (hη : ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
    fieldNorm D.frame m (fun y _ => deriv (fun s => (η n).toFun s y) t, 0) < r ∧
    MonopoleFloer.IsNear D.frame m r (γ t) (turnPhase ((η n).toFun t) (γ' n t)))

include hk hγ hγ' hη

/-- **Trajectories near one in the boundary stay on the inner slope** if they begin there. -/
theorem Push.exists_mem_Icc (h0 : ∀ t, (γ t).radius = 0)
    (hr : ∀ t, -rate D.isLocalFrameOn D.field D.perturbation (γ t) ∈ Ioo (k (1 / 4)) (k (1 / 2)))
    (hx : P.IsLiftIn (Ioo (1 / 4) (1 / 2)) x a) : ∃ s₁ > 1 / 4, ∃ s₂ < 1 / 2, ∀ᶠ n in atTop, ∀ t,
      0 < (γ' n t).radius ∧ (γ' n t).radius ^ 2 / P.radius n ^ 2 ∈ Icc s₁ s₂ := by
  obtain ⟨C, K, -, -, hkp⟩ := hk.exists_isHillProfile
  have hk0 := hkp.contDiff.continuous
  obtain ⟨l, hl, hr'⟩ := exists_rate_mem_Icc hk hγ h0 hr
  have h1 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨s₁, hs₁, h₁⟩ := ((((hk0.tendsto (1 / 4)).eventually_lt_const
    (by linarith : k (1 / 4) < k (1 / 4) + l / 3)).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT h1)).exists
  obtain ⟨s₂, hs₂, h₂⟩ := ((((hk0.tendsto (1 / 2)).eventually_const_lt
    (by linarith : k (1 / 2) - l / 3 < k (1 / 2))).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT h1)).exists
  have h₁₂ : s₁ < s₂ := (hkp.strictMonoOn.lt_iff_lt h₁.2.le h₂.2.le).1
    (by linarith [(hr' 0).1, (hr' 0).2])
  have h2 : ∀ᶠ n in atTop, ∀ᶠ t in atBot,
      (γ' n t).radius ^ 2 / P.radius n ^ 2 ∈ Ioo (1 / 4) (1 / 2) := by
    obtain ⟨c, c₀, -, -, h2⟩ := hx
    filter_upwards [h2, hγ'] with n ⟨hc, h3⟩ h
    obtain ⟨c', hc', h4⟩ := h.2.2.2.1
    rw [(hc'.rate_eq (P.datum n).contMDiff_field D.field_ne_zero (P.isTame n) hc).1] at h3
    exact ((h4.2.1.pow 2).div_const _).eventually (isOpen_Ioo.mem_nhds h3)
  have h3 : ∀ᶠ n in atTop, ∀ t, 0 < (γ' n t).radius := by
    filter_upwards [h2, hγ'] with n h3 h
    obtain ⟨t, ht⟩ := h3.exists
    refine h.radius_pos (P.datum n).contMDiff_field D.field_ne_zero (P.isTame n)
      ((h.2.1 t).2.1.lt_of_ne fun h4 => ?_)
    norm_num [← h4] at ht
  refine ⟨s₁, h₁.1, s₂, h₂.2, ?_⟩
  filter_upwards [Push.eventually_isRadiusOn hk P hγ hγ' hη h3 (by positivity : 0 < l / 3), h2, h3]
    with n ⟨Λ, _, h4, h5⟩ h6 h3 t
  exact ⟨h3 t, mem_Icc_of_isRadiusOn hkp h4 h₁.1.le h₁₂.le h₂.2.le (by positivity : 0 < l / 3)
    (fun t => by
      have h8 := abs_le.1 (h5 t).1
      exact ⟨by linarith [(hr' t).1], by linarith [(hr' t).2]⟩)
    (h6.mono fun t h => Ioo_subset_Icc_self h) t⟩

/-- **The rates of trajectories on the inner slope** normal to the boundary are positive, up to the
derivative of a bounded function. -/
private theorem Push.exists_le_hillRate (h0 : ∀ t, (γ t).radius = 0)
    (hr : ∀ t, -rate D.isLocalFrameOn D.field D.perturbation (γ t) ∈ Ioo (k (1 / 4)) (k (1 / 2)))
    (hx : P.IsLiftIn (Ioo (1 / 4) (1 / 2)) x a) : ∃ ε > 0, ∃ M, ∀ᶠ n in atTop,
    (Continuous fun t => hillRate k ((γ' n t).radius ^ 2 / P.radius n ^ 2)) ∧
      ∃ A : ℝ → ℝ, ContDiff ℝ 1 A ∧
        (∀ t, |hillRate k ((γ' n t).radius ^ 2 / P.radius n ^ 2)| ≤ M ∧ |A t| ≤ M) ∧
        ∀ t, ε ≤ rate D.isLocalFrameOn D.field D.perturbation (γ t) +
          hillRate k ((γ' n t).radius ^ 2 / P.radius n ^ 2) + deriv A t := by
  obtain ⟨C, K, -, -, hkp⟩ := hk.exists_isHillProfile
  obtain ⟨s₁, h₁, s₂, h₂, h3⟩ := Push.exists_mem_Icc hk P hγ hγ' hη h0 hr hx
  obtain ⟨ε, hε, M, hM⟩ := exists_forall_le_hillRate hkp (by linarith : 0 < s₁) h₂
  have hk1 : Continuous (hillRate k) := hkp.contDiff.continuous.add
    ((continuous_const.mul continuous_id).mul (hkp.contDiff.continuous_deriv (by simp)))
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc s₁ s₂) hk1.continuousOn
  refine ⟨ε / 2, half_pos hε, max M M', ?_⟩
  filter_upwards [Push.eventually_isRadiusOn hk P hγ hγ' hη (h3.mono fun n h t => (h t).1)
    (half_pos hε), h3, hγ'] with n ⟨Λ, hΛ, h4, h5⟩ h6 h7
  obtain ⟨A, hA, hA', h9⟩ := hM _ (P.isPush.pos n) hΛ h4 fun t => (h6 t).2
  exact ⟨hk1.comp ((h7.1.2.continuous.pow 2).div_const _), A, hA,
    fun t => ⟨(hM' _ (h6 t).2).trans (le_max_right _ _), (hA' t).trans (le_max_left _ _)⟩,
    fun t => by linarith [h9 t, (abs_le.1 (h5 t).1).2]⟩

/-- **Nearby equations in the boundary.**  The equations along trajectories on the inner slope, one
along their limit with a positive rate normal to the boundary, and those between them are bounded
below together. -/
theorem Push.exists_norm_le_of_radius_eq_zero {c : ℝ →ᵇ D.ZeroTerm}
    (hc : ∀ t, D.IsPointTerm (γ t) (c t)) {c' : ℕ → ℝ →ᵇ D.ZeroTerm}
    (hc' : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, ‖c' n t - c t -
      hillRate k ((γ' n t).radius ^ 2 / P.radius n ^ 2) • D.normalTerm (γ t)‖ ≤ ε)
    (h0 : ∀ t, (γ t).radius = 0)
    (hr : ∀ t, -rate D.isLocalFrameOn D.field D.perturbation (γ t) ∈ Ioo (k (1 / 4)) (k (1 / 2)))
    (hx : P.IsLiftIn (Ioo (1 / 4) (1 / 2)) x a) {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε)
    (hf₀ : ∀ᶠ t in atBot, ε ≤ rate D.isLocalFrameOn D.field D.perturbation (γ t) + f t)
    (hf₁ : ∀ᶠ t in atTop, ε ≤ rate D.isLocalFrameOn D.field D.perturbation (γ t) + f t)
    {c₀ : ℝ →ᵇ D.ZeroTerm} (hc₀ : ∀ t, c₀ t = c t + f t • D.normalTerm (γ t)) {l : ℕ}
    {ℓ : D.spinc.pairs.jets →L[ℝ] Fin l → ℝ} (hi : (withForms (D.line c₀) ℓ).IsInvertible) :
    (∃ K, ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v,
      ‖v‖ ≤ K * (‖D.line ((1 - z) • c₀ + z • c' n) v‖ + ‖ℓ v‖)) ∧
    ∀ v, D.line c₀ v = 0 → Tendsto (fun n => D.line (c' n) v) atTop (𝓝 0) := by
  obtain ⟨ε₁, hε₁, M₁, h1⟩ := Push.exists_le_hillRate hk P hγ hγ' hη h0 hr hx
  have hρ : Continuous fun t => rate D.isLocalFrameOn D.field D.perturbation (γ t) :=
    (contDiff_rate D.contMDiff_field D.field_ne_zero D.isTame hγ.1).continuous
  obtain ⟨A, hA, ⟨M₀, hM₀⟩, h2⟩ := exists_le_add_deriv (hρ.add hf) hf₀ hf₁
  have hf' := abs_le_norm_sub (fun t => norm_normalTerm (hγ.2.1 t)) hc₀
  generalize ‖c₀ - c‖ = M at hf'
  have hM (t : ℝ) : |f t| ≤ max M₁ (max M M₀) ∧ |A t| ≤ max M₁ (max M M₀) :=
    ⟨le_max_of_le_right (le_max_of_le_left (hf' t)),
      le_max_of_le_right (le_max_of_le_right (hM₀ t))⟩
  constructor
  · obtain ⟨κ, hκ, K, h3⟩ := exists_norm_le_of_rate hγ h0 hc (lt_min hε hε₁) hf hA hM
      (fun t => (min_le_left _ _).trans (h2 t)) hc₀ hi
    exact ⟨K, ((h1.and (hc' κ hκ))).mono fun n ⟨⟨hg, B, hB, hB', h4⟩, h5⟩ => h3 hg hB
      (fun t => (hB' t).imp (le_max_of_le_left ·) (le_max_of_le_left ·))
      (fun t => (min_le_right _ _).trans (h4 t)) h5⟩
  · obtain ⟨C, hC, h3⟩ := exists_norm_line_sub_le_mul D
    refine fun v hv => Metric.tendsto_nhds.2 fun r hr => ?_
    filter_upwards [h1, hc' (r / (C * ‖v‖ + 1)) (by positivity)] with n ⟨hg, B, _, hB, _⟩ h4
    obtain ⟨b, hb, h5⟩ := exists_line_eq_zero hγ h0 hc hε hf hA hM h2 hc₀ hv hg
      (fun t => (hB t).1) h4
    have h6 := h3 h5 v
    rw [hb, sub_zero] at h6
    rw [dist_zero_right]
    refine h6.trans_lt ?_
    rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith

end FurtherProofs.MonopoleKnot.SliceDatum
