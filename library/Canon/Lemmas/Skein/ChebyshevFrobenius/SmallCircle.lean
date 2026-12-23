/-
Small circles in a chart of the plane are transverse to the rays from the centre.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Small circles in a chart

Let `h` be a smooth map of a disc of the plane about the origin whose derivative `L` at the
origin is invertible.  The images of the small round circles about the origin, run through in
the right sense from the right starting point, turn around `h 0` with the angle and are
transverse to the rays from `h 0`: these are the two hypotheses under which a closed curve is a
radial graph about a point.

## Main statements

* `Skein.KCF.exists_forall_transverse_small_circle`: the statement above.

The real-linear map `L` is `z ↦ p z + q conj z` with `‖p‖ ≠ ‖q‖`.  If `‖q‖ < ‖p‖` the circles are
run through counterclockwise from `conj p / ‖p‖`, otherwise clockwise from `q / ‖q‖`; then
`L (u e^{e i θ}) e^{-iθ}` has real part at least `|‖p‖ - ‖q‖|`, and `conj (L z) L (e i z)` has
imaginary part `|‖p‖² - ‖q‖²| ‖z‖²`.  The map `h` differs from `h 0 + L` by a map with small
derivative near the origin, which gives both estimates for `h` on small circles.
-/

open Set Metric Complex Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Skein.KCF

/-- A real-linear map of the plane is `z ↦ p z + q conj z`. -/
theorem exists_forall_eq_mul_add_mul_conj (L : ℂ →L[ℝ] ℂ) :
    ∃ p q : ℂ, ∀ z, L z = p * z + q * conj z := by
  refine ⟨(1 / 2 : ℝ) • (L 1 - I * L I), (1 / 2 : ℝ) • (L 1 + I * L I), fun z => ?_⟩
  have hz : z = z.re • (1 : ℂ) + z.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  rw [map_add, map_smul, map_smul]
  apply Complex.ext <;> simp <;> ring

/-- The coefficients of an injective real-linear map `z ↦ p z + q conj z` of the plane have
different norms: the composite with `w ↦ conj p w - q conj w` is `(‖p‖² - ‖q‖²) w`. -/
theorem norm_ne_norm_of_injective {L : ℂ →L[ℝ] ℂ} (hinj : Function.Injective L) {p q : ℂ}
    (hL : ∀ z, L z = p * z + q * conj z) : ‖p‖ ≠ ‖q‖ := by
  intro hpq
  have key : ∀ w : ℂ, L (conj p * w - q * conj w) = 0 := by
    intro w
    rw [hL]
    have h1 : p * conj p = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : q * conj q = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hpq' : ((‖p‖ ^ 2 : ℝ) : ℂ) = ((‖q‖ ^ 2 : ℝ) : ℂ) := by rw [hpq]
    simp only [map_sub, map_mul, Complex.conj_conj]
    linear_combination w * h1 - w * h2 + w * hpq'
  have h1 := hinj ((key 1).trans (map_zero L).symm)
  have hI := hinj ((key I).trans (map_zero L).symm)
  simp only [map_one, mul_one, conj_I, mul_neg] at h1 hI
  have hq : q = 0 := by
    have : (conj p - q) * I + (conj p * I - -(q * I)) = 0 := by rw [h1, hI]; simp
    have h2 : 2 * I * conj p = 0 := by linear_combination this
    have h3 : conj p = 0 := by simpa using h2
    rw [h3] at h1; simpa using h1
  have hp : p = 0 := by
    rw [hq] at h1; simpa using h1
  have : L 1 = L 0 := by rw [hL, hL, hp, hq]; simp
  exact one_ne_zero (hinj this)

/-- The linear model of the small circles.  For an injective real-linear map `L` of the plane there
are a unit `u` and a sense `e = ±1` of rotation with: `L (u e^{e i θ}) e^{-iθ}` has real part
bounded below by a positive constant, and `conj (L z) L (e i z)` has imaginary part bounded below
by a positive multiple of `‖z‖²`. -/
theorem exists_forall_le_re_and_le_im {L : ℂ →L[ℝ] ℂ} (hinj : Function.Injective L) :
    ∃ (u : ℂ) (e m₁ m₂ : ℝ), ‖u‖ = 1 ∧ (e = 1 ∨ e = -1) ∧ 0 < m₁ ∧ 0 < m₂ ∧
      (∀ θ : ℝ, m₁ ≤ (L (u * exp (e * θ * I)) * exp (-(θ * I))).re) ∧
      ∀ z : ℂ, m₂ * ‖z‖ ^ 2 ≤ (conj (L z) * L (e * I * z)).im := by
  obtain ⟨p, q, hL⟩ := exists_forall_eq_mul_add_mul_conj L
  have hpq := norm_ne_norm_of_injective hinj hL
  have hconj : ∀ θ : ℝ, conj (exp (θ * I)) = exp (-(θ * I)) := by
    intro θ
    rw [← Complex.exp_conj]
    simp
  have hconj' : ∀ θ : ℝ, conj (exp (-(θ * I))) = exp (θ * I) := by
    intro θ
    rw [← Complex.exp_conj]
    simp
  have hmul : ∀ θ : ℝ, exp (θ * I) * exp (-(θ * I)) = 1 := by
    intro θ
    rw [← Complex.exp_add]; simp
  have hn : ∀ θ : ℝ, ‖exp (-(θ * I))‖ = 1 := by
    intro θ
    have := Complex.norm_exp_ofReal_mul_I (-θ)
    simpa using this
  have him : ∀ z : ℂ, (conj (p * z + q * conj z) * (I * (p * z - q * conj z))).im =
      (‖p‖ ^ 2 - ‖q‖ ^ 2) * ‖z‖ ^ 2 := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · -- `‖p‖ < ‖q‖`: the map reverses the orientation
    have hq0 : 0 < ‖q‖ := (norm_nonneg p).trans_lt hlt
    have hq0' : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    refine ⟨q / ‖q‖, -1, ‖q‖ - ‖p‖, ‖q‖ ^ 2 - ‖p‖ ^ 2, ?_, Or.inr rfl, by linarith,
      by nlinarith [norm_nonneg p], fun θ => ?_, fun z => ?_⟩
    · rw [norm_div, Complex.norm_real, norm_norm, div_self hq0.ne']
    · have hqq : q * conj q = (‖q‖ : ℂ) * ‖q‖ := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      have h1 : L (q / ‖q‖ * exp ((-1 : ℝ) * θ * I)) * exp (-(θ * I)) =
          ‖q‖ + p * (q / ‖q‖) * exp (-(θ * I)) ^ 2 := by
        rw [hL]
        have e1 : ((-1 : ℝ) : ℂ) * θ * I = -(θ * I) := by push_cast; ring
        rw [e1, map_mul, hconj', map_div₀, Complex.conj_ofReal]
        have : q * (conj q / ‖q‖ * exp (θ * I)) * exp (-(θ * I)) = ‖q‖ := by
          rw [mul_assoc, mul_assoc, hmul, mul_one, ← mul_div_assoc, hqq, mul_div_assoc,
            div_self hq0', mul_one]
        linear_combination this
      rw [h1, add_re, ofReal_re]
      have h2 := abs_re_le_norm (p * (q / ‖q‖) * exp (-(θ * I)) ^ 2)
      rw [norm_mul, norm_mul, norm_pow, hn, norm_div, Complex.norm_real, norm_norm,
        div_self hq0.ne'] at h2
      have := (abs_le.mp h2).1
      linarith
    · rw [hL, hL]
      have e1 : p * (((-1 : ℝ) : ℂ) * I * z) + q * conj (((-1 : ℝ) : ℂ) * I * z) =
          -(I * (p * z - q * conj z)) := by
        simp only [map_mul, Complex.conj_ofReal, conj_I]; push_cast; ring
      rw [e1, mul_neg, neg_im, him]
      linarith
  · -- `‖q‖ < ‖p‖`: the map preserves the orientation
    have hp0 : 0 < ‖p‖ := (norm_nonneg q).trans_lt hlt
    have hp0' : (‖p‖ : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    refine ⟨conj p / ‖p‖, 1, ‖p‖ - ‖q‖, ‖p‖ ^ 2 - ‖q‖ ^ 2, ?_, Or.inl rfl, by linarith,
      by nlinarith [norm_nonneg q], fun θ => ?_, fun z => ?_⟩
    · rw [norm_div, Complex.norm_real, norm_norm, RCLike.norm_conj, div_self hp0.ne']
    · have hpp : p * conj p = (‖p‖ : ℂ) * ‖p‖ := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      have h1 : L (conj p / ‖p‖ * exp ((1 : ℝ) * θ * I)) * exp (-(θ * I)) =
          ‖p‖ + q * (p / ‖p‖) * exp (-(θ * I)) ^ 2 := by
        rw [hL]
        have e1 : ((1 : ℝ) : ℂ) * θ * I = θ * I := by push_cast; ring
        rw [e1, map_mul, hconj, map_div₀, Complex.conj_ofReal, Complex.conj_conj]
        have : p * (conj p / ‖p‖ * exp (θ * I)) * exp (-(θ * I)) = ‖p‖ := by
          rw [mul_assoc, mul_assoc, hmul, mul_one, ← mul_div_assoc, hpp, mul_div_assoc,
            div_self hp0', mul_one]
        linear_combination this
      rw [h1, add_re, ofReal_re]
      have h2 := abs_re_le_norm (q * (p / ‖p‖) * exp (-(θ * I)) ^ 2)
      rw [norm_mul, norm_mul, norm_pow, hn, norm_div, Complex.norm_real, norm_norm,
        div_self hp0.ne'] at h2
      have := (abs_le.mp h2).1
      linarith
    · rw [hL, hL]
      have e1 : p * (((1 : ℝ) : ℂ) * I * z) + q * conj (((1 : ℝ) : ℂ) * I * z) =
          I * (p * z - q * conj z) := by
        simp only [map_mul, Complex.conj_ofReal, conj_I]; push_cast; ring
      rw [e1, him]

/-- A map which is smooth on a disc about the origin, with derivative `L` at the origin, has
derivative within `ε` of `L` on a smaller disc, and there it differs from `h 0 + L` by at most
`ε ‖z‖`. -/
theorem exists_forall_norm_sub_le_of_hasFDerivAt {h : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hh : ContDiffOn ℝ ∞ h (ball 0 ρ)) {L : ℂ →L[ℝ] ℂ} (hL : HasFDerivAt h L 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧ ∀ z : ℂ, ‖z‖ < δ →
      DifferentiableAt ℝ h z ∧ ‖fderiv ℝ h z - L‖ ≤ ε ∧ ‖h z - h 0 - L z‖ ≤ ε * ‖z‖ := by
  have hcont : ContinuousOn (fderiv ℝ h) (ball 0 ρ) :=
    hh.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hcont0 : ContinuousAt (fderiv ℝ h) 0 := hcont.continuousAt (isOpen_ball.mem_nhds h0)
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), dist (fderiv ℝ h z) L < ε := by
    have := Metric.tendsto_nhds.mp hcont0.tendsto ε hε
    rwa [hL.fderiv] at this
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set δ : ℝ := min δ₁ (ρ / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₁ (half_pos hρ)
  have hδρ : δ < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  have hsub : ball (0 : ℂ) δ ⊆ ball 0 ρ := ball_subset_ball hδρ.le
  have hbound : ∀ w ∈ ball (0 : ℂ) δ, ‖fderiv ℝ h w - L‖ ≤ ε := by
    intro w hw
    have : dist w 0 < δ₁ := (mem_ball.mp hw).trans_le (min_le_left _ _)
    have := hball this
    rw [dist_eq_norm] at this
    exact this.le
  have hd : ∀ w ∈ ball (0 : ℂ) δ, DifferentiableAt ℝ h w := fun w hw =>
    (hh.differentiableOn (by simp) w (hsub hw)).differentiableAt (isOpen_ball.mem_nhds (hsub hw))
  refine ⟨δ, hδ, hδρ, fun z hz => ?_⟩
  have hzb : z ∈ ball (0 : ℂ) δ := by simpa using hz
  refine ⟨hd z hzb, hbound z hzb, ?_⟩
  have hdiff : ∀ w ∈ ball (0 : ℂ) δ,
      HasFDerivWithinAt (fun w => h w - L w) (fderiv ℝ h w - L) (ball 0 δ) w := fun w hw =>
    ((hd w hw).hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt
  have := (convex_ball (0 : ℂ) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbound
    (mem_ball_self hδ) hzb
  simpa [sub_sub, add_comm] using this

/-- Let `h` be smooth near the origin of the plane with invertible derivative there.  After a
rotation `u` of the source and with the right sense `e = ±1` of rotation, the images of the small
circles, `θ ↦ h (s u e^{e i θ})`, turn around `h 0` with the angle `θ` and are transverse to the
rays from `h 0`, for every small `s > 0`. -/
theorem exists_forall_transverse_small_circle {h : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hh : ContDiffOn ℝ ∞ h (ball 0 ρ)) {L : ℂ ≃L[ℝ] ℂ}
    (hL : HasFDerivAt h (L : ℂ →L[ℝ] ℂ) 0) :
    ∃ (u : ℂ) (e : ℝ), ‖u‖ = 1 ∧ (e = 1 ∨ e = -1) ∧ ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < ρ ∧
      ∀ s : ℝ, 0 < s → s < s₀ →
        (∀ θ : ℝ, 0 < ((h (s * u * Complex.exp (e * θ * Complex.I)) - h 0) *
          Complex.exp (-(θ * Complex.I))).re) ∧
        ∀ θ : ℝ, 0 < ((starRingEnd ℂ) (h (s * u * Complex.exp (e * θ * Complex.I)) - h 0) *
          deriv (fun θ : ℝ => h (s * u * Complex.exp (e * θ * Complex.I))) θ).im := by
  obtain ⟨u, e, m₁, m₂, hu, he, hm₁, hm₂, hre, him⟩ :=
    exists_forall_le_re_and_le_im (L := (L : ℂ →L[ℝ] ℂ)) L.injective
  set M : ℝ := ‖(L : ℂ →L[ℝ] ℂ)‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  set ε : ℝ := min 1 (min (m₁ / 2) (m₂ / (2 * M + 2))) with hεdef
  have hε : 0 < ε := lt_min one_pos (lt_min (half_pos hm₁) (div_pos hm₂ (by linarith)))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε < m₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hm₁)
  have hε3 : ε * (2 * M + 2) ≤ m₂ := by
    have : ε ≤ m₂ / (2 * M + 2) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by linarith)] at this
  obtain ⟨δ, hδ, hδρ, hT⟩ := exists_forall_norm_sub_le_of_hasFDerivAt hρ hh hL hε
  have he1 : ‖(e : ℂ)‖ = 1 := by
    rcases he with rfl | rfl <;> simp
  have hexp : ∀ θ : ℝ, ‖exp (-(θ * I))‖ = 1 := by
    intro θ
    have := Complex.norm_exp_ofReal_mul_I (-θ)
    simpa using this
  refine ⟨u, e, hu, he, δ, hδ, hδρ, fun s hs hsδ => ?_⟩
  have hzs : ∀ θ : ℝ, ‖(s : ℂ) * u * exp (e * θ * I)‖ = s := by
    intro θ
    have : (e : ℂ) * θ * I = ((e * θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, norm_mul, hu, this, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, mul_one, mul_one, abs_of_pos hs]
  constructor
  · intro θ
    set z : ℂ := (s : ℂ) * u * exp (e * θ * I) with hzdef
    obtain ⟨-, -, hr⟩ := hT z (by rw [hzs]; exact hsδ)
    rw [hzs] at hr
    have hLz : (L : ℂ →L[ℝ] ℂ) z = (s : ℂ) * (L : ℂ →L[ℝ] ℂ) (u * exp (e * θ * I)) := by
      rw [hzdef, mul_assoc, ← Complex.real_smul, map_smul, Complex.real_smul]
    have hsplit : (h z - h 0) * exp (-(θ * I)) =
        (s : ℂ) * ((L : ℂ →L[ℝ] ℂ) (u * exp (e * θ * I)) * exp (-(θ * I))) +
          (h z - h 0 - (L : ℂ →L[ℝ] ℂ) z) * exp (-(θ * I)) := by
      rw [hLz]; ring
    rw [hsplit, add_re, re_ofReal_mul]
    have h1 := hre θ
    have h2 := abs_re_le_norm ((h z - h 0 - (L : ℂ →L[ℝ] ℂ) z) * exp (-(θ * I)))
    rw [norm_mul, hexp, mul_one] at h2
    have h3 := (abs_le.mp h2).1
    nlinarith
  · intro θ
    set z : ℂ := (s : ℂ) * u * exp (e * θ * I) with hzdef
    obtain ⟨hd, hD, hr⟩ := hT z (by rw [hzs]; exact hsδ)
    rw [hzs] at hr
    have hderiv : deriv (fun θ : ℝ => h (s * u * exp (e * θ * I))) θ =
        fderiv ℝ h z ((e : ℂ) * I * z) := by
      have hcurve : HasDerivAt (fun θ : ℝ => (s : ℂ) * u * exp (e * θ * I))
          ((e : ℂ) * I * z) θ := by
        have h1 : HasDerivAt (fun θ : ℝ => (e : ℂ) * θ * I) ((e : ℂ) * I) θ := by
          have := ((hasDerivAt_id θ).ofReal_comp.const_mul (e : ℂ)).mul_const I
          simpa using this
        have h2 := (h1.cexp).const_mul ((s : ℂ) * u)
        exact h2.congr_deriv (by rw [hzdef]; ring)
      exact (hd.hasFDerivAt.comp_hasDerivAt θ hcurve).deriv
    rw [hderiv]
    set D : ℂ →L[ℝ] ℂ := fderiv ℝ h z with hDdef
    set w : ℂ := (e : ℂ) * I * z with hwdef
    have hw : ‖w‖ = s := by
      rw [hwdef, norm_mul, norm_mul, he1, Complex.norm_I, hzs, one_mul, one_mul]
    set r : ℂ := h z - h 0 - (L : ℂ →L[ℝ] ℂ) z with hrdef
    have hsplit : conj (h z - h 0) * D w =
        conj ((L : ℂ →L[ℝ] ℂ) z) * (L : ℂ →L[ℝ] ℂ) w +
          (conj r * (L : ℂ →L[ℝ] ℂ) w + conj ((L : ℂ →L[ℝ] ℂ) z) * (D - (L : ℂ →L[ℝ] ℂ)) w +
            conj r * (D - (L : ℂ →L[ℝ] ℂ)) w) := by
      simp only [hrdef, sub_apply, map_sub]; ring
    rw [hsplit, add_im]
    have h1 := him z
    rw [hzs] at h1
    have hLw : ‖(L : ℂ →L[ℝ] ℂ) w‖ ≤ M * s := by
      have := (L : ℂ →L[ℝ] ℂ).le_opNorm w
      rwa [hw] at this
    have hLz : ‖(L : ℂ →L[ℝ] ℂ) z‖ ≤ M * s := by
      have := (L : ℂ →L[ℝ] ℂ).le_opNorm z
      rwa [hzs] at this
    have hDw : ‖(D - (L : ℂ →L[ℝ] ℂ)) w‖ ≤ ε * s := by
      have := (D - (L : ℂ →L[ℝ] ℂ)).le_opNorm w
      rw [hw] at this
      exact this.trans (mul_le_mul_of_nonneg_right hD hs.le)
    have h2 : ‖conj r * (L : ℂ →L[ℝ] ℂ) w + conj ((L : ℂ →L[ℝ] ℂ) z) * (D - (L : ℂ →L[ℝ] ℂ)) w +
        conj r * (D - (L : ℂ →L[ℝ] ℂ)) w‖ ≤
          ε * s * (M * s) + M * s * (ε * s) + ε * s * (ε * s) := by
      refine (norm_add₃_le).trans ?_
      rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
      gcongr
    have h3 := (abs_le.mp ((abs_im_le_norm _).trans h2)).1
    have hs2 : 0 < s ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hε1 hε.le, mul_pos hε hs2]

end Skein.KCF
