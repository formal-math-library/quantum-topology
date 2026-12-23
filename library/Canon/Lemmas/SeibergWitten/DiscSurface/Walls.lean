/-
Elliptic equations on the plane with large coefficients behind two edges.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.Slices
import Canon.Lemmas.SeibergWitten.DiscSurface.WallLine

/-!
# Walls in the plane

An elliptic equation on the plane has bounded coefficients between two vertical edges and walls
behind them: large coefficients which force its solutions to be tangent to given directions. On
each horizontal line the equation has an inverse of the size of the distance of the edges. The
coefficients change slowly from line to line, so the same is true on the plane.

## Main definitions

* `SeibergWitten.DiscSurface.wallTerm`: the coefficient of a wall.
* `SeibergWitten.DiscSurface.wallsTerm`: the coefficients of both walls.

## Main results

* `SeibergWitten.DiscSurface.exists_slice_le_of_walls`: the estimates on the horizontal lines.
* `SeibergWitten.DiscSurface.exists_integral_norm_sq_le_of_walls`: the estimate on the plane.
-/

open Complex MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.DiscSurface

/-- The operator of a wall in the direction `p` with the coefficients `m` and `c`. -/
def wallTerm (p : ℂ) (m c : ℝ) : ℂ →L[ℝ] ℂ :=
  c • (ContinuousLinearMap.id ℝ ℂ - p • (conjCLE : ℂ →L[ℝ] ℂ)) -
    m • (I * p) • (conjCLE : ℂ →L[ℝ] ℂ)

theorem wallTerm_apply (p : ℂ) (m c : ℝ) (a : ℂ) :
    wallTerm p m c a = c * (a - p * conj a) - m * I * p * conj a := by
  simp [wallTerm, mul_assoc]

theorem wallTerm_zero (p : ℂ) : wallTerm p 0 0 = 0 :=
  ContinuousLinearMap.ext fun a => by simp [wallTerm_apply]

/-- The coefficients of walls are symmetric. -/
theorem inner_wallTerm (p : ℂ) (m c : ℝ) (a b : ℂ) :
    ⟪wallTerm p m c a, b⟫ = ⟪a, wallTerm p m c b⟫ := by
  simp only [wallTerm_apply, Complex.inner]
  simp
  ring

theorem abs_inner_wallTerm_le {p : ℂ} (hp : ‖p‖ = 1) (m c : ℝ) (a : ℂ) :
    |⟪a, wallTerm p m c a⟫| ≤ (2 * |c| + |m|) * ‖a‖ ^ 2 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h : ‖wallTerm p m c a‖ ≤ (2 * |c| + |m|) * ‖a‖ := by
    rw [wallTerm_apply]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖(c : ℂ) * (a - p * conj a)‖ ≤ |c| * (2 * ‖a‖) := by
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg c)
      rw [norm_mul, hp, RCLike.norm_conj]
      linarith
    have h2 : ‖(m : ℂ) * I * p * conj a‖ = |m| * ‖a‖ := by
      simp [hp]
    linarith
  calc ‖a‖ * ‖wallTerm p m c a‖ ≤ ‖a‖ * ((2 * |c| + |m|) * ‖a‖) := by gcongr
    _ = _ := by ring

/-- The integral of a function which is bounded by a constant on the page between two edges, by
another one on a small set, and by a third function everywhere. -/
theorem integral_le_of_layers {B : Set ℝ} (hB : MeasurableSet B) {K r ℓ M a b d : ℝ}
    (hBv : volume B ≤ ENNReal.ofReal (K * r)) (hKr : 0 ≤ K * r) (hℓ : 0 ≤ ℓ) (hb : 0 ≤ b)
    (hd : 0 ≤ d) {f g : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : Integrable g) (hgM : ∫ x, g x ≤ M)
    (h : ∀ x, f x ≤ (Icc 0 ℓ).indicator (fun _ => a) x + B.indicator (fun _ => b) x + d * g x) :
    ∫ x, f x ≤ a * ℓ + b * (K * r) + d * M := by
  have hBf : volume B ≠ ⊤ := (hBv.trans_lt ENNReal.ofReal_lt_top).ne
  have h1 : Integrable ((Icc 0 ℓ).indicator fun _ : ℝ => a) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have h2 : Integrable (B.indicator fun _ : ℝ => b) :=
    (integrable_indicator_iff hB).2 (integrableOn_const hBf)
  have h3 : volume.real B ≤ K * r := ENNReal.toReal_le_of_le_ofReal hKr hBv
  have h4 : Integrable fun x => (Icc 0 ℓ).indicator (fun _ => a) x + B.indicator (fun _ => b) x :=
    h1.add h2
  refine (integral_mono_of_nonneg (.of_forall hf) (h4.add (hg.const_mul d)) (.of_forall h)).trans ?_
  calc _ = a * ℓ + b * volume.real B + d * ∫ x, g x := by
        rw [integral_add' h4 (hg.const_mul d), integral_add h1 h2,
          integral_indicator_const _ measurableSet_Icc, integral_indicator_const _ hB,
          integral_const_mul]
        simp [hℓ, mul_comm]
    _ ≤ _ := by gcongr

/-- The operators of both walls. -/
def wallsTerm (ℓ : ℝ) (p q : ℂ) (m c : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  if z.re < ℓ / 2 then wallTerm p (m z) (c z) else wallTerm q (-m z) (c z)

namespace IsWalled

variable {K κ ℓ r : ℝ} {p q : ℂ} {U : Set ℂ} {B : Set ℝ} {m c : ℂ → ℝ} {S : ℂ → ℂ →L[ℝ] ℂ}

theorem wallsTerm_left (h : IsWalled K κ ℓ r p q U B m c S) (hℓ : 0 < ℓ) {z : ℂ} (hz : z ∈ U)
    (hz' : z.re < ℓ) : wallsTerm ℓ p q m c z = wallTerm p (m z) (c z) := by
  rw [wallsTerm]
  split_ifs with h'
  · rfl
  · obtain ⟨h1, h2, -⟩ := h.page z hz ⟨(half_pos hℓ).le.trans (not_lt.1 h'), hz'.le⟩
    simp [h1, h2, wallTerm_zero]

theorem wallsTerm_right (h : IsWalled K κ ℓ r p q U B m c S) (hℓ : 0 < ℓ) {z : ℂ} (hz : z ∈ U)
    (hz' : 0 < z.re) : wallsTerm ℓ p q m c z = wallTerm q (-m z) (c z) := by
  rw [wallsTerm]
  split_ifs with h'
  · obtain ⟨h1, h2, -⟩ := h.page z hz ⟨hz'.le, (h'.trans (half_lt_self hℓ)).le⟩
    simp [h1, h2, wallTerm_zero]
  · rfl

theorem contDiffOn_wallsTerm (h : IsWalled K κ ℓ r p q U B m c S) (hU : IsOpen U) (hℓ : 0 < ℓ) :
    ContDiffOn ℝ ∞ (wallsTerm ℓ p q m c) U := by
  have hm := h.contDiffOn_mass
  have hc := h.contDiffOn_shear
  have h1 (p : ℂ) (m : ℂ → ℝ) (hm : ContDiffOn ℝ ∞ m U) :
      ContDiffOn ℝ ∞ (fun z => wallTerm p (m z) (c z)) U :=
    (hc.smul contDiffOn_const).sub (hm.smul contDiffOn_const)
  intro z hz
  rcases lt_or_ge z.re ℓ with h' | h'
  · refine (((h1 p m hm).contDiffAt (hU.mem_nhds hz)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hU.mem_nhds hz, continuous_re.continuousAt.eventually_lt_const h'] with y hy hy'
    exact h.wallsTerm_left hℓ hy hy'
  · refine (((h1 q _ hm.neg).contDiffAt (hU.mem_nhds hz)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hU.mem_nhds hz,
      continuous_re.continuousAt.eventually_const_lt (hℓ.trans_le h')] with y hy hy'
    exact h.wallsTerm_right hℓ hy hy'

/-- The operators of the walls change slowly along the edges. -/
theorem abs_inner_fderiv_wallsTerm_le (h : IsWalled K κ ℓ r p q U B m c S) (hU : IsOpen U)
    (hℓ : 0 < ℓ) {z : ℂ} (hz : z ∈ U) (a : ℂ) :
    |⟪a, fderiv ℝ (wallsTerm ℓ p q m c) z I a⟫| ≤
      (2 * |fderiv ℝ c z I| + |fderiv ℝ m z I|) * ‖a‖ ^ 2 := by
  have hm := (h.contDiffOn_mass.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hc := (h.contDiffOn_shear.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have h1 (p : ℂ) (m : ℂ → ℝ) (hm : DifferentiableAt ℝ m z) :
      fderiv ℝ (fun z => wallTerm p (m z) (c z)) z I =
        wallTerm p (fderiv ℝ m z I) (fderiv ℝ c z I) := by
    have h2 := hc.hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℂ - p • (conjCLE : ℂ →L[ℝ] ℂ))
    exact congr($((h2.sub (hm.hasFDerivAt.smul_const _)).fderiv) I)
  rcases lt_or_ge z.re ℓ with h' | h'
  · have h2 : wallsTerm ℓ p q m c =ᶠ[𝓝 z] fun z => wallTerm p (m z) (c z) := by
      filter_upwards [hU.mem_nhds hz, continuous_re.continuousAt.eventually_lt_const h']
        with y hy hy'
      exact h.wallsTerm_left hℓ hy hy'
    rw [h2.fderiv_eq, h1 p m hm]
    exact abs_inner_wallTerm_le h.norm_left _ _ a
  · have h2 : wallsTerm ℓ p q m c =ᶠ[𝓝 z] fun z => wallTerm q (-m z) (c z) := by
      filter_upwards [hU.mem_nhds hz,
        continuous_re.continuousAt.eventually_const_lt (hℓ.trans_le h')] with y hy hy'
      exact h.wallsTerm_right hℓ hy hy'
    rw [h2.fderiv_eq, h1 q _ hm.fun_neg]
    refine (abs_inner_wallTerm_le h.norm_right _ _ a).trans_eq ?_
    rw [fderiv_fun_neg, neg_apply, abs_neg]

/-- Between the edges the coefficients of the walls vanish along the edges. -/
theorem fderiv_eq_zero (h : IsWalled K κ ℓ r p q U B m c S) (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (hz' : z.re ∈ Icc 0 ℓ) : fderiv ℝ m z I = 0 ∧ fderiv ℝ c z I = 0 := by
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, z + t • I ∈ U := by
    refine ContinuousAt.eventually_mem (by fun_prop) ?_
    simpa using hU.mem_nhds hz
  have h2 {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f U) (h0 : ∀ y ∈ U, y.re ∈ Icc 0 ℓ → f y = 0) :
      fderiv ℝ f z I = 0 := by
    have h3 := ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    refine (h3.hasLineDerivAt I).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [h1] with t ht
    exact h0 _ ht (by simpa using hz')
  exact ⟨h2 h.contDiffOn_mass fun y hy hy' => (h.page y hy hy').1,
    h2 h.contDiffOn_shear fun y hy hy' => (h.page y hy hy').2.1⟩

/-- Functions on a line through the walls which are bounded by the coefficients. -/
theorem integral_le (h : IsWalled K κ ℓ r p q U B m c S) (hU : IsOpen U) (hK : 0 < K) (hr : 0 < r)
    (hℓ : 0 < ℓ) {y : ℝ} {u : ℝ → ℂ} (hu : Continuous u) (huc : HasCompactSupport u)
    (hus : ∀ x ∈ tsupport u, (x + y * I : ℂ) ∈ U) {M : ℝ} (hM : ∀ x, ‖u x‖ ^ 2 ≤ M)
    (hm : ∫ x : ℝ, |m (x + y * I)| * ‖u x‖ ^ 2 ≤ M) {F : ℝ → ℝ} (hF : ∀ x, 0 ≤ F x)
    (hF0 : ∀ x, u x = 0 → F x = 0) {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h1 : ∀ x : ℝ, (x + y * I : ℂ) ∈ U → x ∈ Icc 0 ℓ → F x ≤ a * ‖u x‖ ^ 2)
    (h2 : ∀ x : ℝ, (x + y * I : ℂ) ∈ U → x ∉ Icc 0 ℓ → x ∈ B →
      F x ≤ (b + d * |m (x + y * I)|) * ‖u x‖ ^ 2)
    (h3 : ∀ x : ℝ, (x + y * I : ℂ) ∈ U → x ∉ Icc 0 ℓ → x ∉ B →
      F x ≤ d * |m (x + y * I)| * ‖u x‖ ^ 2) :
    ∫ x, F x ≤ (a * ℓ + b * (K * r) + d) * M := by
  have h0 : 0 ≤ M := (sq_nonneg _).trans (hM 0)
  have hs : Function.support (fun x : ℝ => |m (x + y * I)| * ‖u x‖ ^ 2) ⊆ Function.support u :=
    fun x hx hx' => hx (by simp [hx'])
  have hi : Integrable fun x : ℝ => |m (x + y * I)| * ‖u x‖ ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (huc.mono hs)
    have hV : IsOpen {x : ℝ | (x + y * I : ℂ) ∈ U} := hU.preimage (by fun_prop)
    refine ContinuousOn.continuous_of_tsupport_subset (.mul (.abs ?_) (by fun_prop)) hV
      ((closure_mono hs).trans hus)
    exact h.contDiffOn_mass.continuousOn.comp (by fun_prop) fun x hx => hx
  refine (integral_le_of_layers h.measurableSet h.volume_le (by positivity) hℓ.le
    (mul_nonneg hb h0) hd hF hi hm (a := a * M) fun x => ?_).trans_eq (by ring)
  have h4 : 0 ≤ (Icc 0 ℓ).indicator (fun _ => a * M) x :=
    indicator_nonneg (fun _ _ => mul_nonneg ha h0) x
  have h5 : 0 ≤ B.indicator (fun _ => b * M) x :=
    indicator_nonneg (fun _ _ => mul_nonneg hb h0) x
  have h6 : 0 ≤ d * (|m (x + y * I)| * ‖u x‖ ^ 2) := by positivity
  by_cases hx : u x = 0
  · rw [hF0 x hx]
    linarith
  have hxU := hus x (subset_tsupport u hx)
  by_cases hx1 : x ∈ Icc 0 ℓ
  · rw [indicator_of_mem hx1]
    have := (h1 x hxU hx1).trans (mul_le_mul_of_nonneg_left (hM x) ha)
    linarith
  by_cases hx2 : x ∈ B
  · rw [indicator_of_mem hx2]
    have := h2 x hxU hx1 hx2
    have := mul_le_mul_of_nonneg_left (hM x) hb
    linarith
  · have := h3 x hxU hx1 hx2
    linarith

/-- **The terms of the walls along a line.** -/
theorem integral_slice_le (h : IsWalled K κ ℓ r p q U B m c S) (hU : IsOpen U) (hK : 0 < K)
    (hκ : 0 ≤ κ) (hr : 0 < r) (hℓ : 0 < ℓ) {y : ℝ} {u : ℝ → ℂ} (hu : Continuous u)
    (huc : HasCompactSupport u) (hus : ∀ x ∈ tsupport u, (x + y * I : ℂ) ∈ U) {M : ℝ}
    (hM : ∀ x, ‖u x‖ ^ 2 ≤ M) (hm : ∫ x : ℝ, |m (x + y * I)| * ‖u x‖ ^ 2 ≤ M) :
    ∫ x, ‖u x‖ ^ 2 ≤ (ℓ + (K + 1) * r) * M ∧
      ∫ x : ℝ, |⟪u x, fderiv ℝ (wallsTerm ℓ p q m c) (x + y * I) I (u x)⟫| ≤
        κ * (3 * K ^ 2 + 1) * M ∧
      ∫ x : ℝ, ‖(S (x + y * I) - wallsTerm ℓ p q m c (x + y * I)) (u x)‖ ^ 2 ≤
        (κ ^ 2 * ℓ + K ^ 2 * (K + 1) * r) * M := by
  have hre (x : ℝ) : (x + y * I : ℂ).re = x := by simp
  have hmr {x : ℝ} (hx : (x + y * I : ℂ) ∈ U) (hx1 : x ∉ Icc 0 ℓ) (hx2 : x ∉ B) :
      1 ≤ r * |m (x + y * I)| := by
    obtain ⟨h1, -⟩ := h.mass _ hx (by rwa [hre]) (by rwa [hre])
    calc 1 = r * r⁻¹ := (mul_inv_cancel₀ hr.ne').symm
      _ ≤ r * |m (x + y * I)| := by gcongr; exact h1.trans (le_abs_self _)
  have hRK {x : ℝ} (hx : (x + y * I : ℂ) ∈ U) (hx1 : x ∉ Icc 0 ℓ) :
      ‖(S (x + y * I) - wallsTerm ℓ p q m c (x + y * I)) (u x)‖ ^ 2 ≤ K ^ 2 * ‖u x‖ ^ 2 := by
    rw [← mul_pow]
    gcongr
    rw [sub_apply]
    rcases lt_or_ge x 0 with hx0 | hx0
    · rw [h.wallsTerm_left hℓ hx (by rw [hre]; exact hx0.trans hℓ), wallTerm_apply]
      exact h.left _ hx (by rwa [hre]) _
    · have hxℓ : ℓ < x := not_le.1 fun h' => hx1 ⟨hx0, h'⟩
      rw [h.wallsTerm_right hℓ hx (by rw [hre]; exact hℓ.trans hxℓ), wallTerm_apply]
      simpa using h.right _ hx (by rwa [hre]) (u x)
  refine ⟨?_, ?_, ?_⟩
  · refine (h.integral_le hU hK hr hℓ hu huc hus hM hm (a := 1) (b := 1) (d := r)
      (fun x => by positivity) (fun x hx => by simp [hx]) zero_le_one zero_le_one hr.le ?_ ?_
      ?_).trans_eq (by ring)
    · exact fun x _ _ => (one_mul _).ge
    · exact fun x _ _ _ => le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_right (by positivity))
    · exact fun x hx hx1 hx2 => le_mul_of_one_le_left (by positivity) (hmr hx hx1 hx2)
  · refine (h.integral_le hU hK hr hℓ hu huc hus hM hm (a := 0) (b := 3 * κ * K / r) (d := κ)
      (fun x => by positivity) (fun x hx => by simp [hx]) le_rfl (by positivity) hκ ?_ ?_
      ?_).trans_eq (by field_simp; ring)
    · intro x hx hx1
      refine (h.abs_inner_fderiv_wallsTerm_le hU hℓ hx _).trans_eq ?_
      obtain ⟨h1, h2⟩ := h.fderiv_eq_zero hU hx (by rwa [hre])
      simp [h1, h2]
    · intro x hx hx1 hx2
      refine (h.abs_inner_fderiv_wallsTerm_le hU hℓ hx _).trans
        (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      obtain ⟨-, -, h1, h2⟩ := h.layer _ hx (by rwa [hre])
      calc _ ≤ 2 * (κ * K / r) + κ * (K / r + |m (x + y * I)|) := by gcongr
        _ = _ := by ring
    · intro x hx hx1 hx2
      refine (h.abs_inner_fderiv_wallsTerm_le hU hℓ hx _).trans ?_
      obtain ⟨-, -, h1, h2⟩ := h.mass _ hx (by rwa [hre]) (by rwa [hre])
      rw [h2, abs_zero, mul_zero, zero_add]
      gcongr
      exact h1.trans (by gcongr; exact le_abs_self _)
  · refine (h.integral_le hU hK hr hℓ hu huc hus hM hm (a := κ ^ 2) (b := K ^ 2) (d := K ^ 2 * r)
      (fun x => by positivity) (fun x hx => by simp [hx]) (by positivity) (by positivity)
      (by positivity) ?_ ?_ ?_).trans_eq (by ring)
    · intro x hx hx1
      obtain ⟨h1, h2, h3⟩ := h.page _ hx (by rwa [hre])
      rw [← mul_pow]
      gcongr
      have h4 : wallsTerm ℓ p q m c (x + y * I) = 0 := by
        rw [wallsTerm]
        split_ifs <;> simp [h1, h2, wallTerm_zero]
      rw [h4, sub_zero]
      exact (S _).le_of_opNorm_le h3 _
    · intro x hx hx1 hx2
      refine (hRK hx hx1).trans ?_
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    · intro x hx hx1 hx2
      refine (hRK hx hx1).trans ?_
      gcongr
      rw [mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (hmr hx hx1 hx2)

/-- **Estimates with a weight** from those on the horizontal lines. -/
theorem integral_weight_le (h : IsWalled K κ ℓ r p q U B m c S) (hU : IsOpen U) (hℓ : 0 < ℓ)
    {N w : ℂ → ℂ} {ρ : ℂ → ℝ} {τ k : ℝ} (hτ : |τ| = 1) (hk : 0 ≤ k) (hN : ContinuousOn N U)
    (hNτ : ∀ z ∈ U, ‖N z - τ‖ ≤ 1 / 8) (hρ : ContinuousOn ρ U)
    (hu : ∀ (y : ℝ) (u : ℝ → ℂ), ContDiff ℝ ∞ u → HasCompactSupport u →
      (∀ x ∈ tsupport u, (x + y * I : ℂ) ∈ U) →
        let E := ∫ x : ℝ, ‖I * deriv u x + wallsTerm ℓ p q m c (x + y * I) (u x)‖ ^ 2
        ∫ x : ℝ, ρ (x + y * I) * ‖u x‖ ^ 2 ≤ k * E ∧
          ∫ x : ℝ, |⟪u x, fderiv ℝ (wallsTerm ℓ p q m c) (x + y * I) I (u x)⟫| ≤ E / 4 ∧
            ∫ x : ℝ, ‖(S (x + y * I) - wallsTerm ℓ p q m c (x + y * I)) (u x)‖ ^ 2 ≤ E / 64)
    (hw : IsPlaneTest U w) : ∫ z, ρ z * ‖w z‖ ^ 2 ≤
      4 * k * ∫ z, ‖N z * fderiv ℝ w z I + I * fderiv ℝ w z 1 + S z (w z)‖ ^ 2 := by
  have hS := h.contDiffOn_wallsTerm hU hℓ
  refine (integral_norm_sq_le_of_slices hU hτ hk hS (h.continuousOn.sub hS.continuousOn) hN hρ
    (fun z _ a b => ?_) hNτ hu hw).trans_eq
    (congrArg _ (integral_congr_ae (.of_forall fun z => ?_)))
  · rw [wallsTerm]
    split_ifs <;> exact inner_wallTerm ..
  · simp [add_assoc]

end IsWalled

/-- **Walls on the horizontal lines.** -/
theorem exists_slice_le_of_walls {K θ : ℝ} (hK : 0 < K) (hθ : 0 < θ) :
    ∃ c₀ > 0, ∃ D : ℝ, 0 < D ∧ ∀ κ ℓ : ℝ, 0 ≤ κ → 0 < ℓ → κ * ℓ ≤ c₀ → ∃ r₀ > 0, ∀ {r : ℝ} {p q : ℂ}
      {U : Set ℂ} {B : Set ℝ} {m c : ℂ → ℝ} {S : ℂ → ℂ →L[ℝ] ℂ}, 0 < r → r ≤ r₀ → IsOpen U →
      IsWalled K κ ℓ r p q U B m c S → (θ ≤ ‖p - q‖ ∨ ∀ z ∈ U, z.re < ℓ) → ∀ (y : ℝ) (u : ℝ → ℂ),
      ContDiff ℝ ∞ u → HasCompactSupport u → (∀ x ∈ tsupport u, (x + y * I : ℂ) ∈ U) →
        let E := ∫ x : ℝ, ‖I * deriv u x + wallsTerm ℓ p q m c (x + y * I) (u x)‖ ^ 2
        (∀ x, ‖u x‖ ^ 2 ≤ D * ℓ * E) ∧ ∫ x, ‖u x‖ ^ 2 ≤ 2 * D * ℓ ^ 2 * E ∧
          ∫ x : ℝ, |m (x + y * I)| * ‖u x‖ ^ 2 ≤ D * ℓ * E ∧
          ∫ x : ℝ, |⟪u x, fderiv ℝ (wallsTerm ℓ p q m c) (x + y * I) I (u x)⟫| ≤ E / 4 ∧
            ∫ x : ℝ, ‖(S (x + y * I) - wallsTerm ℓ p q m c (x + y * I)) (u x)‖ ^ 2 ≤ E / 64 := by
  obtain ⟨C, hC⟩ := exists_norm_sq_le_of_walls hK hθ
  have hD : 0 < max C 1 := one_pos.trans_le (le_max_right C 1)
  set D := max C 1
  refine ⟨1 / (16 * D * (3 * K ^ 2 + 1)), by positivity, D, hD, fun κ ℓ hκ hℓ hκℓ => ?_⟩
  obtain ⟨r₁, hr₁, hC⟩ := hC ℓ hℓ
  refine ⟨min r₁ (min (ℓ / (K + 1)) (1 / (128 * K ^ 2 * (K + 1) * ℓ * D))), by positivity, ?_⟩
  intro r p q U B m c S hr hr₀ hU h hpq y u hu huc hus E
  have hr2 : (K + 1) * r ≤ ℓ := by
    have := hr₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀' (by positivity)] at this
  have hr3 : r * (128 * K ^ 2 * (K + 1) * ℓ * D) ≤ 1 := by
    have := hr₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  rw [le_div_iff₀ (by positivity)] at hκℓ
  have hE : 0 ≤ E := integral_nonneg fun x => by positivity
  have hre (x : ℝ) : (x + y * I : ℂ).re = x := by simp
  have hV : ContinuousOn (fun x : ℝ => (x + y * I : ℂ)) {x : ℝ | (x + y * I : ℂ) ∈ U} := by fun_prop
  have h0 {x : ℝ} (hx : (x + y * I : ℂ) ∉ U) : u x = 0 ∧ deriv u x = 0 := by
    have hx' : x ∉ tsupport u := fun h => hx (hus x h)
    exact ⟨image_eq_zero_of_notMem_tsupport hx', image_eq_zero_of_notMem_tsupport fun h =>
      hx' (tsupport_deriv_subset h)⟩
  have h12 : (∀ x, ‖u x‖ ^ 2 ≤ C * ℓ * E) ∧
      ∫ x : ℝ, |m (x + y * I)| * ‖u x‖ ^ 2 ≤ C * ℓ * E := by
    refine hC (V := {x : ℝ | (x + y * I : ℂ) ∈ U}) (B := B) (p := p) (q := q)
      (c := fun x => c (x + y * I)) hr (hr₀.trans (min_le_left _ _)) h.measurableSet h.volume_le
      h.norm_left h.norm_right (h.contDiffOn_mass.continuousOn.comp hV fun x hx => hx)
      (h.contDiffOn_shear.continuousOn.comp hV fun x hx => hx) (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx hx1 hx2 => ?_) hu huc hus (hpq.imp_right fun hq x hx => ?_) (fun x hx => ?_)
      (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨h1, h2, -⟩ := h.page _ hx.1 (by rw [hre]; exact hx.2)
      exact ⟨h1, h2⟩
    · obtain ⟨h1, h2, -⟩ := h.layer _ hx.1 (by rw [hre]; exact hx.2)
      exact ⟨h1, h2⟩
    · obtain ⟨h1, h2, -⟩ := h.mass _ hx (by rwa [hre]) (by rwa [hre])
      exact ⟨h1, h2⟩
    · exact (h0 fun h' => ((hq _ h').trans_le hx).ne (hre x)).1
    · by_cases hxU : (x + y * I : ℂ) ∈ U
      · rw [h.wallsTerm_left hℓ hxU (by rw [hre]; exact hx.trans hℓ), wallTerm_apply]
        ring
      · simp [h0 hxU]
    · by_cases hxU : (x + y * I : ℂ) ∈ U
      · obtain ⟨h1, h2, -⟩ := h.page _ hxU (by rwa [hre])
        rw [wallsTerm]
        split_ifs <;> simp [h1, h2, wallTerm_zero]
      · simp [h0 hxU]
    · by_cases hxU : (x + y * I : ℂ) ∈ U
      · rw [h.wallsTerm_right hℓ hxU (by rw [hre]; exact hℓ.trans hx), wallTerm_apply]
        push_cast
        ring
      · simp [h0 hxU]
  have hCD : C * ℓ * E ≤ D * ℓ * E := by
    gcongr
    exact le_max_left C 1
  obtain ⟨h1, h2, h3⟩ := h.integral_slice_le hU hK hκ hr hℓ hu.continuous huc hus
    (fun x => (h12.1 x).trans hCD) (h12.2.trans hCD)
  refine ⟨fun x => (h12.1 x).trans hCD, h1.trans ?_, h12.2.trans hCD, h2.trans ?_, h3.trans ?_⟩
  · calc (ℓ + (K + 1) * r) * (D * ℓ * E) ≤ (ℓ + ℓ) * (D * ℓ * E) := by gcongr
      _ = _ := by ring
  · calc κ * (3 * K ^ 2 + 1) * (D * ℓ * E) =
          κ * ℓ * (16 * D * (3 * K ^ 2 + 1)) * (E / 16) := by ring
      _ ≤ 1 * (E / 16) := by gcongr
      _ ≤ E / 4 := by linarith
  · have h4 : κ * ℓ * D ≤ 1 / 16 := by
      have : κ * ℓ * D * 1 ≤ κ * ℓ * D * (3 * K ^ 2 + 1) := by gcongr; nlinarith
      linarith
    have h5 : κ * ℓ ≤ 1 / 16 := by
      have : κ * ℓ * 1 ≤ κ * ℓ * D := by gcongr; exact le_max_right C 1
      linarith
    have h6 : κ * ℓ * (κ * ℓ * D) ≤ 1 / 16 * (1 / 16) := by gcongr
    calc (κ ^ 2 * ℓ + K ^ 2 * (K + 1) * r) * (D * ℓ * E) =
          (κ * ℓ * (κ * ℓ * D) + r * (128 * K ^ 2 * (K + 1) * ℓ * D) / 128) * E := by ring
      _ ≤ (1 / 16 * (1 / 16) + 1 / 128) * E := by gcongr
      _ ≤ E / 64 := by linarith

/-- **Walls in the plane.** Between two edges at the distance `ℓ` the elliptic equation with
bounded coefficients and with walls behind the edges has an inverse of size `ℓ`, if the directions
at the edges are different, or if there is only one edge. -/
theorem exists_integral_norm_sq_le_of_walls {K θ : ℝ} (hK : 0 < K) (hθ : 0 < θ) :
    ∃ c₀ > 0, ∃ C : ℝ, ∀ κ ℓ : ℝ, 0 ≤ κ → 0 < ℓ → κ * ℓ ≤ c₀ → ∃ r₀ > 0, ∀ {r τ : ℝ} {p q : ℂ}
      {U : Set ℂ} {B : Set ℝ} {m c : ℂ → ℝ} {S : ℂ → ℂ →L[ℝ] ℂ} {N w : ℂ → ℂ}, 0 < r → r ≤ r₀ →
      IsOpen U → IsWalled K κ ℓ r p q U B m c S → (θ ≤ ‖p - q‖ ∨ ∀ z ∈ U, z.re < ℓ) → |τ| = 1 →
      ContinuousOn N U → (∀ z ∈ U, ‖N z - τ‖ ≤ 1 / 8) → IsPlaneTest U w →
        let E := ∫ z, ‖N z * fderiv ℝ w z I + I * fderiv ℝ w z 1 + S z (w z)‖ ^ 2
        ∫ z, ‖w z‖ ^ 2 ≤ C * ℓ ^ 2 * E ∧ ∫ z, |m z| * ‖w z‖ ^ 2 ≤ C * ℓ * E := by
  obtain ⟨c₀, hc₀, D, hD, hC⟩ := exists_slice_le_of_walls hK hθ
  refine ⟨c₀, hc₀, 8 * D, fun κ ℓ hκ hℓ hκℓ => ?_⟩
  obtain ⟨r₀, hr₀, hC⟩ := hC κ ℓ hκ hℓ hκℓ
  refine ⟨r₀, hr₀, fun {r τ p q U B m c S N w} hr hr0 hU h hpq hτ hN hNτ hw => ?_⟩
  have h1 := h.integral_weight_le hU hℓ (k := 2 * D * ℓ ^ 2) hτ (by positivity) hN hNτ
    (ρ := fun _ => 1) continuousOn_const (fun y u hu huc hus => ?_) hw
  have h2 := h.integral_weight_le hU hℓ (k := D * ℓ) hτ (by positivity) hN hNτ
    h.contDiffOn_mass.continuousOn.abs
    (fun y u hu huc hus => (hC hr hr0 hU h hpq y u hu huc hus).2.2) hw
  · simp only [one_mul] at h1
    refine ⟨h1.trans_eq (by ring), h2.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
    · linarith [mul_pos hD hℓ]
    · exact integral_nonneg fun z => by positivity
  · obtain ⟨-, h1, -, h2⟩ := hC hr hr0 hU h hpq y u hu huc hus
    exact ⟨by simpa only [one_mul] using h1, h2⟩

end SeibergWitten.DiscSurface
