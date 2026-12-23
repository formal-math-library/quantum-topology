import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SphereCritical
import Canon.Other.Proofs.Lemmas.Knot.Closure.Planar
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Monotone arcs on a sphere without saddles

A function with at most two critical points on the unit sphere rises along an arc between any two
regular points of different values, and the arc may avoid any given point off its ends: a flow
shifts the values between the extremes at unit rate, and in a chart with a pole at the minimum the
paths round the maximum are made monotone by it.

## Main statements

* `Canon.BridgeSphere.exists_levelShift`: the flow at unit rate.
* `Canon.BridgeSphere.exists_monotone_arc`: the arc.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Real Function Filter

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {h : E → ℝ}

/-- Where no point of the band is critical, a flow along the sphere raises the values at unit
rate. -/
theorem exists_levelShift (hh : ContDiff ℝ ∞ h) {l r : ℝ}
    (hreg : ∀ x, ‖x‖ = 1 → h x ∈ Icc l r → x ∉ sphereCritical h) :
    ∃ Φ : ℝ → E → E, ContDiff ℝ ∞ (uncurry Φ) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧ ∀ (s : ℝ) (x : E), ‖x‖ = 1 →
        ‖Φ s x‖ = 1 ∧ (h x ∈ Icc l r → h x + s ∈ Icc l r → h (Φ s x) = h x + s) := by
  set grad : E → E := fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ h x)
  have hgrad : ∀ x v, fderiv ℝ h x v = ⟪grad x, v⟫ := fun x v =>
    (InnerProductSpace.toDual_symm_apply).symm
  have hgs : ContDiff ℝ ∞ grad :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
      (hh.fderiv_right (by simp))
  set T : E → E := fun x => ⟪x, x⟫ • grad x - ⟪x, grad x⟫ • x
  have hTs : ContDiff ℝ ∞ T :=
    ((contDiff_id.inner ℝ contDiff_id).smul hgs).sub
      ((contDiff_id.inner ℝ hgs).smul contDiff_id)
  set D : E → ℝ := fun x => ⟪grad x, T x⟫
  have hDs : ContDiff ℝ ∞ D := hgs.inner ℝ hTs
  have hperp : ∀ x, ⟪x, T x⟫ = 0 := fun x => by
    simp only [T, inner_sub_right, real_inner_smul_right]; ring
  have hD : ∀ x, ‖x‖ = 1 → D x = ⟪T x, T x⟫ := fun x hx => by
    simp only [D, T, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq x, hx, real_inner_comm x (grad x)]
    ring
  set S := {x : E | ‖x‖ = 1 ∧ h x ∈ Icc l r}
  have hS : IsCompact S := (isCompact_sphere (0 : E) 1).of_isClosed_subset
    ((isClosed_eq continuous_norm continuous_const).inter (isClosed_Icc.preimage hh.continuous))
    fun x hx => mem_sphere_zero_iff_norm.2 hx.1
  obtain ⟨d, hd, hdS⟩ : ∃ d > (0 : ℝ), ∀ x ∈ S, d ≤ D x :=
    hS.exists_forall_le' hDs.continuous.continuousOn fun x hx => by
      rw [hD x hx.1]
      refine real_inner_self_pos.2 fun h0 => hreg x hx.1 hx.2 ?_
      refine (mem_sphereCritical_iff (hh.differentiable (by simp))).2 ⟨hx.1, fun v hv => ?_⟩
      have e : grad x = ⟪x, grad x⟫ • x := by
        have := sub_eq_zero.1 h0
        rwa [real_inner_self_eq_norm_sq, hx.1, one_pow, one_smul] at this
      rw [hgrad, e, real_inner_smul_left, hv, mul_zero]
  -- the reciprocal, cut off below half the bound
  set κ : ℝ → ℝ := fun z => smoothTransition ((z - d / 2) / (d / 2)) / z
  have hκs : ContDiff ℝ ∞ κ := contDiff_iff_contDiffAt.2 fun z => by
    rcases lt_or_ge z (d / 2) with hz | hz
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hz] with y hy
      simp [κ, smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (le_of_lt hy)) (half_pos hd).le)]
    · exact ((smoothTransition.contDiff.comp (by fun_prop)).contDiffAt).div contDiffAt_id
        (show (0 : ℝ) < id z by simpa using (half_pos hd).trans_le hz).ne'
  have hκ : ∀ z, z * κ z ∈ Icc (0 : ℝ) 1 ∧ (d ≤ z → z * κ z = 1) := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [κ, hd]
    simp only [κ, mul_div_cancel₀ _ hz]
    exact ⟨⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
      fun h => smoothTransition.one_of_one_le ((one_le_div (half_pos hd)).2 (by linarith))⟩
  set V : E → E := fun x => (Knot.plateau 1 2 (‖x‖ ^ 2) * κ (D x)) • T x
  have hVs : ContDiff ℝ ∞ V :=
    (((Knot.contDiff_plateau _ _).comp (contDiff_norm_sq ℝ)).mul (hκs.comp hDs)).smul hTs
  have hVc : HasCompactSupport V :=
    HasCompactSupport.intro (isCompact_closedBall 0 2) fun x hx => by
      rw [mem_closedBall_zero_iff, not_le] at hx
      simp [V, Knot.plateau_eq_zero (a := 1) (b := 2) (t := ‖x‖ ^ 2) zero_le_one one_lt_two
        (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith)]
  obtain ⟨B, hB⟩ := hVc.exists_bound_of_continuous hVs.continuous
  obtain ⟨K, hK⟩ := (hVs.of_le (by simp) : ContDiff ℝ 1 V).lipschitzWith_of_hasCompactSupport hVc
    one_ne_zero
  obtain ⟨Φ, hΦs, hΦ0, hΦa, hΦ⟩ := exists_smoothFlow hK
    (L := ⟨max B 0, le_max_right _ _⟩) (fun x => (hB x).trans (le_max_left _ _)) hVs
  refine ⟨Φ, hΦs, hΦ0, hΦa, fun s x hx => ?_⟩
  have hn : ∀ u, ‖Φ u x‖ = 1 := fun u => by
    have hd : ∀ u, HasDerivAt (fun u => ‖Φ u x‖ ^ 2) 0 u := fun u =>
      (hΦ x u).norm_sq.congr_deriv (by simp [V, real_inner_smul_right, hperp])
    have := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) u 0
    simpa [hΦ0, hx, sq_eq_one_iff, (neg_one_lt_zero.trans_le (norm_nonneg _)).ne'] using this
  refine ⟨hn s, fun hxS hsS => ?_⟩
  set g := fun u => h (Φ u x)
  have hg : ∀ u, HasDerivAt g (D (Φ u x) * κ (D (Φ u x))) u := fun u =>
    (((hh.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt u (hΦ x u)).congr_deriv (by
      simp [V, hgrad, real_inner_smul_right, hn u, D,
        Knot.plateau_eq_one (a := 1) (b := 2) zero_le_one one_lt_two (abs_one (α := ℝ)).le]
      ring)
  have hgd : Differentiable ℝ g := fun u => (hg u).differentiableAt
  have hmono : Monotone g := monotone_of_deriv_nonneg hgd fun u => by
    rw [(hg u).deriv]; exact (hκ _).1.1
  have hlip : Antitone fun u => g u - u := antitone_of_deriv_nonpos (hgd.sub differentiable_id)
    fun u => by
      rw [(show HasDerivAt (fun u => g u - u) _ u from (hg u).sub (hasDerivAt_id u)).deriv]
      linarith [(hκ (D (Φ u x))).1.2]
  have g0 : g 0 = h x := by simp [g, hΦ0]
  have hband : ∀ u ∈ uIcc 0 s, g u ∈ Icc l r := fun u hu => by
    rcases le_total 0 s with hs | hs
    · rw [uIcc_of_le hs] at hu
      have h1 := hmono hu.1; have h2 := hlip hu.1
      simp only [g0, sub_zero] at h1 h2
      exact ⟨by linarith [hxS.1], by linarith [hu.2, hsS.2]⟩
    · rw [uIcc_of_ge hs] at hu
      have h1 := hmono hu.2; have h2 := hlip hu.2
      simp only [g0, sub_zero] at h1 h2
      exact ⟨by linarith [hu.1, hsS.1], by linarith [hxS.2]⟩
  have hgen : ∀ u ∈ uIcc 0 s, HasDerivAt (fun u => g u - u) 0 u := fun u hu =>
    ((hg u).sub (hasDerivAt_id u)).congr_deriv (by
      rw [(hκ _).2 (hdS _ ⟨hn u, hband u hu⟩), sub_self])
  have hconst : ∀ u ∈ Icc (min 0 s) (max 0 s), g u - u = g (min 0 s) - min 0 s :=
    constant_of_has_deriv_right_zero (fun u hu => (hgen u hu).continuousAt.continuousWithinAt)
      fun u hu => (hgen u (Ico_subset_Icc_self hu)).hasDerivWithinAt
  have := (hconst 0 left_mem_uIcc).trans (hconst s right_mem_uIcc).symm
  simp only [g0, sub_zero] at this
  show g s = _
  linarith

/-- In logarithms, the paths from `z₀` to `z₁` that avoid zero, bulging by `lam`. -/
def bulge (z₀ z₁ : ℂ) (lam τ : ℝ) : ℂ :=
  ((1 - τ : ℝ) : ℂ) * Complex.log z₀ + (τ : ℂ) * Complex.log z₁ +
    ((lam * τ * (1 - τ) : ℝ) : ℂ) * Complex.I

lemma contDiff_bulge (z₀ z₁ : ℂ) : ContDiff ℝ ∞ (uncurry (bulge z₀ z₁)) :=
  (((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_snd)).mul contDiff_const).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).add
    ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_fst.mul contDiff_snd).mul (contDiff_const.sub contDiff_snd))).mul contDiff_const)

lemma exp_bulge_zero {z₀ : ℂ} (h : z₀ ≠ 0) (z₁ : ℂ) (lam : ℝ) :
    Complex.exp (bulge z₀ z₁ lam 0) = z₀ := by
  simp [bulge, Complex.exp_log h]

lemma exp_bulge_one (z₀ : ℂ) {z₁ : ℂ} (h : z₁ ≠ 0) (lam : ℝ) :
    Complex.exp (bulge z₀ z₁ lam 1) = z₁ := by
  simp [bulge, Complex.exp_log h]

/-- After one period of the bulge the path is back at the same point of its parameter. -/
lemma exp_bulge_period (z₀ z₁ : ℂ) {P τ : ℝ} (hP : P * (τ * (1 - τ)) = 2 * π) :
    Complex.exp (bulge z₀ z₁ P τ) = Complex.exp (bulge z₀ z₁ 0 τ) := by
  have e : bulge z₀ z₁ P τ = bulge z₀ z₁ 0 τ + 2 * π * Complex.I := by
    simp only [bulge, ← mul_assoc] at hP ⊢
    rw [hP]; push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Within one period the bulged paths differ at each parameter inside. -/
lemma exp_bulge_ne (z₀ z₁ : ℂ) {a b τ : ℝ} (h0 : 0 < (b - a) * (τ * (1 - τ)))
    (h1 : (b - a) * (τ * (1 - τ)) < 2 * π) :
    Complex.exp (bulge z₀ z₁ a τ) ≠ Complex.exp (bulge z₀ z₁ b τ) := fun h => by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have him := congrArg Complex.im hn
  simp [bulge] at him
  have e : (n : ℝ) * (2 * π) = -((b - a) * (τ * (1 - τ))) := by linear_combination -him
  have hn0 : (n : ℝ) < 0 := by nlinarith [pi_pos]
  have hn1 : (-1 : ℝ) < n := by nlinarith [pi_pos]
  norm_cast at hn0 hn1
  omega

/-- A continuous function with equal values at the ends of an interval takes one value at two
points less than the whole interval apart. -/
lemma exists_pair_eq {g : ℝ → ℝ} (hg : Continuous g) {P : ℝ} (hP : 0 < P) (hgP : g P = g 0) :
    ∃ a b, 0 ≤ a ∧ b ≤ P ∧ a < b ∧ b - a < P ∧ g a = g b := by
  rcases eq_or_ne (g 0) (g (P / 2)) with e | e
  · exact ⟨0, P / 2, le_rfl, by linarith, by linarith, by linarith, e⟩
  set m := (g 0 + g (P / 2)) / 2
  have hm : m ∈ uIcc (g 0) (g (P / 2)) := by
    rcases le_total (g 0) (g (P / 2)) with h | h <;> simp only [m] <;>
      [rw [uIcc_of_le h]; rw [uIcc_of_ge h]] <;> constructor <;> linarith
  obtain ⟨a, ha, ha'⟩ := intermediate_value_uIcc hg.continuousOn hm
  obtain ⟨b, hb, hb'⟩ := intermediate_value_uIcc (a := P) (b := P / 2) hg.continuousOn (hgP ▸ hm)
  rw [uIcc_of_le (by linarith)] at ha
  rw [uIcc_of_ge (by linarith)] at hb
  have hne : m ≠ g 0 ∧ m ≠ g (P / 2) := by
    constructor <;> intro h <;> apply e <;> simp only [m] at h <;> linarith
  have ha0 : 0 < a := ha.1.lt_of_ne fun h => hne.1 (by rw [h, ha'])
  have ha2 : a < P / 2 := ha.2.lt_of_ne fun h => hne.2 (by rw [← h, ha'])
  exact ⟨a, b, ha.1, hb.2, by linarith [hb.1], by linarith [hb.2], ha'.trans hb'.symm⟩

/-- The sphere less a point, charted by the complex numbers with a second point at zero. -/
lemma exists_punctured_chart {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    ∃ φ : ℂ → E, ContDiff ℝ ∞ φ ∧ (∀ z, ‖φ z‖ = 1) ∧ Injective φ ∧ (∀ z, φ z ≠ u) ∧ φ 0 = v ∧
      ∀ x, ‖x‖ = 1 → x ≠ u → ∃ z, φ z = x := by
  set N : E := !₂[0, 0, 1]
  have hN : ‖N‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [N, Fin.sum_univ_three]
  set R : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (N - u))ᗮ
  have hRN : R N = u := Submodule.reflection_sub (by rw [hN, hu])
  set φ : ℂ → E := fun z => R (sphereChart true (z.re, z.im))
  have hφs : ContDiff ℝ ∞ φ := R.toContinuousLinearEquiv.contDiff.comp
    ((contDiff_sphereChart true).comp (Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff))
  have hφn : ∀ z, ‖φ z‖ = 1 := fun z => by simp [φ, norm_sphereChart]
  have hφinj : Injective φ := fun z w e => by
    have := congrArg (sphereChartInv true) (R.injective e)
    rw [sphereChartInv_sphereChart, sphereChartInv_sphereChart] at this
    exact Complex.ext (congrArg Prod.fst this) (congrArg Prod.snd this)
  have hφu : ∀ z, φ z ≠ u := fun z e => by
    have e' := congrArg (fun x : E => x 2) (R.injective (e.trans hRN.symm))
    simp [sphereChart, N] at e'
    have h0 : 0 < 1 + z.re ^ 2 + z.im ^ 2 := by positivity
    field_simp at e'
    linarith
  have hφsurj : ∀ x, ‖x‖ = 1 → x ≠ u → ∃ z, φ z = x := fun x hx hxu => by
    have hx' : ‖R.symm x‖ = 1 := by simp [hx]
    have hne2 : 1 + (if true then (-1 : ℝ) else 1) * R.symm x 2 ≠ 0 := fun h0 => hxu <| by
      have h2 : R.symm x 2 = 1 := by simp at h0; linarith
      have hs : R.symm x 0 ^ 2 + R.symm x 1 ^ 2 + R.symm x 2 ^ 2 = 1 := by
        rw [← Tie.norm_sq_coords, hx', one_pow]
      have : R.symm x = N := by
        ext i; fin_cases i <;> simp [N, h2] <;> nlinarith
      rw [← hRN, ← this, R.apply_symm_apply]
    refine ⟨⟨(sphereChartInv true (R.symm x)).1, (sphereChartInv true (R.symm x)).2⟩, ?_⟩
    show R (sphereChart true (sphereChartInv true (R.symm x))) = x
    rw [sphereChart_sphereChartInv true hx' hne2, R.apply_symm_apply]
  obtain ⟨c, hcv⟩ := hφsurj v hv (Ne.symm huv)
  exact ⟨fun z => φ (c + z), hφs.comp (contDiff_const.add contDiff_id), fun z => hφn _,
    fun z w e => add_left_cancel (hφinj e), fun z => hφu _, by simpa using hcv,
    fun x hx hxu => (hφsurj x hx hxu).imp' (fun z => z - c) fun z e => by simpa using e⟩

/-- A function with at most two critical points on the sphere rises along an arc between regular
points of different values, avoiding a given point off its ends. -/
theorem exists_monotone_arc (hh : ContDiff ℝ ∞ h) (hfin : (sphereCritical h).Finite)
    (hc : (sphereCritical h).ncard ≤ 2) {p q pole : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpc : ∀ x ∈ sphereCritical h, h x ≠ h p) (hqc : ∀ x ∈ sphereCritical h, h x ≠ h q)
    (hpq : h p < h q) (hop : pole ≠ p) (hoq : pole ≠ q) :
    ∃ γ : ℝ → E, ContDiff ℝ ∞ γ ∧ (∀ θ, ‖γ θ‖ = 1) ∧ γ (-1) = p ∧ γ 1 = q ∧
      ∀ θ ∈ Icc (-1 : ℝ) 1, 0 < deriv (h ∘ γ) θ ∧ γ θ ≠ pole := by
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  -- an extreme of the values on the sphere is critical
  have hext : ∀ x, ‖x‖ = 1 → ((∀ y, ‖y‖ = 1 → h x ≤ h y) ∨ ∀ y, ‖y‖ = 1 → h y ≤ h x) →
      x ∈ sphereCritical h := fun x hx hxy => by
    obtain ⟨s, y, rfl⟩ : ∃ s y, sphereChart s y = x :=
      let ⟨s, hs⟩ := exists_sphereChart_den_pos x
      ⟨s, _, sphereChart_sphereChartInv s hx hs.ne'⟩
    refine (fderiv_comp_sphereChart_eq_zero_iff_mem hd s y).1 ?_
    rcases hxy with hxy | hxy
    · exact IsLocalMin.fderiv_eq_zero
        (Eventually.of_forall fun z => hxy _ (norm_sphereChart s z))
    · exact IsLocalMax.fderiv_eq_zero
        (Eventually.of_forall fun z => hxy _ (norm_sphereChart s z))
  have hne : (Metric.sphere (0 : E) 1).Nonempty := ⟨p, mem_sphere_zero_iff_norm.2 hp⟩
  obtain ⟨u, hu, humin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hd.continuous.continuousOn
  obtain ⟨v, hv, hvmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn hne hd.continuous.continuousOn
  rw [mem_sphere_zero_iff_norm] at hu hv
  have hmin : ∀ y, ‖y‖ = 1 → h u ≤ h y := fun y hy => humin (mem_sphere_zero_iff_norm.2 hy)
  have hmax : ∀ y, ‖y‖ = 1 → h y ≤ h v := fun y hy => hvmax (mem_sphere_zero_iff_norm.2 hy)
  have huC := hext u hu (.inl hmin)
  have hvC := hext v hv (.inr hmax)
  have hup : h u < h p := (hmin p hp).lt_of_ne (hpc u huC)
  have hqv : h q < h v := (hmax q hq).lt_of_ne (hqc v hvC).symm
  have huv : u ≠ v := fun e => by rw [e] at hup; linarith
  have hC : ∀ x ∈ sphereCritical h, x = u ∨ x = v := fun x hx => by
    by_contra hcon
    rw [not_or] at hcon
    have : ({x, u, v} : Set E).ncard ≤ 2 := (ncard_le_ncard (by
      rintro y (rfl | rfl | rfl) <;> assumption) hfin).trans hc
    rw [ncard_insert_of_notMem (by simp [hcon.1, hcon.2]), ncard_pair huv] at this
    omega
  have hlevel : ∀ x, ‖x‖ = 1 → x ≠ u → x ≠ v → h u < h x ∧ h x < h v := fun x hx h1 h2 => by
    refine ⟨(hmin x hx).lt_of_ne fun e => ?_, (hmax x hx).lt_of_ne fun e => ?_⟩
    · exact (hC x (hext x hx (.inl fun y hy => e ▸ hmin y hy))).elim h1 h2
    · exact (hC x (hext x hx (.inr fun y hy => e ▸ hmax y hy))).elim h1 h2
  obtain ⟨φ, hφs, hφn, hφinj, hφu, hφ0, hφsurj⟩ := exists_punctured_chart hu hv huv
  obtain ⟨zp, hzp⟩ := hφsurj p hp (fun e => by rw [e] at hup; linarith)
  obtain ⟨zq, hzq⟩ := hφsurj q hq (fun e => by rw [e] at hpq; linarith [hmin p hp])
  have hzp0 : zp ≠ 0 := fun e => by rw [e, hφ0] at hzp; rw [← hzp] at hpq; linarith
  have hzq0 : zq ≠ 0 := fun e => by rw [e, hφ0] at hzq; rw [← hzq] at hqv; linarith
  -- the paths round the maximum
  set ρ : ℝ → ℝ → E := fun lam τ => φ (Complex.exp (bulge zp zq lam τ))
  have hρs : ContDiff ℝ ∞ (uncurry ρ) :=
    hφs.comp (contDiff_bulge _ _).cexp
  have hρn : ∀ lam τ, ‖ρ lam τ‖ = 1 := fun lam τ => hφn _
  have hρ0 : ∀ lam, ρ lam 0 = p := fun lam => by
    simp [ρ, exp_bulge_zero hzp0, hzp]
  have hρ1 : ∀ lam, ρ lam 1 = q := fun lam => by
    simp [ρ, exp_bulge_one _ hzq0, hzq]
  have hρlev : ∀ lam τ, h u < h (ρ lam τ) ∧ h (ρ lam τ) < h v := fun lam τ =>
    hlevel _ (hρn _ _) (hφu _) fun e => by
      exact Complex.exp_ne_zero _ (hφinj (e.trans hφ0.symm))
  -- at which level the given point lies
  set τ₀ := (h pole - h p) / (h q - h p)
  set Λ := 2 * π / |τ₀ * (1 - τ₀)| + 1
  set S := uncurry (fun lam τ => h (ρ lam τ)) '' (Icc (0 : ℝ) Λ ×ˢ Icc (0 : ℝ) 1)
  have hSc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image
    (hd.continuous.comp hρs.continuous)
  have hΛ : 0 ≤ Λ := by positivity
  obtain ⟨l, hl, hlS⟩ := hSc.exists_forall_le' continuous_id.continuousOn (a := h u) fun x hx => by
    obtain ⟨⟨lam, τ⟩, -, rfl⟩ := hx
    exact (hρlev lam τ).1
  obtain ⟨r', hr', hrS⟩ := hSc.exists_forall_le' continuous_neg.continuousOn (a := -h v)
    fun x hx => by
      obtain ⟨⟨lam, τ⟩, -, rfl⟩ := hx
      exact neg_lt_neg (hρlev lam τ).2
  obtain ⟨Φ, hΦs, hΦ0, hΦa, hΦ⟩ := exists_levelShift hh (l := l) (r := -r') fun x hx hxS hxc => by
    rcases hC x hxc with rfl | rfl
    · linarith [hxS.1]
    · linarith [hxS.2]
  have hin : ∀ lam ∈ Icc (0 : ℝ) Λ, ∀ τ ∈ Icc (0 : ℝ) 1, h (ρ lam τ) ∈ Icc l (-r') :=
    fun lam hlam τ hτ => by
      have hmem : h (ρ lam τ) ∈ S := ⟨(lam, τ), ⟨hlam, hτ⟩, rfl⟩
      exact ⟨hlS _ hmem, by linarith [hrS _ hmem]⟩
  have hpS := hin 0 ⟨le_rfl, hΛ⟩ 0 (by norm_num)
  have hqS := hin 0 ⟨le_rfl, hΛ⟩ 1 (by norm_num)
  rw [hρ0] at hpS; rw [hρ1] at hqS
  set lev : ℝ → ℝ := fun τ => h p + (h q - h p) * τ
  set μ : ℝ → ℝ → E := fun lam τ => Φ (lev τ - h (ρ lam τ)) (ρ lam τ)
  have hμn : ∀ lam τ, ‖μ lam τ‖ = 1 := fun lam τ => (hΦ _ _ (hρn _ _)).1
  have hμlev : ∀ lam ∈ Icc (0 : ℝ) Λ, ∀ τ ∈ Icc (0 : ℝ) 1, h (μ lam τ) = lev τ := by
    intro lam hlam τ hτ
    have hl' : lev τ ∈ Icc l (-r') :=
      ⟨by nlinarith [hτ.1, hpS.1], by nlinarith [hτ.2, hqS.2]⟩
    rw [(hΦ _ _ (hρn _ _)).2 (hin lam hlam τ hτ) (by rwa [add_sub_cancel])]
    ring
  -- a path that misses the point
  obtain ⟨lam, hlam, hmiss⟩ : ∃ lam ∈ Icc (0 : ℝ) Λ, ∀ τ ∈ Icc (0 : ℝ) 1, μ lam τ ≠ pole := by
    have hτeq : ∀ lam ∈ Icc (0 : ℝ) Λ, ∀ τ ∈ Icc (0 : ℝ) 1, μ lam τ = pole → τ = τ₀ := by
      intro lam hlam τ hτ e
      have := hμlev lam hlam τ hτ
      rw [e] at this
      simp only [τ₀, this, lev]
      field_simp [(sub_pos.2 hpq).ne']
      ring
    by_cases hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1
    swap
    · refine ⟨0, ⟨le_rfl, hΛ⟩, fun τ hτ e => ?_⟩
      have := hτeq 0 ⟨le_rfl, hΛ⟩ τ hτ e
      rcases hτ.1.eq_or_lt with h0 | h0
      · subst h0; simp [μ, lev, hρ0, hΦ0] at e; exact hop e.symm
      rcases hτ.2.eq_or_lt with h1 | h1
      · subst h1; simp [μ, lev, hρ1, hΦ0] at e; exact hoq e.symm
      exact hτ₀ (this ▸ ⟨h0, h1⟩)
    obtain ⟨hτ0, hτ1⟩ := hτ₀
    have hk : 0 < τ₀ * (1 - τ₀) := mul_pos hτ0 (by linarith)
    set P := 2 * π / (τ₀ * (1 - τ₀))
    have hP : 0 < P := by positivity
    have hPΛ : P ≤ Λ := by
      show P ≤ 2 * π / |τ₀ * (1 - τ₀)| + 1
      rw [abs_of_pos hk]; exact le_add_of_nonneg_right zero_le_one
    -- two paths through different points of one level
    obtain ⟨a, b, ha, hb, hab, habP, habh⟩ := exists_pair_eq (g := fun lam => h (ρ lam τ₀))
      (hd.continuous.comp (hρs.continuous.comp (continuous_id.prodMk continuous_const))) hP
      (by simp only [ρ]; rw [exp_bulge_period _ _ (div_mul_cancel₀ _ hk.ne')])
    by_contra hcon
    push Not at hcon
    obtain ⟨τa, hτa, ea⟩ := hcon a ⟨ha, by linarith⟩
    obtain ⟨τb, hτb, eb⟩ := hcon b ⟨by linarith, by linarith⟩
    rw [hτeq a ⟨ha, by linarith⟩ τa hτa ea] at ea
    rw [hτeq b ⟨by linarith, by linarith⟩ τb hτb eb] at eb
    have hback : ∀ s x, Φ (-s) (Φ s x) = x := fun s x => by
      rw [← hΦa, neg_add_cancel, hΦ0]
    have heq : ρ a τ₀ = ρ b τ₀ := by
      have := congrArg (Φ (-(lev τ₀ - h (ρ a τ₀)))) (ea.trans eb.symm)
      simp only [μ] at this
      rwa [hback, habh, hback] at this
    exact exp_bulge_ne _ _ (mul_pos (sub_pos.2 hab) hk) ((lt_div_iff₀ hk).1 habP)
      (hφinj heq)
  -- the arc
  set γ : ℝ → E := fun θ => μ lam ((θ + 1) / 2)
  have hγs : ContDiff ℝ ∞ γ := by
    have hτ : ContDiff ℝ ∞ fun θ : ℝ => (θ + 1) / 2 := by fun_prop
    have hρ' := hρs.comp (contDiff_const (c := lam).prodMk hτ)
    exact hΦs.comp (((contDiff_const.add (contDiff_const.mul hτ)).sub (hh.comp hρ')).prodMk hρ')
  refine ⟨γ, hγs, fun θ => hμn _ _, by simp [γ, μ, lev, hρ0, hΦ0],
    by simp [γ, μ, lev, hρ1, hΦ0], fun θ hθ => ⟨?_, hmiss _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩⟩
  have hev : EqOn (h ∘ γ) (fun θ => lev ((θ + 1) / 2)) (Icc (-1) 1) := fun y hy =>
    hμlev lam hlam _ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hder : HasDerivAt (fun θ => lev ((θ + 1) / 2)) ((h q - h p) / 2) θ := by
    exact ((((hasDerivAt_id θ).add_const 1).div_const 2).const_mul (h q - h p)).const_add (h p)
      |>.congr_deriv (by ring)
  have hco : DifferentiableAt ℝ (h ∘ γ) θ := (hh.comp hγs).differentiable (by simp) θ
  rw [(uniqueDiffOn_Icc (show (-1 : ℝ) < 1 by norm_num) θ hθ).eq_deriv _
    hco.hasDerivAt.hasDerivWithinAt (hder.hasDerivWithinAt.congr (fun y hy => hev hy) (hev hθ))]
  linarith

end Canon.BridgeSphere
