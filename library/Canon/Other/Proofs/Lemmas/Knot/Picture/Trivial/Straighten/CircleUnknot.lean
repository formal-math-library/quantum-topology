import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# A descending loop is unknotted

A closed curve over the plane that descends from a base point is moved, by changing its height
alone, to one with a single minimum and a single maximum of the height. Then at each height it has
two points, and turning the plane by an angle depending on the height makes the line through them
vertical: seen from the side such a curve is an embedded one.

## Main definitions

* `Canon.IsDescendingLoop`: a closed curve descending from the parameter zero;
* `Canon.pairSlope`: the slope of a curve between two parameters.

## Main results

* `Canon.IsDescendingLoop.exists_profile`: such a height and such an angle.
-/

noncomputable section

open Set Filter Topology Real Function
open scoped ContDiff

namespace Canon

/-- The slope of a curve between two parameters, its velocity if they are equal. -/
def pairSlope (p : ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  if q.1 = q.2 then deriv p q.1 else (q.1 - q.2)⁻¹ • (p q.1 - p q.2)

theorem sub_eq_smul_pairSlope (p : ℝ → ℂ) (a b : ℝ) :
    p a - p b = (a - b) • pairSlope p (a, b) := by
  by_cases h : a = b
  · simp [pairSlope, h]
  · rw [pairSlope, if_neg h, smul_smul, mul_inv_cancel₀ (sub_ne_zero.2 h), one_smul]

theorem continuous_pairSlope {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) : Continuous (pairSlope p) := by
  refine continuous_iff_continuousAt.2 fun ⟨a, b⟩ => ?_
  by_cases h : a = b
  swap
  · have hcont : ContinuousAt (fun q : ℝ × ℝ => (q.1 - q.2)⁻¹ • (p q.1 - p q.2)) (a, b) :=
      ((continuous_fst.sub continuous_snd).continuousAt.inv₀ (sub_ne_zero.2 h)).smul
        ((hp.continuous.comp continuous_fst).sub
          (hp.continuous.comp continuous_snd)).continuousAt
    refine hcont.congr ?_
    filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (x := (a, b)) h]
      with q hq
    exact (if_neg hq).symm
  subst h
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hstrict := (hp.hasStrictDerivAt (x := a) (by simp)).isLittleO.def (half_pos hε)
  have hderiv : ∀ᶠ q : ℝ × ℝ in 𝓝 (a, a), dist (deriv p q.1) (deriv p a) < ε :=
    ((hp.continuous_deriv (by simp)).comp continuous_fst).continuousAt.eventually
      (Metric.ball_mem_nhds _ hε)
  filter_upwards [hstrict, hderiv] with q hq hd
  by_cases hne : q.1 = q.2
  · simpa [pairSlope, hne] using hne ▸ hd
  · have hpos : 0 < ‖q.1 - q.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [pairSlope, if_neg hne, pairSlope, if_pos rfl, dist_eq_norm,
      show (q.1 - q.2)⁻¹ • (p q.1 - p q.2) - deriv p a =
        (q.1 - q.2)⁻¹ • (p q.1 - p q.2 - (q.1 - q.2) • deriv p a) by
          rw [smul_sub _ (p q.1 - p q.2), smul_smul (q.1 - q.2)⁻¹, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul],
      norm_smul, norm_inv, inv_mul_lt_iff₀ hpos, mul_comm]
    refine lt_of_le_of_lt (by simpa using hq) ?_
    simp only [Real.norm_eq_abs] at hpos ⊢
    nlinarith

/-- A closed curve over the plane, given by its shadow and its height, that descends from the
parameter zero: of two parameters over one point the later is the higher, the base excepted, where
the shadow is immersed, and where the shadow stops the height grows. -/
structure IsDescendingLoop (p : ℝ → ℂ) (z : ℝ → ℝ) : Prop where
  contDiff_shadow : ContDiff ℝ ∞ p
  contDiff_height : ContDiff ℝ ∞ z
  periodic_shadow : Periodic p 1
  periodic_height : Periodic z 1
  base_immersed : deriv p 0 ≠ 0
  higher : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, s < u → p s = p u →
    ¬(s = 0 ∧ u = 1) → z s < z u
  steady : ∀ s ∈ Icc (0 : ℝ) 1, deriv p s ≠ 0 ∨ 0 < deriv z s

namespace IsDescendingLoop

variable {p : ℝ → ℂ} {z : ℝ → ℝ} (h : IsDescendingLoop p z)

private theorem deriv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : Periodic f 1) (s : ℝ) (k : ℤ) : deriv f (s + k) = deriv f s := by
  rw [← deriv_comp_add_const (f := f)]
  exact congrArg (fun g => deriv g s) (funext fun t => by simpa using hf.int_mul k t)

include h

/-- Parameters over one point are next to no end of the period, where the shadow is immersed. -/
private theorem exists_margin : ∃ ε, 0 < ε ∧ ε < 1 / 2 ∧
    (∀ s ∈ Ico (0 : ℝ) 1, ∀ u ∈ Ico (0 : ℝ) 1, s ≠ u → p s = p u →
      s ∈ Ioo ε (1 - ε) ∧ u ∈ Ioo ε (1 - ε)) ∧
    ∀ s ∈ Icc (-ε) ε, deriv p s ≠ 0 := by
  have hp := h.contDiff_shadow
  -- injective next to the base
  have hnb : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), pairSlope p q ≠ 0 :=
    (continuous_pairSlope hp).continuousAt.eventually_ne (by simpa [pairSlope] using h.base_immersed)
  obtain ⟨η₀, hη₀, hball⟩ := Metric.eventually_nhds_iff.1 hnb
  set η := min (η₀ / 2) (1 / 4) with hη
  have hη0 : 0 < η := lt_min (half_pos hη₀) (by norm_num)
  have hηq : η ≤ 1 / 4 := min_le_right _ _
  have hloc : ∀ s ∈ Icc (-η) η, ∀ u ∈ Icc (-η) η, pairSlope p (s, u) ≠ 0 := fun s hs u hu => by
    refine hball ?_
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs]
    have : η ≤ η₀ / 2 := min_le_left _ _
    exact max_lt (by linarith [abs_le.2 ⟨hs.1, hs.2⟩]) (by linarith [abs_le.2 ⟨hu.1, hu.2⟩])
  -- away from the base the shadow avoids that of the base
  have hbase : ∀ u ∈ Icc η (1 - η), p 0 ≠ p u := fun u hu e => by
    have h₁ := h.higher 0 ⟨le_rfl, zero_le_one⟩ u ⟨by linarith [hu.1], by linarith [hu.2]⟩
      (by linarith [hu.1]) e (fun e' => by linarith [e'.2, hu.2])
    have h₂ := h.higher u ⟨by linarith [hu.1], by linarith [hu.2]⟩ 1 ⟨zero_le_one, le_rfl⟩
      (by linarith [hu.2]) (e.symm.trans (by simpa using (h.periodic_shadow 0).symm))
      (fun e' => by linarith [e'.1, hu.1])
    have : z 1 = z 0 := by simpa using h.periodic_height 0
    linarith
  obtain ⟨ε₁, hε₁, hfar⟩ : ∃ ε₁ > 0, ∀ s, |s| < ε₁ → ∀ u ∈ Icc η (1 - η), p s ≠ p u := by
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u ∈ Icc η (1 - η), p s ≠ p u :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
        (((hp.continuous.comp continuous_fst).sub (hp.continuous.comp continuous_snd)).continuousAt
          (x := ((0 : ℝ), u))).eventually_ne (sub_ne_zero.2 (hbase u hu))
            |>.mono fun q hq => sub_ne_zero.1 hq
    obtain ⟨ε₁, hε₁, he⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨ε₁, hε₁, fun s hs => he (by simpa [Real.dist_eq] using hs)⟩
  set ε := min (ε₁ / 2) (η / 2) with hε
  have hε0 : 0 < ε := lt_min (half_pos hε₁) (half_pos hη0)
  have hεη : ε ≤ η / 2 := min_le_right _ _
  have hεε₁ : ε < ε₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- a parameter next to an end shares its point with no other
  have hend : ∀ s ∈ Ico (0 : ℝ) 1, ∀ u ∈ Ico (0 : ℝ) 1, s ∉ Ioo ε (1 - ε) → p s = p u → s = u := by
    intro s hs u hu hout e
    obtain ⟨k, hsk⟩ : ∃ k : ℤ, |s + k| ≤ ε := by
      rcases not_and_or.1 hout with hh | hh
      · exact ⟨0, by rw [Int.cast_zero, add_zero, abs_le]; constructor <;> linarith [hs.1]⟩
      · exact ⟨-1, by push_cast; rw [abs_le]; constructor <;> linarith [hs.2]⟩
    have he : p (s + k) = p u := by rw [← e]; simpa using h.periodic_shadow.int_mul k s
    by_cases hmid : u ∈ Icc η (1 - η)
    · exact absurd he (hfar _ (hsk.trans_lt hεε₁) u hmid)
    obtain ⟨l, hl⟩ : ∃ l : ℤ, |u + l| ≤ η := by
      rcases not_and_or.1 hmid with hh | hh
      · exact ⟨0, by rw [Int.cast_zero, add_zero, abs_le]; constructor <;> linarith [hu.1]⟩
      · exact ⟨-1, by push_cast; rw [abs_le]; constructor <;> linarith [hu.2]⟩
    have he' : p (s + k) = p (u + l) := by rw [he]; simpa using (h.periodic_shadow.int_mul l u).symm
    have hsl : s + k = u + l := by
      by_contra hne
      have hz := sub_eq_smul_pairSlope p (s + k) (u + l)
      rw [he', sub_self] at hz
      exact hloc _ (abs_le.1 (hsk.trans (by linarith))) _ (abs_le.1 hl)
        ((smul_eq_zero.1 hz.symm).resolve_left (sub_ne_zero.2 hne))
    have hkl : ((l - k : ℤ) : ℝ) = s - u := by push_cast; linarith
    have h1 : l - k < 1 := by exact_mod_cast (show ((l - k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) by
      rw [hkl]; push_cast; linarith [hs.2, hu.1])
    have h2 : -1 < l - k := by exact_mod_cast (show ((-1 : ℤ) : ℝ) < ((l - k : ℤ) : ℝ) by
      rw [hkl]; push_cast; linarith [hs.1, hu.2])
    have h0 : l - k = 0 := by omega
    rw [h0] at hkl
    push_cast at hkl
    linarith
  refine ⟨ε, hε0, by linarith, fun s hs u hu hne e => ?_, fun s hs => ?_⟩
  · exact ⟨by_contra fun hh => hne (hend s hs u hu hh e),
      by_contra fun hh => hne (hend u hu s hs hh e.symm).symm⟩
  · have := hloc s ⟨by linarith [hs.1], by linarith [hs.2]⟩ s
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa [pairSlope] using this

omit h in
/-- A height with a single minimum at zero and a single maximum at `m`. -/
private theorem exists_height {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) : ∃ g : ℝ → ℝ,
    ContDiff ℝ ∞ g ∧ Periodic g 1 ∧ (∀ s, g s ∈ Icc (0 : ℝ) 1) ∧ g 0 = 0 ∧ g m = 1 ∧
      (∀ s ∈ Ioo 0 m, 0 < deriv g s) ∧ ∀ s ∈ Ioo m 1, deriv g s < 0 := by
  set v := fun s : ℝ => sin (π * s) ^ 2 with hv
  set w := fun s : ℝ => sin (π * (s - m)) ^ 2 with hw
  have hmπ : 0 < sin (π * m) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hm.1)
    (by nlinarith [pi_pos, hm.2])
  have hpos : ∀ s, 0 < v s + w s := fun s => by
    refine lt_of_le_of_ne (by positivity) fun e => ?_
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 e.symm
    simp only [hv, hw, pow_eq_zero_iff two_ne_zero] at h₁ h₂
    have := sin_sub (π * s) (π * (s - m))
    rw [h₁, h₂, zero_mul, mul_zero, sub_zero, show π * s - π * (s - m) = π * m by ring] at this
    linarith
  have hd : ∀ s, HasDerivAt (fun x => v x / (v x + w x))
      (2 * π * sin (π * s) * sin (π * (s - m)) * -sin (π * m) / (v s + w s) ^ 2) s := fun s => by
    have h₁ : HasDerivAt v (2 * sin (π * s) * (cos (π * s) * π)) s := by
      simpa [hv] using! (((hasDerivAt_id' s).const_mul π).sin.pow 2)
    have h₂ : HasDerivAt w (2 * sin (π * (s - m)) * (cos (π * (s - m)) * π)) s := by
      simpa [hw] using! ((((hasDerivAt_id' s).sub_const m).const_mul π).sin.pow 2)
    refine (h₁.div (h₁.add h₂) (hpos s).ne').congr_deriv ?_
    have hsub := sin_sub (π * (s - m)) (π * s)
    rw [show π * (s - m) - π * s = -(π * m) by ring, sin_neg] at hsub
    congr 1
    simp only [hv, hw, Pi.add_apply]
    linear_combination (-2 * π * sin (π * s) * sin (π * (s - m))) * hsub
  have hvc : ContDiff ℝ ∞ v := (contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2
  have hwc : ContDiff ℝ ∞ w :=
    (contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).pow 2
  refine ⟨fun s => v s / (v s + w s), hvc.div (hvc.add hwc) fun s => (hpos s).ne', fun s => ?_,
    fun s => ⟨div_nonneg (sq_nonneg _) (hpos s).le,
      (div_le_one (hpos s)).2 (le_add_of_nonneg_right (sq_nonneg _))⟩, by simp [hv],
    ?_, fun s hs => ?_, fun s hs => ?_⟩
  · simp only [hv, hw, mul_add, mul_one, sin_add_pi, neg_sq,
      show s + 1 - m = s - m + 1 by ring]
  · have : v m ≠ 0 := by simpa [hv] using hmπ.ne'
    simp [hw, this]
  · rw [(hd s).deriv]
    have h₁ : 0 < sin (π * s) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hs.1)
      (by nlinarith [pi_pos, hs.2, hm.2])
    have h₂ : sin (π * (s - m)) < 0 := sin_neg_of_neg_of_neg_pi_lt (by nlinarith [pi_pos, hs.2])
      (by nlinarith [pi_pos, hs.1, hm.2])
    refine div_pos ?_ (pow_pos (hpos s) 2)
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) h₂) (neg_neg_of_pos hmπ)
  · rw [(hd s).deriv]
    have h₁ : 0 < sin (π * s) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (hm.1.trans hs.1))
      (by nlinarith [pi_pos, hs.2])
    have h₂ : 0 < sin (π * (s - m)) := sin_pos_of_pos_of_lt_pi
      (mul_pos pi_pos (sub_pos.2 hs.1)) (by nlinarith [pi_pos, hs.2, hm.1])
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos hmπ))
      (pow_pos (hpos s) 2)

omit h in
/-- The inverse of an injective function on an interval is continuous. -/
private theorem exists_branch {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f) (hinj : InjOn f (Icc a b))
    (honto : Icc (0 : ℝ) 1 ⊆ f '' Icc a b) :
    ∃ A : ℝ → ℝ, ContinuousOn A (Icc 0 1) ∧ ∀ y ∈ Icc (0 : ℝ) 1, A y ∈ Icc a b ∧ f (A y) = y := by
  choose A hA hfA using fun y : Icc (0 : ℝ) 1 => honto y.2
  have hg : Continuous fun s : Icc a b => f s := hf.comp continuous_subtype_val
  have hemb := (hg.isClosedEmbedding fun x y h => Subtype.ext (hinj x.2 y.2 h)).isEmbedding
  have hc : Continuous fun y : Icc (0 : ℝ) 1 => (⟨A y, hA y⟩ : Icc a b) :=
    hemb.continuous_iff.2 (continuous_subtype_val.congr fun y => (hfA y).symm)
  refine ⟨IccExtend zero_le_one A,
    (continuous_subtype_val.comp hc).Icc_extend'.continuousOn, fun y hy => ?_⟩
  rw [IccExtend_of_mem _ _ hy]
  exact ⟨hA ⟨y, hy⟩, hfA ⟨y, hy⟩⟩

omit h in
/-- A direction that nowhere vanishes is turned upwards by a smooth angle. -/
private theorem exists_turn {V : ℝ → ℂ} (hV : ContinuousOn V (Icc 0 1))
    (hne : ∀ y ∈ Icc (0 : ℝ) 1, V y ≠ 0) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      ∀ y ∈ Icc (0 : ℝ) 1, 0 < (Complex.exp (φ y * Complex.I) * V y).im := by
  have : Fact ((0 : ℝ) < 2 * π) := ⟨two_pi_pos⟩
  have hc : Continuous fun y : unitInterval => ((Complex.arg (V y) : ℝ) : Real.Angle) :=
    continuous_iff_continuousAt.2 fun y =>
      ContinuousAt.comp (g := fun x : ℂ => ((Complex.arg x : ℝ) : Real.Angle))
        (f := fun y : unitInterval => V y) (Complex.continuousAt_arg_coe_angle (hne _ y.2))
        hV.domRestrict.continuousAt
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective
    ((Complex.arg (V (0 : unitInterval)) : ℝ) : Real.Angle)
  set P := (AddCircle.isCoveringMap_coe (2 * π)).liftPath ⟨_, hc⟩ e he.symm
  have hP : ∀ y : unitInterval, ((P y : ℝ) : Real.Angle) = (Complex.arg (V y) : ℝ) := fun y =>
    congrFun ((AddCircle.isCoveringMap_coe (2 * π)).liftPath_lifts _ _ he.symm) y
  obtain ⟨φ, hφ⟩ := exists_polynomial_near_of_continuousOn 0 1
    (fun y => π / 2 - IccExtend zero_le_one P y)
    (continuous_const.sub P.continuous.Icc_extend').continuousOn (π / 4) (by positivity)
  refine ⟨fun y => φ.eval y,
    by simpa [Polynomial.coe_aeval_eq_eval] using φ.contDiff_aeval (𝕜 := ℝ) ∞, fun y hy => ?_⟩
  set x := V y with hx
  have ha : ((IccExtend zero_le_one P y : ℝ) : Real.Angle) = (Complex.arg x : ℝ) := by
    rw [IccExtend_of_mem _ _ hy]; exact hP ⟨y, hy⟩
  set θ := IccExtend zero_le_one P y with hθ
  have hre : x.re = ‖x‖ * cos θ := by
    rw [← Real.Angle.cos_coe θ, ha, Real.Angle.cos_coe, Complex.norm_mul_cos_arg]
  have him : x.im = ‖x‖ * sin θ := by
    rw [← Real.Angle.sin_coe θ, ha, Real.Angle.sin_coe, Complex.norm_mul_sin_arg]
  have hval : (Complex.exp (φ.eval y * Complex.I) * x).im = ‖x‖ * sin (φ.eval y + θ) := by
    rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hre, him,
      sin_add]
    ring
  rw [hval]
  have hclose := abs_lt.1 (hφ y hy)
  exact mul_pos (norm_pos_iff.2 (hne y hy))
    (sin_pos_of_pos_of_lt_pi (by linarith [hclose.1, pi_pos]) (by linarith [hclose.2, pi_pos]))

/-- The height of a descending loop can be changed linearly, the loop staying embedded and
immersed, to one `g` with values in the unit interval such that the plane turned at each height
by some angle shows the loop from the side as an embedded curve. -/
theorem exists_profile : ∃ (g φ : ℝ → ℝ), ContDiff ℝ ∞ g ∧ Periodic g 1 ∧
    (∀ s, g s ∈ Icc (0 : ℝ) 1) ∧ ContDiff ℝ ∞ φ ∧
    (∀ μ ∈ Icc (0 : ℝ) 1, ∀ s u, p s = p u →
      (1 - μ) * z s + μ * g s = (1 - μ) * z u + μ * g u → ∃ k : ℤ, u = s + k) ∧
    (∀ μ ∈ Icc (0 : ℝ) 1, ∀ s, deriv p s ≠ 0 ∨ (1 - μ) * deriv z s + μ * deriv g s ≠ 0) ∧
    (∀ s u, g s = g u → (Complex.exp (φ (g s) * Complex.I) * p s).im =
      (Complex.exp (φ (g u) * Complex.I) * p u).im → ∃ k : ℤ, u = s + k) ∧
    ∀ s, deriv g s ≠ 0 ∨ deriv (fun x => (Complex.exp (φ (g x) * Complex.I) * p x).im) s ≠ 0 := by
  obtain ⟨ε, hε, hε2, hcross, himm⟩ := h.exists_margin
  set m := 1 - ε / 2 with hm
  have hm01 : m ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨g, hg, hgper, hgI, hg0, hgm, hup, hdown⟩ := exists_height hm01
  have hg1 : g 1 = 0 := by rw [← hg0]; simpa using hgper 0
  have hmono : StrictMonoOn g (Icc 0 m) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hg.continuous.continuousOn
      fun s hs => hup s (interior_Icc (a := (0 : ℝ)) ▸ hs)
  have hanti : StrictAntiOn g (Icc m 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hg.continuous.continuousOn
      fun s hs => hdown s (interior_Icc (a := m) ▸ hs)
  have hfract : ∀ {f : ℝ → ℝ}, Periodic f 1 → ∀ s, f (Int.fract s) = f s := fun hf s => by
    rw [Int.fract]
    simpa only [mul_one] using hf.sub_int_mul_eq (x := s) ⌊s⌋
  have hfractp : ∀ s, p (Int.fract s) = p s := fun s => by
    rw [Int.fract]
    simpa only [mul_one] using h.periodic_shadow.sub_int_mul_eq (x := s) ⌊s⌋
  have hfr : ∀ s, Int.fract s ∈ Ico (0 : ℝ) 1 := fun s => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hsame : ∀ s u : ℝ, Int.fract s = Int.fract u → ∃ k : ℤ, u = s + k := fun s u e => by
    refine ⟨⌊u⌋ - ⌊s⌋, ?_⟩
    simp only [Int.fract] at e
    push_cast
    linarith
  -- order along the mixed heights
  have horder : ∀ μ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico (0 : ℝ) 1, ∀ u ∈ Ico (0 : ℝ) 1, s < u →
      p s = p u → (1 - μ) * z s + μ * g s < (1 - μ) * z u + μ * g u := by
    intro μ hμ s hs u hu hsu e
    have hz := h.higher s (Ico_subset_Icc_self hs) u (Ico_subset_Icc_self hu) hsu e
      fun e' => hu.2.ne e'.2
    obtain ⟨hsε, huε⟩ := hcross s hs u hu hsu.ne e
    have hgg : g s < g u := hmono ⟨by linarith [hsε.1], by linarith [hsε.2]⟩
      ⟨by linarith [huε.1], by linarith [huε.2]⟩ hsu
    rcases hμ.1.eq_or_lt with rfl | hμ0
    · simpa using hz
    · nlinarith [mul_lt_mul_of_pos_left hgg hμ0, mul_le_mul_of_nonneg_left hz.le (sub_nonneg.2 hμ.2)]
  -- the two branches
  obtain ⟨A, hAc, hA⟩ := exists_branch hg.continuous hmono.injOn (b := m) (a := 0) fun y hy =>
    intermediate_value_Icc hm01.1.le hg.continuous.continuousOn (by rwa [hg0, hgm])
  obtain ⟨B, hBc, hB⟩ := exists_branch hg.continuous hanti.injOn (a := m) (b := 1) fun y hy =>
    intermediate_value_Icc' hm01.2.le hg.continuous.continuousOn (by rwa [hg1, hgm])
  have hAB : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < A y ∧ A y < m ∧ m < B y ∧ B y < 1 := fun y hy => by
    obtain ⟨hA₁, hA₂⟩ := hA y (Ioo_subset_Icc_self hy)
    obtain ⟨hB₁, hB₂⟩ := hB y (Ioo_subset_Icc_self hy)
    refine ⟨lt_of_le_of_ne hA₁.1 fun e => ?_, lt_of_le_of_ne hA₁.2 fun e => ?_,
      lt_of_le_of_ne hB₁.1 fun e => ?_, lt_of_le_of_ne hB₁.2 fun e => ?_⟩
    · rw [← e, hg0] at hA₂; exact hy.1.ne hA₂
    · rw [e, hgm] at hA₂; exact hy.2.ne' hA₂
    · rw [← e, hgm] at hB₂; exact hy.2.ne' hB₂
    · rw [e, hg1] at hB₂; exact hy.1.ne hB₂
  set V := fun y => (B y - A y) • pairSlope p (A y, B y - 1) -
    (1 - (B y - A y)) • pairSlope p (A y, B y) with hV
  have hVd : ∀ y ∈ Icc (0 : ℝ) 1,
      ((B y - A y) * (1 - (B y - A y))) • V y =
        ((B y - A y) ^ 2 + (1 - (B y - A y)) ^ 2) • (p (A y) - p (B y)) := fun y _ => by
    have e₁ := sub_eq_smul_pairSlope p (A y) (B y - 1)
    have e₂ := sub_eq_smul_pairSlope p (A y) (B y)
    rw [show p (B y - 1) = p (B y) by simpa using h.periodic_shadow.sub_eq (B y),
      show A y - (B y - 1) = 1 - (B y - A y) by ring] at e₁
    simp only [hV, smul_sub, smul_smul, add_smul]
    rw [show (B y - A y) * (1 - (B y - A y)) * (B y - A y) =
        (B y - A y) ^ 2 * (1 - (B y - A y)) by ring, ← smul_smul, ← e₁,
      show (B y - A y) * (1 - (B y - A y)) * (1 - (B y - A y)) =
        -((1 - (B y - A y)) ^ 2 * (A y - B y)) by ring, neg_smul, ← smul_smul, ← e₂]
    module
  have hpne : ∀ y ∈ Ioo (0 : ℝ) 1, p (A y) ≠ p (B y) := fun y hy e => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hAB y hy
    have := horder 1 ⟨zero_le_one, le_rfl⟩ _ ⟨h₁.le, h₂.trans hm01.2⟩ _
      ⟨(hm01.1.trans h₃).le, h₄⟩ (h₂.trans h₃) e
    simp [(hA y (Ioo_subset_Icc_self hy)).2, (hB y (Ioo_subset_Icc_self hy)).2] at this
  have hend : V 0 = deriv p 0 ∧ V 1 = -deriv p m := by
    have a0 : A 0 = 0 := hmono.injOn (hA 0 (by simp)).1 (left_mem_Icc.2 hm01.1.le)
      (by rw [(hA 0 (by simp)).2, hg0])
    have b0 : B 0 = 1 := hanti.injOn (hB 0 (by simp)).1 (right_mem_Icc.2 hm01.2.le)
      (by rw [(hB 0 (by simp)).2, hg1])
    have a1 : A 1 = m := hmono.injOn (hA 1 (by simp)).1 (right_mem_Icc.2 hm01.1.le)
      (by rw [(hA 1 (by simp)).2, hgm])
    have b1 : B 1 = m := hanti.injOn (hB 1 (by simp)).1 (left_mem_Icc.2 hm01.2.le)
      (by rw [(hB 1 (by simp)).2, hgm])
    simp [hV, a0, b0, a1, b1, pairSlope]
  have hderivm : deriv p m ≠ 0 := by
    rw [← deriv_periodic h.periodic_shadow m (-1)]
    exact himm _ ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hVne : ∀ y ∈ Icc (0 : ℝ) 1, V y ≠ 0 := fun y hy e => by
    rcases hy.1.eq_or_lt with rfl | h0
    · exact h.base_immersed (hend.1 ▸ e)
    rcases hy.2.eq_or_lt with rfl | h1
    · exact hderivm (neg_eq_zero.1 (hend.2 ▸ e))
    have := hVd y hy
    rw [e, smul_zero] at this
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hAB y ⟨h0, h1⟩
    rcases smul_eq_zero.1 this.symm with hh | hh
    · nlinarith [sq_pos_of_pos (show 0 < B y - A y by linarith), sq_nonneg (1 - (B y - A y))]
    · exact hpne y ⟨h0, h1⟩ (sub_eq_zero.1 hh)
  have hVc : ContinuousOn V (Icc 0 1) :=
    ((hBc.sub hAc).smul ((continuous_pairSlope h.contDiff_shadow).comp_continuousOn
      (hAc.prodMk (hBc.sub continuousOn_const)))).sub
      (((continuousOn_const).sub (hBc.sub hAc)).smul
        ((continuous_pairSlope h.contDiff_shadow).comp_continuousOn (hAc.prodMk hBc)))
  obtain ⟨φ, hφ, hφV⟩ := exists_turn hVc hVne
  set Y := fun x => (Complex.exp (φ (g x) * Complex.I) * p x).im with hY
  have hYper : Periodic Y 1 := fun x => by simp only [hY, hgper x, h.periodic_shadow x]
  have hbr : ∀ y ∈ Ioo (0 : ℝ) 1, Y (B y) < Y (A y) := fun y hy => by
    have hd := hVd y (Ioo_subset_Icc_self hy)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hAB y hy
    have := congrArg (fun v => (Complex.exp (φ y * Complex.I) * v).im) hd
    simp only [mul_smul_comm, Complex.smul_im, mul_sub, Complex.sub_im, smul_eq_mul] at this
    have hy' := Ioo_subset_Icc_self hy
    simp only [hY, (hA y hy').2, (hB y hy').2]
    have hpos := mul_pos (mul_pos (show 0 < B y - A y by linarith)
      (show 0 < 1 - (B y - A y) by linarith)) (hφV y hy')
    by_contra! hle
    nlinarith [sq_nonneg (B y - A y), sq_nonneg (1 - (B y - A y))]
  refine ⟨g, φ, hg, hgper, hgI, hφ, fun μ hμ s u e he => hsame s u ?_, fun μ hμ s => ?_,
    fun s u e he => hsame s u ?_, fun s => ?_⟩
  · by_contra hne
    have key : ∀ x, (1 - μ) * z (Int.fract x) + μ * g (Int.fract x) = (1 - μ) * z x + μ * g x :=
      fun x => by rw [hfract h.periodic_height, hfract hgper]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := horder μ hμ _ (hfr s) _ (hfr u) hlt (by rw [hfractp, hfractp, e])
      rw [key, key] at this
      linarith
    · have := horder μ hμ _ (hfr u) _ (hfr s) hlt (by rw [hfractp, hfractp, e])
      rw [key, key] at this
      linarith
  · by_cases hp0 : deriv p s = 0
    swap
    · exact .inl hp0
    refine .inr ?_
    have hs' : Int.fract s = s + ((-⌊s⌋ : ℤ) : ℝ) := by rw [Int.fract]; push_cast; ring
    rw [← deriv_periodic h.periodic_height s (-⌊s⌋), ← deriv_periodic hgper s (-⌊s⌋), ← hs']
    rw [← deriv_periodic h.periodic_shadow s (-⌊s⌋), ← hs'] at hp0
    have hz := (h.steady _ (Ico_subset_Icc_self (hfr s))).resolve_left (not_not.2 hp0)
    have hmid : Int.fract s ∈ Ioo 0 m := by
      by_contra hout
      have key : ∀ k : ℤ, |Int.fract s + k| ≤ ε → False := fun k hk =>
        himm _ (abs_le.1 hk) (by rw [deriv_periodic h.periodic_shadow, hp0])
      rcases not_and_or.1 hout with hh | hh
      · refine key 0 ?_
        rw [Int.cast_zero, add_zero, abs_le]
        constructor <;> linarith [(hfr s).1]
      · refine key (-1) ?_
        push_cast
        rw [abs_le]
        constructor <;> linarith [(hfr s).2]
    have hg' := hup _ hmid
    rcases hμ.1.eq_or_lt with rfl | hμ0
    · simpa using hz.ne'
    · nlinarith [mul_nonneg (sub_nonneg.2 hμ.2) hz.le, mul_pos hμ0 hg']
  · -- parameters with one height and one side view
    replace e : g (Int.fract s) = g (Int.fract u) := by rwa [hfract hgper, hfract hgper]
    replace he : Y (Int.fract s) = Y (Int.fract u) := by rwa [hfract hYper, hfract hYper]
    set a := Int.fract s
    set b := Int.fract u
    have ha := hfr s
    have hb := hfr u
    have hside : ∀ {a b : ℝ}, a ∈ Ico (0 : ℝ) 1 → b ∈ Ico (0 : ℝ) 1 → a ≤ m → m < b →
        g a = g b → Y a = Y b → False := by
      intro a b ha hb ham hmb e he
      have hgb : g b ∈ Ioo (0 : ℝ) 1 := by
        constructor
        · rw [← hg1]; exact hanti ⟨hmb.le, hb.2.le⟩ (right_mem_Icc.2 hm01.2.le) hb.2
        · rw [← hgm]; exact hanti (left_mem_Icc.2 hm01.2.le) ⟨hmb.le, hb.2.le⟩ hmb
      obtain ⟨hA₁, hA₂⟩ := hA _ (Ioo_subset_Icc_self hgb)
      obtain ⟨hB₁, hB₂⟩ := hB _ (Ioo_subset_Icc_self hgb)
      have ea : A (g b) = a := hmono.injOn hA₁ ⟨ha.1, ham⟩ (hA₂.trans e.symm)
      have eb : B (g b) = b := hanti.injOn hB₁ ⟨hmb.le, hb.2.le⟩ hB₂
      have := hbr _ hgb
      rw [ea, eb, he] at this
      exact lt_irrefl _ this
    rcases le_or_gt a m with ham | ham <;> rcases le_or_gt b m with hbm | hbm
    · exact hmono.injOn ⟨ha.1, ham⟩ ⟨hb.1, hbm⟩ e
    · exact (hside ha hb ham hbm e he).elim
    · exact (hside hb ha hbm ham e.symm he.symm).elim
    · exact hanti.injOn ⟨ham.le, ha.2.le⟩ ⟨hbm.le, hb.2.le⟩ e
  · -- the side view is immersed
    by_cases hg' : deriv g s = 0
    swap
    · exact .inl hg'
    refine .inr fun hY' => ?_
    have hd : HasDerivAt Y ((Complex.exp (φ (g s) * Complex.I) * deriv p s).im) s := by
      have h₁ : HasDerivAt (fun x => φ (g x)) 0 s := by
        simpa [hg', Function.comp_def] using! ((hφ.differentiable (by simp) (g s)).hasDerivAt.comp s
          (hg.differentiable (by simp) s).hasDerivAt)
      have h₂ := ((h₁.ofReal_comp.mul_const Complex.I).cexp.mul
        (h.contDiff_shadow.differentiable (by simp) s).hasDerivAt)
      have h₃ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h₂
      simpa [hY, Function.comp_def] using h₃
    rw [hd.deriv] at hY'
    have hs0 : deriv g (Int.fract s) = 0 := by
      rw [← hg', ← deriv_periodic hgper (Int.fract s) ⌊s⌋, Int.fract_add_floor]
    have hp' : deriv p (Int.fract s) = deriv p s := by
      rw [← deriv_periodic h.periodic_shadow (Int.fract s) ⌊s⌋, Int.fract_add_floor]
    rw [← hp', ← hfract hgper s] at hY'
    obtain ⟨h₁, h₂⟩ := hfr s
    rcases lt_trichotomy (Int.fract s) m with hlt | heq | hgt
    · rcases h₁.eq_or_lt with h0 | h0
      · have := hφV 0 (by simp)
        rw [hend.1] at this
        rw [← h0, hg0] at hY'
        exact this.ne' hY'
      · exact (hup _ ⟨h0, hlt⟩).ne' hs0
    · have := hφV 1 (by simp)
      rw [hend.2, mul_neg, Complex.neg_im] at this
      rw [heq, hgm] at hY'
      linarith
    · exact (hdown _ ⟨hgt, h₂⟩).ne hs0

end IsDescendingLoop

end Canon

end
