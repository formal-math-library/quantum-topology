/-
The limaçon in the plane without the origin.
-/
import Canon.Lemmas.FundamentalGroup.ClosedCurve
import Canon.Lemmas.MarkedSurface.LoopCrossings
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The limaçon

The limaçon `z + c z²`, where `z` runs once round the unit circle, has one crossing if `c > 1/2`.
In the plane without the origin its small loop contracts for `c < 1`, while the whole curve does
not; for `c > 1` neither of its two loops contracts.

* `limacon`, `limaconOff`: the curve, in the plane and off the origin.
* `exists_limacon_eq`, `isCrossing_limaconOff`: its crossing.
* `exists_chart_limaconOff`: it is immersed, with simple transverse crossings only.
* `exists_smallLoop`: the small loop, which contracts for `c < 1`.
* `not_nullhomotopic_piece`: the two loops for `c > 1`.
-/

open Set Topology FundamentalGroup

namespace MarkedSurface.Limacon

/-- The direction of a point of the plane without the origin. -/
noncomputable def direction : C({z : ℂ // z ≠ 0}, AddCircle (1 : ℝ)) :=
  (ContinuousMap.mk (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
    (Homeomorph.continuous _)).comp
    ⟨fun z => ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [z.2])⟩,
      Continuous.subtype_mk (continuous_subtype_val.div (by fun_prop) fun z => by simp [z.2]) _⟩

/-- The direction of a product of a point of the unit circle and a point that is not `0`. -/
theorem direction_eq {w : {z : ℂ // z ≠ 0}} (a : ℝ) {h : ℂ}
    (hw : (w : ℂ) = Complex.exp ((2 * Real.pi * a : ℝ) * Complex.I) * h) :
    direction w = ((a + Complex.arg h / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  have hh : h ≠ 0 := fun h0 => w.2 (by rw [hw, h0, mul_zero])
  show (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm _ = _
  rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  refine Subtype.ext ?_
  show (w : ℂ) / (‖(w : ℂ)‖ : ℂ) =
    (Circle.exp (2 * Real.pi / 1 * (a + Complex.arg h / (2 * Real.pi))) : ℂ)
  rw [Circle.coe_exp, hw, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_div_assoc]
  have h1 : h / (‖h‖ : ℂ) = Complex.exp (Complex.arg h * Complex.I) := by
    rw [div_eq_iff (by simpa using hh), mul_comm, Complex.norm_mul_exp_arg_mul_I]
  rw [h1, ← Complex.exp_add]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- The *limaçon* `z + c z²`, where `z` runs once round the unit circle. -/
noncomputable def limacon (c : ℝ) : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨fun θ => AddCircle.toCircle θ + c * (AddCircle.toCircle θ : ℂ) ^ 2, by fun_prop⟩

/-- The limaçon at the time `t`. -/
theorem limacon_coe (c t : ℝ) : limacon c (t : AddCircle (1 : ℝ)) =
    Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) +
      c * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) ^ 2 := by
  have h : (AddCircle.toCircle ((t : ℝ) : AddCircle (1 : ℝ)) : ℂ) =
      Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]
  show (AddCircle.toCircle ((t : ℝ) : AddCircle (1 : ℝ)) : ℂ) +
    c * (AddCircle.toCircle ((t : ℝ) : AddCircle (1 : ℝ)) : ℂ) ^ 2 = _
  rw [h]

/-- Two points of the unit circle at which the limaçon agrees are conjugate, with the real part
`-1 / (2c)`. -/
theorem conj_of_limacon_eq {c : ℝ} (hc : 0 < c) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hne : z ≠ w) (h : z + c * z ^ 2 = w + c * w ^ 2) :
    w = (starRingEnd ℂ) z ∧ 2 * c * z.re = -1 := by
  have h1 : c * (z + w) = -1 := by
    have h2 : (z - w) * (c * (z + w) + 1) = 0 := by linear_combination h
    linear_combination (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)
  have hre : c * (z.re + w.re) = -1 := by simpa using congrArg Complex.re h1
  have him : z.im + w.im = 0 := by
    have := congrArg Complex.im h1
    simpa [hc.ne'] using this
  have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    linarith
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at this
    linarith
  have him' : w.im = -z.im := by linarith
  have h3 : (z.re - w.re) * (z.re + w.re) = 0 := by
    rw [him'] at hw2
    linear_combination hz2 - hw2
  have h4 : z.re = w.re := by
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · rw [h4, mul_zero] at hre
      norm_num at hre
  exact ⟨Complex.ext (by simp [h4]) (by simp [him']), by rw [← h4] at hre; linarith⟩

/-- The velocity of the limaçon. -/
theorem hasDerivAt_limacon (c t : ℝ) : HasDerivAt (fun u : ℝ => limacon c (u : AddCircle (1 : ℝ)))
    (2 * Real.pi * Complex.I * (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) *
      (1 + 2 * c * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)))) t := by
  have h1 : HasDerivAt (fun u : ℝ => Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I))
      (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) * (2 * Real.pi * Complex.I)) t := by
    have h2 : HasDerivAt (fun u : ℝ => ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)
        (2 * Real.pi * Complex.I) t := by
      have h3 := (((hasDerivAt_id t).const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I
      simpa using h3
    exact h2.cexp
  have h4 := h1.add ((h1.pow 2).const_mul (c : ℂ))
  refine (h4.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  · push_cast
    ring
  · exact limacon_coe c u

/-- Two times give the same point of the unit circle when they differ by an integer. -/
theorem exp_eq_iff (s t : ℝ) : Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) =
    Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) ↔ ∃ n : ℤ, s - t = n := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  have h : ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + n * (2 * Real.pi * Complex.I) ↔
        ((s - t : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
    push_cast
    constructor
    · intro h
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * (s - t - n) = 0 := by linear_combination h
      have h2 : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by simp [hpi]
      linear_combination (mul_eq_zero.1 h1).resolve_left h2
    · intro h
      linear_combination 2 * (Real.pi : ℂ) * Complex.I * h
  rw [h]
  exact Complex.ofReal_inj

/-- Two different times at which the limaçon is at the same point give conjugate points of the unit
circle, with the real part `-1 / (2c)`. -/
theorem conj_of_limacon_coe_eq {c : ℝ} (hc : 0 < c) {s t : ℝ}
    (hst : (s : AddCircle (1 : ℝ)) ≠ t)
    (h : limacon c (s : AddCircle (1 : ℝ)) = limacon c (t : AddCircle (1 : ℝ))) :
    Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) =
        (starRingEnd ℂ) (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)) ∧
      2 * c * (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)).re = -1 := by
  rw [limacon_coe, limacon_coe] at h
  refine conj_of_limacon_eq hc (Complex.norm_exp_ofReal_mul_I _) (Complex.norm_exp_ofReal_mul_I _)
    (fun h1 => hst ?_) h
  obtain ⟨n, hn⟩ := (exp_eq_iff s t).1 h1
  rw [← sub_eq_zero, ← AddCircle.coe_sub, hn, AddCircle.coe_eq_zero_iff]
  exact ⟨n, by simp⟩

/-- The limaçon passes through no point three times. -/
theorem limacon_eq_or_eq {c : ℝ} (hc : 0 < c) (r s t : AddCircle (1 : ℝ))
    (hrs : limacon c r = limacon c s) (hst : limacon c s = limacon c t) :
    r = s ∨ s = t ∨ r = t := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective r
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  by_contra! h
  have h1 := (conj_of_limacon_coe_eq hc h.1 hrs).1
  have h2 := (conj_of_limacon_coe_eq hc h.2.1 hst).1
  rw [h1, Complex.conj_conj] at h2
  obtain ⟨n, hn⟩ := (exp_eq_iff t r).1 h2
  refine h.2.2 ?_
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, hn, AddCircle.coe_eq_zero_iff]
  exact ⟨n, by simp⟩

/-- The charts along the strands of the limaçon with `2c > 1`. -/
theorem exists_chart_limacon {c : ℝ} (hc : 1 / 2 < c) (s : AddCircle (1 : ℝ)) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      (∀ᶠ r : ℝ in 𝓝 0, limacon c (s + r) ∈ e.source ∧ e (limacon c (s + r)) = r) ∧
        ∀ t ≠ s, limacon c t = limacon c s →
          ∀ᶠ r : ℝ in 𝓝 0, e (limacon c (t + r)) = r * Complex.I := by
  have hpos : 0 < c := by linarith
  have hE : ContDiff ℝ 1 fun t : ℝ => Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 1 fun t : ℝ =>
      2 * Real.pi * t)).mul contDiff_const).cexp
  refine exists_chart_of_contDiff ?_ (hasDerivAt_limacon c) (fun t ht => ?_) (limacon_eq_or_eq hpos)
    (fun s t hne h => ?_) s
  · simp only [limacon_coe]
    exact hE.add (contDiff_const.mul (hE.pow 2))
  · have h1 : 1 + 2 * c * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) = 0 := by
      simpa [Real.pi_ne_zero, Complex.exp_ne_zero] using ht
    have h2 := congrArg norm (eq_neg_of_add_eq_zero_right h1)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_neg, norm_one, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.norm_ofNat] at h2
    linarith
  · obtain ⟨h1, h2⟩ := conj_of_limacon_coe_eq hpos hne h
    rw [h1]
    have hz := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * s)
    generalize Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) = z at h2 hz ⊢
    have h3 : 1 + 2 * c * z = ((2 * c * z.im : ℝ) : ℂ) * Complex.I :=
      Complex.ext (by simp; linarith) (by simp)
    have h4 : 2 * Real.pi * Complex.I * (z * (1 + 2 * c * z)) * (starRingEnd ℂ)
        (2 * Real.pi * Complex.I * ((starRingEnd ℂ) z * (1 + 2 * c * (starRingEnd ℂ) z))) =
          ((-16 * Real.pi ^ 2 * c ^ 2 * z.im ^ 2 : ℝ) : ℂ) * z ^ 2 := by
      have h5 : (starRingEnd ℂ) (2 * Real.pi * Complex.I *
          ((starRingEnd ℂ) z * (1 + 2 * c * (starRingEnd ℂ) z))) =
            -(2 * Real.pi * Complex.I * (z * (1 + 2 * c * z))) := by
        simp [map_ofNat]
      rw [h5, h3]
      push_cast
      linear_combination (-16 * (Real.pi : ℂ) ^ 2 * c ^ 2 * z.im ^ 2 * z ^ 2 *
        (Complex.I ^ 2 - 1)) * Complex.I_sq
    have hx : z.re ≠ 0 := fun h => by rw [h, mul_zero] at h2; norm_num at h2
    have hy : z.im ≠ 0 := fun h => by
      have h5 := Complex.sq_norm z
      rw [hz, Complex.normSq_apply, h] at h5
      nlinarith
    have h5 : (z ^ 2).im = 2 * z.re * z.im := by
      rw [sq, Complex.mul_im]
      ring
    rw [h4, Complex.im_ofReal_mul, h5]
    exact mul_ne_zero (by simp [Real.pi_ne_zero, hpos.ne', hy]) (by simp [hx, hy])

/-- The limaçon with `2c > 1` is at the same point at two times `s` and `1 - s`, where
`cos (2πs) = -1 / (2c)`. -/
theorem exists_limacon_eq {c : ℝ} (hc : 1 / 2 < c) :
    ∃ s : ℝ, 0 < s ∧ s < 1 / 2 ∧ 2 * c * Real.cos (2 * Real.pi * s) = -1 ∧
      limacon c (s : AddCircle (1 : ℝ)) = limacon c ((1 - s : ℝ) : AddCircle (1 : ℝ)) ∧
      (s : AddCircle (1 : ℝ)) ≠ ((1 - s : ℝ) : AddCircle (1 : ℝ)) := by
  have hpos : 0 < c := by linarith
  have hx : -1 < -1 / (2 * c) ∧ -1 / (2 * c) < 0 := by
    constructor
    · rw [lt_div_iff₀ (by linarith)]
      linarith
    · exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
  have hcos := Real.cos_arccos hx.1.le (by linarith [hx.2])
  have h0 : 0 < Real.arccos (-1 / (2 * c)) := Real.arccos_pos.2 (by linarith [hx.2])
  have h1 : Real.arccos (-1 / (2 * c)) < Real.pi := by
    refine lt_of_le_of_ne (Real.arccos_le_pi _) fun h => ?_
    rw [h, Real.cos_pi] at hcos
    linarith [hx.1]
  set s := Real.arccos (-1 / (2 * c)) / (2 * Real.pi) with hs
  have hpi := Real.pi_pos
  have hs1 : 2 * Real.pi * s = Real.arccos (-1 / (2 * c)) := by
    rw [hs]
    field_simp
  have hcs : 2 * c * Real.cos (2 * Real.pi * s) = -1 := by
    rw [hs1, hcos]
    field_simp
  have hs0 : 0 < s := by positivity
  have hs2 : s < 1 / 2 := by
    rw [hs, div_lt_iff₀ (by positivity)]
    linarith
  have heq : limacon c ((1 - s : ℝ) : AddCircle (1 : ℝ)) = limacon c (s : AddCircle (1 : ℝ)) := by
    have h2 : Complex.exp ((2 * Real.pi * (1 - s) : ℝ) * Complex.I) =
        Complex.exp ((-(2 * Real.pi * s) : ℝ) * Complex.I) := by
      have h3 := (exp_eq_iff (1 - s) (-s)).2 ⟨1, by push_cast; ring⟩
      rwa [show 2 * Real.pi * -s = -(2 * Real.pi * s) by ring] at h3
    rw [limacon_coe, limacon_coe, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    have h4 : (2 : ℂ) * c * Real.cos (2 * Real.pi * s) = -1 := by exact_mod_cast hcs
    rw [Real.cos_neg, Real.sin_neg]
    push_cast at h4 ⊢
    linear_combination (-2 * Complex.sin (2 * Real.pi * s) * Complex.I) * h4
  exact ⟨s, hs0, hs2, hcs, heq.symm, (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
    ⟨hs0.le, by linarith⟩ ⟨by linarith, by linarith⟩).not.2 (by linarith)⟩

/-- The limaçon in the plane without the origin, through which it passes for `c = 1` only. -/
noncomputable def limaconOff {c : ℝ} (h0 : 0 < c) (h1 : c ≠ 1) :
    C(AddCircle (1 : ℝ), {z : ℂ // z ≠ 0}) :=
  ⟨fun θ => ⟨limacon c θ, fun h => by
    have h2 : (AddCircle.toCircle θ : ℂ) * (1 + c * AddCircle.toCircle θ) = 0 := by
      rw [← h]
      show _ = (AddCircle.toCircle θ : ℂ) + c * (AddCircle.toCircle θ : ℂ) ^ 2
      ring
    have h3 := eq_neg_of_add_eq_zero_right ((mul_eq_zero.1 h2).resolve_left (Circle.coe_ne_zero _))
    have h4 := congrArg norm h3
    rw [norm_mul, Circle.norm_coe, mul_one, norm_neg, norm_one, Complex.norm_real,
      Real.norm_of_nonneg h0.le] at h4
    exact h1 h4⟩, by fun_prop⟩

/-- The charts along the strands of the limaçon with `2c > 1` in the plane without the origin. -/
theorem exists_chart_limaconOff {c : ℝ} (h0 : 0 < c) (h1 : c ≠ 1) (hc : 1 / 2 < c)
    (s : AddCircle (1 : ℝ)) : ∃ e : OpenPartialHomeomorph {z : ℂ // z ≠ 0} ℂ,
      (∀ᶠ r : ℝ in 𝓝 0, limaconOff h0 h1 (s + r) ∈ e.source ∧ e (limaconOff h0 h1 (s + r)) = r) ∧
        ∀ t ≠ s, limaconOff h0 h1 t = limaconOff h0 h1 s →
          ∀ᶠ r : ℝ in 𝓝 0, e (limaconOff h0 h1 (t + r)) = r * Complex.I :=
  exists_chart_of_val (U := {z : ℂ | z ≠ 0}) isOpen_ne (exists_chart_limacon hc) s

/-- A point through which the limaçon passes twice is a crossing in the plane without the origin. -/
theorem isCrossing_limaconOff {c : ℝ} (h0 : 0 < c) (h1 : c ≠ 1) (hc : 1 / 2 < c)
    {s t : AddCircle (1 : ℝ)} (hst : s ≠ t) (h : limacon c s = limacon c t) :
    IsCrossing ∅ (range (limaconOff h0 h1)) (limaconOff h0 h1 s) :=
  isCrossing_of_exists_chart (exists_chart_limaconOff h0 h1 hc) hst.symm (Subtype.ext h.symm)

/-- **The small loop.**  For `1/2 < c < 1` the small loop of the limaçon contracts in the plane
without the origin. -/
theorem exists_smallLoop {c : ℝ} (h0 : 0 < c) (hc : 1 / 2 < c) (hc1 : c < 1) :
    ∃ s : ℝ, ∃ t ∈ Ioo s (s + 1),
      IsCrossing ∅ (range (limaconOff h0 hc1.ne)) (limaconOff h0 hc1.ne (s : AddCircle (1 : ℝ))) ∧
      ∃ β : C(AddCircle (1 : ℝ), {z : ℂ // z ≠ 0}), β.Nullhomotopic ∧ ∀ u ∈ Icc (0 : ℝ) 1,
        β u = limaconOff h0 hc1.ne ((s + u * (t - s) : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨s, hs0, hs2, hcs, heq, hne⟩ := exists_limacon_eq hc
  -- the small loop lies in a half-plane
  have hneg : ∀ u ∈ Icc s (1 - s), (limacon c (u : AddCircle (1 : ℝ))).re < 0 := by
    intro u hu
    have hx : Real.cos (2 * Real.pi * u) ≤ Real.cos (2 * Real.pi * s) := by
      rcases le_total u (1 / 2) with h | h
      · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos, hu.1])
      · rw [show 2 * Real.pi * u = 2 * Real.pi - 2 * Real.pi * (1 - u) by ring,
          Real.cos_two_pi_sub]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos, hu.2])
    have h1 := Real.neg_one_le_cos (2 * Real.pi * u)
    have h2 : (limacon c (u : AddCircle (1 : ℝ))).re = Real.cos (2 * Real.pi * u) +
        c * (2 * Real.cos (2 * Real.pi * u) ^ 2 - 1) := by
      rw [limacon_coe, ← Complex.exp_nat_mul]
      have h3 : ((2 : ℕ) : ℂ) * (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) =
          ((2 * (2 * Real.pi * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h3, Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_re, Real.cos_two_mul]
    have h4 : 2 * c * Real.cos (2 * Real.pi * u) ≤ -1 := by nlinarith
    rw [h2]
    nlinarith [mul_nonneg (by linarith : 0 ≤ Real.cos (2 * Real.pi * u) + 1)
      (by linarith : 0 ≤ -(2 * c * Real.cos (2 * Real.pi * u) + 1 - 2 * c))]
  have hmem : ∀ u : unitInterval, s + u * (1 - s - s) ∈ Icc s (1 - s) := fun u =>
    ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  -- where it contracts
  let H : Set ℂ := {z | z.re < 0}
  have hH : Convex ℝ H := convex_halfSpace_re_lt 0
  let x : H := ⟨limacon c (s : AddCircle (1 : ℝ)), hneg s ⟨le_rfl, by linarith⟩⟩
  have : ContractibleSpace H := hH.contractibleSpace ⟨x.1, x.2⟩
  let Q : Path x x :=
    { toFun := fun u => ⟨limacon c ((s + u * (1 - s - s) : ℝ) : AddCircle (1 : ℝ)),
        hneg _ (hmem u)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [x])
      target' := Subtype.ext (by
        show limacon c ((s + ((1 : unitInterval) : ℝ) * (1 - s - s) : ℝ) : AddCircle (1 : ℝ)) = _
        rw [Icc.coe_one, one_mul, add_sub_cancel, ← heq]) }
  let i : C(H, {z : ℂ // z ≠ 0}) := ⟨fun z => ⟨z, fun h => by
    have := z.2
    rw [mem_ofPred_eq, h, Complex.zero_re] at this
    exact lt_irrefl _ this⟩, by fun_prop⟩
  obtain ⟨β, hβ⟩ := exists_closedCurve (Q.map i.continuous)
  refine ⟨s, 1 - s, ⟨by linarith, by linarith⟩, isCrossing_limaconOff _ _ hc hne heq, β, ?_,
    fun u hu => (hβ ⟨u, hu⟩).symm⟩
  exact (nullhomotopic_iff_homotopic_refl β _ hβ).2
    ((SimplyConnectedSpace.paths_homotopic Q (Path.refl x)).map i)

/-- The limaçon with `c < 1` goes once round the origin, so it is no singular disc. -/
theorem not_nullhomotopic_limaconOff {c : ℝ} (h0 : 0 < c) (hc1 : c < 1) :
    ¬ (limaconOff h0 hc1.ne).Nullhomotopic := fun h => by
  let E : ℝ → ℂ := fun u => Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I)
  have hE : ∀ u, 0 < (1 + c * E u).re := fun u => by
    have h1 := Real.neg_one_le_cos (2 * Real.pi * u)
    rw [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    nlinarith
  have hcont : Continuous fun u => Complex.arg (1 + c * E u) :=
    continuous_iff_continuousAt.2 fun u => ContinuousAt.comp (f := fun u => 1 + c * E u)
      (Complex.continuousAt_arg (Or.inl (hE u))) (by fun_prop)
  have key := eq_of_nullhomotopic h direction
    ⟨fun u => u + Complex.arg (1 + c * E u) / (2 * Real.pi), by fun_prop⟩
    fun u _ => direction_eq u (by
      show limacon c (u : AddCircle (1 : ℝ)) = _
      rw [limacon_coe]
      ring)
  have h1 : E 1 = E 0 := (exp_eq_iff 1 0).2 ⟨1, by norm_num⟩
  simp only [ContinuousMap.coe_mk, h1] at key
  linarith

/-- **The two loops.**  For `c > 1` neither the limaçon nor a piece of it that returns to its start
within one turn contracts in the plane without the origin. -/
theorem not_nullhomotopic_piece {c : ℝ} (h0 : 0 < c) (hc : 1 < c) :
    ¬ (limaconOff h0 hc.ne').Nullhomotopic ∧ ∀ s t : ℝ, s < t → t < s + 1 →
      ∀ β : C(AddCircle (1 : ℝ), {z : ℂ // z ≠ 0}), (∀ u ∈ Icc (0 : ℝ) 1,
        β u = limaconOff h0 hc.ne' ((s + u * (t - s) : ℝ) : AddCircle (1 : ℝ))) →
          ¬ β.Nullhomotopic := by
  let E : ℝ → ℂ := fun u => Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I)
  have hconj : ∀ u, E u * (starRingEnd ℂ) (E u) = 1 := fun u => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    simp
  have hE : ∀ u, 0 < (c + (starRingEnd ℂ) (E u)).re := fun u => by
    have h1 := Real.neg_one_le_cos (2 * Real.pi * u)
    rw [Complex.add_re, Complex.ofReal_re, Complex.conj_re, Complex.exp_ofReal_mul_I_re]
    linarith
  let f : C(ℝ, ℝ) := ⟨fun u => 2 * u + Complex.arg (c + (starRingEnd ℂ) (E u)) / (2 * Real.pi), by
    have hcont : Continuous fun u => Complex.arg (c + (starRingEnd ℂ) (E u)) :=
      continuous_iff_continuousAt.2 fun u => ContinuousAt.comp
        (f := fun u => c + (starRingEnd ℂ) (E u))
        (Complex.continuousAt_arg (Or.inl (hE u))) (by fun_prop)
    fun_prop⟩
  have hf : ∀ u : ℝ, direction (limaconOff h0 hc.ne' (u : AddCircle (1 : ℝ))) =
      (f u : AddCircle (1 : ℝ)) := fun u => direction_eq (2 * u) (by
    show limacon c (u : AddCircle (1 : ℝ)) = _
    have h1 : Complex.exp ((2 * Real.pi * (2 * u) : ℝ) * Complex.I) = E u ^ 2 := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [limacon_coe, h1]
    linear_combination (-E u) * hconj u)
  refine ⟨fun h => ?_, ?_⟩
  · have key := eq_of_nullhomotopic h direction f fun u _ => hf u
    have h1 : E 1 = E 0 := (exp_eq_iff 1 0).2 ⟨1, by norm_num⟩
    simp only [f, ContinuousMap.coe_mk, h1] at key
    linarith
  · intro s t hst hts β hβ hβn
    have key := eq_of_nullhomotopic hβn direction (f.comp ⟨fun u => s + u * (t - s), by fun_prop⟩)
      fun u hu => (congrArg direction (hβ u hu)).trans (hf _)
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, zero_mul, add_zero, one_mul,
      add_sub_cancel] at key
    -- the two times give conjugate points of the unit circle
    have h1 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
      simp [AddCircle.coe_period]
    have h2 : limacon c (s : AddCircle (1 : ℝ)) = limacon c (t : AddCircle (1 : ℝ)) := by
      have h3 := hβ 0 ⟨le_rfl, zero_le_one⟩
      have h4 := hβ 1 ⟨zero_le_one, le_rfl⟩
      rw [zero_mul, add_zero] at h3
      rw [h1, one_mul, add_sub_cancel] at h4
      exact congrArg Subtype.val (h3.symm.trans h4)
    rw [limacon_coe, limacon_coe] at h2
    obtain ⟨h3, h4⟩ := conj_of_limacon_eq (by linarith) (Complex.norm_exp_ofReal_mul_I _)
      (Complex.norm_exp_ofReal_mul_I _) (fun h => by
        obtain ⟨n, hn⟩ := (exp_eq_iff s t).1 h
        have h5 : (-1 : ℝ) < n := by rw [← hn]; linarith
        have h6 : (n : ℝ) < 0 := by rw [← hn]; linarith
        have h7 : (-1 : ℤ) < n := by exact_mod_cast h5
        have h8 : n < 0 := by exact_mod_cast h6
        omega) h2
    -- so the direction turns by less than a quarter between them
    have h5 : 0 < (c + E s).re := by simpa using hE s
    have h6 : Complex.arg (c + (starRingEnd ℂ) (E s)) = -Complex.arg (c + E s) := by
      have h7 := Complex.arg_conj (c + E s)
      rw [if_neg fun h => by
        have h8 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h5)
        rw [h, abs_of_pos Real.pi_pos] at h8
        linarith [Real.pi_pos], map_add, Complex.conj_ofReal] at h7
      exact h7
    have h7 : E t = (starRingEnd ℂ) (E s) := h3
    simp only [f, ContinuousMap.coe_mk, h6, h7, Complex.conj_conj] at key
    have h8 : Complex.arg (c + E s) = -(2 * Real.pi * (t - s)) := by
      have hpi := Real.pi_pos
      field_simp at key
      linarith
    have h9 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h5)
    rw [h8, abs_neg, abs_of_pos (by have := Real.pi_pos; nlinarith)] at h9
    have h10 : 0 < Real.cos (2 * Real.pi * (t - s)) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], h9⟩
    have h11 : (E s).re = Real.cos (2 * Real.pi * s) := Complex.exp_ofReal_mul_I_re _
    have h12 : (E s).im = Real.sin (2 * Real.pi * s) := Complex.exp_ofReal_mul_I_im _
    have h13 : Real.cos (2 * Real.pi * t) = (E s).re :=
      (Complex.exp_ofReal_mul_I_re _).symm.trans
        ((congrArg Complex.re h7).trans (Complex.conj_re _))
    have h14 : Real.sin (2 * Real.pi * t) = -(E s).im :=
      (Complex.exp_ofReal_mul_I_im _).symm.trans
        ((congrArg Complex.im h7).trans (Complex.conj_im _))
    rw [mul_sub, Real.cos_sub, h13, h14, h11, h12] at h10
    rw [show Complex.re _ = Real.cos (2 * Real.pi * s) from h11] at h4
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * s),
      mul_nonneg (sq_nonneg (Real.cos (2 * Real.pi * s))) (by nlinarith : 0 ≤ c ^ 2 - 1),
      congrArg (· ^ 2) h4]

end MarkedSurface.Limacon
