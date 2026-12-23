/-
Lifted curves run between the ends of their axes; crossing axes force lifts to meet.
-/
import Canon.Lemmas.Surface.CurveGraph.CurveAxis.Hyperbolic
import Canon.Lemmas.Topology.DiscInterlaced
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Order.ExtendFrom

/-!
# The ends of an equivariant line

Let `k` be hyperbolic and let `G` be a continuous line in the upper half-plane with
`G (t + 1) = k • G t`.  Then `G` runs from the repelling fixed point of `k` to the attracting
one, both finite real numbers.  So two such lines meet when the axes cross.

* `Surface.exists_axisEnds`: the two fixed points and the multiplier.
* `Surface.tendsto_axisEnd_atTop`, `Surface.tendsto_axisEnd_atBot`: the limits of the line.
* `Surface.exists_eq_of_axesCross`: crossing axes force the lines to meet.
-/

open scoped MatrixGroups UpperHalfPlane ComplexConjugate
open Filter Topology Set

namespace Surface

/-- A hyperbolic matrix has two real fixed points `a`, `b`, and the ratio of the differences to
them is multiplied by `μ` under the matrix, where `0 < μ < 1`. -/
theorem exists_axisEnds {k : SL(2, ℤ)} (hk : 2 < |k 0 0 + k 1 1|) :
    ∃ a b μ : ℝ, a ≠ b ∧ 0 < μ ∧ μ < 1 ∧
      (k 0 0 : ℝ) - k 1 1 = k 1 0 * (a + b) ∧ -(k 0 1 : ℝ) = k 1 0 * (a * b) ∧
      ∀ z : ℍ, (((k • z : ℍ) : ℂ) - a) * ((z : ℂ) - b) =
        μ * ((z : ℂ) - a) * (((k • z : ℍ) : ℂ) - b) := by
  set t : ℝ := (k 0 0 : ℝ) + k 1 1 with ht
  have hc : (k 1 0 : ℝ) ≠ 0 := by exact_mod_cast (offDiag_ne_zero hk).1
  have hdet : (k 0 0 : ℝ) * k 1 1 - k 0 1 * k 1 0 = 1 := by exact_mod_cast det_entries k
  have habs : 2 < |t| := by
    have : ((2 : ℤ) : ℝ) < ((|k 0 0 + k 1 1| : ℤ) : ℝ) := Int.cast_lt.2 hk
    simpa [ht] using this
  have hpos : 0 < t ^ 2 - 4 := by nlinarith [abs_mul_abs_self t]
  obtain ⟨l, hl, hl1⟩ : ∃ l : ℝ, l ^ 2 - t * l + 1 = 0 ∧ 1 < l ^ 2 := by
    rcases lt_abs.1 habs with h | h
    · refine ⟨(t + √(t ^ 2 - 4)) / 2, by nlinarith [Real.sq_sqrt hpos.le], ?_⟩
      nlinarith [Real.sqrt_nonneg (t ^ 2 - 4)]
    · refine ⟨(t - √(t ^ 2 - 4)) / 2, by nlinarith [Real.sq_sqrt hpos.le], ?_⟩
      nlinarith [Real.sqrt_nonneg (t ^ 2 - 4)]
  have hl0 : l ≠ 0 := fun h => by norm_num [h] at hl
  have hl' : t - l = l⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination -hl)
  refine ⟨(l - k 1 1) / k 1 0, (t - l - k 1 1) / k 1 0, (l ^ 2)⁻¹, fun e => ?_,
    inv_pos.2 (zero_lt_one.trans hl1), inv_lt_one_of_one_lt₀ hl1, ?_, ?_, fun z => ?_⟩
  · rw [div_left_inj' hc, hl'] at e
    have : l * l = 1 := by
      have e' : l = l⁻¹ := by linarith
      nth_rewrite 2 [e']
      exact mul_inv_cancel₀ hl0
    nlinarith
  · field_simp
    rw [ht]
    ring
  · field_simp
    rw [ht] at hl ⊢
    linear_combination hl + hdet
  · set a : ℝ := (l - k 1 1) / k 1 0 with ha
    set b : ℝ := (t - l - k 1 1) / k 1 0 with hb
    have ca : (k 1 0 : ℝ) * a = l - k 1 1 := mul_div_cancel₀ _ hc
    have cb : (k 1 0 : ℝ) * b = t - l - k 1 1 := mul_div_cancel₀ _ hc
    have fa : (k 0 1 : ℝ) - k 1 1 * a = -(k 0 0 - k 1 0 * a) * a := by
      refine mul_right_cancel₀ hc ?_
      rw [ht] at hl
      linear_combination -hdet - hl - (k 1 0 * a - (k 0 0 : ℝ) + l) * ca
    have fb : (k 0 1 : ℝ) - k 1 1 * b = -(k 0 0 - k 1 0 * b) * b := by
      refine mul_right_cancel₀ hc ?_
      rw [ht] at hl cb
      linear_combination -hdet - hl -
        (k 1 0 * b - (k 0 0 : ℝ) + (k 0 0 + k 1 1 - l)) * cb
    have ga : (k 0 0 : ℝ) - k 1 0 * a = (l ^ 2)⁻¹ * l := by
      rw [ca, pow_two, mul_inv, mul_assoc, inv_mul_cancel₀ hl0, mul_one, ← hl', ht]
      ring
    have gb : (k 0 0 : ℝ) - k 1 0 * b = l := by
      rw [cb, ht]
      ring
    have hden : (k 1 0 : ℂ) * z + (k 1 1 : ℂ) ≠ 0 := by
      intro h0
      have h1 := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        Complex.zero_im, zero_mul, add_zero] at h1
      exact (mul_ne_zero hc z.im_pos.ne') h1
    have hz : ((k • z : ℍ) : ℂ) * ((k 1 0 : ℂ) * z + (k 1 1 : ℂ)) =
        (k 0 0 : ℂ) * z + (k 0 1 : ℂ) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
      rw [div_mul_cancel₀ _ hden]
    have fa' : (k 0 1 : ℂ) - k 1 1 * (a : ℂ) = -((k 0 0 : ℂ) - k 1 0 * a) * a := by
      exact_mod_cast fa
    have fb' : (k 0 1 : ℂ) - k 1 1 * (b : ℂ) = -((k 0 0 : ℂ) - k 1 0 * b) * b := by
      exact_mod_cast fb
    have ga' : (k 0 0 : ℂ) - k 1 0 * (a : ℂ) = (((l ^ 2)⁻¹ : ℝ) : ℂ) * (l : ℂ) := by
      exact_mod_cast ga
    have gb' : (k 0 0 : ℂ) - k 1 0 * (b : ℂ) = (l : ℂ) := by exact_mod_cast gb
    refine mul_right_cancel₀ hden ?_
    linear_combination ((z : ℂ) - b) * hz + ((z : ℂ) - b) * fa' +
      ((z : ℂ) - a) * ((z : ℂ) - b) * ga' -
      (((l ^ 2)⁻¹ : ℝ) : ℂ) * ((z : ℂ) - a) *
        (hz + fb' + ((z : ℂ) - b) * gb')

/-- A point of the half-plane is no real number. -/
theorem coe_sub_ofReal_ne_zero (z : ℍ) (a : ℝ) : (z : ℂ) - a ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at this
  exact z.im_pos.ne' this

/-- A line on which the ratio of the differences to two real numbers is contracted by one period
tends to the first of them. -/
theorem tendsto_axisEnd_atTop {a b μ : ℝ} (hab : a ≠ b) (h0 : 0 < μ) (h1 : μ < 1) {G : ℝ → ℍ}
    (hG : Continuous G) (h : ∀ t, ((G (t + 1) : ℂ) - a) * ((G t : ℂ) - b) =
      μ * ((G t : ℂ) - a) * ((G (t + 1) : ℂ) - b)) :
    Tendsto (fun t => (G t : ℂ)) atTop (𝓝 (a : ℂ)) := by
  set u : ℝ → ℂ := fun t => ((G t : ℂ) - a) / ((G t : ℂ) - b) with hu
  have hne : ∀ t, (G t : ℂ) - b ≠ 0 := fun t => coe_sub_ofReal_ne_zero _ b
  have hstep : ∀ t, u (t + 1) = μ * u t := fun t => by
    simp only [hu]
    rw [← mul_div_assoc, div_eq_div_iff (hne _) (hne _), h]
  have hn : ∀ (n : ℕ) (t : ℝ), u (t + n) = (μ : ℂ) ^ n * u t := by
    intro n t
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, hstep, ih, pow_succ]; ring
  have huc : Continuous u :=
    ((UpperHalfPlane.continuous_coe.comp hG).sub continuous_const).div
      ((UpperHalfPlane.continuous_coe.comp hG).sub continuous_const) hne
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    huc.continuousOn
  have hlim : Tendsto (fun t : ℝ => μ ^ ⌊t⌋₊ * M) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp
      tendsto_nat_floor_atTop).mul_const M
  have hu0 : Tendsto u atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have e := hn ⌊t⌋₊ (t - ⌊t⌋₊)
    rw [sub_add_cancel] at e
    rw [e, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le]
    gcongr
    exact hM _ ⟨sub_nonneg.2 (Nat.floor_le ht), by linarith [Nat.lt_floor_add_one t]⟩
  have hinv : ∀ t, (G t : ℂ) = ((a : ℂ) - u t * b) / (1 - u t) := fun t => by
    have hd : (1 : ℂ) - u t ≠ 0 := by
      rw [hu]
      simp only
      rw [one_sub_div (hne t), sub_sub_sub_cancel_left, ← Complex.ofReal_sub]
      exact div_ne_zero (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hab)) (hne t)
    rw [eq_div_iff hd]
    simp only [hu]
    field_simp [hne t]
    ring
  have := ((hu0.mul_const (b : ℂ)).const_sub (a : ℂ)).div (hu0.const_sub (1 : ℂ)) (by norm_num)
  simpa [← hinv] using this.congr fun t => (hinv t).symm

/-- The same line tends backwards to the second number. -/
theorem tendsto_axisEnd_atBot {a b μ : ℝ} (hab : a ≠ b) (h0 : 0 < μ) (h1 : μ < 1) {G : ℝ → ℍ}
    (hG : Continuous G) (h : ∀ t, ((G (t + 1) : ℂ) - a) * ((G t : ℂ) - b) =
      μ * ((G t : ℂ) - a) * ((G (t + 1) : ℂ) - b)) :
    Tendsto (fun t => (G t : ℂ)) atBot (𝓝 (b : ℂ)) := by
  have := tendsto_axisEnd_atTop (G := fun t => G (-t)) hab.symm h0 h1 (hG.comp continuous_neg)
    fun t => by
      have e := h (-(t + 1))
      rw [show -(t + 1) + 1 = -t by ring] at e
      linear_combination e
  simpa [Function.comp_def] using this.comp tendsto_neg_atBot_atTop

/-- A line with limits at both ends closes to a path. -/
theorem exists_path_of_tendsto {f : ℝ → ℂ} (hf : Continuous f) {A B : ℂ}
    (hA : Tendsto f atBot (𝓝 A)) (hB : Tendsto f atTop (𝓝 B)) :
    ∃ γ : unitInterval → ℂ, Continuous γ ∧ γ 0 = A ∧ γ 1 = B ∧
      ∀ s, γ s = A ∨ γ s = B ∨ ∃ t, γ s = f t := by
  set g : ℝ → ℂ := f ∘ Real.tan with hg
  have hgc : ContinuousOn g (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    hf.comp_continuousOn Real.continuousOn_tan_Ioo
  have hl := hA.comp Real.tendsto_tan_neg_pi_div_two
  have hr := hB.comp Real.tendsto_tan_pi_div_two
  have hlt : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  have hext := continuousOn_Icc_extendFrom_Ioo hgc hl hr
  have hmem : ∀ s : unitInterval,
      -(Real.pi / 2) + Real.pi * s ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun s =>
    ⟨by nlinarith [Real.pi_pos, s.2.1], by nlinarith [Real.pi_pos, s.2.2]⟩
  refine ⟨fun s => extendFrom (Ioo (-(Real.pi / 2)) (Real.pi / 2)) g
    (-(Real.pi / 2) + Real.pi * s), hext.comp_continuous (by fun_prop) hmem, ?_, ?_, fun s => ?_⟩
  · simpa using eq_lim_at_left_extendFrom_Ioo hlt hl
  · have e : -(Real.pi / 2) + Real.pi * ((1 : unitInterval) : ℝ) = Real.pi / 2 := by simp; ring
    simp only [e]
    exact eq_lim_at_right_extendFrom_Ioo hlt hr
  · rcases (hmem s).1.lt_or_eq with h1 | h1
    · rcases (hmem s).2.lt_or_eq with h2 | h2
      · exact Or.inr (Or.inr ⟨_, extendFrom_extends hgc _ ⟨h1, h2⟩⟩)
      · simp only [h2]
        exact Or.inr (Or.inl (eq_lim_at_right_extendFrom_Ioo hlt hr))
    · simp only [← h1]
      exact Or.inl (eq_lim_at_left_extendFrom_Ioo hlt hl)

/-- The map of the half-plane onto the disc. -/
theorem norm_cayley_lt_one (z : ℍ) : ‖((z : ℂ) - Complex.I) / (z + Complex.I)‖ < 1 := by
  have hne : (z : ℂ) + Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith [z.im_pos]
  rw [norm_div, div_lt_one (norm_pos_iff.2 hne), ← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (norm_nonneg ((z : ℂ) + Complex.I))]
  refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
  have : 0 < (z : ℂ).im := z.im_pos
  nlinarith

/-- The side of a chord of the circle on which a point lies, in the coordinate of the line. -/
theorem cayley_chord_im (a b x : ℝ) :
    (conj (((a : ℂ) - Complex.I) / (a + Complex.I) - ((b : ℂ) - Complex.I) / (b + Complex.I)) *
        (((x : ℂ) - Complex.I) / (x + Complex.I) - ((b : ℂ) - Complex.I) / (b + Complex.I))).im =
      4 * ((a - b) * (x - b) * (x - a)) /
        ((a ^ 2 + 1) * (b ^ 2 + 1) * (x ^ 2 + 1)) := by
  have hne : ∀ r : ℝ, (r : ℂ) + Complex.I ≠ 0 := fun r h => by
    simpa using congrArg Complex.im h
  have hne' : ∀ r : ℝ, (r : ℂ) - Complex.I ≠ 0 := fun r h => by
    simpa using congrArg Complex.im h
  have hpos : ∀ r : ℝ, (r : ℂ) ^ 2 + 1 = ((r : ℂ) + Complex.I) * ((r : ℂ) - Complex.I) :=
    fun r => by linear_combination Complex.I_sq
  have e : conj (((a : ℂ) - Complex.I) / (a + Complex.I) - ((b : ℂ) - Complex.I) /
      (b + Complex.I)) *
      (((x : ℂ) - Complex.I) / (x + Complex.I) - ((b : ℂ) - Complex.I) / (b + Complex.I)) =
      (((4 * ((a - b) * (x - b)) : ℝ) : ℂ) * (((a : ℂ) + Complex.I) * ((x : ℂ) - Complex.I))) /
        (((a ^ 2 + 1) * (b ^ 2 + 1) * (x ^ 2 + 1) : ℝ) : ℂ) := by
    simp only [map_sub, map_div₀, map_add, Complex.conj_ofReal, Complex.conj_I, sub_neg_eq_add,
      ← sub_eq_add_neg]
    push_cast
    rw [hpos, hpos, hpos]
    field_simp [hne a, hne b, hne x, hne' a, hne' b, hne' x]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [e, Complex.div_ofReal_im]
  congr 1
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
  ring

/-- **Crossing axes force equivariant lines to meet.** -/
theorem exists_eq_of_axesCross {k l : SL(2, ℤ)} (hk : 2 < |k 0 0 + k 1 1|)
    (hl : 2 < |l 0 0 + l 1 1|) (hx : AxesCross k l) {G H : ℝ → ℍ} (hG : Continuous G)
    (hH : Continuous H) (hGk : ∀ t, G (t + 1) = k • G t) (hHl : ∀ t, H (t + 1) = l • H t) :
    ∃ t t', G t = H t' := by
  obtain ⟨a, b, μ, hab, hμ0, hμ1, ksum, kprod, hz⟩ := exists_axisEnds hk
  obtain ⟨a', b', ν, hab', hν0, hν1, lsum, lprod, hz'⟩ := exists_axisEnds hl
  have hres : (axisResultant k l : ℝ) =
      (k 1 0 * l 1 0 : ℝ) ^ 2 * (((a' - a) * (a' - b)) * ((b' - a) * (b' - b))) := by
    have e1 : (k 1 1 : ℝ) - k 0 0 = -(k 1 0 * (a + b)) := by linarith
    have e2 : (l 1 1 : ℝ) - l 0 0 = -(l 1 0 * (a' + b')) := by linarith
    unfold axisResultant
    push_cast
    rw [kprod, lprod, e1, e2]
    ring
  have hneg : ((a' - a) * (a' - b)) * ((b' - a) * (b' - b)) < 0 := by
    have hlt : (axisResultant k l : ℝ) < 0 := Int.cast_lt_zero.2 hx
    rw [hres] at hlt
    nlinarith [sq_nonneg (k 1 0 * l 1 0 : ℝ)]
  have hrec : ∀ t, ((G (t + 1) : ℂ) - a) * ((G t : ℂ) - b) =
      μ * ((G t : ℂ) - a) * ((G (t + 1) : ℂ) - b) := fun t => by rw [hGk]; exact hz (G t)
  have hrec' : ∀ t, ((H (t + 1) : ℂ) - a') * ((H t : ℂ) - b') =
      ν * ((H t : ℂ) - a') * ((H (t + 1) : ℂ) - b') := fun t => by rw [hHl]; exact hz' (H t)
  set cay : ℂ → ℂ := fun z => (z - Complex.I) / (z + Complex.I) with hcay
  have hcat : ∀ r : ℝ, ContinuousAt cay r := fun r =>
    (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const)
      fun h => by simpa using congrArg Complex.im h
  have hzI : ∀ z : ℍ, (z : ℂ) + Complex.I ≠ 0 := fun z h => by
    have := congrArg Complex.im h
    simp at this
    linarith [z.im_pos]
  have hline : ∀ {F : ℝ → ℍ}, Continuous F → Continuous fun t => cay (F t) := fun hF =>
    ((UpperHalfPlane.continuous_coe.comp hF).sub continuous_const).div
      ((UpperHalfPlane.continuous_coe.comp hF).add continuous_const) fun t => hzI _
  have hn1 : ∀ r : ℝ, ‖cay r‖ = 1 := fun r => by
    have e : (r : ℂ) - Complex.I = conj ((r : ℂ) + Complex.I) := by simp [sub_eq_add_neg]
    rw [hcay, norm_div, e, RCLike.norm_conj, div_self]
    exact norm_ne_zero_iff.2 fun h => by simpa using congrArg Complex.im h
  obtain ⟨P, hP, hP0, hP1, hPv⟩ := exists_path_of_tendsto (hline hG)
    ((hcat b).tendsto.comp (tendsto_axisEnd_atBot hab hμ0 hμ1 hG hrec))
    ((hcat a).tendsto.comp (tendsto_axisEnd_atTop hab hμ0 hμ1 hG hrec))
  obtain ⟨Q, hQ, hQ0, hQ1, hQv⟩ := exists_path_of_tendsto (hline hH)
    ((hcat b').tendsto.comp (tendsto_axisEnd_atBot hab' hν0 hν1 hH hrec'))
    ((hcat a').tendsto.comp (tendsto_axisEnd_atTop hab' hν0 hν1 hH hrec'))
  have hPd : ∀ s, ‖P s‖ ≤ 1 := fun s => by
    rcases hPv s with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [(hn1 b).le, (hn1 a).le, (norm_cayley_lt_one _).le]
  have hQd : ∀ s, ‖Q s‖ ≤ 1 := fun s => by
    rcases hQv s with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [(hn1 b').le, (hn1 a').le, (norm_cayley_lt_one _).le]
  have hside : ∀ x : ℝ, (conj (P 1 - P 0) * (cay x - P 0)).im =
      4 * ((a - b) * (x - b) * (x - a)) / ((a ^ 2 + 1) * (b ^ 2 + 1) * (x ^ 2 + 1)) := fun x => by
    rw [hP0, hP1]
    exact cayley_chord_im a b x
  have hopp : ((a - b) * (a' - b) * (a' - a)) * ((a - b) * (b' - b) * (b' - a)) < 0 := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hab)]
  have hDen : ∀ x : ℝ, 0 < (a ^ 2 + 1) * (b ^ 2 + 1) * (x ^ 2 + 1) := fun x => by positivity
  have hmeet : ∃ s s', P s = Q s' := by
    rcases mul_neg_iff.1 hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Complex.exists_eq_of_interlaced_closedBall hP hQ hPd hQd (by rw [hP0]; exact hn1 b)
        (by rw [hP1]; exact hn1 a) (by rw [hQ0]; exact hn1 b') (by rw [hQ1]; exact hn1 a') ?_ ?_
      · rw [hQ0, hside]
        exact div_neg_of_neg_of_pos (by linarith) (hDen _)
      · rw [hQ1, hside]
        exact div_pos (by linarith) (hDen _)
    · obtain ⟨s, s', e⟩ := Complex.exists_eq_of_interlaced_closedBall hP
        (hQ.comp unitInterval.continuous_symm) hPd (fun s => hQd _) (by rw [hP0]; exact hn1 b)
        (by rw [hP1]; exact hn1 a) (by simp [hQ1, hn1]) (by simp [hQ0, hn1])
        (by
          simp only [Function.comp_apply, unitInterval.symm_zero, hQ1, hside]
          exact div_neg_of_neg_of_pos (by linarith) (hDen _))
        (by
          simp only [Function.comp_apply, unitInterval.symm_one, hQ0, hside]
          exact div_pos (by linarith) (hDen _))
      exact ⟨s, _, e⟩
  obtain ⟨s, s', e⟩ := hmeet
  have hneq : a ≠ a' ∧ a ≠ b' ∧ b ≠ a' ∧ b ≠ b' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp at hneg
  have hinj : ∀ x y : ℂ, x + Complex.I ≠ 0 → y + Complex.I ≠ 0 → cay x = cay y → x = y := by
    intro x y hx0 hy0 h
    simp only [hcay] at h
    rw [div_eq_div_iff hx0 hy0] at h
    have : (2 * Complex.I) * (x - y) = 0 := by linear_combination h
    simpa [sub_eq_zero] using this
  have hrI : ∀ r : ℝ, (r : ℂ) + Complex.I ≠ 0 := fun r h => by
    simpa using congrArg Complex.im h
  have hrr : ∀ r r' : ℝ, cay r = cay r' → r = r' := fun r r' h =>
    Complex.ofReal_injective (hinj _ _ (hrI r) (hrI r') h)
  have hrz : ∀ (r : ℝ) (z : ℍ), cay r ≠ cay z := fun r z h =>
    coe_sub_ofReal_ne_zero z r (sub_eq_zero.2 (hinj _ _ (hrI r) (hzI z) h).symm)
  rcases hPv s with p | p | ⟨t, p⟩ <;> rcases hQv s' with q | q | ⟨t', q⟩ <;> rw [p, q] at e
  · exact absurd (hrr _ _ e) hneq.2.2.2
  · exact absurd (hrr _ _ e) hneq.2.2.1
  · exact absurd e (hrz _ _)
  · exact absurd (hrr _ _ e) hneq.2.1
  · exact absurd (hrr _ _ e) hneq.1
  · exact absurd e (hrz _ _)
  · exact absurd e.symm (hrz _ _)
  · exact absurd e.symm (hrz _ _)
  · exact ⟨t, t', UpperHalfPlane.ext (hinj _ _ (hzI _) (hzI _) e)⟩

end Surface
