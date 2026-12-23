import Canon.Other.Proofs.Lemmas.Knot.Tie.Invariance
import Canon.Other.Proofs.Lemmas.Knot.Tie.Squeezed
import Canon.Other.Proofs.Lemmas.Knot.Tie.Window

/-!
# A plane sum in normal form is a sum formed by tying

The conformal map sending the round circle to the first axis carries the part of the sum from the
right summand into the unit ball and the rest out of it, so the sum becomes the result of tying a
long knot of the right summand into a chart of the left one.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Real

namespace Canon.Tie

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A knot in `x > -1` keeps its type under the map to the axis. -/
theorem exists_circleToAxis (K : Knot) (hK : ∀ t, -1 < K.curve t 0) :
    ∃ M : Knot, (M.curve = fun t => circleToAxis (K.curve t)) ∧ K.type = M.type := by
  have hp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < 1 + 1 * u * K.curve t 0 := fun u hu t => by
    rcases eq_or_lt_of_le hu.1 with e | e
    · rw [← e]; norm_num
    · nlinarith [mul_lt_mul_of_pos_left (hK t) e, hu.2]
  obtain ⟨M₁, hM₁, e₁⟩ := exists_specialConformal (K := K) (c := 1) hp
  obtain ⟨M₂, hM₂, e₂⟩ := exists_quarterTurn M₁ (σ := 1) (by norm_num)
  refine ⟨M₂, funext fun t => ?_, e₁.trans e₂⟩
  rw [hM₂, circleToAxis_eq (conformalDen_pos (by linarith [hK t]))]
  simp [hM₁]

/-- A window change of parameter keeps the outside of its window away from the inside. -/
lemma norm_coe_windowReparam {c : ℝ} (hc : 0 < c) {h : CircleReparam}
    (hh : ∀ s, |s| ≤ 3 / 8 → h.toFun s = arctan (c * s) / π) {o : ℝ} (ho : |o| ≤ 1 / 2)
    (hlo : 3 / 8 < |o|) : arctan (c * (3 / 8)) / π < ‖(h.toFun o : UnitAddCircle)‖ := by
  set a := arctan (c * (3 / 8)) / π with ha
  have hm := h.strictMono
  have e1 : h.toFun (3 / 8) = a := hh _ (by norm_num)
  have e2 : h.toFun (-(3 / 8)) = -a := by
    rw [hh _ (by norm_num), mul_neg, arctan_neg, neg_div]
  have ha0 : 0 < a := div_pos (arctan_pos.2 (by positivity)) pi_pos
  have ha2 : a < 1 / 2 := by
    rw [ha, div_lt_iff₀ pi_pos]; linarith [arctan_lt_pi_div_two (c * (3 / 8))]
  have e3 : h.toFun (-(3 / 8) + 1) = 1 - a := by rw [h.map_add_one, e2]; ring
  obtain ⟨z, hz1, hz2, hz3⟩ : ∃ z, a < z ∧ z < 1 - a ∧
      ((h.toFun o : ℝ) : UnitAddCircle) = z := by
    rcases le_total 0 o with hpos | hneg
    · rw [abs_of_nonneg hpos] at hlo ho
      exact ⟨h.toFun o, e1 ▸ hm hlo, e3 ▸ hm (by linarith), rfl⟩
    · rw [abs_of_nonpos hneg] at hlo ho
      refine ⟨h.toFun (o + 1), e1 ▸ hm (by linarith), e3 ▸ hm (by linarith), ?_⟩
      rw [h.map_add_one, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  rw [hz3]
  rcases le_total z (1 / 2) with h' | h'
  · rw [norm_coe_of_abs_le (abs_le.2 ⟨by linarith, h'⟩), abs_of_pos (by linarith)]
    exact hz1
  · rw [norm_coe_of_half_le h' (by linarith)]
    linarith

variable {A B L : Knot} {δ : ℝ}

/-- The radii by which the window can be taken. -/
theorem exists_windowRadius (h : IsNormalForm A B L δ) (hA : ∀ t, -1 < A.curve t 0) :
    ∃ ρ, 1 < ρ ∧ ρ ≤ 9 / 8 ∧ arctan ρ / π ≤ 1 / 4 + δ ∧
      ∀ t : ℝ, 1 / 4 + δ ≤ ‖(t : UnitAddCircle)‖ → ρ < ‖circleToAxis (A.curve t)‖ := by
  have hδ := h.pos
  obtain ⟨N, hN, -⟩ := exists_circleToAxis A hA
  have hkey : ∀ t : ℝ, 1 / 4 + δ ≤ ‖(t : UnitAddCircle)‖ → 1 < ‖N.curve t‖ := fun t ht => by
    have hden : 0 < conformalDen 1 (A.curve t) := conformalDen_pos (by linarith [hA t])
    have h1 := norm_circleToAxis_sq hden
    have h2 : 0 < -(4 * A.curve t 0 / conformalDen 1 (A.curve t)) :=
      neg_pos.2 (div_neg_of_neg_of_pos (by linarith [h.left_neg t (by linarith)]) hden)
    rw [hN]
    nlinarith [norm_nonneg (circleToAxis (A.curve t))]
  have hδ8 := h.le_eighth
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := 1 / 4 + δ) (b := 3 / 4 - δ)).exists_isMinOn
    (nonempty_Icc.2 (by linarith)) N.contDiff_curve.continuous.norm.continuousOn
  have hm1 : 1 < ‖N.curve t₀‖ := by
    refine hkey t₀ ?_
    rcases le_total t₀ (1 / 2) with h' | h'
    · rw [norm_coe_of_abs_le (abs_le.2 ⟨by linarith [ht₀.1], h'⟩),
        abs_of_nonneg (by linarith [ht₀.1])]
      exact ht₀.1
    · rw [norm_coe_of_half_le h' (by linarith [ht₀.2])]
      linarith [ht₀.2]
  have hm : ∀ t : ℝ, 1 / 4 + δ ≤ ‖(t : UnitAddCircle)‖ → ‖N.curve t₀‖ ≤ ‖N.curve t‖ :=
    fun t ht => by
      rw [UnitAddCircle.norm_eq] at ht
      have h2 := abs_sub_round t
      set o := t - round t with ho
      have hp : N.curve t = N.curve o := by
        rw [show o = t - (round t : ℝ) * 1 by rw [ho, mul_one]]
        exact ((N.periodic_curve.int_mul _).sub_eq t).symm
      rw [hp]
      rcases le_total 0 o with h' | h'
      · rw [abs_of_nonneg h'] at ht h2
        exact isMinOn_iff.1 hmin o ⟨ht, by linarith⟩
      · rw [abs_of_nonpos h'] at ht h2
        rw [← N.periodic_curve o]
        exact isMinOn_iff.1 hmin (o + 1) ⟨by linarith, by linarith⟩
  set T := tan (π * (1 / 4 + δ))
  have hT : 1 < T := by
    rw [← tan_pi_div_four]
    exact tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pi_pos]) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])
  set m := min (min T ‖N.curve t₀‖) (9 / 8)
  have hm' : 1 < m := lt_min (lt_min hT hm1) (by norm_num)
  have hmT : m ≤ T := (min_le_left _ _).trans (min_le_left _ _)
  have hmN : m ≤ ‖N.curve t₀‖ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨(1 + m) / 2, by linarith, by linarith [min_le_right (min T ‖N.curve t₀‖) (9 / 8)], ?_,
    fun t ht => ?_⟩
  · rw [div_le_iff₀ pi_pos]
    calc arctan ((1 + m) / 2) ≤ arctan T := arctan_le_arctan_iff.2 (by linarith)
      _ = (1 / 4 + δ) * π := by
        rw [arctan_tan (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]; ring
  · have := hm t ht
    simp only [hN] at this hm1 hmN
    linarith

/-- The left summand in its window chart. -/
theorem exists_leftChart (h : IsNormalForm A B L δ) {N : Knot}
    (hN : N.curve = fun t => circleToAxis (A.curve t)) {ρ c : ℝ} (hρ : 1 < ρ)
    (hcρ : c * (3 / 8) = ρ) (hρδ : arctan ρ / π ≤ 1 / 4 + δ)
    (hfar : ∀ t : ℝ, 1 / 4 + δ ≤ ‖(t : UnitAddCircle)‖ → ρ < ‖circleToAxis (A.curve t)‖)
    {χ : AmbientIsotopy} (hχ : ∀ x, χ.toFun 1 x = c • x) {k : CircleReparam}
    (hk : ∀ s, |s| ≤ 3 / 8 → k.toFun s = arctan (c * s) / π) :
    IsClear (N.reparam k) χ 0 (3 / 8) := by
  have hc : 0 < c := by linarith
  have hcirc : ∀ z : ℝ, ‖(z : UnitAddCircle)‖ ≤ 1 / 4 + δ →
      N.curve z = axis (tan (π * Knot.offset 0 z)) ∧ |Knot.offset 0 z| ≤ 1 / 4 + δ := fun z hz => by
    have ho : ‖(z : UnitAddCircle)‖ = |Knot.offset 0 z| := by
      rw [UnitAddCircle.norm_eq, Knot.offset, sub_zero]
    refine ⟨?_, ho ▸ hz⟩
    rw [← N.curve_add_offset 0 z, zero_add, hN]
    show circleToAxis (A.curve (Knot.offset 0 z)) = _
    have hle := ho ▸ hz
    have hd := h.le_eighth
    rw [h.left_circle _ (by rw [norm_coe_of_abs_le (by linarith)]; exact hle), circleToAxis_unknot]
    refine (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' <;> nlinarith [abs_le.1 hle, pi_pos]
  have hin : ∀ o, |o| ≤ 3 / 8 → (N.reparam k).curve o = axis (c * o) := fun o ho => by
    rw [Knot.reparam_curve, hk o ho, hN]
    show circleToAxis (A.curve (windowAngle c o)) = _
    rw [h.left_circle _ ((norm_coe_windowAngle_le c o (T := ρ) ?_).trans hρδ),
      circleToAxis_unknot (cos_windowAngle_ne_zero c o), tan_windowAngle]
    rw [abs_mul, abs_of_pos hc, ← hcρ]
    exact mul_le_mul_of_nonneg_left ho hc.le
  refine ⟨by norm_num, by norm_num, fun s hs => by rw [hχ, smul_axis, zero_add, hin s hs],
    fun x t hx he => ?_⟩
  set o := Knot.offset 0 t
  have ho : (N.reparam k).curve o = c • x := by
    rw [← hχ, ← he, ← (N.reparam k).curve_add_offset 0 t, zero_add]
  rcases le_or_gt |o| (3 / 8) with h' | h'
  · rw [hin o h', ← smul_axis] at ho
    exact (smul_right_injective E hc.ne' ho).symm
  · exfalso
    have hnorm : ‖c • x‖ ≤ ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, ← hcρ]
      exact mul_le_mul_of_nonneg_left hx hc.le
    have hz := norm_coe_windowReparam hc hk (Knot.abs_offset_le 0 t) h'
    rw [hcρ] at hz
    rw [Knot.reparam_curve] at ho
    set z := k.toFun o
    rcases le_or_gt ‖(z : UnitAddCircle)‖ (1 / 4 + δ) with hzle | hzgt
    · obtain ⟨hz1, hz2⟩ := hcirc z hzle
      rw [hz1] at ho
      rw [UnitAddCircle.norm_eq, show z - round z = Knot.offset 0 z by
        rw [Knot.offset, sub_zero]] at hz
      set w := Knot.offset 0 z
      have hd := h.le_eighth
      rw [div_lt_iff₀ pi_pos, mul_comm] at hz
      have h5 : ρ < tan (π * |w|) := (tan_arctan ρ).symm.trans_lt <|
        tan_lt_tan_of_lt_of_lt_pi_div_two (neg_pi_div_two_lt_arctan ρ) (by nlinarith [pi_pos]) hz
      have h6 : tan (π * |w|) ≤ |tan (π * w)| := by
        rcases le_total 0 w with hw0 | hw0
        · rw [abs_of_nonneg hw0]; exact le_abs_self _
        · rw [abs_of_nonpos hw0, mul_neg, tan_neg]; exact neg_le_abs _
      rw [← ho, norm_axis] at hnorm
      linarith
    · have := hfar z hzgt.le
      have h7 : N.curve z = circleToAxis (A.curve z) := by rw [hN]
      rw [← h7, ho] at this
      linarith

/-- The right summand as a knot with a straight chart at one half whose long knot, for a turn
made from the window angle, is the scaled image under the map to the axis. -/
theorem exists_rightLongKnot (h : IsNormalForm A B L δ) (hB : ∀ t, B.curve t 0 < 1) {c : ℝ}
    (hc : 0 < c) (hc3 : c⁻¹ ≤ 3) (hc8 : 3 / 8 ≤ c) :
    ∃ (K₂ : Knot) (χ : AmbientIsotopy) (W R : ℝ) (φ : ℝ → ℝ), B.type = K₂.type ∧
      IsClear K₂ χ (1 / 2) W ∧ IsTurn R φ ∧
      longFun K₂ χ (1 / 2) φ = fun s => c⁻¹ • circleToAxis (B.curve (windowAngle c s)) := by
  have hδ := h.pos
  obtain ⟨C₁, hC₁, eC₁⟩ := exists_specialConformal (K := B) (c := -1) fun u hu t => by
    rcases eq_or_lt_of_le hu.1 with e | e
    · rw [← e]; norm_num
    · nlinarith [mul_lt_mul_of_pos_left (hB t) e, hu.2]
  obtain ⟨C, hC, eC⟩ := exists_quarterTurn C₁ (σ := -1) (by norm_num)
  have hCform : ∀ y, C.curve y =
      quarterTurn (-1) (specialConformal (-1) (B.curve y)) + !₂[0, 1, 0] := fun y => by
    simp [hC, hC₁]
  obtain ⟨k, hk⟩ := exists_windowReparam (inv_pos.2 hc) hc3
  obtain ⟨χ, hχ, hχi⟩ := exists_dilation (inv_pos.2 hc)
  set k₂ := ((CircleReparam.shift (-(1 / 2))).trans k).trans (CircleReparam.shift (1 / 2))
  have hk₂v : ∀ x, k₂.toFun x = k.toFun (x + -(1 / 2)) + 1 / 2 := fun x => rfl
  have hax : ∀ s, |s| ≤ 3 / 8 → χ.toFun 1 (axis s) = (C.reparam k₂).curve (1 / 2 + s) :=
    fun s hs => by
      have hcs : |c⁻¹ * s| ≤ 1 := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc, mul_one]
        exact hs.trans hc8
      have hb := norm_coe_windowAngle_le c⁻¹ s hcs
      rw [arctan_one, show π / 4 / π = 1 / 4 by field_simp,
        norm_coe_of_abs_le (abs_windowAngle_lt _ _).le] at hb
      rw [hχ, smul_axis, Knot.reparam_curve, hk₂v, show 1 / 2 + s + -(1 / 2) = s by ring,
        hk s hs, show arctan (c⁻¹ * s) / π = windowAngle c⁻¹ s from rfl,
        add_comm _ (1 / 2 : ℝ), hCform, h.right_circle (1 / 2 + windowAngle c⁻¹ s) ?_,
        quarterTurn_specialConformal_unknot (cos_windowAngle_ne_zero _ _), tan_windowAngle]
      set y := windowAngle c⁻¹ s
      rcases le_total y 0 with hy | hy
      · rw [norm_coe_of_abs_le (abs_le.2 ⟨by linarith [(abs_le.1 hb).1], by linarith⟩),
          abs_of_nonneg (by linarith [(abs_le.1 hb).1])]
        linarith [(abs_le.1 hb).1]
      · rw [norm_coe_of_half_le (by linarith) (by linarith [(abs_le.1 hb).2])]
        linarith [(abs_le.1 hb).2]
  obtain ⟨W, hW⟩ := exists_isClear (by norm_num : (0 : ℝ) < 3 / 8) hax
  set φ : ℝ → ℝ := fun s => k.symm.toFun (windowAngle c s + 1 / 2)
  have hkinv : ∀ y, k.toFun (k.symm.toFun y) = y := k.toFun_symm
  have hend : ∀ s, 8 / 3 ≤ |s| → k.toFun (-s⁻¹) = -(arctan (c * s)⁻¹ / π) := fun s hs => by
    rw [hk (-s⁻¹) (by
      rw [abs_neg, abs_inv, inv_le_comm₀ (by linarith) (by norm_num)]
      linarith), mul_neg, arctan_neg, neg_div, ← mul_inv]
  have hφ : IsTurn (8 / 3) φ := by
    refine ⟨k.symm.smooth.comp ((contDiff_windowAngle c).add contDiff_const), fun s => ?_,
      by norm_num, fun s hs => ?_, fun s hs => ?_⟩
    · have := ((k.symm.differentiable (windowAngle c s + 1 / 2)).hasDerivAt.comp s
        ((hasDerivAt_windowAngle c s).add_const (1 / 2))).deriv
      rw [show φ = k.symm.toFun ∘ fun s => windowAngle c s + 1 / 2 from rfl, this]
      exact mul_pos (k.symm.deriv_pos _) (by positivity)
    · refine k.strictMono.injective ?_
      show k.toFun (k.symm.toFun _) = _
      have hs0 : s < 0 := by linarith
      rw [hkinv, hend s (by rw [abs_of_neg hs0]; linarith),
        arctan_inv_of_neg (mul_neg_of_pos_of_neg hc hs0), windowAngle]
      field_simp
      ring
    · refine k.strictMono.injective ?_
      show k.toFun (k.symm.toFun _) = _
      have hs0 : 0 < s := by linarith
      rw [hkinv, show 1 - s⁻¹ = -s⁻¹ + 1 by ring, k.map_add_one,
        hend s (by rw [abs_of_pos hs0]; linarith),
        arctan_inv_of_pos (mul_pos hc hs0), windowAngle]
      field_simp
      ring
  refine ⟨C.reparam k₂, χ, W, 8 / 3, φ,
    (eC₁.trans eC).trans (Knot.type_eq_iff.2 (C.isIsotopic_reparam k₂)), hW, hφ, funext fun s => ?_⟩
  set q := windowAngle c s
  have e1 : k₂.toFun (1 / 2 + φ s) = q + 1 := by
    rw [hk₂v, show 1 / 2 + φ s + -(1 / 2) = φ s by ring]
    show k.toFun (k.symm.toFun (q + 1 / 2)) + 1 / 2 = _
    rw [hkinv]; ring
  have hgt : -1 < B.curve q 0 := by
    have hq := abs_windowAngle_lt c s
    rcases lt_or_ge ‖(q : UnitAddCircle)‖ (1 / 4 - δ) with h' | h'
    · linarith [h.right_pos q (by linarith)]
    · rw [h.right_circle q h', unknot_zero_eq_cos_norm, norm_coe_of_abs_le hq.le, ← cos_pi]
      exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl (by nlinarith [pi_pos])
  have hsm : ∀ y : E, inversion (c • y) = c⁻¹ • inversion y := fun y => by
    rw [inversion, inversion, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
    ext j
    fin_cases j <;> simp <;> field_simp
  rw [longFun, hχi, inv_inv, Knot.reparam_curve, e1, C.periodic_curve, hCform,
    ← inversion_circleToAxis_eq (conformalDen_pos (by linarith))
      (conformalDen_pos (by linarith [hB q])), hsm, inversion_inversion]

/-- A plane sum in normal form is isotopic to a sum of isotopic knots formed by tying. -/
theorem exists_isTieSum_of_normalForm (h₀ : IsNormalForm A B L δ) :
    ∃ A' B' M : Knot, A.1.IsIsotopic A'.1 ∧ B.1.IsIsotopic B'.1 ∧ L.1.IsIsotopic M.1 ∧
      IsTieSum A' B' M := by
  obtain ⟨A₀, B₀, L₀, eA, eB, eL, h, hAgt, hBlt, hLgt⟩ := h₀.exists_squeezed
  have hδ := h.pos
  obtain ⟨ρ, hρ, hρ98, hρδ, hfar⟩ := exists_windowRadius h hAgt
  set c := ρ / (3 / 8) with hc_def
  have hcρ : c * (3 / 8) = ρ := by rw [hc_def]; field_simp
  have hc : 0 < c := by linarith
  have hc3 : c ≤ 3 := by linarith
  obtain ⟨N₁, hN₁, eN₁⟩ := exists_circleToAxis A₀ hAgt
  obtain ⟨N, hN, eN⟩ := exists_circleToAxis L₀ hLgt
  obtain ⟨k, hk⟩ := exists_windowReparam hc hc3
  obtain ⟨χ, hχ, -⟩ := exists_dilation hc
  have hc₁ := exists_leftChart h hN₁ hρ hcρ hρδ hfar hχ hk
  obtain ⟨K₂, χ₂, W₂, R₂, φ, eK₂, hc₂, hφ, hlong⟩ := exists_rightLongKnot h hBlt hc
    (by rw [inv_le_comm₀ hc (by norm_num)]; linarith) (by linarith)
  have hax : ∀ s, c⁻¹ ≤ |s| → longFun K₂ χ₂ (1 / 2) φ s = axis s := fun s hs => by
    have h1 : 1 ≤ |c * s| := by
      rw [abs_mul, abs_of_pos hc]
      calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
        _ ≤ c * |s| := mul_le_mul_of_nonneg_left hs hc.le
    rw [hlong]
    show c⁻¹ • circleToAxis _ = _
    rw [h.right_circle _ ?_, circleToAxis_unknot (cos_windowAngle_ne_zero c s), tan_windowAngle,
      smul_axis, inv_mul_cancel_left₀ hc.ne']
    linarith [(quarter_le_norm_coe_windowAngle c s).2 h1]
  have hnorm : ∀ s, |s| < c⁻¹ → ‖longFun K₂ χ₂ (1 / 2) φ s‖ < c⁻¹ := fun s hs => by
    have h1 : |c * s| < 1 := by
      rw [abs_mul, abs_of_pos hc]
      calc c * |s| < c * c⁻¹ := mul_lt_mul_of_pos_left hs hc
        _ = 1 := mul_inv_cancel₀ hc.ne'
    have h2 : ‖(windowAngle c s : UnitAddCircle)‖ < 1 / 4 :=
      lt_of_not_ge fun h' => h1.not_ge ((quarter_le_norm_coe_windowAngle c s).1 h')
    have hpos := h.right_pos _ h2
    have hden : 0 < conformalDen 1 (B₀.curve (windowAngle c s)) :=
      conformalDen_pos (by linarith)
    have h3 := norm_circleToAxis_sq hden
    have h4 : 0 < 4 * B₀.curve (windowAngle c s) 0 / conformalDen 1 (B₀.curve (windowAngle c s)) :=
      div_pos (by linarith) hden
    rw [hlong]
    show ‖c⁻¹ • _‖ < _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
    refine mul_lt_of_lt_one_right (inv_pos.2 hc) ?_
    nlinarith [norm_nonneg (circleToAxis (B₀.curve (windowAngle c s)))]
  have hℓ : IsLongKnot c⁻¹ (longFun K₂ χ₂ (1 / 2) φ) :=
    ⟨contDiff_longFun hc₂ hφ, deriv_longFun_ne_zero hc₂ hφ, injective_longFun hφ,
      inv_pos.2 hc, hax, hnorm⟩
  have hRW : (1 : ℝ) * c⁻¹ < 3 / 8 := by
    rw [one_mul, inv_lt_comm₀ hc (by norm_num)]
    linarith
  refine ⟨N₁.reparam k, K₂, N.reparam k,
    Knot.type_eq_iff.1 ((eA.trans eN₁).trans (Knot.type_eq_iff.2 (N₁.isIsotopic_reparam k))),
    Knot.type_eq_iff.1 (eB.trans eK₂),
    Knot.type_eq_iff.1 ((eL.trans eN).trans (Knot.type_eq_iff.2 (N.isIsotopic_reparam k))),
    χ, 0, χ₂, 1 / 2, W₂, R₂, φ, hc₂, hφ, 3 / 8, 1, c⁻¹, hc₁, hℓ, one_pos, hRW,
    funext fun t => ?_⟩
  rw [hlong, tieFun, Knot.replaceFun, ← (N.reparam k).curve_add_offset 0 t, zero_add,
    Knot.reparam_curve]
  set o := Knot.offset 0 t
  have hcond : |o| ≤ 3 / 8 → ‖(windowAngle c o : UnitAddCircle)‖ ≤ 1 / 4 + δ := fun ho =>
    (norm_coe_windowAngle_le c o (T := ρ) (by
      rw [abs_mul, abs_of_pos hc, ← hcρ]
      exact mul_le_mul_of_nonneg_left ho hc.le)).trans hρδ
  split_ifs with h'
  · rw [hk o h'.le, hN, hχ, one_smul, div_one]
    show circleToAxis (L₀.curve (windowAngle c o)) =
      c • (c⁻¹ • circleToAxis (B₀.curve (windowAngle c o)))
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    rcases le_total ‖(windowAngle c o : UnitAddCircle)‖ (1 / 4) with hle | hge
    · rw [h.eq_right _ hle]
    · rw [h.eq_left _ hge, h.left_circle _ (hcond h'.le), h.right_circle _ (by linarith)]
  · rw [← (N₁.reparam k).curve_add_offset 0 t, zero_add, Knot.reparam_curve, hN, hN₁]
    show circleToAxis (L₀.curve (k.toFun o)) = circleToAxis (A₀.curve (k.toFun o))
    have hρ4 : 1 / 4 < arctan ρ / π := by
      rw [lt_div_iff₀ pi_pos, show 1 / 4 * π = arctan 1 by rw [arctan_one]; ring]
      exact arctan_strictMono hρ
    rw [h.eq_left _ ?_]
    rcases eq_or_lt_of_le (not_lt.1 h') with e | e
    · rw [hk o e.ge]
      refine (quarter_le_norm_coe_windowAngle c o).2 ?_
      rw [abs_mul, abs_of_pos hc, ← e, hcρ]
      exact hρ.le
    · have := norm_coe_windowReparam hc hk (Knot.abs_offset_le 0 t) e
      rw [hcρ] at this
      linarith

end Canon.Tie
