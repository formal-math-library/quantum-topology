import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Knot.Satellite.LoopPattern
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The flattened Whitehead pattern

The Whitehead pattern swings over two thirds of a turn to either side. Seen from the side it is two
parallel strands over the middle of its swing and a clasp opposite. It is deformed through patterns
until, away from the clasp, the two strands lie in the horizontal plane at distance one from each
other; then its shadow crosses itself in the two points of the clasp only.

## Main definitions

* `Canon.DoublePattern.curve`: the deformation, for either clasp.

## Main results

* `Canon.DoublePattern.isLoopPattern_curve`
* `Canon.DoublePattern.eq_or_clasp`: where the shadow of the deformed pattern meets itself.
* `Canon.IsLoopPattern.mul_const`: a pattern turned in the plane is a pattern.
-/

noncomputable section

open Set Real Function
open scoped ContDiff

namespace Canon

/-- A pattern whose disc is multiplied by a number other than zero is a pattern. -/
theorem IsLoopPattern.mul_const {P : ℝ → ℝ × ℂ} (hP : IsLoopPattern P) {z : ℂ} (hz : z ≠ 0) :
    IsLoopPattern fun t => ((P t).1, z * (P t).2) := by
  refine ⟨hP.contDiff.fst.prodMk (contDiff_const.mul hP.contDiff.snd),
    fun t => by simp [hP.periodic t], fun t t' k e => hP.injective t t' k ?_, fun t e => ?_⟩
  · simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at e ⊢
    exact ⟨e.1, mul_left_cancel₀ hz e.2⟩
  · have h := (hP.contDiff.differentiable (by simp) t).hasDerivAt
    have hd : HasDerivAt (fun t => ((P t).1, z * (P t).2)) ((deriv P t).1, z * (deriv P t).2) t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t h).prodMk
        (((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t h).const_mul z)
    rw [hd.deriv, Prod.ext_iff] at e
    exact hP.deriv_ne_zero t (Prod.ext e.1 ((mul_eq_zero.1 e.2).resolve_left hz))

namespace DoublePattern

/-- The position across the band: at first half the cosine, at last equal to `0` and `1` on the
two strands. -/
def spread (u c : ℝ) : ℝ :=
  (1 - u) * (c / 2) + u * smoothTransition ((c + 24 / 25) / (48 / 25))

/-- The factor of the height: at first a quarter, at last zero over the middle of the swing. -/
def lift (u a : ℝ) : ℝ := (1 - u) / 4 + u * smoothTransition (8 * a ^ 2 - 1 / 2)

/-- The deformation of the pattern at the time `u`, for the clasp `s`: the swing, the position
across the band and the height. -/
def curve (s u t : ℝ) : ℝ × ℂ :=
  (2 / 3 * sin (2 * π * t),
    ⟨-spread u (cos (2 * π * t)),
      s * sin (2 * π * t) * lift u (sin (2 * π * t)) * cos (2 * π * t)⟩)

lemma contDiff_curve (s : ℝ) : ContDiff ℝ ∞ (uncurry (curve s)) := by
  have hS : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin (2 * π * p.2) :=
    (contDiff_const.mul contDiff_snd).sin
  have hC : ContDiff ℝ ∞ fun p : ℝ × ℝ => cos (2 * π * p.2) :=
    (contDiff_const.mul contDiff_snd).cos
  have hsp : ContDiff ℝ ∞ fun p : ℝ × ℝ => spread p.1 (cos (2 * π * p.2)) :=
    ((contDiff_const.sub contDiff_fst).mul (hC.div_const 2)).add
      (contDiff_fst.mul (smoothTransition.contDiff.comp ((hC.add contDiff_const).div_const _)))
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ => lift p.1 (sin (2 * π * p.2)) :=
    ((contDiff_const.sub contDiff_fst).div_const _).add
      (contDiff_fst.mul (smoothTransition.contDiff.comp
        ((contDiff_const.mul (hS.pow 2)).sub contDiff_const)))
  exact (contDiff_const.mul hS).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp
      (hsp.neg.prodMk (((contDiff_const.mul hS).mul hl).mul hC)))

lemma periodic_curve (s u : ℝ) : Periodic (curve s u) 1 := fun t => by
  simp [curve, mul_add]

/-- At the start the deformation is the pattern turned a quarter. -/
lemma curve_zero (s t : ℝ) : curve s 0 t = (2 / 3 * sin (2 * π * t),
    Complex.I * ⟨s * sin (2 * π * t) * cos (2 * π * t) / 4, cos (2 * π * t) / 2⟩) := by
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [curve, spread, lift]
  ring

lemma lift_pos {u a : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ha : 1 / 4 < |a|) : 0 < lift u a := by
  have h : 0 < smoothTransition (8 * a ^ 2 - 1 / 2) :=
    smoothTransition.pos_of_pos (by rw [← sq_abs]; nlinarith)
  rcases hu.2.eq_or_lt with rfl | hlt
  · simpa [lift] using h
  · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hu.1 h.le)

lemma lift_one_of_le {a : ℝ} (ha : |a| ≤ 1 / 4) : lift 1 a = 0 := by
  rw [lift, smoothTransition.zero_of_nonpos (by rw [← sq_abs]; nlinarith [abs_nonneg a])]
  ring

/-- Away from the saturated ends the position across the band increases. -/
lemma strictMonoOn_spread {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (spread u) (Icc (-(24 / 25)) (24 / 25)) := by
  intro c hc c' hc' hlt
  have hT : smoothTransition ((c + 24 / 25) / (48 / 25)) <
      smoothTransition ((c' + 24 / 25) / (48 / 25)) :=
    smoothTransition_strictMonoOn
      ⟨div_nonneg (by linarith [hc.1]) (by norm_num),
        (div_le_one (by norm_num)).2 (by linarith [hc.2])⟩
      ⟨div_nonneg (by linarith [hc'.1]) (by norm_num),
        (div_le_one (by norm_num)).2 (by linarith [hc'.2])⟩
      (div_lt_div_of_pos_right (by linarith) (by norm_num))
  rcases hu.1.eq_or_lt with rfl | h0
  · simp [spread]; linarith
  · unfold spread
    nlinarith [mul_pos h0 (sub_pos.2 hT), hu.2]

lemma monotone_spread {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : Monotone (spread u) := fun c c' h =>
  add_le_add (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hu.2))
    (mul_le_mul_of_nonneg_left
      (smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by norm_num))) hu.1)

lemma spread_one_of_le {c : ℝ} (h : c ≤ -(24 / 25)) : spread 1 c = 0 := by
  simp [spread, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith : c + 24 / 25 ≤ 0) (by norm_num : (0 : ℝ) ≤ 48 / 25))]

lemma spread_one_of_ge {c : ℝ} (h : 24 / 25 ≤ c) : spread 1 c = 1 := by
  simp [spread, smoothTransition.one_of_one_le
    ((one_le_div (by norm_num)).2 (by linarith : (48 / 25 : ℝ) ≤ c + 24 / 25))]

lemma spread_mem {c : ℝ} : spread 1 c ∈ Icc (0 : ℝ) 1 := by
  simp [spread, smoothTransition.nonneg, smoothTransition.le_one]

/-- The two strands are never at one place across the band. -/
lemma eq_zero_of_spread_neg {u c : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h : spread u (-c) = spread u c) :
    c = 0 := by
  have key : ∀ d : ℝ, 0 < d → spread u (-d) ≠ spread u d := fun d hd e => by
    set m := min d (24 / 25)
    have hm : 0 < m := lt_min hd (by norm_num)
    have h1 := strictMonoOn_spread hu (a := -m) (b := m)
      ⟨by linarith [min_le_right d (24 / 25)], by linarith [min_le_right d (24 / 25)]⟩
      ⟨by linarith, min_le_right _ _⟩ (by linarith)
    linarith [monotone_spread hu (show -d ≤ -m by linarith [min_le_left d (24 / 25)]),
      monotone_spread hu (show m ≤ d from min_le_left _ _)]
  rcases lt_trichotomy c 0 with hc | hc | hc
  · exact absurd (by rw [neg_neg]; exact h.symm) (key (-c) (by linarith))
  · exact hc
  · exact absurd h (key c hc)

lemma sin_eq_of_level {a a' : ℝ} {k : ℤ} (ha : |a| ≤ 1) (ha' : |a'| ≤ 1)
    (h : 2 / 3 * a' = 2 / 3 * a + k) : a' = a ∨ (1 / 2 ≤ |a| ∧ 1 / 2 ≤ |a'|) := by
  have h1 := abs_le.1 ha
  have h2 := abs_le.1 ha'
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    exact .inr ⟨(le_abs.2 (.inl (by linarith))), le_abs.2 (.inr (by linarith))⟩
  · exact .inl (by push_cast at h; linarith)
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact .inr ⟨(le_abs.2 (.inr (by linarith))), le_abs.2 (.inl (by linarith))⟩

/-- Where two parameters have one level and one place across the band, they are one parameter,
or they are opposite at the clasp. -/
theorem eq_or_clasp {u t t' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {k : ℤ}
    (hx : 2 / 3 * sin (2 * π * t') = 2 / 3 * sin (2 * π * t) + k)
    (hr : spread u (cos (2 * π * t')) = spread u (cos (2 * π * t))) :
    (∃ m : ℤ, t' = t + m) ∨
      (|sin (2 * π * t)| = 3 / 4 ∧ sin (2 * π * t') = -sin (2 * π * t) ∧
        cos (2 * π * t') = cos (2 * π * t)) := by
  have hsq := sin_sq_add_cos_sq (2 * π * t)
  have hsq' := sin_sq_add_cos_sq (2 * π * t')
  have hone : sin (2 * π * t') = sin (2 * π * t) → cos (2 * π * t') = cos (2 * π * t) →
      ∃ m : ℤ, t' = t + m := fun hS hC => by
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hC hS)
    exact ⟨m, mul_left_cancel₀ two_pi_pos.ne' (by rw [mul_add]; linarith)⟩
  rcases sin_eq_of_level (abs_sin_le_one _) (abs_sin_le_one _) hx with hS | ⟨h, h'⟩
  · refine .inl (hone hS ?_)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show cos (2 * π * t') ^ 2 = cos (2 * π * t) ^ 2 by
      rw [hS] at hsq'; linarith) with hC | hC
    · exact hC
    · rw [hC] at hr ⊢
      simp [eq_zero_of_spread_neg hu hr]
  · have hb : ∀ x y : ℝ, 1 / 2 ≤ |x| → x ^ 2 + y ^ 2 = 1 → y ∈ Icc (-(24 / 25)) (24 / 25) :=
      fun x y hx he => abs_le.1 (abs_le_of_sq_le_sq (by rw [← sq_abs x] at he; nlinarith) (by norm_num))
    have hC := (strictMonoOn_spread hu).injOn (hb _ _ h' hsq') (hb _ _ h hsq) hr
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show sin (2 * π * t') ^ 2 = sin (2 * π * t) ^ 2 by
      rw [hC] at hsq'; linarith) with hS | hS
    · exact .inl (hone hS hC)
    rw [hS] at hx
    rcases eq_or_ne (sin (2 * π * t)) 0 with h0 | h0
    · exact .inl (hone (by rw [hS, h0, neg_zero]) hC)
    refine .inr ⟨?_, hS, hC⟩
    have hk : (k : ℝ) = -(4 / 3) * sin (2 * π * t) := by linarith
    have h1 := abs_le.1 (abs_sin_le_one (2 * π * t))
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · obtain rfl : k = -1 := by
        have h2 : (-2 : ℤ) < k := by exact_mod_cast (by linarith : (-2 : ℝ) < k)
        omega
      rw [show sin (2 * π * t) = 3 / 4 by push_cast at hk; linarith]; norm_num
    · exact absurd (by push_cast at hk; linarith) h0
    · obtain rfl : k = 1 := by
        have h2 : k < 2 := by exact_mod_cast (by linarith : (k : ℝ) < 2)
        omega
      rw [show sin (2 * π * t) = -(3 / 4) by push_cast at hk; linarith]; norm_num

lemma hasDerivAt_spread (u c : ℝ) : HasDerivAt (spread u)
    ((1 - u) * (1 / 2) + u * (deriv smoothTransition ((c + 24 / 25) / (48 / 25)) * (25 / 48))) c := by
  have hi : HasDerivAt (fun c : ℝ => (c + 24 / 25) / (48 / 25)) (25 / 48) c :=
    (((hasDerivAt_id' c).add_const _).div_const _).congr_deriv (by norm_num)
  have hT := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((c + 24 / 25) / (48 / 25))).hasDerivAt.comp c hi
  exact (((hasDerivAt_id' c).div_const 2).const_mul _).add (hT.const_mul u)

lemma deriv_spread_pos {u c : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hc : |c| < 24 / 25) :
    0 < deriv (spread u) c := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hc
  rw [(hasDerivAt_spread u c).deriv]
  have hp : 0 < deriv smoothTransition ((c + 24 / 25) / (48 / 25)) * (25 / 48) :=
    mul_pos (deriv_smoothTransition_pos (div_pos (by linarith) (by norm_num))
      ((div_lt_one (by norm_num)).2 (by linarith))) (by norm_num)
  rcases hu.1.eq_or_lt with rfl | h0
  · norm_num
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) (by norm_num)) (mul_pos h0 hp)

/-- The level and the place across the band never stop together. -/
theorem deriv_ne_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    deriv (fun t => 2 / 3 * sin (2 * π * t)) t ≠ 0 ∨
      deriv (fun t => -spread u (cos (2 * π * t))) t ≠ 0 := by
  have hl : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h1 : HasDerivAt (fun t => 2 / 3 * sin (2 * π * t))
      (2 / 3 * (cos (2 * π * t) * (2 * π))) t := ((hasDerivAt_sin _).comp t hl).const_mul _
  by_cases hc : cos (2 * π * t) = 0
  · right
    have h2 : HasDerivAt (fun t => -spread u (cos (2 * π * t)))
        (-(deriv (spread u) (cos (2 * π * t)) * (-sin (2 * π * t) * (2 * π)))) t :=
      ((hasDerivAt_spread u _).differentiableAt.hasDerivAt.comp t
        ((hasDerivAt_cos _).comp t hl)).neg
    rw [h2.deriv]
    have hs : sin (2 * π * t) ≠ 0 := fun h => by
      have := sin_sq_add_cos_sq (2 * π * t)
      simp [h, hc] at this
    have := (deriv_spread_pos hu (c := cos (2 * π * t)) (by simp [hc])).ne'
    simp [this, hs, pi_ne_zero]
  · left
    rw [h1.deriv]
    simp [hc, pi_ne_zero]

/-- Every stage of the deformation is a pattern. -/
theorem isLoopPattern_curve {s u : ℝ} (hs : s ≠ 0) (hu : u ∈ Icc (0 : ℝ) 1) :
    IsLoopPattern (curve s u) := by
  have hcd : ContDiff ℝ ∞ (curve s u) := by
    have h := ContDiff.comp (g := uncurry (curve s)) (f := fun t : ℝ => (u, t)) (contDiff_curve s)
      (contDiff_const.prodMk contDiff_id)
    exact h
  refine ⟨hcd, periodic_curve s u, fun t t' k e => ?_, fun t e => ?_⟩
  · simp only [curve, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, Complex.ext_iff,
      neg_inj] at e
    rcases eq_or_clasp hu e.1 e.2.1 with h | ⟨hS, hS', hC⟩
    · exact h
    · exfalso
      have h2 := e.2.2
      rw [hS', hC, show lift u (-sin (2 * π * t)) = lift u (sin (2 * π * t)) by simp [lift]] at h2
      have h0 : sin (2 * π * t) ≠ 0 := fun h => by simp [h] at hS; norm_num at hS
      have hl := (lift_pos hu (by rw [hS]; norm_num : 1 / 4 < |sin (2 * π * t)|)).ne'
      have hc : cos (2 * π * t) ≠ 0 := fun h => by
        have := sin_sq_add_cos_sq (2 * π * t)
        rw [← sq_abs (sin _), hS, h] at this
        norm_num at this
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs h0) hl) hc (by linarith)
  · have hd := (hcd.differentiable (by simp) t).hasDerivAt
    rw [e] at hd
    have h1 : HasDerivAt (fun t => 2 / 3 * sin (2 * π * t)) 0 t :=
      (((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt (x := curve s u t)).comp_hasDerivAt t
        hd).congr_deriv (map_zero _)
    have h2 : HasDerivAt (fun t => -spread u (cos (2 * π * t))) 0 t :=
      (((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
        (x := curve s u t)).comp_hasDerivAt t hd).congr_deriv (map_zero _)
    rcases deriv_ne_zero hu t with h | h
    · exact h h1.deriv
    · exact h h2.deriv

end DoublePattern

end Canon
