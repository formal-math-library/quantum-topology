import Canon.Other.Proofs.Lemmas.Braid.Braiding.Secant
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Tuned

/-!
# The fully pushed shadow turns anticlockwise

Where no profile is active the shadow already turns anticlockwise. Where one is, the push turns
the clockwise part round and the slope of the profile only helps; at a join the two slopes add up
and dominate everything else.
-/

noncomputable section

open scoped Topology
open Set Function Filter

namespace Canon.Braiding

open Link (planeCross)

theorem fold_pos {e len x f A : ℝ} (he : 0 < e) (he' : e ≤ 1 / 24) (hlen : 0 < len) (hA : 0 < A)
    (hlt : x < 2 / 3 → 0 < f) (hgt : 2 / 3 < x → f < 0) :
    0 < (1 - 3 / 2 * step e x) * f + stepSlope e x / len * A := by
  have hnn : 0 ≤ stepSlope e x / len * A :=
    mul_nonneg (div_nonneg (stepSlope_nonneg he x) hlen.le) hA.le
  rcases lt_trichotomy x (2 / 3) with h | rfl | h
  · have : step e x < 2 / 3 := (monotone_step he (le_max_left x e)).trans_lt (by
      rw [step_eq_self he (le_max_right x e) (max_le (by linarith) (by linarith))]
      exact max_lt h (by linarith))
    nlinarith [hlt h]
  · rw [step_eq_self he (by linarith) (by linarith),
        stepSlope_eq_one he (by linarith) (by linarith)]
    have : 0 < 1 / len * A := by positivity
    linarith
  · have : 2 / 3 < step e x := lt_of_lt_of_le (by
      rw [step_eq_self he (le_min (by linarith) (by linarith)) (min_le_right x (1 - e))]
      exact lt_min h (by linarith)) (monotone_step he (min_le_left x (1 - e)))
    nlinarith [hgt h]

theorem join_pos {e ℓ x f A F : ℝ} (he : 0 < e) (he' : e ≤ 1 / 24) (hℓ : 0 < ℓ) (hA : ℓ * F < A)
    (hA0 : 0 ≤ A) (hx : e ≤ x) (hf : f < 0) (hF : |f| ≤ F) :
    0 < (1 - 3 / 2 * step e x) * f + stepSlope e x / ℓ * A := by
  have hnn : 0 ≤ stepSlope e x / ℓ * A :=
    mul_nonneg (div_nonneg (stepSlope_nonneg he x) hℓ.le) hA0
  rcases le_or_gt (step e x) (2 / 3) with h | h
  · have hx' : x ≤ 1 - e := by
      by_contra hlt
      have := monotone_step he (not_le.1 hlt).le
      rw [step_eq_self he (by linarith) le_rfl] at this
      linarith
    rw [stepSlope_eq_one he hx hx']
    have h1 : F < 1 / ℓ * A := by
      rw [one_div_mul_eq_div, lt_div_iff₀ hℓ, mul_comm]
      exact hA
    have h2 : (1 - 3 / 2 * step e x) * f ≥ f := by
      nlinarith [step_nonneg he x]
    linarith [(abs_le.1 hF).1]
  · nlinarith

/-- A small disturbance of a position and a velocity, and a large slope. -/
theorem planeCross_disturbed_pos {q v P V D : ℝ × ℝ} {R X : ℝ} (hq : ‖q‖ ≤ R) (hv : ‖v‖ ≤ R)
    (hP : ‖P‖ ≤ R / 4) (hV : ‖V‖ ≤ R / 4) (hX : 4 * R ^ 2 + 2 * ‖P‖ * ‖D‖ < X)
    (hD : X ≤ planeCross q D) : 0 < planeCross (q + P) (v + V + D) := by
  have hR : 0 ≤ R := (norm_nonneg q).trans hq
  have b : ∀ {a a' : ℝ × ℝ} {r r' : ℝ}, ‖a‖ ≤ r → ‖a'‖ ≤ r' → -(2 * r * r') ≤ planeCross a a' :=
    fun ha ha' => by
      refine (neg_le_neg ?_).trans (neg_le_of_abs_le (le_refl |planeCross _ _|))
      refine (abs_planeCross_le _ _).trans ?_
      have := (norm_nonneg _).trans ha
      gcongr
  have := neg_le_of_abs_le (abs_planeCross_le P D)
  rw [planeCross_add_left, planeCross_add_right, planeCross_add_right, planeCross_add_right,
    planeCross_add_right]
  nlinarith [b hq hv, b hq hV, b hP hv, b hP hV]

theorem join_turn_pos {q v u u' : ℝ × ℝ} {A B S S' e ℓ R G : ℝ} (hq : ‖q‖ ≤ R) (hv : ‖v‖ ≤ R)
    (hℓ : 0 < ℓ) (he : e ≤ 1 / 24) (hA : |A| ≤ e) (hB : |B| ≤ e) (hS : 0 ≤ S) (hS' : 0 ≤ S')
    (hsum : S + S' = 1) (hg : G ≤ planeCross q (push u q))
    (hg' : G ≤ -planeCross q (push u' q)) (hbig : 4 * ℓ * R ^ 2 + 36 * e * R ^ 2 < G) :
    0 < planeCross (q + (A • push u' q + B • push u q))
      (v + (A • push u' v + B • push u v) + (-(S' / ℓ) • push u' q + (S / ℓ) • push u q)) := by
  have hR : 0 ≤ R := (norm_nonneg q).trans hq
  have he0 : 0 ≤ e := (abs_nonneg A).trans hA
  have hsize : ∀ z : ℝ × ℝ, ‖z‖ ≤ R → ‖A • push u' z + B • push u z‖ ≤ 6 * e * R := fun z hz => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ e * (3 * R) + e * (3 * R) := by
          gcongr <;> exact (norm_push_le _ _).trans (by linarith)
      _ = _ := by ring
  have h6 : 6 * e * R ≤ R / 4 := by nlinarith
  have hD : ‖-(S' / ℓ) • push u' q + (S / ℓ) • push u q‖ ≤ 3 * R / ℓ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hS' hℓ.le), abs_of_nonneg (div_nonneg hS hℓ.le)]
    calc _ ≤ S' / ℓ * (3 * R) + S / ℓ * (3 * R) := by
          gcongr <;> exact (norm_push_le _ _).trans (by linarith)
      _ = (S + S') * (3 * R) / ℓ := by ring
      _ = _ := by rw [hsum, one_mul]
  refine planeCross_disturbed_pos (X := G / ℓ) hq hv ((hsize q hq).trans h6)
    ((hsize v hv).trans h6) ?_ ?_
  · have hP := hsize q hq
    calc 4 * R ^ 2 + 2 * _ * _ ≤ 4 * R ^ 2 + 2 * (6 * e * R) * (3 * R / ℓ) := by gcongr
      _ = (4 * ℓ * R ^ 2 + 36 * e * R ^ 2) / ℓ := by field_simp; ring
      _ < G / ℓ := by gcongr
  · rw [planeCross_add_right, planeCross_smul_right, planeCross_smul_right]
    have h1 : G * (S' / ℓ) ≤ -(S' / ℓ) * planeCross q (push u' q) := by
      rw [neg_mul, ← mul_neg, mul_comm G]
      exact mul_le_mul_of_nonneg_left hg' (div_nonneg hS' hℓ.le)
    have h2 : G * (S / ℓ) ≤ S / ℓ * planeCross q (push u q) := by
      rw [mul_comm G]
      exact mul_le_mul_of_nonneg_left hg (div_nonneg hS hℓ.le)
    have h3 : G / ℓ = G * (S' / ℓ) + G * (S / ℓ) := by
      rw [← mul_add, ← add_div, add_comm S', hsum, mul_one_div]
    linarith

namespace Cutting

variable {L : Link} {ι : Type} [Fintype ι] {C : Cutting L ι} {e ℓ K ρ c R : ℝ}
  (h : C.Tuned ρ c R e ℓ K)
include h

private theorem Tuned.turn_le (i : Fin L.numComponents) (t : ℝ) : |L.turn i t| ≤ 2 * R ^ 2 := by
  have := h.margins.norm_dslope_le i t t
  rw [dslope_same] at this
  refine (abs_planeCross_le _ _).trans ?_
  rw [sq, ← mul_assoc]
  have := h.margins.norm_shadow_le i t
  have := h.margins.one_le
  gcongr

/-- The gain per unit slope of a profile. -/
private theorem Tuned.gain_le {u q : ℝ × ℝ} {x : ℝ} (hu : ‖u‖ ≤ R) (hd : c ≤ planeDot q u)
    (hx : c ≤ x) : c ^ 2 / (2 * R ^ 2) ≤ 3 / 2 * planeDot q u / planeDot u u * x := by
  have hc := h.margins.c_pos; have hR := h.margins.one_le
  have hu0 : u ≠ 0 := fun h0 => by simp [h0, planeDot] at hd; linarith
  have hpos := planeDot_self_pos hu0
  have h2 : planeDot u u ≤ 2 * R ^ 2 := by
    have := abs_le.1 (abs_planeDot_le u u)
    nlinarith [norm_nonneg u]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hpos]
  calc c ^ 2 * planeDot u u ≤ c ^ 2 * (2 * R ^ 2) := by gcongr
    _ = c * c * (2 * R ^ 2) := by ring
    _ ≤ 3 / 2 * planeDot q u * x * (2 * R ^ 2) := by
        gcongr
        · exact mul_nonneg (by norm_num) (hc.le.trans hd)
        · linarith

private theorem Tuned.turning_none {i : Fin L.numComponents} {t : ℝ}
    (hnone : ∀ k, C.comp k = i → C.profile e ℓ k t = 0) : 0 < L.turn i t := by
  by_contra hle
  obtain ⟨k, hk, m, hm⟩ := C.cover i t (not_lt.1 hle)
  have := hnone k hk
  rw [C.profile_eq (C.window_of_mem hm), bump] at this
  have hA := h.toAdmissible
  have he := hA.e_le; have hw := C.w_pos
  refine mul_ne_zero (step_pos hA.e_pos (by linarith) ?_).ne'
    (step_pos hA.e_pos (by linarith) ?_).ne' this
  all_goals
    refine lt_of_lt_of_le (neg_lt_zero.2 hA.e_pos) (add_nonneg (div_nonneg (by
      linarith [hm.1, hm.2]) ?_) ?_)
  exacts [(hA.lenLo_pos k).le, by unfold shiftLo; split <;> norm_num, (hA.lenHi_pos k).le,
    by unfold shiftHi; split <;> norm_num]

private theorem Tuned.turning_single {k : ι} {t : ℝ} {m : ℤ}
    (ht : t - m ∈ Icc (C.lo k - C.w) (C.hi k + C.w))
    (hone : ∀ l, C.comp l = C.comp k → l ≠ k → C.profile e ℓ l t = 0) :
    0 < (1 - 3 / 2 * C.profile e ℓ k t) * L.turn (C.comp k) t + deriv (C.profile e ℓ k) t *
      (3 / 2 * planeDot (L.shadow (C.comp k) t) (C.dir k) / planeDot (C.dir k) (C.dir k) *
        planeCross (C.dir k) (L.shadow (C.comp k) t)) := by
  have hA := h.toAdmissible
  have hM := h.margins
  have hc := hM.c_pos; have hR := hM.one_le; have hw := C.w_pos; have hlong := C.long k
  have hturn : L.turn (C.comp k) t = L.turn (C.comp k) (t - m) := by
    simp only [Link.turn, shadow_sub_int]
    rw [sub_eq_add_neg, ← Int.cast_neg, L.deriv_shadow_add_int]
  have hdot := hM.le_planeDot k _ ht
  rw [shadow_sub_int] at hdot
  have hℓF : ℓ * (2 * R ^ 2) < c ^ 2 / (2 * R ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [h.ℓ_small, mul_pos hA.ℓ_pos (pow_pos (zero_lt_one.trans_le hR) 4)]
  have hgain0 : 0 < c ^ 2 / (2 * R ^ 2) := by positivity
  rcases le_or_gt (t - m) (C.lo k + C.w / 2) with hl | hl
  · have hzone : t - m ∈ Ico (C.lo k - C.w) (C.hi k - C.w / 2) := ⟨ht.1, by linarith⟩
    have hx := hM.le_ahead_lo k _ ⟨ht.1, hl⟩
    rw [shadow_sub_int] at hx
    have hgain := h.gain_le (hM.norm_dir_le k) hdot hx
    rw [(hA.hasDerivAt_profile_rise hzone).deriv, (hA.eventuallyEq_rise hzone).eq_of_nhds]
    simp only [rise]
    rcases C.lo_cases k with ⟨hz, hpos⟩ | ⟨hneg, j, hji, hjk⟩
    · simp only [lenLo, shiftLo, hz, if_true]
      refine fold_pos hA.e_pos hA.e_le hw (hgain0.trans_le hgain) (fun hlt => ?_) fun hgt => ?_
      · rw [hturn]
        refine hpos _ ⟨ht.1, ?_⟩
        have : (t - m - C.lo k) / C.w < 0 := by linarith
        rw [div_neg_iff] at this
        rcases this with h1 | h1 <;> linarith
      · rw [hturn]
        have : 0 < (t - m - C.lo k) / C.w := by linarith
        rw [div_pos_iff] at this
        refine C.turn_neg k _ ⟨?_, by linarith⟩
        rcases this with h1 | h1 <;> linarith
    · obtain ⟨hlen, hshift, -, -⟩ := C.lenLo_of_join (ℓ := ℓ) hji hjk
      rw [hlen, hshift, add_zero]
      have habs : |t - m - C.lo k| ≤ C.w := abs_le.2 ⟨by linarith [ht.1], by linarith⟩
      have hj0 := (hA.profile_eq_of_join hji hjk habs).1
      rw [hone j hji fun e => by subst e; linarith] at hj0
      have hxe : e ≤ (t - m - C.lo k) / ℓ := by
        by_contra hlt
        refine (step_pos hA.e_pos (by linarith [hA.e_le]) ?_).ne' hj0.symm
        rw [show (C.lo k - (t - m)) / ℓ = -((t - m - C.lo k) / ℓ) by ring]
        linarith
      have hlo : C.lo k < t - m := by
        have : 0 < (t - m - C.lo k) / ℓ := hA.e_pos.trans_le hxe
        rw [div_pos_iff] at this
        rcases this with h1 | h1 <;> linarith [hA.ℓ_pos]
      exact join_pos hA.e_pos hA.e_le hA.ℓ_pos (hℓF.trans_le hgain)
        (hgain0.le.trans hgain) hxe (hturn ▸ C.turn_neg k _ ⟨hlo, by linarith⟩) (h.turn_le _ _)
  rcases lt_or_ge (t - m) (C.hi k - C.w / 2) with hr | hr
  · have hone' : C.profile e ℓ k t = 1 := by
      rw [C.profile_eq ht, bump, hA.rise_eq_one hl.le, hA.fall_eq_one hr.le, mul_one]
    have hd : deriv (C.profile e ℓ k) t = 0 :=
      IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x => by
        rw [hone']; exact (hA.profile_mem k x).2)
    rw [hone', hd]
    have := C.turn_neg k (t - m) ⟨by linarith, by linarith⟩
    rw [← hturn] at this
    linarith
  · have hzone : t - m ∈ Ioc (C.lo k + C.w / 2) (C.hi k + C.w) := ⟨hl, ht.2⟩
    have hx := hM.le_ahead_hi k _ ⟨hr, ht.2⟩
    rw [shadow_sub_int, planeCross_comm] at hx
    set A := -(3 / 2 * planeDot (L.shadow (C.comp k) t) (C.dir k) / planeDot (C.dir k) (C.dir k) *
      planeCross (C.dir k) (L.shadow (C.comp k) t)) with hAdef
    have hgain : c ^ 2 / (2 * R ^ 2) ≤ A := by
      rw [hAdef, ← mul_neg]
      exact h.gain_le (hM.norm_dir_le k) hdot hx
    rw [(hA.hasDerivAt_profile_fall hzone).deriv, (hA.eventuallyEq_fall hzone).eq_of_nhds]
    rw [neg_mul_comm, ← hAdef]
    simp only [fall]
    rcases C.hi_cases k with ⟨hz, hpos⟩ | ⟨hneg, j, hji, hjk⟩
    · simp only [lenHi, shiftHi, hz, if_true]
      refine fold_pos hA.e_pos hA.e_le hw (hgain0.trans_le hgain) (fun hlt => ?_) fun hgt => ?_
      · rw [hturn]
        refine hpos _ ⟨?_, ht.2⟩
        have : (C.hi k - (t - m)) / C.w < 0 := by linarith
        rw [div_neg_iff] at this
        rcases this with h1 | h1 <;> linarith
      · rw [hturn]
        have : 0 < (C.hi k - (t - m)) / C.w := by linarith
        rw [div_pos_iff] at this
        refine C.turn_neg k _ ⟨by linarith, ?_⟩
        rcases this with h1 | h1 <;> linarith
    · obtain ⟨-, -, hlen, hshift⟩ := C.lenLo_of_join (ℓ := ℓ) hji.symm hjk.symm
      rw [hlen, hshift, add_zero]
      have habs : |t - m - C.lo j| ≤ C.w := abs_le.2 ⟨by linarith, by linarith [ht.2]⟩
      have hj0 := (hA.profile_eq_of_join hji.symm hjk.symm habs).2
      rw [hone j hji fun e => by subst e; linarith] at hj0
      have hxe : e ≤ (C.hi k - (t - m)) / ℓ := by
        by_contra hlt
        refine (step_pos hA.e_pos (by linarith [hA.e_le]) ?_).ne' hj0.symm
        rw [hjk, show (t - m - C.hi k) / ℓ = -((C.hi k - (t - m)) / ℓ) by ring]
        linarith
      have hhi : t - m < C.hi k := by
        have : 0 < (C.hi k - (t - m)) / ℓ := hA.e_pos.trans_le hxe
        rw [div_pos_iff] at this
        rcases this with h1 | h1 <;> linarith [hA.ℓ_pos]
      exact join_pos hA.e_pos hA.e_le hA.ℓ_pos (hℓF.trans_le hgain)
        (hgain0.le.trans hgain) hxe (hturn ▸ C.turn_neg k _ ⟨by linarith, hhi⟩) (h.turn_le _ _)

private theorem Tuned.turning_join {j k : ι} {t : ℝ} {m : ℤ} (hji : C.comp j = C.comp k)
    (hjk : C.hi j = C.lo k) (ht : |t - m - C.lo k| ≤ C.w) (hj : C.profile e ℓ j t ≠ 0)
    (hk : C.profile e ℓ k t ≠ 0) :
    0 < planeCross
      (L.shadow (C.comp k) t + (C.profile e ℓ j t • push (C.dir j) (L.shadow (C.comp k) t) +
        C.profile e ℓ k t • push (C.dir k) (L.shadow (C.comp k) t)))
      (deriv (L.shadow (C.comp k)) t +
        (C.profile e ℓ j t • push (C.dir j) (deriv (L.shadow (C.comp k)) t) +
          C.profile e ℓ k t • push (C.dir k) (deriv (L.shadow (C.comp k)) t)) +
        (deriv (C.profile e ℓ j) t • push (C.dir j) (L.shadow (C.comp k) t) +
          deriv (C.profile e ℓ k) t • push (C.dir k) (L.shadow (C.comp k) t))) := by
  have hA := h.toAdmissible
  have hM := h.margins
  have hc := hM.c_pos; have hR := hM.one_le; have hw := C.w_pos
  have he := hA.e_pos; have hℓ := hA.ℓ_pos
  have := C.long j; have := C.long k
  obtain ⟨hjv, hkv⟩ := hA.profile_eq_of_join hji hjk ht
  have hje := hA.fall_le_of_rise_ne_zero hji hjk ht hk
  have hke := hA.rise_le_of_fall_ne_zero hji hjk ht hj
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  obtain ⟨hl1, hl2, hl3, hl4⟩ := C.lenLo_of_join (ℓ := ℓ) hji hjk
  have hdj := (hA.hasDerivAt_profile_fall (k := j) (m := m) (t := t)
    ⟨by linarith, by linarith⟩).deriv
  have hdk := (hA.hasDerivAt_profile_rise (k := k) (m := m) (t := t)
    ⟨by linarith, by linarith⟩).deriv
  rw [hl3, hl4, add_zero, hjk] at hdj
  rw [hl1, hl2, add_zero] at hdk
  set x := (t - m - C.lo k) / ℓ with hx
  have hxe : |x| ≤ e := by
    rw [abs_le]
    constructor <;> by_contra hlt
    · refine hk (hkv.trans (step_eq_zero he ?_))
      linarith [not_le.1 hlt]
    · refine hj (hjv.trans (step_eq_zero he ?_))
      rw [show (C.lo k - (t - m)) / ℓ = -x by rw [hx]; ring]
      linarith [not_le.1 hlt]
  rw [show (C.lo k - (t - m)) / ℓ = -x by rw [hx]; ring] at hdj
  have hsum := stepSlope_add_neg he (by linarith [hA.e_le]) hxe
  have hS := stepSlope_nonneg he x
  have hS' := stepSlope_nonneg he (-x)
  have hdotk := hM.le_planeDot k (t - m) ⟨by linarith, by linarith⟩
  have hdotj := hM.le_planeDot j (t - m) ⟨by linarith, by linarith⟩
  rw [shadow_sub_int] at hdotk hdotj
  rw [hji] at hdotj
  set q := L.shadow (C.comp k) t
  set v := deriv (L.shadow (C.comp k)) t
  have hq : ‖q‖ ≤ R := hM.norm_shadow_le _ t
  have hv : ‖v‖ ≤ R := by simpa [dslope_same] using hM.norm_dslope_le (C.comp k) t t
  set G := c ^ 2 / (2 * R ^ 2) with hGdef
  -- the two slopes together
  have hxk : t - m ∈ Icc (C.lo k - C.w) (C.lo k + C.w / 2) ∧
      t - m ∈ Icc (C.hi j - C.w / 2) (C.hi j + C.w) := by
    have : |t - m - C.lo k| = |x| * ℓ := by
      rw [hx, abs_div, abs_of_pos hℓ, div_mul_cancel₀ _ hℓ.ne']
    have : |t - m - C.lo k| ≤ C.w / 2 := by
      rw [this]
      nlinarith [abs_nonneg x, hA.e_le, hA.ℓ_le]
    obtain ⟨h1, h2⟩ := abs_le.1 this
    exact ⟨⟨by linarith, by linarith⟩, by rw [hjk]; linarith, by rw [hjk]; linarith⟩
  have hak := hM.le_ahead_lo k _ hxk.1
  have haj := hM.le_ahead_hi j _ hxk.2
  rw [shadow_sub_int] at hak haj
  rw [hji, planeCross_comm] at haj
  have hcross : ∀ l, planeCross q (push (C.dir l) q) =
      3 / 2 * planeDot q (C.dir l) / planeDot (C.dir l) (C.dir l) * planeCross (C.dir l) q :=
    fun l => by simpa using planeCross_pushed_push 0 (C.dir l) q
  have hgk : G ≤ planeCross q (push (C.dir k) q) :=
      hcross k ▸ h.gain_le (hM.norm_dir_le k) hdotk hak
  have hgj : G ≤ -planeCross q (push (C.dir j) q) := by
    rw [hcross, ← mul_neg]
    exact h.gain_le (hM.norm_dir_le j) hdotj haj
  have hcR : c ≤ R := by
    have := hM.le_norm_dslope (C.comp k) t t (by simpa using hM.ρ_pos.le)
    rw [dslope_same] at this
    exact this.trans hv
  have hbig : 4 * ℓ * R ^ 2 + 36 * e * R ^ 2 < G := by
    have hn : (1 : ℝ) ≤ Fintype.card ι + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have he144 : 144 * e * R ^ 4 < c ^ 2 := by
      refine lt_of_le_of_lt ?_ h.e_small
      calc 144 * e * R ^ 4 = 144 * 1 * e * R ^ 4 := by ring
        _ ≤ _ := by gcongr
    rw [hGdef, lt_div_iff₀ (by positivity)]
    nlinarith [h.ℓ_small, pow_pos hc 2]
  rw [hdj, hdk]
  exact join_turn_pos hq hv hℓ hA.e_le
    (by rwa [abs_of_nonneg (hA.profile_mem j t).1]) (by rwa [abs_of_nonneg (hA.profile_mem k t).1])
    hS hS' hsum hgk hgj hbig

/-- The shadow at time one turns strictly anticlockwise about the origin. -/
theorem Tuned.turning (i : Fin L.numComponents) (t : ℝ) :
    0 < planeCross (C.movedShadow e ℓ 1 i t) (deriv (C.movedShadow e ℓ 1 i) t) := by
  have hA := h.toAdmissible
  rw [← dslope_same (C.movedShadow e ℓ 1 i), hA.dslope_movedShadow, one_smul, movedShadow,
    one_smul, shadowPush, dslope_same]
  have hterm : ∀ k, dslope (fun x => C.profile e ℓ k x • push (C.dir k) (L.shadow i x)) t t =
      deriv (C.profile e ℓ k) t • push (C.dir k) (L.shadow i t) +
        C.profile e ℓ k t • push (C.dir k) (deriv (L.shadow i) t) := fun k => by
    rw [(dslope_smul_push (hA.differentiable_profile k t) (differentiable_shadow L i t) _ t).1,
      dslope_same, dslope_same]
  simp only [hterm]
  have hzero : ∀ k, C.profile e ℓ k t = 0 →
      C.profile e ℓ k t • push (C.dir k) (L.shadow i t) = 0 ∧
        deriv (C.profile e ℓ k) t • push (C.dir k) (L.shadow i t) +
          C.profile e ℓ k t • push (C.dir k) (deriv (L.shadow i) t) = 0 := fun k hk => by
    rw [← dslope_same (C.profile e ℓ k), hA.dslope_profile_eq_zero hk hk]
    simp [hk]
  rcases hA.active_cases i (a := t) (b := t) (by simpa using by linarith [C.w_pos]) with
    hnone | ⟨k, rfl, ⟨m, hm, -⟩, hone⟩ | ⟨j, k, hji, rfl, hjk, ⟨m, hm, -⟩, hj, hk, hone⟩
  · rw [Finset.sum_eq_zero fun k hk => (hzero k (hnone k (Finset.mem_filter.1 hk).2).1).1,
      Finset.sum_eq_zero fun k hk => (hzero k (hnone k (Finset.mem_filter.1 hk).2).1).2,
      add_zero, add_zero]
    exact h.turning_none fun k hk => (hnone k hk).1
  · rw [Finset.sum_eq_single_of_mem k (by simp) fun l hl hlk =>
        (hzero l (hone l (Finset.mem_filter.1 hl).2 hlk).1).1,
      Finset.sum_eq_single_of_mem k (by simp) fun l hl hlk =>
        (hzero l (hone l (Finset.mem_filter.1 hl).2 hlk).1).2]
    have hu : C.dir k ≠ 0 := fun h0 => by
      have := C.dot_pos k _ hm
      simp [h0, planeDot] at this
    have := h.turning_single hm fun l hl hlk => (hone l hl hlk).1
    rw [← add_assoc, add_right_comm, planeCross_add_right, planeCross_pushed hu,
      planeCross_smul_right, planeCross_pushed_push]
    exact this
  · have hne : j ≠ k := fun e => by subst e; linarith [C.long j, C.w_pos]
    rw [Finset.sum_eq_add_of_mem j k (by simp [hji]) (by simp) hne fun l hl hlk =>
        (hzero l (hone l (Finset.mem_filter.1 hl).2 hlk.1 hlk.2).1).1,
      Finset.sum_eq_add_of_mem j k (by simp [hji]) (by simp) hne fun l hl hlk =>
        (hzero l (hone l (Finset.mem_filter.1 hl).2 hlk.1 hlk.2).1).2]
    convert h.turning_join hji hjk hm (hj.elim id id) (hk.elim id id) using 2
    abel

end Cutting

end Canon.Braiding
