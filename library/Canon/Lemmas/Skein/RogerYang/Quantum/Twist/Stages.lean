/-
A turned resolution moved to a band which crosses itself once.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Twist.Band

/-!
# Straightening a turned resolution

The band of a resolution moves to the band in polar coordinates with the radius `innerRadius`,
the angle `resAngle` and the height `-middleStep`; so its image under a full turn moves to the
turned image of that band.  As its middle is not turned, that image moves on to the band turned by
the angle `spiralTurn`, which crosses itself once, over the second axis at the radius `1 / 2`.

## Main definitions and statements

* `Skein.RogerYang.Quantum.BandsIsotopic`: joined by a smooth family of inner bands.
* `Skein.RogerYang.Quantum.roundBand`, `turnedBand`.
* `Skein.RogerYang.Quantum.bandsIsotopic_roundBand`, `bandsIsotopic_twistBand_roundBand`,
  `bandsIsotopic_turnedBand`.
-/

open scoped ContDiff Topology
open Set Function Real

noncomputable section

namespace Skein.RogerYang.Quantum

open Merge

/-- A smooth family of inner bands of the standard ball starts at `W` and is `W'` at the time
`1`. -/
def BandsIsotopic (W W' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ F : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => F q.1 q.2) ∧
    (∀ u, IsInnerBand standardBall (F u)) ∧ F 0 = W ∧ F 1 = W'

/-- The time of a family, in `[0, 1]` for every parameter. -/
def familyTime (u : ℝ) : ℝ :=
  smoothTransition u

theorem contDiff_familyTime : ContDiff ℝ ∞ familyTime :=
  smoothTransition.contDiff

@[simp]
theorem familyTime_zero : familyTime 0 = 0 :=
  smoothTransition.zero

@[simp]
theorem familyTime_one : familyTime 1 = 1 :=
  smoothTransition.one

theorem familyTime_mem (u : ℝ) : familyTime u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩

theorem abs_eq_one_iff {e : ℝ} (he : |e| = 1) : e = 1 ∨ e = -1 :=
  (abs_eq one_pos.le).1 he

/-! ### The round band -/

/-- The angle of the round band of the resolution on the side `e`. -/
def resAngle (e x : ℝ) : ℝ :=
  e * (π / 2 * (1 - middleStep x))

theorem contDiff_resAngle (e : ℝ) : ContDiff ℝ ∞ (resAngle e) :=
  contDiff_const.mul (contDiff_const.mul (contDiff_const.sub contDiff_middleStep))

theorem resAngle_of_ge (e : ℝ) {x : ℝ} (hx : 1 / 8 ≤ x) : resAngle e x = 0 := by
  simp [resAngle, middleStep_of_ge hx]

theorem resAngle_of_le (e : ℝ) {x : ℝ} (hx : x ≤ -(1 / 8)) : resAngle e x = e * π := by
  rw [resAngle, middleStep_of_le hx]
  ring

theorem cos_resAngle {e : ℝ} (he : |e| = 1) (x : ℝ) :
    cos (resAngle e x) = sin (π / 2 * middleStep x) := by
  rw [resAngle, ← cos_pi_div_two_sub]
  rcases abs_eq_one_iff he with rfl | rfl
  · congr 1
    ring
  · rw [← cos_neg]
    congr 1
    ring

theorem sin_resAngle {e : ℝ} (he : |e| = 1) (x : ℝ) :
    sin (resAngle e x) = e * cos (π / 2 * middleStep x) := by
  rw [resAngle, ← sin_pi_div_two_sub]
  rcases abs_eq_one_iff he with rfl | rfl
  · rw [one_mul, one_mul]
    congr 1
    ring
  · rw [neg_one_mul, neg_one_mul, sin_neg, neg_inj]
    congr 1
    ring

theorem cos_resAngle_out {e : ℝ} (he : |e| = 1) {x : ℝ} :
    (x ≤ -(1 / 8) → cos (resAngle e x) = -1 ∧ sin (resAngle e x) = 0) ∧
      (1 / 8 ≤ x → cos (resAngle e x) = 1 ∧ sin (resAngle e x) = 0) := by
  constructor <;> intro hx <;> rw [cos_resAngle he, sin_resAngle he]
  · simp [middleStep_of_le hx]
  · simp [middleStep_of_ge hx]

/-- The band of the resolution on the side `e`, scaled horizontally by `1 / 2`. -/
def halfBand (e : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, e * (hill (2 * p.1) / 2), resHeight (2 * p.1) + p.2 / 4]

/-- The band of the resolution on the side `e` in polar coordinates. -/
def roundBand (e : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  polarAt (innerRadius p.1) (resAngle e p.1) (-middleStep p.1 + p.2 / 4)

/-- The round band turned by the angle `spiralTurn`. -/
def turnedBand (e : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  polarAt (innerRadius p.1) (resAngle e p.1 + spiralTurn p.1) (-middleStep p.1 + p.2 / 4)

/-- **The band of a resolution moves to its round band**, keeping its first coordinate
increasing. -/
theorem exists_family_roundBand {e : ℝ} (he : |e| = 1) :
    ∃ F : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => F q.1 q.2) ∧
      (∀ u, IsInnerBand standardBall (F u)) ∧ F 0 = halfBand e ∧ F 1 = roundBand e ∧
      (∀ u, ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, F u p 0 ^ 2 + F u p 1 ^ 2 ≤ 9) ∧
      ∀ u x s, (x ≤ -(1 / 2) → F u (x, s) = !₂[x, 0, 1 + s / 4]) ∧
        (1 / 2 ≤ x → F u (x, s) = !₂[x, 0, -1 + s / 4]) := by
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  set P : ℝ → ℝ → ℝ := fun u x => (1 - familyTime u) * x +
    familyTime u * (innerRadius x * sin (π / 2 * middleStep x))
  set Q : ℝ → ℝ → ℝ := fun u x => e * ((1 - familyTime u) * (hill (2 * x) / 2) +
    familyTime u * (innerRadius x * cos (π / 2 * middleStep x)))
  set Z : ℝ → ℝ → ℝ := fun u x =>
    (1 - familyTime u) * resHeight (2 * x) + familyTime u * -middleStep x
  have hσd := contDiff_middleStep
  have hρd := contDiff_innerRadius
  have hP : ContDiff ℝ ∞ fun q : ℝ × ℝ => P q.1 q.2 :=
    ((contDiff_const.sub (contDiff_familyTime.comp contDiff_fst)).mul contDiff_snd).add
      ((contDiff_familyTime.comp contDiff_fst).mul ((hρd.comp contDiff_snd).mul
        (contDiff_const.mul (hσd.comp contDiff_snd)).sin))
  have hQ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Q q.1 q.2 :=
    contDiff_const.mul (((contDiff_const.sub (contDiff_familyTime.comp contDiff_fst)).mul
      ((contDiff_hill.comp (contDiff_const.mul contDiff_snd)).div_const 2)).add ((contDiff_familyTime.comp contDiff_fst).mul
        ((hρd.comp contDiff_snd).mul (contDiff_const.mul (hσd.comp contDiff_snd)).cos)))
  have hZ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Z q.1 q.2 :=
    ((contDiff_const.sub (contDiff_familyTime.comp contDiff_fst)).mul
      (contDiff_resHeight.comp (contDiff_const.mul contDiff_snd))).add
        ((contDiff_familyTime.comp contDiff_fst).mul (hσd.comp contDiff_snd).neg)
  have hPd : ∀ u x, 0 < deriv (P u) x := by
    intro u x
    obtain ⟨l0, l1⟩ := familyTime_mem u
    have d1 := (hρd.differentiable (by simp) x).hasDerivAt
    have d2 := ((hσd.differentiable (by simp) x).hasDerivAt.const_mul (π / 2)).sin
    have d : HasDerivAt (P u) ((1 - familyTime u) * 1 + familyTime u *
        (deriv innerRadius x * sin (π / 2 * middleStep x) + innerRadius x *
          (cos (π / 2 * middleStep x) * (π / 2 * deriv middleStep x)))) x :=
      ((hasDerivAt_id x).const_mul _).add ((d1.mul d2).const_mul _)
    rw [d.deriv, mul_one]
    obtain ⟨s1, s2⟩ := middleStep_mem x
    have hc : 0 ≤ cos (π / 2 * middleStep x) :=
      cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    have hb : 0 ≤ innerRadius x *
        (cos (π / 2 * middleStep x) * (π / 2 * deriv middleStep x)) := by
      have := deriv_middleStep_nonneg x
      have := innerRadius_pos x
      positivity
    have hpos : 0 < deriv innerRadius x * sin (π / 2 * middleStep x) + innerRadius x *
        (cos (π / 2 * middleStep x) * (π / 2 * deriv middleStep x)) := by
      rcases lt_trichotomy x 0 with hx | hx | hx
      · have hd : deriv innerRadius x < 0 := lt_of_le_of_ne
          (by nlinarith [mul_deriv_innerRadius_nonneg x]) (deriv_innerRadius_ne_zero hx.ne)
        have hs : sin (π / 2 * middleStep x) < 0 := sin_neg_of_neg_of_neg_pi_lt
          (by nlinarith [pi_pos, middleStep_neg' hx]) (by nlinarith [pi_pos])
        nlinarith
      · subst hx
        have := deriv_middleStep_pos (x := 0) (by norm_num)
        have := innerRadius_pos 0
        simp
        positivity
      · have hs : 0 < sin (π / 2 * middleStep x) := sin_pos_of_pos_of_lt_pi
          (by nlinarith [pi_pos, middleStep_pos hx]) (by nlinarith [pi_pos])
        nlinarith [deriv_innerRadius_pos hx]
    rcases l0.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · nlinarith
  have hPmono : ∀ u, StrictMono (P u) := fun u => strictMono_of_deriv_pos (hPd u)
  have hPout : ∀ u x, 1 / 2 ≤ |x| → P u x = x ∧ Q u x = 0 := by
    intro u x hx
    have h8 : (1 : ℝ) / 8 ≤ |x| := le_trans (by norm_num) hx
    have hh : hill (2 * x) = 0 :=
      hill_of_one_le (by rw [abs_mul, abs_two]; linarith)
    rcases le_abs.1 hx with h | h
    · simp only [P, Q, innerRadius_of_le h8, middleStep_of_ge (show (1 : ℝ) / 8 ≤ x by linarith),
        mul_one, sin_pi_div_two, cos_pi_div_two, hh, abs_of_nonneg (show 0 ≤ x by linarith)]
      constructor <;> ring
    · simp only [P, Q, innerRadius_of_le h8, middleStep_of_le (show x ≤ -(1 / 8) by linarith),
        mul_neg, mul_one, sin_neg, cos_neg, sin_pi_div_two, cos_pi_div_two, hh,
        abs_of_nonpos (show x ≤ 0 by linarith)]
      constructor <;> ring
  have hZ1 : ∀ u x, |Z u x| ≤ 1 := fun u x => by
    obtain ⟨l0, l1⟩ := familyTime_mem u
    obtain ⟨r1, r2⟩ := abs_le.1 (abs_resHeight_le (2 * x))
    obtain ⟨s1, s2⟩ := middleStep_mem x
    rw [abs_le]
    constructor <;> simp only [Z] <;> nlinarith
  have hsq : ∀ u, ∀ x ∈ Icc (-3 : ℝ) 3, P u x ^ 2 + Q u x ^ 2 ≤ 9 := by
    intro u x hx
    rcases le_or_gt 1 |x| with h | h
    · obtain ⟨e1, e2⟩ := hPout u x (le_trans (by norm_num) h)
      rw [e1, e2]
      nlinarith [hx.1, hx.2]
    · obtain ⟨l0, l1⟩ := familyTime_mem u
      obtain ⟨h1, h2⟩ := abs_lt.1 h
      have p1 := (hPmono u).monotone h1.le
      have p2 := (hPmono u).monotone h2.le
      rw [(hPout u (-1) (by norm_num)).1] at p1
      rw [(hPout u 1 (by norm_num)).1] at p2
      have q0 := innerRadius_le (x := x) (r := 1) (by norm_num) h.le
      have q1 := innerRadius_pos x
      have q2 := abs_le.1 (abs_cos_le_one (π / 2 * middleStep x))
      have q3 := hill_nonneg (2 * x)
      have q4 := hill_le_one (2 * x)
      have hb : |innerRadius x * cos (π / 2 * middleStep x)| ≤ 1 :=
        abs_le.2 ⟨by nlinarith, by nlinarith⟩
      obtain ⟨b1, b2⟩ := abs_le.1 hb
      have hq : |(1 - familyTime u) * (hill (2 * x) / 2) +
          familyTime u * (innerRadius x * cos (π / 2 * middleStep x))| ≤ 1 :=
        abs_le.2 ⟨by nlinarith, by nlinarith⟩
      have hQ1 : |Q u x| ≤ 1 := by
        simp only [Q, abs_mul, he, one_mul]
        exact hq
      nlinarith [abs_le.1 hQ1]
  have hflat : ∀ u x s, (x ≤ -(1 / 2) → (!₂[P u x, Q u x, Z u x + s / 4] :
      EuclideanSpace ℝ (Fin 3)) = !₂[x, 0, 1 + s / 4]) ∧ (1 / 2 ≤ x → (!₂[P u x, Q u x,
        Z u x + s / 4] : EuclideanSpace ℝ (Fin 3)) = !₂[x, 0, -1 + s / 4]) := by
    refine fun u x s => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨e1, e2⟩ := hPout u x (le_abs.2 (Or.inr (by linarith)))
      ext k
      fin_cases k <;> simp [e1, e2, Z, resHeight_of_le (show 2 * x ≤ -1 by linarith),
        middleStep_of_le (show x ≤ -(1 / 8) by linarith)]
    · obtain ⟨e1, e2⟩ := hPout u x (le_abs.2 (Or.inl hx))
      ext k
      fin_cases k <;> simp [e1, e2, Z, resHeight_of_ge (show 1 ≤ 2 * x by linarith),
        middleStep_of_ge (show (1 : ℝ) / 8 ≤ x by linarith)]
      ring
  refine ⟨fun u p => !₂[P u p.1, Q u p.1, Z u p.1 + p.2 / 4], ?_, fun u => ?_, ?_, ?_,
    fun u p hp => by simpa using hsq u p.1 hp.1, hflat⟩
  · have hj : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1) := by fun_prop
    refine (contDiff_piLp 2).2 fun k => ?_
    fin_cases k
    · simpa [Function.comp_def] using hP.comp hj
    · simpa [Function.comp_def] using hQ.comp hj
    · simpa [Function.comp_def] using
        (hZ.comp hj).add ((contDiff_snd.comp contDiff_snd).div_const 4)
  · have hj : ContDiff ℝ ∞ fun p : ℝ × ℝ => (u, p.1) := contDiff_const.prodMk contDiff_fst
    refine ⟨?_, fun x s hx => ?_, fun x s hx => ?_, fun p hp => ?_, ?_, fun p _ => ?_,
      fun p hp => ?_⟩
    · refine (contDiff_piLp 2).2 fun k => ?_
      fin_cases k
      · simpa [Function.comp_def] using hP.comp hj
      · simpa [Function.comp_def] using hQ.comp hj
      · simpa [Function.comp_def] using (hZ.comp hj).add (contDiff_snd.div_const 4)
    · exact (hflat u x s).1 (by linarith)
    · exact (hflat u x s).2 (by linarith)
    · have h := hsq u p.1 hp.1
      refine ⟨?_, ?_⟩ <;>
      · intro k
        fin_cases k
        · simpa using abs_le.2 ⟨by nlinarith, by nlinarith⟩
        · simpa using abs_le.2 ⟨by nlinarith, by nlinarith⟩
        · have := abs_le.1 (hZ1 u p.1)
          simpa using abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    · rintro ⟨x, s⟩ _ ⟨x', s'⟩ _ e'
      have e0 : P u x = P u x' := by simpa using congrArg (fun q => q 0) e'
      obtain rfl := (hPmono u).injective e0
      have e2 : Z u x + s / 4 = Z u x + s' / 4 := by simpa using congrArg (fun q => q 2) e'
      exact Prod.ext rfl (by linarith)
    · refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      have hd : DifferentiableAt ℝ
          (fun q : ℝ × ℝ => !₂[P u q.1, Q u q.1, Z u q.1 + q.2 / 4]) p := by
        have : ContDiff ℝ ∞ fun q : ℝ × ℝ => !₂[P u q.1, Q u q.1, Z u q.1 + q.2 / 4] := by
          refine (contDiff_piLp 2).2 fun k => ?_
          fin_cases k
          · simpa [Function.comp_def] using hP.comp hj
          · simpa [Function.comp_def] using hQ.comp hj
          · simpa [Function.comp_def] using (hZ.comp hj).add (contDiff_snd.div_const 4)
        exact this.differentiable (by simp) p
      have g : ∀ (k : Fin 3) (f : ℝ × ℝ → ℝ) (D : ℝ × ℝ →L[ℝ] ℝ), HasFDerivAt f D p →
          (∀ q, f q = (!₂[P u q.1, Q u q.1, Z u q.1 + q.2 / 4] : EuclideanSpace ℝ (Fin 3)) k) →
          D w = 0 := fun k f D hD hf => by
        have := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p hd.hasFDerivAt).unique
          (hD.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => (hf q).symm))
        rw [← this]
        simp [hw]
      have dP : DifferentiableAt ℝ (P u) p.1 :=
        ((hP.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p.1 :)
      have dZ : DifferentiableAt ℝ (Z u) p.1 :=
        ((hZ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p.1 :)
      have hw0 := g 0 _ _ (dP.hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst) fun q => by simp
      have hw2 := g 2 _ _ ((dZ.hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst).add
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul (4⁻¹ : ℝ))) fun q => by
          simp [div_eq_inv_mul]
      simp at hw0 hw2
      have h1 : w.1 = 0 := hw0.resolve_left (hPd u p.1).ne'
      exact Prod.ext h1 (by simpa [h1] using hw2)
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rintro ⟨e0, e1⟩
      have h0 : P u 0 = 0 := by simp [P]
      have hx : p.1 = 0 := (hPmono u).injective (e0.trans h0.symm)
      obtain ⟨l0, l1⟩ := familyTime_mem u
      simp only [hx, Q, middleStep_zero, mul_zero, cos_zero, mul_one, hill_zero, mul_eq_zero,
        he0, false_or] at e1
      have := innerRadius_pos 0
      rcases l0.eq_or_lt with h | h
      · rw [← h] at e1
        norm_num at e1
      · nlinarith
  · funext p
    ext k
    fin_cases k <;> simp [P, Q, Z, halfBand]
  · funext p
    ext k
    fin_cases k <;> simp [P, Q, Z, roundBand, cos_resAngle he, sin_resAngle he]
    ring

/-- The band of a resolution and its round band are isotopic. -/
theorem bandsIsotopic_roundBand {e : ℝ} (he : |e| = 1) :
    BandsIsotopic (halfBand e) (roundBand e) := by
  obtain ⟨F, h1, h2, h3, h4, -⟩ := exists_family_roundBand he
  exact ⟨F, h1, h2, h3, h4⟩

theorem isInnerBand_roundBand {e : ℝ} (he : |e| = 1) : IsInnerBand standardBall (roundBand e) := by
  obtain ⟨F, -, h2, -, h4, -⟩ := exists_family_roundBand he
  exact h4 ▸ h2 1

/-! ### The full turn -/

theorem contDiff_twistAngle : ContDiff ℝ ∞ twistAngle :=
  contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))

theorem twistAngle_of_le {z : ℝ} (hz : z ≤ 1 / 2) : twistAngle z = 0 := by
  rw [twistAngle, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem twistAngle_of_ge {z : ℝ} (hz : 3 / 4 ≤ z) : twistAngle z = 2 * π := by
  rw [twistAngle, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem contDiff_twist (k : ℤ) : ContDiff ℝ ∞ (twist k) := by
  have hk : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  have ha : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => (k : ℝ) * twistAngle (p 2) :=
    contDiff_const.mul (contDiff_twistAngle.comp (hk 2))
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · simpa [twist] using ((hk 0).mul ha.cos).sub ((hk 1).mul ha.sin)
  · simpa [twist] using ((hk 0).mul ha.sin).add ((hk 1).mul ha.cos)
  · simpa [twist] using hk 2

theorem twist_neg_twist (k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) : twist (-k) (twist k p) = p := by
  ext i
  fin_cases i
  · simp [twist]
    linear_combination (p 0) * sin_sq_add_cos_sq ((k : ℝ) * twistAngle (p 2))
  · simp [twist]
    linear_combination (p 1) * sin_sq_add_cos_sq ((k : ℝ) * twistAngle (p 2))
  · simp [twist]

theorem injective_fderiv_twist (k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    Injective (fderiv ℝ (twist k) p) := by
  have h : fderiv ℝ (twist (-k) ∘ twist k) p = ContinuousLinearMap.id ℝ _ := by
    rw [show twist (-k) ∘ twist k = id from funext (twist_neg_twist k), fderiv_id]
  rw [fderiv_comp p ((contDiff_twist _).differentiable (by simp) _)
    ((contDiff_twist _).differentiable (by simp) _)] at h
  intro x y e
  simpa [e] using (DFunLike.congr_fun h x).symm.trans
    ((congrArg (fderiv ℝ (twist (-k)) (twist k p)) e).trans (DFunLike.congr_fun h y))

/-- Space turned about the third axis by the angle `a`. -/
def turnPoint (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0 * cos a - q 1 * sin a, q 0 * sin a + q 1 * cos a, q 2]

theorem twist_one_apply (q : EuclideanSpace ℝ (Fin 3)) :
    twist 1 q = turnPoint (twistAngle (q 2)) q := by
  simp [twist, turnPoint]

theorem turnPoint_polarAt (b r a z : ℝ) :
    turnPoint b (polarAt r a z) = polarAt r (a + b) z := by
  ext i
  fin_cases i <;> simp [turnPoint, cos_add, sin_add] <;> ring

/-- The part where the full turn is read from the height of the point. -/
def turnCut (x : ℝ) : ℝ :=
  1 - smoothTransition (4 * (x * x) - 1)

theorem contDiff_turnCut : ContDiff ℝ ∞ turnCut :=
  contDiff_const.sub (smoothTransition.contDiff.comp (by fun_prop))

theorem turnCut_of_le {x : ℝ} (hx : |x| ≤ 1 / 2) : turnCut x = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [turnCut, smoothTransition.zero_of_nonpos (by nlinarith), sub_zero]

theorem turnCut_of_ge {x : ℝ} (hx : 1 ≤ |x|) : turnCut x = 0 := by
  rw [turnCut, smoothTransition.one_of_one_le (by nlinarith [sq_abs x]), sub_self]

/-- A band twisted once; beyond `1 / 2` the angle is read from the middle line, which changes
nothing for the transversals in `[-1, 1]`. -/
def twistBand (W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  turnPoint (turnCut p.1 * twistAngle (W p 2) +
    (1 - turnCut p.1) * twistAngle (W (p.1, 0) 2)) (W p)

theorem contDiff_twistBand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hW : ContDiff ℝ ∞ fun q : E × ℝ × ℝ => W q.1 q.2) :
    ContDiff ℝ ∞ fun q : E × ℝ × ℝ => twistBand (W q.1) q.2 := by
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : E × ℝ × ℝ => W q.1 q.2 k := fun k =>
    contDiff_euclidean.1 hW k
  have hcut : ContDiff ℝ ∞ fun q : E × ℝ × ℝ => turnCut q.2.1 :=
    contDiff_turnCut.comp (contDiff_fst.comp contDiff_snd)
  have hmid : ContDiff ℝ ∞ fun q : E × ℝ × ℝ => W q.1 (q.2.1, 0) 2 :=
    (hk 2).comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const))
  have ha := (hcut.mul (contDiff_twistAngle.comp (hk 2))).add
    (((contDiff_const (c := (1 : ℝ))).sub hcut).mul (contDiff_twistAngle.comp hmid))
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · simpa [twistBand, turnPoint] using ((hk 0).mul ha.cos).sub ((hk 1).mul ha.sin)
  · simpa [twistBand, turnPoint] using ((hk 0).mul ha.sin).add ((hk 1).mul ha.cos)
  · simpa [twistBand, turnPoint] using hk 2

/-- On the rectangle a band which is straight beyond `1 / 2` is simply twisted. -/
theorem twistBand_eqOn {W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hflat : ∀ x s, (x ≤ -(1 / 2) → W (x, s) = !₂[x, 0, 1 + s / 4]) ∧
      (1 / 2 ≤ x → W (x, s) = !₂[x, 0, -1 + s / 4])) :
    EqOn (twistBand W) (twist 1 ∘ W) (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  rintro ⟨x, s⟩ ⟨-, hs⟩
  rcases le_or_gt |x| (1 / 2) with h | h
  · simp [twistBand, turnCut_of_le h, twist_one_apply]
  · have e : twistAngle (W (x, 0) 2) = twistAngle (W (x, s) 2) := by
      rcases lt_abs.1 h with h | h
      · rw [(hflat x 0).2 h.le, (hflat x s).2 h.le]
        simp [twistAngle_of_le (show (-1 : ℝ) + s / 4 ≤ 1 / 2 by linarith [hs.2]),
          twistAngle_of_le (show (-1 : ℝ) ≤ 1 / 2 by norm_num)]
      · rw [(hflat x 0).1 (by linarith), (hflat x s).1 (by linarith)]
        simp [twistAngle_of_ge (show (3 : ℝ) / 4 ≤ 1 + s / 4 by linarith [hs.1]),
          twistAngle_of_ge (show (3 : ℝ) / 4 ≤ 1 by norm_num)]
    rw [comp_apply, twist_one_apply, twistBand, e]
    congr 1
    ring

theorem isInnerBand_twistBand {W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hW : IsInnerBand standardBall W)
    (hsq : ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, W p 0 ^ 2 + W p 1 ^ 2 ≤ 9)
    (hflat : ∀ x s, (x ≤ -(1 / 2) → W (x, s) = !₂[x, 0, 1 + s / 4]) ∧
      (1 / 2 ≤ x → W (x, s) = !₂[x, 0, -1 + s / 4])) :
    IsInnerBand standardBall (twistBand W) := by
  have heq := twistBand_eqOn hflat
  have hsm : ContDiff ℝ ∞ (twistBand W) :=
    ContDiff.comp (g := fun q : ℝ × ℝ × ℝ => twistBand W q.2) (f := fun p : ℝ × ℝ => ((0 : ℝ), p))
      (contDiff_twistBand (E := ℝ) (W := fun _ => W) (hW.contDiff.comp contDiff_snd))
      (contDiff_const.prodMk contDiff_id)
  refine ⟨hsm, fun x s hx => ?_, fun x s hx => ?_,
    fun p hp => ?_, ?_, fun p hp => ?_, fun p hp e => ?_⟩
  · have h1 := (hflat x 0).1 (by linarith)
    have h2 := (hflat x s).1 (by linarith)
    simp [twistBand, h1, h2, turnCut_of_ge (le_abs.2 (Or.inr (by linarith : 1 ≤ -x))), turnPoint,
      twistAngle_of_ge (show (3 : ℝ) / 4 ≤ 1 by norm_num)]
  · have h1 := (hflat x 0).2 (by linarith)
    have h2 := (hflat x s).2 (by linarith)
    simp [twistBand, h1, h2, turnCut_of_ge (le_abs.2 (Or.inl hx)), turnPoint,
      twistAngle_of_le (show (-1 : ℝ) ≤ 1 / 2 by norm_num)]
  · rw [heq hp]
    have h := hsq p hp
    have h2 := (hW.mem p hp).2 2
    have hs := sin_sq_add_cos_sq (twistAngle (W p 2))
    have key : twist 1 (W p) 0 ^ 2 + twist 1 (W p) 1 ^ 2 ≤ 9 := by
      simp [twist]
      nlinarith
    have key0 : |twist 1 (W p) 0| ≤ 3 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have key1 : |twist 1 (W p) 1| ≤ 3 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    refine ⟨?_, ?_⟩ <;>
    · intro k
      fin_cases k
      · exact key0
      · exact key1
      · simpa [twist] using h2
  · exact ((LeftInverse.injective (twist_neg_twist 1)).comp_injOn hW.injOn).congr heq.symm
  · have hu : UniqueDiffWithinAt ℝ (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) p :=
      ((uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc (by norm_num))) p hp
    have hd : DifferentiableAt ℝ (twist 1 ∘ W) p :=
      ((contDiff_twist 1).comp hW.contDiff).differentiable (by simp) p
    rw [← fderivWithin_eq_fderiv hu (hsm.differentiable (by simp) p),
      fderivWithin_congr heq (heq hp), fderivWithin_eq_fderiv hu hd,
      fderiv_comp p ((contDiff_twist 1).differentiable (by simp) _)
        (hW.contDiff.differentiable (by simp) _)]
    exact (injective_fderiv_twist 1 _).comp (hW.injective_fderiv p hp)
  · refine hW.ne_axis p hp ?_
    obtain ⟨e0, e1⟩ := e
    rw [heq hp] at e0 e1
    have he : ∀ i : Fin 3, twist (-1) (twist 1 (W p)) i = W p i := fun i => by
      rw [twist_neg_twist]
    simp only [comp_apply] at e0 e1
    constructor
    · rw [← he 0]
      show twist 1 (W p) 0 * _ - twist 1 (W p) 1 * _ = 0
      rw [e0, e1]
      ring
    · rw [← he 1]
      show twist 1 (W p) 0 * _ + twist 1 (W p) 1 * _ = 0
      rw [e0, e1]
      ring

/-- The twisted bands of a resolution and of its round band are isotopic. -/
theorem bandsIsotopic_twistBand_roundBand {e : ℝ} (he : |e| = 1) :
    BandsIsotopic (twistBand (halfBand e)) (twistBand (roundBand e)) := by
  obtain ⟨F, h1, h2, h3, h4, h5, h6⟩ := exists_family_roundBand he
  exact ⟨fun u => twistBand (F u), contDiff_twistBand h1,
    fun u => isInnerBand_twistBand (h2 u) (h5 u) (h6 u), by simp only [h3], by simp only [h4]⟩

/-- A band in polar coordinates over the round one with an angle which, where the two halves can
meet, is the angle of the round band turned by a constant is an inner band. -/
theorem isInnerBand_turned {e : ℝ} (he : |e| = 1) {B : ℝ × ℝ → ℝ} (hB : ContDiff ℝ ∞ B)
    (hleft : ∀ x s, x ≤ -1 → ∃ k : ℤ, B (x, s) = k * (2 * π))
    (hright : ∀ x s, 1 ≤ x → ∃ k : ℤ, B (x, s) = k * (2 * π))
    {b : ℝ} (hmid : ∀ x s, |x| < 1 / 8 → |middleStep x| < 1 / 2 →
      |-middleStep x + s / 4| < 1 / 2 → B (x, s) = b) :
    IsInnerBand standardBall fun p : ℝ × ℝ =>
      polarAt (innerRadius p.1) (resAngle e p.1 + B p) (-middleStep p.1 + p.2 / 4) := by
  have hadd : ∀ (k : ℤ) (a : ℝ), cos (a + k * (2 * π)) = cos a ∧ sin (a + k * (2 * π)) = sin a :=
    fun k a => ⟨cos_add_int_mul_two_pi a k, sin_add_int_mul_two_pi a k⟩
  refine isInnerBand_innerRadius (((contDiff_resAngle e).comp contDiff_fst).add hB)
    contDiff_middleStep.neg (fun x => ?_) (fun x s hx => ?_) (fun x s hx => ?_) ?_ fun s hs => ?_
  · rw [abs_neg, abs_le]
    obtain ⟨h1, h2⟩ := middleStep_mem x
    constructor <;> linarith
  · obtain ⟨k, hk⟩ := hleft x s hx
    refine ⟨by rw [middleStep_of_le (by linarith), neg_neg], ?_⟩
    rw [hk, (hadd k _).1, (hadd k _).2]
    exact (cos_resAngle_out he).1 (by linarith)
  · obtain ⟨k, hk⟩ := hright x s hx
    refine ⟨by rw [middleStep_of_ge (by linarith)], ?_⟩
    rw [hk, (hadd k _).1, (hadd k _).2]
    exact (cos_resAngle_out he).2 (by linarith)
  · intro x s s' hx hs hs' eh k ea
    simp only [middleStep_neg, neg_neg] at eh
    have hx8 : |x| < 1 / 8 := by
      by_contra hge
      rcases le_abs.1 (not_lt.1 hge) with h | h
      · rw [middleStep_of_ge h] at eh
        linarith [hs.1, hs.2, hs'.1, hs'.2]
      · rw [middleStep_of_le (show x ≤ -(1 / 8) by linarith)] at eh
        linarith [hs.1, hs.2, hs'.1, hs'.2]
    have hz : |-middleStep x + s / 4| < 1 / 2 :=
      abs_lt.2 ⟨by linarith [hs.1, hs'.1], by linarith [hs.2, hs'.2]⟩
    have hz' : |-middleStep (-x) + s' / 4| < 1 / 2 := by
      rw [middleStep_neg, neg_neg, ← eh]
      exact hz
    have hσ : |middleStep x| < 1 / 2 :=
      abs_lt.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
    rw [hmid x s hx8 hσ hz, hmid (-x) s' (by rwa [abs_neg])
      (by rwa [middleStep_neg, abs_neg]) hz'] at ea
    simp only [Function.comp_apply, resAngle, middleStep_neg] at ea
    have hk : e * middleStep x = k * 2 := by
      refine mul_right_cancel₀ pi_ne_zero ?_
      linarith
    have h1 : |middleStep x| ≤ 1 / 4 :=
      abs_le.2 ⟨by linarith [hs.1, hs'.1, hs.2, hs'.2], by linarith [hs.1, hs'.1, hs.2, hs'.2]⟩
    have h2 : |(k : ℝ) * 2| ≤ 1 / 4 := by
      rw [← hk, abs_mul, he, one_mul]
      exact h1
    have hk0 : k = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      rw [abs_mul, abs_two] at h2
      linarith
    rw [hk0, Int.cast_zero, zero_mul] at hk
    refine hx (middleStep_eq_zero_iff.1 ((mul_eq_zero.1 hk).resolve_left fun h => ?_))
    simp [h] at he
  · have hev : (fun p : ℝ × ℝ => resAngle e p.1 + B p) =ᶠ[𝓝 ((0 : ℝ), s)]
        fun p => resAngle e p.1 + b := by
      have ho : IsOpen {p : ℝ × ℝ | |p.1| < 1 / 8 ∧ |middleStep p.1| < 1 / 2 ∧
          |-middleStep p.1 + p.2 / 4| < 1 / 2} :=
        (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
          ((isOpen_lt (continuous_abs.comp (contDiff_middleStep.continuous.comp continuous_fst))
            continuous_const).inter (isOpen_lt
          (continuous_abs.comp ((contDiff_middleStep.continuous.comp continuous_fst).neg.add
            (continuous_snd.div_const 4))) continuous_const))
      filter_upwards [ho.mem_nhds (x := ((0 : ℝ), s)) ⟨by norm_num, by norm_num, by
        simpa [abs_div] using lt_of_le_of_lt (div_le_div_of_nonneg_right (abs_le.2 hs)
          (by norm_num : (0 : ℝ) ≤ 4)) (by norm_num : (1 : ℝ) / 4 < 1 / 2)⟩] with p hp
      rw [hmid p.1 p.2 hp.1 hp.2.1 hp.2.2]
    have hd : HasFDerivAt (fun p : ℝ × ℝ => resAngle e p.1 + b)
        ((e * (π / 2 * -deriv middleStep 0)) • ContinuousLinearMap.fst ℝ ℝ ℝ) ((0 : ℝ), s) := by
      have h1 : HasDerivAt (resAngle e) (e * (π / 2 * -deriv middleStep 0)) 0 :=
        ((((contDiff_middleStep.differentiable (by simp)) 0).hasDerivAt.const_sub 1).const_mul
          (π / 2)).const_mul e
      exact (h1.comp_hasFDerivAt (f := Prod.fst) ((0 : ℝ), s)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), s)))).add_const b
    simp only [Function.comp_def]
    rw [hev.fderiv_eq, hd.fderiv]
    have he0 : e ≠ 0 := fun h => by simp [h] at he
    have := deriv_middleStep_pos (x := 0) (by norm_num)
    simp [he0, pi_ne_zero, this.ne']

theorem isInnerBand_turnedBand {e : ℝ} (he : |e| = 1) :
    IsInnerBand standardBall (turnedBand e) :=
  isInnerBand_turned he (B := fun p => spiralTurn p.1) (contDiff_spiralTurn.comp contDiff_fst)
    (fun x _ hx => ⟨1, by rw [spiralTurn_of_le (by linarith)]; simp⟩)
    (fun x _ hx => ⟨0, by rw [spiralTurn_of_ge (by linarith)]; simp⟩)
    fun x _ hx _ _ => spiralTurn_of_abs_le (by linarith)

/-- **The twisted round band moves to the band turned along the spiral.** -/
theorem bandsIsotopic_turnedBand {e : ℝ} (he : |e| = 1) :
    ∃ W, BandsIsotopic (twistBand (roundBand e)) W ∧ BandsIsotopic W (turnedBand e) := by
  set M : ℝ × ℝ → ℝ := fun p => twistAngle (-middleStep p.1)
  set T : ℝ × ℝ → ℝ := fun p => twistAngle (-middleStep p.1 + p.2 / 4)
  have hM : ContDiff ℝ ∞ M :=
    contDiff_twistAngle.comp (contDiff_middleStep.comp contDiff_fst).neg
  have hT : ContDiff ℝ ∞ T := contDiff_twistAngle.comp
    ((contDiff_middleStep.comp contDiff_fst).neg.add (contDiff_snd.div_const 4))
  have hMl : ∀ x s, x ≤ -1 → M (x, s) = 2 * π := fun x s hx => by
    simp only [M, middleStep_of_le (show x ≤ -(1 / 8) by linarith), neg_neg]
    exact twistAngle_of_ge (by norm_num)
  have hMr : ∀ x s, 1 ≤ x → M (x, s) = 0 := fun x s hx => by
    simp only [M, middleStep_of_ge (show (1 : ℝ) / 8 ≤ x by linarith)]
    exact twistAngle_of_le (by norm_num)
  refine ⟨fun p => polarAt (innerRadius p.1) (resAngle e p.1 + M p) (-middleStep p.1 + p.2 / 4),
    ⟨fun u p => polarAt (innerRadius p.1) (resAngle e p.1 +
      ((1 - familyTime u) * turnCut p.1 * T p + (1 - (1 - familyTime u) * turnCut p.1) * M p))
      (-middleStep p.1 + p.2 / 4), ?_, fun u => ?_, ?_, ?_⟩,
    ⟨fun u p => polarAt (innerRadius p.1) (resAngle e p.1 +
      ((1 - familyTime u) * M p + familyTime u * spiralTurn p.1))
      (-middleStep p.1 + p.2 / 4), ?_, fun u => ?_, ?_, ?_⟩⟩
  · have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
    have hc := (contDiff_const (c := (1 : ℝ))).sub (contDiff_familyTime.comp contDiff_fst)
      |>.mul (contDiff_turnCut.comp hx)
    exact contDiff_polarAt (contDiff_innerRadius.comp hx) (((contDiff_resAngle e).comp hx).add
      ((hc.mul (hT.comp contDiff_snd)).add ((contDiff_const.sub hc).mul (hM.comp contDiff_snd))))
      ((contDiff_middleStep.comp hx).neg.add ((contDiff_snd.comp contDiff_snd).div_const 4))
  · have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - familyTime u) * turnCut p.1 :=
      contDiff_const.mul (contDiff_turnCut.comp contDiff_fst)
    refine isInnerBand_turned he ((hc.mul hT).add ((contDiff_const.sub hc).mul hM))
      (fun x s hx => ⟨1, ?_⟩) (fun x s hx => ⟨0, ?_⟩) (b := 0) fun x s hx hσ hz => ?_
    · simp [turnCut_of_ge (le_abs.2 (Or.inr (by linarith : 1 ≤ -x))), hMl x s hx]
    · simp [turnCut_of_ge (le_abs.2 (Or.inl hx)), hMr x s hx]
    · obtain ⟨z1, z2⟩ := abs_lt.1 hz
      have e1 : T (x, s) = 0 := twistAngle_of_le z2.le
      simp [M, e1, twistAngle_of_le (show -middleStep x ≤ 1 / 2 by linarith [(abs_lt.1 hσ).1])]
  · funext p
    simp only [familyTime_zero, sub_zero, one_mul]
    rw [twistBand, roundBand, turnPoint_polarAt]
    simp only [roundBand, polarAt_apply_two, T, M]
    congr 2
    ring
  · funext p
    simp
  · have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
    have hl := contDiff_familyTime.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
    exact contDiff_polarAt (contDiff_innerRadius.comp hx) (((contDiff_resAngle e).comp hx).add
      (((contDiff_const.sub hl).mul (hM.comp contDiff_snd)).add
        (hl.mul (contDiff_spiralTurn.comp hx))))
      ((contDiff_middleStep.comp hx).neg.add ((contDiff_snd.comp contDiff_snd).div_const 4))
  · refine isInnerBand_turned he ((contDiff_const.mul hM).add
      (contDiff_const.mul (contDiff_spiralTurn.comp contDiff_fst))) (fun x s hx => ⟨1, ?_⟩)
      (fun x s hx => ⟨0, ?_⟩) (b := familyTime u * π) fun x s hx hσ _ => ?_
    · simp [hMl x s hx, spiralTurn_of_le (show x ≤ -(3 / 4) by linarith)]
      ring
    · simp [hMr x s hx, spiralTurn_of_ge (show 3 / 4 ≤ x by linarith)]
    · simp [M, spiralTurn_of_abs_le (show |x| ≤ 1 / 4 by linarith),
        twistAngle_of_le (show -middleStep x ≤ 1 / 2 by linarith [(abs_lt.1 hσ).1])]
  · funext p
    simp
  · funext p
    simp [turnedBand]

end Skein.RogerYang.Quantum
