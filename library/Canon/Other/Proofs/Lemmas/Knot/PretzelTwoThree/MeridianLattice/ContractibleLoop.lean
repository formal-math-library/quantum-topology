import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.InnerBases
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies

/-!
# Loops of a level that contract in the inner solid torus

In the inner coordinates a loop of a level in one cell is pushed towards a circle about a positive
`ζ` and there, where the knot has no points, shrunk and deformed into a small round loop. The push
meets the chord only between the turns `1/4` and `3/4` on the negative side, so a loop that stays
out of this square is a trivial circle beside every link further out, up to a power of `-A³`.

## Main results

* `Canon.PretzelTwoThree.mk_union_cellLoop_isFramingMultiple`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology
open Canon.Skein (unitLoop unitLoop_eq norm_unitLoop contDiff_unitLoop exists_int_of_unitLoop_eq)

namespace Canon.PretzelTwoThree

/-- A loop of one cell of a level that stays out of the central square. -/
structure IsCellLoop (b : ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  periodic : Periodic b 1
  injective : ∀ s t, b s = b t → ∃ m : ℤ, t = s + m
  moving : ∀ t, deriv b t ≠ 0
  turn_mem : ∀ t, (b t).1 ∈ Ioo (0 : ℝ) 1
  angle_mem : ∀ t, (b t).2 ∈ Ioo (0 : ℝ) 1
  off_square : ∀ t, (b t).2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) → (b t).1 ∉ Icc (1 / 4 : ℝ) (3 / 4)
  ne_moving : ∀ t, b t ≠ (3 / 4, 1 / 4)
  ne_fixed : ∀ t, b t ≠ (1 / 4, 3 / 4)

variable {b : ℝ → ℝ × ℝ}

lemma IsCellLoop.isLevelLoop (hb : IsCellLoop b) : IsLevelLoop b := by
  have hz : ∀ {x y : ℝ} {k : ℤ}, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 → x = y + k → k = 0 :=
    fun {x y k} hx hy e => by
      have a1 : (-1 : ℤ) < k := by
        exact_mod_cast (show (-1 : ℝ) < k by linarith [hx.1, hy.2])
      have a2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hx.2, hy.1])
      omega
  refine ⟨hb.smooth, ⟨0, 0, fun t => by simp [hb.periodic t]⟩, fun s t ⟨k, l, e⟩ => ?_, hb.moving,
    fun t k l => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [hz (hb.turn_mem s) (hb.turn_mem t) (congrArg Prod.fst e),
      hz (hb.angle_mem s) (hb.angle_mem t) (congrArg Prod.snd e)] at e
    exact hb.injective s t (e.trans (by simp [← Prod.zero_eq_mk]))
  · obtain rfl := hz (hb.turn_mem t) (y := 3 / 4) (by norm_num) (congrArg Prod.fst e)
    obtain rfl := hz (hb.angle_mem t) (y := 1 / 4) (by norm_num) (congrArg Prod.snd e)
    exact hb.ne_moving t (by simpa using e)
  · obtain rfl := hz (hb.turn_mem t) (y := 1 / 4) (by norm_num) (congrArg Prod.fst e)
    obtain rfl := hz (hb.angle_mem t) (y := 3 / 4) (by norm_num) (congrArg Prod.snd e)
    exact hb.ne_fixed t (by simpa using e)

/-- The inner point at the turn and the angle of `x` on the circle of radius `ρ` about `a`. -/
def shiftedCoords (a ρ : ℝ) (x : ℝ × ℝ) : ℝ × ℂ := (x.1, (a : ℂ) + (ρ : ℂ) * unitLoop x.2)

/-- A curve on a shifted circle, framed along the circle's radius, is an inner knot if it is
embedded in one cell and misses the chord. -/
lemma isInnerKnot_shiftedCoords {r a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (hr : a + ρ ≤ r)
    {x : ℝ → ℝ × ℝ} (hx : ContDiff ℝ ∞ x) (hper : Periodic x 1)
    (hinj : ∀ s t, x s = x t → ∃ m : ℤ, t = s + m) (hmov : ∀ t, deriv x t ≠ 0)
    (hu : ∀ s t, |(x s).1 - (x t).1| < 1) (hw : ∀ s t, |(x s).2 - (x t).2| < 1)
    (hoff : ∀ t, a + ρ * cos (2 * π * (x t).2) = 0 →
      Int.fract (x t).1 ≠ 1 / 2 + chordShift (ρ * sin (2 * π * (x t).2))) :
    IsInnerKnot r (fun t => shiftedCoords a ρ (x t)) fun t => unitLoop (x t).2 := by
  have hz : ∀ {k : ℤ}, |(k : ℝ)| < 1 → k = 0 := fun {k} h => by
    obtain ⟨p, q⟩ := abs_lt.1 h
    have : -1 < k ∧ k < 1 := ⟨by exact_mod_cast p, by exact_mod_cast q⟩
    omega
  refine ⟨hx.fst.prodMk (contDiff_const.add
      (contDiff_const.mul (contDiff_unitLoop.comp hx.snd))), contDiff_unitLoop.comp hx.snd,
    fun t => ⟨0, by simp [hper t]⟩, fun t => by simp only [hper t], fun s t ⟨k, e⟩ => ?_,
    fun t α β e => ?_, fun t => ?_, fun t ht => ?_⟩
  · have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    simp only [shiftedCoords, Prod.fst_add, Prod.snd_add, add_zero] at e₁ e₂
    obtain rfl := hz (k := k) (by rw [← sub_eq_of_eq_add' e₁]; exact hu s t)
    obtain ⟨m, hm⟩ := exists_int_of_unitLoop_eq
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') (add_left_cancel e₂))
    obtain rfl := hz (k := m) (by rw [← sub_eq_of_eq_add' hm]; exact hw t s)
    exact hinj s t (Prod.ext (by simpa using e₁) (by simpa using hm.symm))
  · have hd := (hx.differentiable (by simp) t).hasDerivAt
    have d1 : HasDerivAt (fun t => (x t).1) (deriv x t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have d2 : HasDerivAt (fun t => (x t).2) (deriv x t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have hD : HasDerivAt (fun t => shiftedCoords a ρ (x t)) _ t :=
      d1.prodMk ((((Skein.hasDerivAt_unitLoop (x t).2).scomp (g₁ := unitLoop) t d2).const_mul
        (ρ : ℂ)).const_add (a : ℂ))
    rw [hD.deriv] at e
    have e₁ : α * (deriv x t).1 = 0 := by simpa using congrArg Prod.fst e
    have e₂ : ((α * (ρ * ((deriv x t).2 * (2 * π))) : ℝ) * Complex.I + (β : ℂ)) *
        unitLoop (x t).2 = 0 := by
      rw [← show _ = (0 : ℂ) from congrArg Prod.snd e]
      simp [Complex.real_smul]
      ring
    have h := (mul_eq_zero.1 e₂).resolve_right
      (norm_ne_zero_iff.1 (by rw [norm_unitLoop]; exact one_ne_zero))
    have hr₀ : β = 0 := by simpa using congrArg Complex.re h
    have hi : α = 0 ∨ (deriv x t).2 = 0 := by
      simpa [hρ.ne', pi_ne_zero] using congrArg Complex.im h
    refine ⟨hi.elim id fun h2 => ?_, hr₀⟩
    exact (mul_eq_zero.1 e₁).resolve_right fun h1 => hmov t (Prod.ext h1 h2)
  · refine (norm_add_le _ _).trans ?_
    simp [norm_unitLoop, abs_of_nonneg ha, abs_of_pos hρ, hr]
  · simp only [shiftedCoords, Complex.add_re, Complex.ofReal_re, re_ofReal_mul_unitLoop] at ht
    simp only [shiftedCoords, Complex.add_im, Complex.ofReal_im, im_ofReal_mul_unitLoop, zero_add]
    exact hoff t ht

/-- The loop moved to the middle of a cell, as a loop in the complex plane. -/
def centredLoop (b : ℝ → ℝ × ℝ) (t : ℝ) : ℂ :=
  ((b t).1 - 1 / 2 : ℝ) + ((b t).2 - 1 / 2 : ℝ) * Complex.I

lemma IsCellLoop.isLoop_centredLoop (hb : IsCellLoop b) : PlaneCurves.IsLoop (centredLoop b) := by
  refine ⟨(Complex.ofRealCLM.contDiff.comp (hb.smooth.fst.sub contDiff_const)).add
    ((Complex.ofRealCLM.contDiff.comp (hb.smooth.snd.sub contDiff_const)).mul contDiff_const),
    fun t => by simp only [centredLoop, hb.periodic t], fun s t e => ?_, fun t e => ?_⟩
  · refine hb.injective s t (Prod.ext ?_ ?_)
    · simpa [centredLoop] using congrArg Complex.re e
    · simpa [centredLoop] using congrArg Complex.im e
  · have hd := (hb.smooth.differentiable (by simp) t).hasDerivAt
    have d1 : HasDerivAt (fun t => (b t).1) (deriv b t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have d2 : HasDerivAt (fun t => (b t).2) (deriv b t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have hC : HasDerivAt (centredLoop b) _ t := (d1.sub_const (1 / 2)).ofReal_comp.add
      ((d2.sub_const (1 / 2)).ofReal_comp.mul_const Complex.I)
    rw [hC.deriv] at e
    exact hb.moving t (Prod.ext (by simpa using congrArg Complex.re e)
      (by simpa using congrArg Complex.im e))

/-- A loop of a cell moved to the middle deforms into the unit circle in one of its directions. -/
lemma IsCellLoop.exists_deformation (hb : IsCellLoop b) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ∃ Φ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (uncurry Φ) ∧ (∀ s, PlaneCurves.IsLoop (Φ s)) ∧
      Φ 0 = centredLoop b ∧ Φ 1 = fun t => circleMap 0 1 (ε * (2 * π * t)) := by
  rcases hb.isLoop_centredLoop.exists_isotopic_circle with h | h
  · obtain ⟨Φ, a, b, c₀, c₁⟩ := h.symm
    exact ⟨1, .inl rfl, Φ, a, b, c₀, by simpa using c₁⟩
  · obtain ⟨Φ, a, b, c₀, c₁⟩ := h.symm
    exact ⟨-1, .inr rfl, Φ, a, b, c₀, by simpa using c₁⟩

/-- The factor of the shrinking: down to `lam`, and at the end up to `1/40`. -/
def shrinkFactor (lam s : ℝ) : ℝ :=
  1 - step (1 / 5) (2 / 5) s + step (1 / 5) (2 / 5) s * lam +
    step (3 / 5) (4 / 5) s * (1 / 40 - lam)

/-- The turn and the angle on the way to the small loop: first shrunk, then deformed, then grown
again and moved to the angle zero. -/
def shrinkingPath (lam : ℝ) (Φ : ℝ → ℝ → ℂ) (s t : ℝ) : ℝ × ℝ :=
  (1 / 2 + shrinkFactor lam s * (Φ (step (2 / 5) (3 / 5) s) t).re,
    1 / 2 * (1 - step (3 / 5) (4 / 5) s) +
      shrinkFactor lam s * (Φ (step (2 / 5) (3 / 5) s) t).im)

/-- The centre of the circle of `ζ`, pushed out at the start and back at the end. -/
def shiftCentre (r s : ℝ) : ℝ := 3 / 5 * r * step 0 (1 / 5) s * (1 - step (4 / 5) 1 s)

/-- The radius of the circle of `ζ`, from `r` to `r'`. -/
def shiftRadius (r r' s : ℝ) : ℝ :=
  r * (1 - 3 / 5 * step 0 (1 / 5) s) * (1 - step (4 / 5) 1 s) + r' * step (4 / 5) 1 s

lemma shrinkFactor_pos {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 40) (s : ℝ) :
    0 < shrinkFactor lam s := by
  have a₀ := step_nonneg (1 / 5) (2 / 5) s
  have c₀ := step_nonneg (3 / 5) (4 / 5) s
  simp only [shrinkFactor]
  rcases (step_le_one (1 / 5) (2 / 5) s).lt_or_eq with e | e
  · nlinarith
  · rw [e]; nlinarith

section

variable {Φ : ℝ → ℝ → ℂ} {lam ε B : ℝ} (hb : IsCellLoop b) (hΦ0 : Φ 0 = centredLoop b)
  (hΦ1 : Φ 1 = fun t => circleMap 0 1 (ε * (2 * π * t)))
  (hbound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ‖Φ s t‖ ≤ B) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 40)
  (hlamB : lam * B ≤ 1 / 40)
include hb hΦ0 hΦ1 hbound hlam0 hlam1 hlamB

/-- The path stays in one cell, and at the end near the angle zero. -/
lemma abs_shrinkingPath_lt (s t : ℝ) :
    |shrinkFactor lam s * (Φ (step (2 / 5) (3 / 5) s) t).re| < 1 / 2 ∧
      |shrinkFactor lam s * (Φ (step (2 / 5) (3 / 5) s) t).im| < 1 / 2 ∧
      (3 / 5 ≤ s → |shrinkFactor lam s * (Φ (step (2 / 5) (3 / 5) s) t).im| ≤ 1 / 40) := by
  have hkpos := shrinkFactor_pos hlam0 hlam1
  have q₁m := And.intro (step_nonneg (1 / 5) (2 / 5) s) (step_le_one (1 / 5) (2 / 5) s)
  have q₃m := And.intro (step_nonneg (3 / 5) (4 / 5) s) (step_le_one (3 / 5) (4 / 5) s)
  rcases le_total s (2 / 5) with h | h
  · have e₂ : step (2 / 5) (3 / 5) s = 0 := step_of_le (by norm_num) h
    have e₃ : step (3 / 5) (4 / 5) s = 0 := step_of_le (by norm_num) (by linarith)
    have e : shrinkFactor lam s ≤ 1 := by
      simp only [shrinkFactor, e₃]
      nlinarith [q₁m.1]
    have hh : ∀ u ∈ Ioo (0 : ℝ) 1, |shrinkFactor lam s * (u - 1 / 2)| < 1 / 2 := fun u hu => by
      rw [abs_mul, abs_of_pos (hkpos s)]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) e) (abs_lt.2 ?_)
      constructor <;> linarith [hu.1, hu.2]
    rw [e₂, hΦ0]
    refine ⟨?_, ?_, fun h' => absurd h' (by linarith)⟩
    · simpa [centredLoop] using hh _ (hb.turn_mem t)
    · simpa [centredLoop] using hh _ (hb.angle_mem t)
  · have e₁ : step (1 / 5) (2 / 5) s = 1 := step_of_ge (by norm_num) h
    have key : shrinkFactor lam s * ‖Φ (step (2 / 5) (3 / 5) s) t‖ ≤ 1 / 40 := by
      rcases le_total s (3 / 5) with h' | h'
      · rw [shrinkFactor, e₁, step_of_le (a := 3 / 5) (by norm_num) h']
        calc (1 - 1 + 1 * lam + 0 * (1 / 40 - lam)) * ‖Φ (step (2 / 5) (3 / 5) s) t‖
            = lam * ‖Φ (step (2 / 5) (3 / 5) s) t‖ := by ring
          _ ≤ lam * B := mul_le_mul_of_nonneg_left
              (hbound _ ⟨step_nonneg _ _ _, step_le_one _ _ _⟩ t) hlam0.le
          _ ≤ 1 / 40 := hlamB
      · rw [step_of_ge (a := 2 / 5) (b := 3 / 5) (by norm_num) h', hΦ1]
        simp only [norm_circleMap_zero, abs_one, mul_one, shrinkFactor, e₁]
        nlinarith [q₃m.2]
    refine ⟨?_, ?_, fun _ => ?_⟩ <;> rw [abs_mul, abs_of_pos (hkpos s)]
    · nlinarith [Complex.abs_re_le_norm (Φ (step (2 / 5) (3 / 5) s) t), hkpos s]
    · nlinarith [Complex.abs_im_le_norm (Φ (step (2 / 5) (3 / 5) s) t), hkpos s]
    · nlinarith [Complex.abs_im_le_norm (Φ (step (2 / 5) (3 / 5) s) t), hkpos s]

/-- On the way the curves miss the chord. -/
lemma shrinkingPath_off {r r' : ℝ} (hr : 1 / 5 < r) (s t : ℝ)
    (hρ0 : 0 < shiftRadius r r' s) (ha0 : 0 ≤ shiftCentre r s)
    (ht : shiftCentre r s + shiftRadius r r' s * cos (2 * π * (shrinkingPath lam Φ s t).2) = 0) :
    Int.fract (shrinkingPath lam Φ s t).1 ≠
      1 / 2 + chordShift (shiftRadius r r' s * sin (2 * π * (shrinkingPath lam Φ s t).2)) := by
  have hcs := abs_le.1 (abs_cos_le_one (2 * π * (shrinkingPath lam Φ s t).2))
  rcases le_or_gt s (1 / 5) with h | h
  · have e₁ : step (1 / 5) (2 / 5) s = 0 := step_of_le (by norm_num) h
    have e₂ : step (2 / 5) (3 / 5) s = 0 := step_of_le (by norm_num) (by linarith)
    have e₃ : step (3 / 5) (4 / 5) s = 0 := step_of_le (by norm_num) (by linarith)
    have e₅ : step (4 / 5) 1 s = 0 := step_of_le (by norm_num) (by linarith)
    have hXb : shrinkingPath lam Φ s t = b t := by
      rw [shrinkingPath, shrinkFactor, e₁, e₂, e₃, hΦ0]
      simp [centredLoop]
    rw [hXb] at ht hcs ⊢
    obtain ⟨w0, w1⟩ := hb.angle_mem t
    obtain ⟨u0, u1⟩ := hb.turn_mem t
    rw [Int.fract_eq_self.2 ⟨u0.le, u1⟩]
    have hcos : cos (2 * π * (b t).2) ≤ 0 := by nlinarith
    have hw : (b t).2 ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
      refine ⟨le_of_not_gt fun hlt => ?_, le_of_not_gt fun hgt => ?_⟩
      · linarith [cos_pos_of_mem_Ioo (x := 2 * π * (b t).2)
          ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩]
      · rw [← cos_sub_two_pi] at hcos
        linarith [cos_pos_of_mem_Ioo (x := 2 * π * (b t).2 - 2 * π)
          ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩]
    intro e
    have hm := chordShift_mem (shiftRadius r r' s * sin (2 * π * (b t).2))
    have hu : (b t).1 ∈ Icc (1 / 4 : ℝ) (3 / 4) :=
      ⟨by linarith [hm.1], by linarith [hm.2]⟩
    -- only the two ends of the push remain
    have hends : cos (2 * π * (b t).2) = 0 → shiftCentre r s = 0 := fun hz => by
      rw [hz, mul_zero, add_zero] at ht; exact ht
    rcases hw.1.eq_or_lt with hlo | hlo
    · rw [← hlo, show 2 * π * (1 / 4 : ℝ) = π / 2 by ring] at hends e
      have hz := hends cos_pi_div_two
      have hp0 : step 0 (1 / 5) s = 0 := by
        simpa [shiftCentre, e₅, (by linarith : r ≠ 0)] using hz
      have hρr : shiftRadius r r' s = r := by rw [shiftRadius, hp0, e₅]; ring
      rw [hρr, sin_pi_div_two, mul_one, chordShift_of_ge hr.le] at e
      exact hb.ne_moving t (Prod.ext (by linarith) hlo.symm)
    rcases hw.2.eq_or_lt with hhi | hhi
    · rw [hhi, show 2 * π * (3 / 4 : ℝ) = π / 2 + π by ring] at hends e
      have hz := hends (by rw [cos_add_pi, cos_pi_div_two, neg_zero])
      have hp0 : step 0 (1 / 5) s = 0 := by
        simpa [shiftCentre, e₅, (by linarith : r ≠ 0)] using hz
      have hρr : shiftRadius r r' s = r := by rw [shiftRadius, hp0, e₅]; ring
      rw [hρr, sin_add_pi, sin_pi_div_two, mul_neg, mul_one, chordShift_neg,
        chordShift_of_ge hr.le] at e
      exact hb.ne_fixed t (Prod.ext (by linarith) hhi)
    exact hb.off_square t ⟨hlo, hhi⟩ hu
  rcases le_or_gt s (4 / 5) with h' | h'
  · exfalso
    have e₀ : step 0 (1 / 5) s = 1 := step_of_ge (by norm_num) h.le
    have e₅ : step (4 / 5) 1 s = 0 := step_of_le (by norm_num) h'
    simp only [shiftCentre, shiftRadius, e₀, e₅] at ht
    nlinarith
  · exfalso
    have hc3 : step (3 / 5) (4 / 5) s = 1 := step_of_ge (by norm_num) h'.le
    have hw : |(shrinkingPath lam Φ s t).2| ≤ 1 / 40 := by
      simpa [shrinkingPath, hc3] using
        (abs_shrinkingPath_lt hb hΦ0 hΦ1 hbound hlam0 hlam1 hlamB s t).2.2 (by linarith)
    obtain ⟨w0, w1⟩ := abs_le.1 hw
    have : 0 < cos (2 * π * (shrinkingPath lam Φ s t).2) := cos_pos_of_mem_Ioo
      ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    nlinarith [mul_pos hρ0 this]

/-- Each curve on the way is an inner knot. -/
lemma isInnerKnot_shrinkingPath (hloop : ∀ s, PlaneCurves.IsLoop (Φ s)) {r r' : ℝ}
    (hr : 1 / 5 < r) (hr' : 0 < r') (hrr : r' ≤ r) (s : ℝ) :
    IsInnerKnot r
      (fun t => shiftedCoords (shiftCentre r s) (shiftRadius r r' s) (shrinkingPath lam Φ s t))
      fun t => unitLoop (shrinkingPath lam Φ s t).2 := by
  have hmem := abs_shrinkingPath_lt hb hΦ0 hΦ1 hbound hlam0 hlam1 hlamB s
  have hkpos := shrinkFactor_pos hlam0 hlam1 s
  have P := And.intro (step_nonneg 0 (1 / 5) s) (step_le_one 0 (1 / 5) s)
  have P' := And.intro (step_nonneg (4 / 5) 1 s) (step_le_one (4 / 5) 1 s)
  have hρ0 : 0 < shiftRadius r r' s := by
    simp only [shiftRadius]
    rcases P'.2.lt_or_eq with e | e
    · have : 0 < r * (1 - 3 / 5 * step 0 (1 / 5) s) * (1 - step (4 / 5) 1 s) :=
        mul_pos (mul_pos (by linarith) (by linarith [P.2])) (sub_pos.2 e)
      nlinarith [mul_nonneg hr'.le P'.1]
    · rw [e]; linarith
  have ha0 : 0 ≤ shiftCentre r s :=
    mul_nonneg (mul_nonneg (by linarith) P.1) (sub_nonneg.2 P'.2)
  have hsum : shiftCentre r s + shiftRadius r r' s ≤ r := by
    simp only [shiftCentre, shiftRadius]
    nlinarith [mul_le_mul_of_nonneg_right hrr P'.1]
  have h := (hloop (step (2 / 5) (3 / 5) s)).contDiff
  refine isInnerKnot_shiftedCoords ha0 hρ0 hsum
    ((contDiff_const.add (contDiff_const.mul (Complex.reCLM.contDiff.comp h))).prodMk
      (contDiff_const.add (contDiff_const.mul (Complex.imCLM.contDiff.comp h))))
    (fun t => by simp only [shrinkingPath, (hloop _).periodic t]) (fun t u e => ?_) (fun t e => ?_)
    (fun t u => ?_) (fun t u => ?_)
    fun t => shrinkingPath_off hb hΦ0 hΦ1 hbound hlam0 hlam1 hlamB hr s t hρ0 ha0
  · simp only [shrinkingPath, Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, hkpos.ne',
      or_false] at e
    exact (hloop _).inj t u (Complex.ext e.1 e.2)
  · have h' := (h.differentiable (by simp) t).hasDerivAt
    have hd : HasDerivAt (shrinkingPath lam Φ s) _ t :=
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h').const_mul (shrinkFactor lam s)
        |>.const_add _).prodMk
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h').const_mul (shrinkFactor lam s)
          |>.const_add _)
    rw [hd.deriv, Prod.mk_eq_zero, mul_eq_zero, mul_eq_zero] at e
    simp only [hkpos.ne', false_or] at e
    exact (hloop _).deriv_ne t (Complex.ext e.1 e.2)
  · obtain ⟨a₁, a₂⟩ := abs_lt.1 (hmem t).1
    obtain ⟨b₁, b₂⟩ := abs_lt.1 (hmem u).1
    simp only [shrinkingPath]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · obtain ⟨a₁, a₂⟩ := abs_lt.1 (hmem t).2.1
    obtain ⟨b₁, b₂⟩ := abs_lt.1 (hmem u).2.1
    simp only [shrinkingPath]
    exact abs_lt.2 ⟨by linarith, by linarith⟩

end

/-- The small loop run in either direction is a level loop. -/
lemma isLevelLoop_smallBase_turn {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsLevelLoop fun t => smallBase (-ε * t) := by
  have h := isLevelLoop_smallBase
  obtain ⟨i, j, hij⟩ := h.periodic
  have hdd : ∀ t, HasDerivAt (fun t => smallBase (-ε * t))
      (-ε • deriv smallBase (-ε * t)) t := fun t => by
    have hl : HasDerivAt (fun t : ℝ => -ε * t) (-ε) t := by
      simpa using (hasDerivAt_id t).const_mul (-ε)
    exact (h.smooth.differentiable (by simp) _).hasDerivAt.scomp t hl
  have hper : Periodic smallBase 1 := fun t => by
    simp [smallBase, mul_add, cos_add_two_pi, sin_add_two_pi]
  refine ⟨h.smooth.comp (contDiff_const.mul contDiff_id), ⟨0, 0, fun t => ?_⟩,
    fun s t e => ?_, fun t e => ?_, fun t => h.free _⟩
  · rcases hε with rfl | rfl
    · simp only [neg_mul, one_mul, neg_add, hper.sub_eq, ← sub_eq_add_neg]
      simp
    · simp [hper t]
  · obtain ⟨m, hm⟩ := h.injective _ _ e
    rcases hε with rfl | rfl
    · exact ⟨-m, by push_cast; linarith⟩
    · exact ⟨m, by linarith⟩
  · rw [(hdd t).deriv, smul_eq_zero] at e
    refine e.elim (fun e => ?_) (h.moving _)
    rcases hε with rfl | rfl <;> simp at e

variable {n : ℤ} {θ : ℝ} {L ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
  {R : Type*} [CommRing R]

/-- Beside every link further out a loop of a cell that stays out of the central square is a
trivial circle up to a power of `-A³`. -/
theorem mk_union_cellLoop_isFramingMultiple (hθ : θ ∈ Icc (4 / 25 : ℝ) (18 / 100))
    (hb : IsCellLoop b)
    (hL : ∀ p ∈ L.image, knotRadius θ ^ 2 < (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2)
    (hν : IsStraightBand n ν (levelCurve θ b)) (hd : Disjoint L.image ν.image) (A : Rˣ) :
    Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
      (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν hd))
      ((-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) •
        SkeinModule.mk (modelKnot n).complementOrientation R A L) := by
  set θ' := θ - 1 / 200 with hθ'
  have hθ₁ : θ' ∈ Icc (31 / 200 : ℝ) (18 / 100) :=
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  set r := knotRadius θ with hr
  set r' := knotRadius θ' with hr'
  obtain ⟨hr1, hr2⟩ := innerRadius_mem (θ := θ) ⟨by linarith [hθ.1], hθ.2⟩
  obtain ⟨hr'1, -⟩ := innerRadius_mem hθ₁
  have hrr : r' ≤ r := knotRadius_le_of_le (by linarith [hθ₁.1]) (by linarith) (by linarith [hθ.2])
  -- the loop in the plane, deformed to a circle
  obtain ⟨ε, hε, Φ, hΦ, hloop, hΦ0, hΦ1⟩ := hb.exists_deformation
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      hΦ.continuous.continuousOn
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ‖Φ s t‖ ≤ B := fun s hs t => by
    rw [← (hloop s).periodic.sub_int_mul_eq ⌊t⌋, mul_one]
    exact hB (_, _) ⟨hs, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hbound 0 ⟨le_rfl, zero_le_one⟩ 0)
  set lam := 1 / (40 * (B + 1)) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 / 40 := by
    rw [hlam]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hlamB : lam * B ≤ 1 / 40 := by
    rw [hlam, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have hknot := isInnerKnot_shrinkingPath hb hΦ0 hΦ1 hbound hlam0 hlam1 hlamB hloop hr1
    (by linarith : 0 < r') hrr
  set b₁ : ℝ → ℝ × ℝ := fun t => smallBase (-ε * t) with hb₁
  have hsb : IsLevelLoop b₁ := isLevelLoop_smallBase_turn hε
  obtain ⟨hk₁, ha₁⟩ := isStraightKnot_levelCurve (θ := θ') hsb
    ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
  obtain ⟨μ, hμ⟩ := exists_isStraightBand (n := n) hk₁ ha₁
  obtain ⟨hk₂, ha₂⟩ := isStraightKnot_levelCurve (θ := θ') isLevelLoop_smallBase
    ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
  obtain ⟨μ', hμ'⟩ := exists_isStraightBand (n := n) hk₂ ha₂
  have hmiss : ∀ x : ℝ → ℝ × ℝ, ∀ t, ∀ p ∈ L.image,
      toSphereThree (straightPoint n (levelCurve θ' x t)) ≠ p.1 := fun x t p hp =>
    straightPoint_ne_of_lt (by linarith [hθ.2] : θ ≤ 22 / 100)
      ⟨show 0 ≤ θ' by linarith [hθ₁.1], show θ' ≤ θ by linarith⟩ (hL p hp)
  have hdμ : Disjoint L.image μ.image := Knot.IsSpaceBand.disjoint hμ (hmiss b₁)
  have hdμ' : Disjoint L.image μ'.image := Knot.IsSpaceBand.disjoint hμ' (hmiss smallBase)
  have hXc : ContDiff ℝ ∞ fun x : ℝ × ℝ => shrinkingPath lam Φ x.1 x.2 := by
    have hq : ContDiff ℝ ∞ fun x : ℝ × ℝ => Φ (step (2 / 5) (3 / 5) x.1) x.2 :=
      hΦ.comp (((contDiff_step _ _).comp contDiff_fst).prodMk contDiff_snd)
    have hk' : ContDiff ℝ ∞ (shrinkFactor lam) :=
      ((contDiff_const.sub (contDiff_step _ _)).add ((contDiff_step _ _).mul contDiff_const)).add
        ((contDiff_step _ _).mul contDiff_const)
    exact (contDiff_const.add ((hk'.comp contDiff_fst).mul
      (Complex.reCLM.contDiff.comp hq))).prodMk
        ((contDiff_const.mul (contDiff_const.sub ((contDiff_step _ _).comp contDiff_fst))).add
          ((hk'.comp contDiff_fst).mul (Complex.imCLM.contDiff.comp hq)))
  have hcirc : ContDiff ℝ ∞ (shiftCentre r) ∧ ContDiff ℝ ∞ (shiftRadius r r') :=
    ⟨(contDiff_const.mul (contDiff_step _ _)).mul (contDiff_const.sub (contDiff_step _ _)),
      ((contDiff_const.mul (contDiff_const.sub (contDiff_const.mul (contDiff_step _ _)))).mul
        (contDiff_const.sub (contDiff_step _ _))).add (contDiff_const.mul (contDiff_step _ _))⟩
  have hsweep := mk_union_innerSweep_isFramingMultiple hr2 (θ₀ := θ) (θ₁ := θ') (b₀ := b)
    (b₁ := b₁) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
    (fun x => shiftedCoords (shiftCentre r x.1) (shiftRadius r r' x.1)
      (shrinkingPath lam Φ x.1 x.2))
    (hXc.fst.prodMk ((Complex.ofRealCLM.contDiff.comp (hcirc.1.comp contDiff_fst)).add
      ((Complex.ofRealCLM.contDiff.comp (hcirc.2.comp contDiff_fst)).mul
        (contDiff_unitLoop.comp hXc.snd))))
    (fun x => unitLoop (shrinkingPath lam Φ x.1 x.2).2) (contDiff_unitLoop.comp hXc.snd)
    (fun s _ => hknot s)
    (fun t => ?_) (fun t => ?_) hL hν hμ hd hdμ A
  · refine hsweep.trans ((Skein.IsFramingMultiple.of_eq (SkeinModule.mk_eq_mk_of_isIsotopic
      (hμ.isIsotopic_union_of_range_eq hμ' ?_ hdμ hdμ'))).trans
      (mk_union_smallBase_isFramingMultiple hθ₁ (fun p hp => ?_) hμ' hdμ' A))
    · refine Surjective.range_comp (f := fun t : ℝ => -ε * t) (fun y => ⟨-ε * y, ?_⟩)
        (levelCurve θ' smallBase)
      rcases hε with rfl | rfl <;> ring
    · refine lt_of_le_of_lt (pow_le_pow_left₀ ?_ ?_ 2) (hL p hp)
      · exact mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi
          (by nlinarith [pi_pos, hθ.1]) (by nlinarith [pi_pos, hθ.2]))
      · exact knotRadius_le_of_le (by linarith [hθ.1]) (by linarith) (by linarith [hθ.2])
  · simp only [shrinkingPath, shrinkFactor, shiftCentre, shiftRadius]
    simp only [step_of_le (show (0 : ℝ) < 1 / 5 by norm_num) le_rfl,
      step_of_le (show (1 / 5 : ℝ) < 2 / 5 by norm_num) (show (0 : ℝ) ≤ 1 / 5 by norm_num),
      step_of_le (show (2 / 5 : ℝ) < 3 / 5 by norm_num) (show (0 : ℝ) ≤ 2 / 5 by norm_num),
      step_of_le (show (3 / 5 : ℝ) < 4 / 5 by norm_num) (show (0 : ℝ) ≤ 3 / 5 by norm_num),
      step_of_le (show (4 / 5 : ℝ) < 1 by norm_num) (show (0 : ℝ) ≤ 4 / 5 by norm_num), hΦ0]
    simp [shiftedCoords, innerCoords, centredLoop, hr]
  · simp only [shrinkingPath, shrinkFactor, shiftCentre, shiftRadius]
    simp only [step_of_ge (show (0 : ℝ) < 1 / 5 by norm_num) (show (1 / 5 : ℝ) ≤ 1 by norm_num),
      step_of_ge (show (1 / 5 : ℝ) < 2 / 5 by norm_num) (show (2 / 5 : ℝ) ≤ 1 by norm_num),
      step_of_ge (show (2 / 5 : ℝ) < 3 / 5 by norm_num) (show (3 / 5 : ℝ) ≤ 1 by norm_num),
      step_of_ge (show (3 / 5 : ℝ) < 4 / 5 by norm_num) (show (4 / 5 : ℝ) ≤ 1 by norm_num),
      step_of_ge (show (4 / 5 : ℝ) < 1 by norm_num) le_rfl, hΦ1]
    rcases hε with rfl | rfl <;>
      simp [shiftedCoords, innerCoords, hb₁, smallBase, circleMap, hr', Complex.exp_re,
        Complex.exp_im, mul_comm, mul_left_comm]

end Canon.PretzelTwoThree

end
