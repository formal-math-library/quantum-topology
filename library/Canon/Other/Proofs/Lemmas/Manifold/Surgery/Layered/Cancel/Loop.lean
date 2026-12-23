import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Cancel.Annulus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Meridian

/-!
# The loop round the crossing of the annulus

A loop in the annulus runs along both edges except near time zero, where it crosses over twice.
Shrinking it to a small circle round the crossing with the core keeps it simple and off the
crossing. The framing that follows the turning push-off on one edge and turns the other way on
the other edge deforms along it to the constant one.

## Main definitions

* `LayerCancel.loop p u`: the family of loops, round the point `p`;
* `LayerCancel.loopField`: the framing along the first loop, at the stages of its deformation.
-/

noncomputable section

open Set Function Complex
open scoped ContDiff

namespace Canon.LayerCancel

open LayerCrossing (turnFactor phase)
open Real (smoothTransition)

/-- The odd function that is `-1 / 2` up to `-1` and `1 / 2` from `1` on. -/
def clamp (x : ℝ) : ℝ := (smoothTransition ((x + 1) / 2) - smoothTransition ((1 - x) / 2)) / 2

theorem contDiff_clamp : ContDiff ℝ ∞ clamp :=
  ((Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)).sub
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const 2))).div_const 2

theorem clamp_neg (x : ℝ) : clamp (-x) = -clamp x := by
  simp only [clamp, show (-x + 1) / 2 = (1 - x) / 2 by ring,
    show (1 - -x) / 2 = (x + 1) / 2 by ring]
  ring

theorem clamp_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp x = 1 / 2 := by
  rw [clamp, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem clamp_of_le_neg_one {x : ℝ} (h : x ≤ -1) : clamp x = -(1 / 2) := by
  rw [← neg_neg x, clamp_neg, clamp_of_one_le (by linarith)]

theorem abs_clamp_le (x : ℝ) : |clamp x| ≤ 1 / 2 := by
  have h := fun y => Real.smoothTransition.nonneg y
  have h' := fun y => Real.smoothTransition.le_one y
  rw [clamp, abs_le]
  constructor <;>
    linarith [h ((x + 1) / 2), h ((1 - x) / 2), h' ((x + 1) / 2), h' ((1 - x) / 2)]

theorem clamp_pos {x : ℝ} (h : 0 < x) : 0 < clamp x := by
  rcases le_or_gt 1 x with h1 | h1
  · rw [clamp_of_one_le h1]; norm_num
  · have := smoothTransition_strictMonoOn (a := (1 - x) / 2) ⟨by linarith, by linarith⟩
      (b := (x + 1) / 2) ⟨by linarith, by linarith⟩ (by linarith)
    rw [clamp]
    linarith

theorem clamp_mul_nonneg (x : ℝ) : 0 ≤ clamp x * x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have := clamp_pos (neg_pos.2 h)
    rw [clamp_neg] at this
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) h.le
  · simp
  · exact mul_nonneg (clamp_pos h).le h.le

/-- The slope of the clamp. -/
def clampSlope (x : ℝ) : ℝ :=
  (deriv smoothTransition ((x + 1) / 2) + deriv smoothTransition ((1 - x) / 2)) / 4

theorem hasDerivAt_clamp (x : ℝ) : HasDerivAt clamp (clampSlope x) x := by
  have hS : ∀ y, HasDerivAt smoothTransition (deriv smoothTransition y) y := fun y =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) y).hasDerivAt
  refine ((((hS _).comp x (((hasDerivAt_id' x).add_const 1).div_const 2)).sub
    ((hS _).comp x (((hasDerivAt_id' x).const_sub 1).div_const 2))).div_const 2).congr_deriv ?_
  simp only [clampSlope]
  ring

theorem clampSlope_zero : 0 < clampSlope 0 := by
  norm_num [clampSlope, smoothTransition_hasDerivAt_half.deriv]

theorem clampSlope_of_one_le {x : ℝ} (h : 1 ≤ |x|) : clampSlope x = 0 := by
  rcases le_abs.1 h with h | h
  · rw [clampSlope, deriv_smoothTransition_eq_zero (.inr (by linarith)),
      deriv_smoothTransition_eq_zero (.inl (by linarith))]
    simp
  · rw [clampSlope, deriv_smoothTransition_eq_zero (.inl (by linarith)),
      deriv_smoothTransition_eq_zero (.inr (by linarith))]
    simp

/-- The width of a loop of the family. -/
def loopWidth (u : ℝ) : ℝ := (1 - u) * (9 / 20) + u / 20

/-- The height of a loop of the family. -/
def loopHeight (u x : ℝ) : ℝ := (1 - u) * clamp (2 * x) + u * (x / 20)

/-- The loops, from the one along both edges to a small circle round `p`. -/
def loop (p : ℝ × ℝ) (u τ : ℝ) : ℝ × ℝ :=
  ((1 - u) * (1 / 2) + u * p.1 - loopWidth u * Real.cos (2 * Real.pi * τ),
    (1 - u) * (1 / 2) + u * p.2 - loopHeight u (Real.sin (2 * Real.pi * τ)))

/-- The slope of the height. -/
def heightSlope (u x : ℝ) : ℝ := (1 - u) * (2 * clampSlope (2 * x)) + u * (1 / 20)

/-- The velocity of a loop, up to the factor `2π`. -/
def loopVelocity (u τ : ℝ) : ℝ × ℝ :=
  (loopWidth u * Real.sin (2 * Real.pi * τ),
    -(heightSlope u (Real.sin (2 * Real.pi * τ)) * Real.cos (2 * Real.pi * τ)))

variable {p : ℝ × ℝ}

theorem contDiff_loop (p : ℝ × ℝ) : ContDiff ℝ ∞ (uncurry (loop p)) := by
  have hτ : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * Real.pi * q.2 := contDiff_const.mul contDiff_snd
  exact ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
      (contDiff_fst.mul contDiff_const)).sub
        ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
          (contDiff_fst.div_const 20)).mul
          hτ.cos)).prodMk
    ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
      (contDiff_fst.mul contDiff_const)).sub
        (((contDiff_const.sub contDiff_fst).mul
          (contDiff_clamp.comp (contDiff_const.mul hτ.sin))).add
          (contDiff_fst.mul (hτ.sin.div_const 20))))

theorem periodic_loop (p : ℝ × ℝ) (u : ℝ) : Periodic (loop p u) 1 := fun τ => by
  simp only [loop, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem hasDerivAt_loop (p : ℝ × ℝ) (u τ : ℝ) :
    HasDerivAt (loop p u) ((2 * Real.pi) • loopVelocity u τ) τ := by
  have hτ : HasDerivAt (fun x => 2 * Real.pi * x) (2 * Real.pi) τ := by
    simpa using (hasDerivAt_id τ).const_mul (2 * Real.pi)
  have hB : HasDerivAt (fun x => loopHeight u (Real.sin (2 * Real.pi * x)))
      (heightSlope u (Real.sin (2 * Real.pi * τ)) *
        (Real.cos (2 * Real.pi * τ) * (2 * Real.pi))) τ := by
    have hs := hτ.sin
    refine ((((hasDerivAt_clamp _).comp τ (hs.const_mul 2)).const_mul (1 - u)).add
      ((hs.div_const 20).const_mul u)).congr_deriv ?_
    simp only [heightSlope]
    ring
  refine (((hτ.cos.const_mul (loopWidth u)).const_sub _).prodMk (hB.const_sub _)).congr_deriv ?_
  simp only [loopVelocity, Prod.smul_mk, smul_eq_mul]
  exact Prod.ext (by ring) (by ring)

section

variable {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)

include hu

theorem loopWidth_pos : 0 < loopWidth u := by
  simp only [loopWidth]
  linarith [hu.1, hu.2]

theorem loopVelocity_ne_zero (τ : ℝ) : loopVelocity u τ ≠ 0 := fun h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [loopVelocity, Prod.fst_zero, Prod.snd_zero, neg_eq_zero, mul_eq_zero,
    (loopWidth_pos hu).ne', false_or] at h1 h2
  rw [h1] at h2
  have hB : 0 < heightSlope u 0 := by
    rw [heightSlope, mul_zero]
    rcases hu.1.eq_or_lt with rfl | h0
    · linarith [clampSlope_zero]
    · nlinarith [clampSlope_zero, hu.2]
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * τ)
  rw [h1, h2.resolve_left hB.ne'] at this
  norm_num at this

theorem loopHeight_pos {x : ℝ} (h : 0 < x) : 0 < loopHeight u x := by
  rcases hu.1.eq_or_lt with rfl | h0
  · simpa [loopHeight] using clamp_pos (show 0 < 2 * x by positivity)
  · have := clamp_pos (show 0 < 2 * x by positivity)
    have h20 : 0 < u * (x / 20) := by positivity
    simp only [loopHeight]
    nlinarith [hu.2]

theorem loop_eq_imp (s t : ℝ) (h : loop p u s = loop p u t) : ∃ k : ℤ, t = s + k := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [loop, sub_right_inj] at h1 h2
  have hc := mul_left_cancel₀ (loopWidth_pos hu).ne' h1
  have hs : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) := by
    have e1 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    have e2 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    rw [← hc] at e2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show Real.sin (2 * Real.pi * s) ^ 2 =
      Real.sin (2 * Real.pi * t) ^ 2 by linarith) with e | e
    · exact e
    · have hodd : ∀ x, loopHeight u (-x) = -loopHeight u x := fun x => by
        simp only [loopHeight, mul_neg, clamp_neg, neg_div]
        ring
      rw [e, hodd] at h2
      rcases lt_trichotomy (Real.sin (2 * Real.pi * t)) 0 with h | h | h
      · have := loopHeight_pos hu (neg_pos.2 h)
        rw [hodd] at this
        linarith
      · rw [e, h, neg_zero]
      · linarith [loopHeight_pos hu h]
  refine rimPoint_eq_imp ?_
  simp only [rimPoint_eq]
  exact Complex.ext (by rw [exp_ofReal_mul_I_re, exp_ofReal_mul_I_re]; exact hc)
    (by rw [exp_ofReal_mul_I_im, exp_ofReal_mul_I_im]; exact hs)

/-- The loops stay in the annulus over the period from zero to one. -/
theorem loop_mem (hp : p ∈ Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (3 / 10 : ℝ) (7 / 10)) (τ : ℝ) :
    loop p u τ ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hp
  have hA := loopWidth_pos hu
  have hc1 := mul_le_mul_of_nonneg_left (Real.cos_le_one (2 * Real.pi * τ)) hA.le
  have hc2 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2 * Real.pi * τ)) hA.le
  have hB : |loopHeight u (Real.sin (2 * Real.pi * τ))| ≤ (1 - u) / 2 + u / 20 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2), abs_of_nonneg hu.1, abs_div]
    have h20 : |Real.sin (2 * Real.pi * τ)| / |(20 : ℝ)| ≤ 1 / 20 := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 20)]
      gcongr
      exact Real.abs_sin_le_one _
    nlinarith [mul_le_mul_of_nonneg_left (abs_clamp_le (2 * Real.sin (2 * Real.pi * τ)))
      (sub_nonneg.2 hu.2), mul_le_mul_of_nonneg_left h20 hu.1]
  obtain ⟨hB1, hB2⟩ := abs_le.1 hB
  have hu0 := hu.1
  have hu1 := hu.2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [loop, loopWidth] at hc1 hc2 ⊢
  · nlinarith [mul_le_mul_of_nonneg_left a1.le hu0]
  · nlinarith [mul_le_mul_of_nonneg_left a2.le hu0]
  · nlinarith [mul_le_mul_of_nonneg_left b1 hu0]
  · nlinarith [mul_le_mul_of_nonneg_left b2 hu0]

/-- The loops avoid the point they close in on. -/
theorem loop_ne (hp : p ∈ Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (3 / 10 : ℝ) (7 / 10)) (τ : ℝ) :
    loop p u τ ≠ p := fun h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hp
  simp only [loop, loopWidth, loopHeight] at h1 h2
  set C := Real.cos (2 * Real.pi * τ)
  set S := Real.sin (2 * Real.pi * τ)
  set X := (p.1 - 1 / 2) * C + (p.2 - 1 / 2) * S
  have hCS : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hsum : (1 - u) * (X + 9 / 20 * C ^ 2 + clamp (2 * S) * S) + u / 20 = 0 := by
    simp only [X]
    linear_combination (-C) * h1 + (-S) * h2 - (u / 20) * hCS
  have hX : X ^ 2 ≤ (p.1 - 1 / 2) ^ 2 + (p.2 - 1 / 2) ^ 2 := by
    simp only [X]
    nlinarith [sq_nonneg ((p.1 - 1 / 2) * S - (p.2 - 1 / 2) * C)]
  have hX' : -(321 / 1000) ≤ X := by nlinarith
  have hQ : 3375 / 10000 ≤ 9 / 20 * C ^ 2 + clamp (2 * S) * S := by
    rcases le_or_gt (1 / 2) |S| with hS | hS
    · have : clamp (2 * S) * S = |S| / 2 := by
        rcases le_abs.1 hS with h | h
        · rw [clamp_of_one_le (by linarith), abs_of_nonneg (by linarith)]; ring
        · rw [clamp_of_le_neg_one (by linarith), abs_of_nonpos (by linarith)]; ring
      nlinarith [sq_abs S, abs_nonneg S, sq_nonneg C]
    · nlinarith [clamp_mul_nonneg (2 * S), sq_abs S, abs_nonneg S]
  rcases hu.1.eq_or_lt with rfl | h0
  · linarith
  · nlinarith [hu.2]

end

/-- On the first loop the share is zero or one away from time zero. -/
theorem loop_zero_snd {τ : ℝ} (h : |(loop p 0 τ).1 - 1 / 2| ≤ 3 / 10) :
    (loop p 0 τ).2 = 0 ∧ 1 / 2 ≤ Real.sin (2 * Real.pi * τ) ∨
      (loop p 0 τ).2 = 1 ∧ Real.sin (2 * Real.pi * τ) ≤ -(1 / 2) := by
  simp only [loop, loopWidth, loopHeight] at h ⊢
  norm_num at h ⊢
  have hc : |Real.cos (2 * Real.pi * τ)| ≤ 2 / 3 := by linarith
  have hs : 1 / 2 ≤ |Real.sin (2 * Real.pi * τ)| := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * τ), sq_abs (Real.sin (2 * Real.pi * τ)),
      sq_abs (Real.cos (2 * Real.pi * τ)), abs_nonneg (Real.sin (2 * Real.pi * τ)),
      abs_nonneg (Real.cos (2 * Real.pi * τ))]
  rcases le_abs.1 hs with hs | hs
  · exact .inl ⟨by rw [clamp_of_one_le (by linarith)]; norm_num, hs⟩
  · exact .inr ⟨by rw [clamp_of_le_neg_one (by linarith)]; norm_num, by linarith⟩

/-- The first loop runs along both edges away from time zero. -/
theorem exists_loop_zero {t : ℝ} (h : |t - 1 / 2| ≤ 3 / 10) (l : ℝ) (hl : l = 0 ∨ l = 1) :
    ∃ τ, loop p 0 τ = (t, l) := by
  set C := (1 / 2 - t) / (9 / 20) with hCd
  have hC : |C| ≤ 2 / 3 := by
    rw [hCd, abs_div, abs_sub_comm, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 20),
      div_le_iff₀ (by norm_num)]
    linarith
  obtain ⟨hC1, hC2⟩ := abs_le.1 hC
  have hS : 1 / 2 ≤ Real.sin (Real.arccos C) := by
    rw [Real.sin_arccos, Real.le_sqrt' (by norm_num)]
    nlinarith
  have hcos := Real.cos_arccos (x := C) (by linarith) (by linarith)
  rcases hl with rfl | rfl
  · refine ⟨Real.arccos C / (2 * Real.pi), ?_⟩
    simp only [loop, loopWidth, loopHeight,
      mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero), hcos,
      clamp_of_one_le (show 1 ≤ 2 * Real.sin (Real.arccos C) by linarith)]
    exact Prod.ext (by rw [hCd]; ring) (by ring)
  · refine ⟨-Real.arccos C / (2 * Real.pi), ?_⟩
    simp only [loop, loopWidth, loopHeight,
      mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero), Real.cos_neg, Real.sin_neg,
      hcos, clamp_of_le_neg_one (show 2 * -Real.sin (Real.arccos C) ≤ -1 by linarith)]
    exact Prod.ext (by rw [hCd]; ring) (by ring)

/-- The framing along the first loop in the coordinates across the core, at stage `v` of the
deformation to the constant one. -/
def loopField (p : ℝ × ℝ) (v τ : ℝ) : ℝ × ℂ :=
  let r := (‖(⟨(loopVelocity 0 τ).1, (loopVelocity 0 τ).2⟩ : ℂ)‖)⁻¹ *
    Real.sin (2 * Real.pi * ((1 - v) * phase (loop p 0 τ).1))
  (-((loopVelocity 0 τ).2 * r),
    ⟨Real.cos (2 * Real.pi * ((1 - v) * phase (loop p 0 τ).1)), -((loopVelocity 0 τ).1 * r)⟩)

theorem norm_loopVelocity_ne_zero (τ : ℝ) :
    ‖(⟨(loopVelocity 0 τ).1, (loopVelocity 0 τ).2⟩ : ℂ)‖ ≠ 0 := fun h => by
  obtain ⟨h1, h2⟩ := Complex.ext_iff.1 (norm_eq_zero.1 h)
  exact loopVelocity_ne_zero (left_mem_Icc.2 zero_le_one) τ (Prod.ext h1 h2)

theorem periodic_loopField (p : ℝ × ℝ) (v : ℝ) : Periodic (loopField p v) 1 := fun τ => by
  have h : loopVelocity 0 (τ + 1) = loopVelocity 0 τ := by
    simp only [loopVelocity, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  simp only [loopField, h, periodic_loop p 0 τ]

theorem contDiff_loopField (p : ℝ × ℝ) : ContDiff ℝ ∞ (uncurry (loopField p)) := by
  have hτ : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * Real.pi * q.2 := contDiff_const.mul contDiff_snd
  have hclamp : ContDiff ℝ ∞ clampSlope :=
    (((contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2.comp
      ((contDiff_id.add contDiff_const).div_const 2)).add
        ((contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2.comp
          ((contDiff_const.sub contDiff_id).div_const 2))).div_const 4
  have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ => (loopVelocity 0 q.2).2 :=
    (((contDiff_const.mul (contDiff_const.mul (hclamp.comp (contDiff_const.mul hτ.sin)))).add
      contDiff_const).mul hτ.cos).neg
  have ha : ContDiff ℝ ∞ fun q : ℝ × ℝ => (loopVelocity 0 q.2).1 := contDiff_const.mul hτ.sin
  have hC : ∀ {a b : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      ContDiff ℝ ∞ fun q => (⟨a q, b q⟩ : ℂ) := fun ha hb =>
    Complex.equivRealProdCLM.symm.contDiff.comp (ha.prodMk hb)
  have hph : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      2 * Real.pi * ((1 - q.1) * phase (loop p 0 q.2).1) :=
    contDiff_const.mul ((contDiff_const.sub contDiff_fst).mul (LayerCrossing.contDiff_phase.comp
      (contDiff_fst.comp ((contDiff_loop p).comp (contDiff_const.prodMk contDiff_snd)))))
  have hr := (((hC ha hb).norm ℝ fun q h => norm_loopVelocity_ne_zero q.2
    (by rw [h, norm_zero])).inv fun q => norm_loopVelocity_ne_zero q.2).mul hph.sin
  exact (hb.mul hr).neg.prodMk (hC hph.cos (ha.mul hr).neg)

/-- The deformed framing ends at the constant one. -/
theorem loopField_one (p : ℝ × ℝ) (τ : ℝ) : loopField p 1 τ = (0, 1) := by
  simp [loopField, Complex.ext_iff]

/-- Where the first loop crosses over its framing is one, and turns against or with the push-off
on the edges. -/
theorem loopField_zero (hp : p ∈ Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (3 / 10 : ℝ) (7 / 10)) (τ : ℝ) :
    ((loop p 0 τ).1 ∉ Ioo (1 / 4 : ℝ) (3 / 4) → loopField p 0 τ = (0, 1)) ∧
      ((loop p 0 τ).2 = 0 → loopField p 0 τ = (0, starRingEnd ℂ (turnFactor (loop p 0 τ).1))) ∧
      ((loop p 0 τ).2 = 1 → loopField p 0 τ = (0, turnFactor (loop p 0 τ).1)) := by
  obtain ⟨hmem, -⟩ := loop_mem (left_mem_Icc.2 zero_le_one) hp τ
  set t := (loop p 0 τ).1 with ht
  have hin : t ∉ Ioo (1 / 4 : ℝ) (3 / 4) → loopField p 0 τ = (0, 1) ∧ turnFactor t = 1 := by
    intro hn
    have hph : phase t = 0 ∨ phase t = 1 := by
      rw [phase_eq_smoothTransition ⟨hmem.1.le, hmem.2.le⟩]
      rcases not_and_or.1 hn with hn | hn <;> rw [not_lt] at hn
      · exact .inl (Real.smoothTransition.zero_of_nonpos (by linarith))
      · exact .inr (Real.smoothTransition.one_of_one_le (by linarith))
    refine ⟨?_, (turnFactor_eq_one_of_notMem ⟨hmem.1.le, hmem.2.le⟩ hn).1⟩
    rcases hph with e | e <;> simp [loopField, ← ht, e, Complex.ext_iff]
  have hedge : |t - 1 / 2| ≤ 3 / 10 →
      loopField p 0 τ = (0, ⟨Real.cos (2 * Real.pi * phase t),
        -((if 0 ≤ Real.sin (2 * Real.pi * τ) then (1 : ℝ) else -1) *
          Real.sin (2 * Real.pi * phase t))⟩) := by
    intro h
    have hS : 1 / 2 ≤ |Real.sin (2 * Real.pi * τ)| := by
      rcases loop_zero_snd h with ⟨-, hs⟩ | ⟨-, hs⟩
      · rwa [abs_of_nonneg (by linarith)]
      · rw [abs_of_nonpos (by linarith)]; linarith
    have hb : (loopVelocity 0 τ).2 = 0 := by
      simp [loopVelocity, heightSlope,
        clampSlope_of_one_le (show 1 ≤ |2 * Real.sin (2 * Real.pi * τ)|
        by rw [abs_mul, abs_two]; linarith)]
    have hn : ‖(⟨(loopVelocity 0 τ).1, 0⟩ : ℂ)‖ = 9 / 20 * |Real.sin (2 * Real.pi * τ)| := by
      rw [show (⟨(loopVelocity 0 τ).1, 0⟩ : ℂ) = ((loopVelocity 0 τ).1 : ℂ) from rfl,
        Complex.norm_real, Real.norm_eq_abs]
      simp only [loopVelocity, loopWidth]
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      norm_num
    simp only [loopField, hb, ← ht, hn, sub_zero, one_mul, zero_mul, neg_zero]
    refine Prod.ext rfl (Complex.ext rfl ?_)
    simp only [loopVelocity, loopWidth]
    split_ifs with hs
    · rw [abs_of_nonneg hs] at hS ⊢
      have hne : Real.sin (2 * Real.pi * τ) ≠ 0 := by linarith
      field_simp
      ring
    · have hne : Real.sin (2 * Real.pi * τ) ≠ 0 := (not_le.1 hs).ne
      rw [abs_of_neg (not_le.1 hs)] at hS ⊢
      field_simp
      ring
  have hre : (turnFactor t).re = Real.cos (2 * Real.pi * phase t) ∧
      (turnFactor t).im = Real.sin (2 * Real.pi * phase t) :=
    ⟨exp_ofReal_mul_I_re _, exp_ofReal_mul_I_im _⟩
  have hout : 3 / 10 < |t - 1 / 2| → t ∉ Ioo (1 / 4 : ℝ) (3 / 4) := fun h ht => by
    rw [lt_abs] at h
    rcases h with h | h <;> linarith [ht.1, ht.2]
  refine ⟨fun h => (hin h).1, fun hl => ?_, fun hl => ?_⟩
  all_goals
    rcases lt_or_ge (3 / 10) |t - 1 / 2| with h | h
    · obtain ⟨h1, h2⟩ := hin (hout h)
      simp [h1, h2]
    rw [hedge h]
    rcases loop_zero_snd h with ⟨e, hs⟩ | ⟨e, hs⟩
  · rw [if_pos (by linarith)]
    exact Prod.ext rfl (Complex.ext (by simp [hre]) (by simp [hre]))
  · rw [hl] at e; norm_num at e
  · rw [hl] at e; norm_num at e
  · rw [if_neg (by linarith)]
    exact Prod.ext rfl (Complex.ext (by simp [hre]) (by simp [hre]))

/-- The deformed framing is never tangent to the first loop in the annulus. -/
theorem loopField_ne_smul (hp : p ∈ Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (3 / 10 : ℝ) (7 / 10))
    (v τ r : ℝ) : loopField p v τ ≠ r • deriv (fun x => annulus (loop p 0 x)) τ := by
  obtain ⟨hmem, -⟩ := loop_mem (left_mem_Icc.2 zero_le_one) hp τ
  have hd := hasDerivAt_annulus (a := 2 * Real.pi * (loopVelocity 0 τ).1)
    (b := 2 * Real.pi * (loopVelocity 0 τ).2) (hasDerivAt_loop p 0 τ)
  rw [hd.deriv]
  intro h
  simp only [loopField] at h
  set t := (loop p 0 τ).1 with ht
  set φ := 2 * Real.pi * ((1 - v) * phase t) with hφ
  set a := (loopVelocity 0 τ).1
  set b := (loopVelocity 0 τ).2
  set n := (‖(⟨a, b⟩ : ℂ)‖)⁻¹ with hn
  have hn0 : n ≠ 0 := inv_ne_zero (norm_loopVelocity_ne_zero τ)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨h2, h3⟩ := Complex.ext_iff.1 h2
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_smul, mul_re, mul_im,
    ofReal_re, ofReal_im, add_re, add_im, sub_re, sub_im, I_re, I_im, far, zero_mul, one_mul,
    sub_zero, zero_sub, add_zero, zero_add] at h1 h2 h3
  have hsc := Real.sin_sq_add_cos_sq φ
  rcases eq_or_ne b 0 with hb | hb
  · have ha : a ≠ 0 := fun ha => loopVelocity_ne_zero (left_mem_Icc.2 zero_le_one) τ
      (Prod.ext ha hb)
    have hr : r = 0 := by
      rw [hb] at h1
      simpa [ha, Real.pi_ne_zero] using h1.symm
    rw [hr] at h2 h3
    simp [ha, hn0] at h2 h3
    rw [h2, h3] at hsc
    norm_num at hsc
  · have hout : t ∉ Ioo (1 / 4 : ℝ) (3 / 4) := by
      intro hin
      refine hb ?_
      rcases loop_zero_snd (p := p) (τ := τ)
        (abs_le.2 ⟨by linarith [hin.1], by linarith [hin.2]⟩) with ⟨-, hs⟩ | ⟨-, hs⟩ <;>
      simp [b, loopVelocity, heightSlope, clampSlope_of_one_le
        (show 1 ≤ |2 * Real.sin (2 * Real.pi * τ)| by rw [le_abs]; first
          | (left; linarith) | (right; linarith))]
    obtain ⟨hg, hg'⟩ := turnFactor_eq_one_of_notMem ⟨hmem.1.le, hmem.2.le⟩ hout
    simp [hg, hg'] at h2 h3
    have hsin : Real.sin φ ≠ 0 := fun e => by
      rw [e, h2] at hsc
      norm_num at hsc
    have hq : (n * Real.sin φ) * (a ^ 2 + 2 * b ^ 2) = 0 := by
      linear_combination (-2 * b) * h1 + a * h3
    have : 0 < a ^ 2 + 2 * b ^ 2 := by positivity
    simp [hn0, hsin, this.ne'] at hq

end Canon.LayerCancel
