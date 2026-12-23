import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Saddle
import Mathlib.Algebra.Order.Star.Real

/-!
# Angles and amplitude at the saddle

The logarithmic derivative of the critical value in the length of the edge `0` is `i θ`, with `θ`
the exterior dihedral angle read off from the cofactors of the Gram matrix; the amplitude at the
saddle is `exp (i π / 4)` up to a positive factor.  Both statements hold up to a discrete ambiguity
by algebra, which continuity along the segment to the regular right-angled shape removes.
-/

noncomputable section

open Complex Filter Topology Matrix Tetrahedron

namespace QuantumGroup.SixJAsymptotic

variable {a : Fin 6 → ℝ}

/-- The regular shape with right angles. -/
def baseShape : Fin 6 → ℝ := fun _ => 1 / 4

/-- The segment of Gram matrices from the identity to the shape. -/
def shapePath (a : Fin 6 → ℝ) (s : ℝ) (i : Fin 6) : ℝ :=
  Real.arccos (s * Real.cos (2 * Real.pi * a i)) / (2 * Real.pi)

theorem cos_shapePath (a : Fin 6 → ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (i : Fin 6) :
    Real.cos (2 * Real.pi * shapePath a s i) = s * Real.cos (2 * Real.pi * a i) := by
  rw [shapePath, mul_div_cancel₀ _ Real.two_pi_pos.ne', Real.cos_arccos] <;>
    nlinarith [hs.1, hs.2, Real.neg_one_le_cos (2 * Real.pi * a i),
      Real.cos_le_one (2 * Real.pi * a i)]

theorem continuous_shapePath (a : Fin 6 → ℝ) : Continuous (shapePath a) := by
  unfold shapePath
  fun_prop

theorem shapePath_zero (a : Fin 6 → ℝ) : shapePath a 0 = baseShape := by
  funext i
  simp [shapePath, baseShape]
  field_simp
  ring

theorem shapeGram_shapePath (a : Fin 6 → ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    shapeGram (shapePath a s) = (1 - s) • 1 + s • shapeGram a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shapeGram, edgeGram, cos_shapePath a hs]

namespace IsShape

theorem abs_cos_lt_one (h : IsShape a) (i : Fin 6) : |Real.cos (2 * Real.pi * a i)| < 1 := by
  have hs : 0 < Real.sin (2 * Real.pi * a i) := Real.sin_pos_of_pos_of_lt_pi
    (by have := h.pos i; positivity) (by nlinarith [Real.pi_pos, h.lt_half i])
  rw [← sq_lt_one_iff_abs_lt_one]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * a i)]

theorem abs_mul_cos_lt_one (h : IsShape a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (i : Fin 6) :
    -1 < s * Real.cos (2 * Real.pi * a i) ∧ s * Real.cos (2 * Real.pi * a i) < 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (h.abs_cos_lt_one i)
  constructor <;> nlinarith [hs.1, hs.2]

theorem shapePath_one (h : IsShape a) : shapePath a 1 = a := by
  funext i
  rw [shapePath, one_mul, Real.arccos_cos (by have := h.pos i; positivity)
    (by nlinarith [Real.pi_pos, h.lt_half i])]
  field_simp

theorem shapePath_mem (h : IsShape a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsShape (shapePath a s) := by
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · exact div_pos (Real.arccos_pos.2 (h.abs_mul_cos_lt_one hs i).2) Real.two_pi_pos
  · rw [shapePath, div_lt_iff₀ Real.two_pi_pos]
    have := Real.arccos_lt_pi.2 (h.abs_mul_cos_lt_one hs i).1
    linarith
  · rw [shapeGram_shapePath a hs]
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · simpa using PosDef.one
    · exact ((h.posDef.smul hpos).posSemidef_add (PosSemidef.one.smul (sub_nonneg.2 hs.2)))

end IsShape

theorem isShape_baseShape : IsShape baseShape :=
  ⟨fun _ => by norm_num [baseShape], fun _ => by norm_num [baseShape], by
    rw [show shapeGram baseShape = 1 by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [shapeGram, edgeGram, baseShape, show 2 * Real.pi * 4⁻¹ = Real.pi / 2 by ring]]
    exact PosDef.one⟩

/-- The shapes form a connected set. -/
theorem isPreconnected_setOf_isShape : IsPreconnected {b : Fin 6 → ℝ | IsShape b} := by
  refine isPreconnected_of_forall baseShape fun b (hb : IsShape b) =>
    ⟨shapePath b '' Set.Icc 0 1, ?_, ⟨0, by simp, shapePath_zero b⟩, ⟨1, by simp, hb.shapePath_one⟩,
      (isPreconnected_Icc.image _ (continuous_shapePath b).continuousOn)⟩
  rintro _ ⟨s, hs, rfl⟩
  exact hb.shapePath_mem hs

/-- The Gram determinant of the face opposite to the first vertex of the edge `3`. -/
def oppFace (a : Fin 6 → ℝ) : ℝ :=
  faceGram (Real.cos (2 * Real.pi * a 0)) (Real.cos (2 * Real.pi * a 4))
    (Real.cos (2 * Real.pi * a 5))

/-- The exterior dihedral angle at the edge `0`, from the cofactors. -/
def edgeAngle (a : Fin 6 → ℝ) : ℝ :=
  Real.arccos (oppCofactor (fun i => Real.cos (2 * Real.pi * a i)) /
    Real.sqrt (oppFace a * faceGram (Real.cos (2 * Real.pi * a 0)) (Real.cos (2 * Real.pi * a 1))
      (Real.cos (2 * Real.pi * a 2))))

/-- The part of the logarithmic derivative from the triangle coefficients. -/
def edgeWeight (a : Fin 6 → ℝ) : ℝ :=
  Real.log (Real.sin (Real.pi * (a 0 + a 4 - a 5))) +
      Real.log (Real.sin (Real.pi * (a 0 + a 1 - a 2))) +
      Real.log (Real.sin (Real.pi * (a 0 - a 1 + a 2))) +
      Real.log (Real.sin (Real.pi * (a 0 - a 4 + a 5))) -
    Real.log (Real.sin (Real.pi * (-a 0 + a 4 + a 5))) -
    Real.log (Real.sin (Real.pi * (-a 0 + a 1 + a 2))) -
    Real.log (Real.sin (Real.pi * (a 0 + a 1 + a 2))) -
    Real.log (Real.sin (Real.pi * (a 0 + a 4 + a 5)))

/-- The logarithmic derivative of the critical value in the length of the edge `0`. -/
def edgeLog (a : Fin 6 → ℝ) : ℂ :=
  sinLog (saddlePoint a - markTau a 0) + sinLog (saddlePoint a - markTau a 1) -
      sinLog ((markKappa a 0 : ℂ) - saddlePoint a) - sinLog ((markKappa a 1 : ℂ) - saddlePoint a) +
    (edgeWeight a / 2 : ℝ)

namespace IsShape

theorem sin_two_pi_pos (h : IsShape a) (i : Fin 6) : 0 < Real.sin (2 * Real.pi * a i) :=
  Real.sin_pos_of_pos_of_lt_pi (by have := h.pos i; positivity)
    (by nlinarith [Real.pi_pos, h.lt_half i])

theorem oppFace_pos (h : IsShape a) : 0 < oppFace a := by
  have := h.comp_edgeCycle.comp_edgeSwap.faceGram_pos
  simp only [Function.comp_apply, edgeSwap, edgeCycle, Matrix.cons_val] at this
  convert this using 1
  simp only [oppFace, faceGram]
  ring

theorem oppCofactor_sq_add (a : Fin 6 → ℝ) :
    oppCofactor (fun i => Real.cos (2 * Real.pi * a i)) ^ 2 +
        (shapeGram a).det * Real.sin (2 * Real.pi * a 0) ^ 2 =
      oppFace a * faceGram (Real.cos (2 * Real.pi * a 0)) (Real.cos (2 * Real.pi * a 1))
        (Real.cos (2 * Real.pi * a 2)) := by
  rw [Real.sin_sq, det_shapeGram]
  simp only [oppCofactor, gramPoly, oppFace, faceGram]
  ring

/-- The point `exp (i θ)` in terms of the cofactors. -/
theorem exp_edgeAngle (h : IsShape a) :
    exp (edgeAngle a * I) * (Real.sqrt (oppFace a * faceGram (Real.cos (2 * Real.pi * a 0))
        (Real.cos (2 * Real.pi * a 1)) (Real.cos (2 * Real.pi * a 2))) : ℂ) =
      ((oppCofactor (fun i => Real.cos (2 * Real.pi * a i)) : ℝ) : ℂ) +
        (Real.sqrt (shapeGram a).det : ℂ) * (Real.sin (2 * Real.pi * a 0) : ℂ) * I := by
  have hP := mul_pos h.oppFace_pos h.faceGram_pos
  have hsum := oppCofactor_sq_add a
  have hd := h.det_pos
  have hs := h.sin_two_pi_pos 0
  set P := oppFace a * faceGram (Real.cos (2 * Real.pi * a 0)) (Real.cos (2 * Real.pi * a 1))
    (Real.cos (2 * Real.pi * a 2))
  set c := oppCofactor (fun i => Real.cos (2 * Real.pi * a i))
  have hr : 0 < Real.sqrt P := Real.sqrt_pos.2 hP
  have hsq : (c / Real.sqrt P) ^ 2 ≤ 1 := by
    rw [div_pow, Real.sq_sqrt hP.le, div_le_one hP]
    nlinarith [mul_pos hd (pow_pos hs 2)]
  have hθ : edgeAngle a = Real.arccos (c / Real.sqrt P) := rfl
  have hcos : Real.cos (edgeAngle a) = c / Real.sqrt P := by
    rw [hθ, Real.cos_arccos] <;> nlinarith [abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hsq)]
  have hsin : Real.sin (edgeAngle a) =
      Real.sqrt (shapeGram a).det * Real.sin (2 * Real.pi * a 0) / Real.sqrt P := by
    rw [hθ, Real.sin_arccos,
      show 1 - (c / Real.sqrt P) ^ 2 =
        (shapeGram a).det * Real.sin (2 * Real.pi * a 0) ^ 2 / P by
        rw [div_pow, Real.sq_sqrt hP.le]; field_simp; linarith,
      Real.sqrt_div (mul_nonneg hd.le (sq_nonneg _)), Real.sqrt_mul hd.le, Real.sqrt_sq hs.le]
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, hcos, hsin, ofReal_div, ofReal_div, ofReal_mul]
  field_simp [ofReal_ne_zero.2 hr.ne']

/-- The four distinguished margins. -/
theorem sin_margins_pos (h : IsShape a) :
    (0 < Real.sin (Real.pi * (a 0 + a 4 - a 5)) ∧ 0 < Real.sin (Real.pi * (a 0 + a 1 - a 2)) ∧
      0 < Real.sin (Real.pi * (a 0 - a 1 + a 2)) ∧ 0 < Real.sin (Real.pi * (a 0 - a 4 + a 5))) ∧
    0 < Real.sin (Real.pi * (-a 0 + a 4 + a 5)) ∧ 0 < Real.sin (Real.pi * (-a 0 + a 1 + a 2)) ∧
      0 < Real.sin (Real.pi * (a 0 + a 1 + a 2)) ∧ 0 < Real.sin (Real.pi * (a 0 + a 4 + a 5)) := by
  obtain ⟨⟨u0, u1, -, -⟩, ⟨p0, q0, r0⟩, ⟨p1, q1, r1⟩, -⟩ := h.faces
  have l0 := h.lt_half 0; have l1 := h.lt_half 1; have l2 := h.lt_half 2
  have l4 := h.lt_half 4; have l5 := h.lt_half 5
  have p := h.pos 0; have p2 := h.pos 1; have p3 := h.pos 2
  have p4 := h.pos 4; have p5 := h.pos 5
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith))
      (mul_lt_of_lt_one_right Real.pi_pos (by linarith))

theorem exp_half_edgeWeight (h : IsShape a) :
    Real.exp (edgeWeight a / 2) * Real.sqrt (oppFace a * faceGram (Real.cos (2 * Real.pi * a 0))
        (Real.cos (2 * Real.pi * a 1)) (Real.cos (2 * Real.pi * a 2))) =
      4 * (Real.sin (Real.pi * (a 0 + a 4 - a 5)) * Real.sin (Real.pi * (a 0 + a 1 - a 2)) *
        Real.sin (Real.pi * (a 0 - a 1 + a 2)) * Real.sin (Real.pi * (a 0 - a 4 + a 5))) := by
  obtain ⟨⟨k1, k2, k3, k4⟩, k5, k6, k7, k8⟩ := h.sin_margins_pos
  rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow,
    Real.sq_sqrt (mul_pos h.oppFace_pos h.faceGram_pos).le, ← Real.exp_nat_mul,
    Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  simp only [edgeWeight, oppFace, faceGram_cos, Real.exp_sub, Real.exp_add, Real.exp_log k1,
    Real.exp_log k2, Real.exp_log k3, Real.exp_log k4, Real.exp_log k5, Real.exp_log k6,
    Real.exp_log k7, Real.exp_log k8]
  field_simp

/-- The exponential of `edgeLog` is `exp (i θ)`. -/
theorem exp_edgeLog (h : IsShape a) : exp (edgeLog a) = exp (edgeAngle a * I) := by
  have hmem := h.saddlePoint_mem_domain
  have hi := h.saddlePoint_spec.im_pos
  have hw := MarkConfig.offsets_mem hmem hi
  set w := saddlePoint a with hwdef
  have hne : ∀ i, sin (Real.pi * ((markKappa a i : ℂ) - w)) ≠ 0 := fun i =>
    exp_sinLog (hw i).2.1 (slitPlane_ne_zero (hw i).2.2) ▸ exp_ne_zero _
  have e0 : exp (sinLog (w - markTau a 0)) = sin (Real.pi * (w - markTau a 0)) :=
    exp_sinLog (hw 0).1.1 (slitPlane_ne_zero (hw 0).1.2)
  have e1 : exp (sinLog (w - markTau a 1)) = sin (Real.pi * (w - markTau a 1)) :=
    exp_sinLog (hw 1).1.1 (slitPlane_ne_zero (hw 1).1.2)
  have e2 : exp (sinLog ((markKappa a 0 : ℂ) - w)) = sin (Real.pi * ((markKappa a 0 : ℂ) - w)) :=
    exp_sinLog (hw 0).2.1 (slitPlane_ne_zero (hw 0).2.2)
  have e3 : exp (sinLog ((markKappa a 1 : ℂ) - w)) = sin (Real.pi * ((markKappa a 1 : ℂ) - w)) :=
    exp_sinLog (hw 1).2.1 (slitPlane_ne_zero (hw 1).2.2)
  obtain ⟨hu, hR⟩ := h.root_eq hi (h.saddlePoint_spec.sineSum_eq_zero h)
  set Z := shapeUnit a
  have hZ : ∀ i, Z i ≠ 0 := shapeUnit_ne_zero a
  set u := exp (2 * Real.pi * w * I) with hudef
  have hq : markQuad Z (u / ∏ i, Z i) = 0 := by
    have := sineSum_eq a w
    rw [h.saddlePoint_spec.sineSum_eq_zero h] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (div_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.2 fun i _ => hZ i) (inv_ne_zero (exp_ne_zero _))) (by norm_num))
  have key := edge_ratio hZ hq
  simp only [hR] at key
  simp only [Z, shapeUnit_sub_inv, shapeUnit_add_inv] at key
  rw [show shapeUnit a 0 * shapeUnit a 1 * shapeUnit a 2 * shapeUnit a 3 * shapeUnit a 4 *
    shapeUnit a 5 * (u / ∏ i, shapeUnit a i) = u by
      rw [← Fin.prod_univ_six, mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => hZ i)]] at key
  rw [show oppCofactor (fun i => (Real.cos (2 * Real.pi * a i) : ℂ)) =
      ((oppCofactor fun i => Real.cos (2 * Real.pi * a i) : ℝ) : ℂ) by simp [oppCofactor],
    show (2 * I * (Real.sin (2 * Real.pi * a 0) : ℂ)) / 2 =
      (Real.sin (2 * Real.pi * a 0) : ℂ) * I by ring,
    ← mul_assoc ((Real.sqrt (shapeGram a).det : ℝ) : ℂ), ← h.exp_edgeAngle] at key
  have hm : ∀ x : ℝ, (Real.sin (Real.pi * x) : ℂ) =
      exp (Real.pi * x * I) * (1 - exp (-(2 * Real.pi * x * I))) / (2 * I) := fun x => by
    rw [ofReal_sin, mul_sub, ← exp_add, sin,
      eq_div_iff (mul_ne_zero two_ne_zero I_ne_zero)]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have hP4 : (4 * (Real.sin (Real.pi * (a 0 + a 4 - a 5)) * Real.sin (Real.pi * (a 0 + a 1 - a 2)) *
      Real.sin (Real.pi * (a 0 - a 1 + a 2)) * Real.sin (Real.pi * (a 0 - a 4 + a 5))) : ℂ) =
      shapeUnit a 0 ^ 2 / 4 * (1 - shapeUnit a 5 / (shapeUnit a 0 * shapeUnit a 4)) *
        (1 - shapeUnit a 2 / (shapeUnit a 0 * shapeUnit a 1)) *
        (1 - shapeUnit a 1 / (shapeUnit a 0 * shapeUnit a 2)) *
        (1 - shapeUnit a 4 / (shapeUnit a 0 * shapeUnit a 5)) := by
    have hz : exp (Real.pi * (a 0 + a 4 - a 5 : ℝ) * I) * exp (Real.pi * (a 0 + a 1 - a 2 : ℝ) * I) *
        exp (Real.pi * (a 0 - a 1 + a 2 : ℝ) * I) * exp (Real.pi * (a 0 - a 4 + a 5 : ℝ) * I) =
        shapeUnit a 0 ^ 2 := by
      rw [shapeUnit, sq, ← exp_add, ← exp_add, ← exp_add, ← exp_add]
      push_cast
      ring_nf
    have hd : ∀ i j k : Fin 6, ∀ x : ℝ, x = a i + a j - a k →
        exp (-(2 * Real.pi * x * I)) = shapeUnit a k / (shapeUnit a i * shapeUnit a j) := by
      rintro i j k x rfl
      rw [shapeUnit, shapeUnit, shapeUnit, ← exp_add, ← exp_sub]
      push_cast
      ring_nf
    rw [hm, hm, hm, hm, hd 0 4 5 _ rfl, hd 0 1 2 _ rfl, hd 0 2 1 (a 0 - a 1 + a 2) (by ring),
      hd 0 5 4 (a 0 - a 4 + a 5) (by ring), ← hz]
    field_simp
    rw [I_pow_four]
    ring
  have hP5 := congrArg ((↑) : ℝ → ℂ) h.exp_half_edgeWeight
  push_cast at hP5
  push_cast at hP4
  rw [← hP4, ← hP5] at key
  have hS : sin (Real.pi * (w - markTau a 0)) * sin (Real.pi * (w - markTau a 1)) *
      ((1 - u * (shapeUnit a 0 * shapeUnit a 1 * shapeUnit a 3 * shapeUnit a 4)⁻¹) *
        (1 - u * (shapeUnit a 0 * shapeUnit a 2 * shapeUnit a 3 * shapeUnit a 5)⁻¹)) =
      sin (Real.pi * ((markKappa a 0 : ℂ) - w)) * sin (Real.pi * ((markKappa a 1 : ℂ) - w)) *
        ((1 - u * (shapeUnit a 0 * shapeUnit a 1 * shapeUnit a 2)⁻¹) *
          (1 - u * (shapeUnit a 0 * shapeUnit a 4 * shapeUnit a 5)⁻¹)) / shapeUnit a 3 := by
    have q0 : exp (2 * Real.pi * (markTau a 0 : ℝ) * I) =
        shapeUnit a 0 * shapeUnit a 1 * shapeUnit a 2 := by
      simp [markTau, shapeUnit, ← exp_add]; ring_nf
    have q1 : exp (2 * Real.pi * (markTau a 1 : ℝ) * I) =
        shapeUnit a 0 * shapeUnit a 4 * shapeUnit a 5 := by
      simp [markTau, shapeUnit, ← exp_add]; ring_nf
    have r0 : exp (2 * Real.pi * (markKappa a 0 : ℝ) * I) =
        shapeUnit a 0 * shapeUnit a 1 * shapeUnit a 3 * shapeUnit a 4 := by
      simp [markKappa, shapeUnit, ← exp_add]; ring_nf
    have r1 : exp (2 * Real.pi * (markKappa a 1 : ℝ) * I) =
        shapeUnit a 0 * shapeUnit a 2 * shapeUnit a 3 * shapeUnit a 5 := by
      simp [markKappa, shapeUnit, ← exp_add]; ring_nf
    have hpre : exp (-(Real.pi * (w - markTau a 0) * I)) * exp (-(Real.pi * (w - markTau a 1) * I)) *
        shapeUnit a 3 = exp (-(Real.pi * (w - markKappa a 0) * I)) *
          exp (-(Real.pi * (w - markKappa a 1) * I)) := by
      rw [shapeUnit, ← exp_add, ← exp_add, ← exp_add]
      simp [markTau, markKappa]
      ring_nf
    rw [eq_div_iff (hZ 3), sin_pi_mul_sub, sin_pi_mul_sub, sin_pi_mul_sub', sin_pi_mul_sub', ← hudef,
      q0, q1, r0, r1]
    linear_combination ((1 - u * (shapeUnit a 0 * shapeUnit a 1 * shapeUnit a 2)⁻¹) *
      (1 - u * (shapeUnit a 0 * shapeUnit a 4 * shapeUnit a 5)⁻¹) *
      (1 - u * (shapeUnit a 0 * shapeUnit a 1 * shapeUnit a 3 * shapeUnit a 4)⁻¹) *
      (1 - u * (shapeUnit a 0 * shapeUnit a 2 * shapeUnit a 3 * shapeUnit a 5)⁻¹) /
      (2 * I) / (2 * I)) * hpre
  rw [edgeLog, ← hwdef, exp_add, exp_sub, exp_sub, exp_add, e0, e1, e2, e3, ← ofReal_exp]
  have hr : (Real.sqrt (oppFace a * faceGram (Real.cos (2 * Real.pi * a 0))
      (Real.cos (2 * Real.pi * a 1)) (Real.cos (2 * Real.pi * a 2))) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos h.oppFace_pos h.faceGram_pos)).ne'
  have hk : ∀ i : Fin 4, (1 : ℂ) - u * (exp (2 * Real.pi * (markKappa a i : ℝ) * I))⁻¹ ≠ 0 := by
    intro i hc0
    have := hne i
    rw [sin_pi_mul_sub', ← hudef, hc0] at this
    simp at this
  have hk0 := hk 0
  have hk1 := hk 1
  rw [show exp (2 * Real.pi * (markKappa a 0 : ℝ) * I) =
      shapeUnit a 0 * shapeUnit a 1 * shapeUnit a 3 * shapeUnit a 4 by
    simp [markKappa, shapeUnit, ← exp_add]; ring_nf] at hk0
  rw [show exp (2 * Real.pi * (markKappa a 1 : ℝ) * I) =
      shapeUnit a 0 * shapeUnit a 2 * shapeUnit a 3 * shapeUnit a 5 by
    simp [markKappa, shapeUnit, ← exp_add]; ring_nf] at hk1
  have alg : ∀ {A B K T E R Z X : ℂ}, A * K = B * T / Z → E * R / Z * T = X * R * K → B ≠ 0 →
      R ≠ 0 → K ≠ 0 → Z ≠ 0 → A / B * E = X := fun {A B K T E R Z X} h1 h2 hB hR' hK hZ' => by
    rw [eq_div_iff hZ'] at h1
    rw [div_mul_eq_mul_div, div_eq_iff hZ'] at h2
    rw [div_mul_eq_mul_div, div_eq_iff hB]
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hK hZ') hR') ?_
    linear_combination E * R * h1 + B * h2
  push_cast
  rw [div_div]
  exact alg hS key (mul_ne_zero (hne 0) (hne 1)) hr (mul_ne_zero hk0 hk1) (hZ 3)

end IsShape

end QuantumGroup.SixJAsymptotic
