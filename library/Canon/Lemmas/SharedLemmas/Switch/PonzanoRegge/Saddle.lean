/-
The values at the saddle point of Racah's sum of a Euclidean tetrahedron.
-/
import Canon.Lemmas.SharedLemmas.Switch.PonzanoRegge.Tetrahedron
import Canon.Lemmas.SharedLemmas.Switch.PonzanoRegge.TriangleProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The saddle point of a Euclidean tetrahedron

For the edge lengths `l` of a Euclidean tetrahedron the saddle point of Racah's sum is the root of
a quadratic in the upper half plane.  The exponent there is `-D + i ∑ l θ`, with `θ` the exterior
angles, and the amplitude of Laplace's method has the modulus and argument of the Ponzano–Regge
formula.

## Main results

* `HasLengths.sum_euclideanExteriorAngle`: the edges are seen from the saddle point under the
  exterior angles.
* `HasLengths.re_saddle_term`: the leading term at the saddle point.
-/

noncomputable section

open Complex Filter Topology Set Tetrahedron SixJ
open scoped Real

namespace SharedLemmas.PonzanoRegge

theorem faceSum_map {R S : Type*} [Add R] [Add S] {f : R → S} (hf : ∀ x y, f (x + y) = f x + f y)
    (m : Fin 6 → R) (a : Fin 4) : f (faceSum m a) = faceSum (f ∘ m) a := by
  fin_cases a <;> simp [faceSum, hf]

theorem pairSum_map {R S : Type*} [Add R] [Add S] {f : R → S} (hf : ∀ x y, f (x + y) = f x + f y)
    (m : Fin 6 → R) (b : Fin 3) : f (pairSum m b) = pairSum (f ∘ m) b := by
  fin_cases b <;> simp [pairSum, hf]

/-- The angle of a triangle over `[t, q]` at its apex is positive. -/
theorem arg_sub_arg_lt_pi {t q : ℝ} (htq : t < q) {z : ℂ} (hz : 0 < z.im) :
    0 < arg (z - t) - arg ((q : ℂ) - z) ∧ arg (z - t) - arg ((q : ℂ) - z) < π := by
  rw [arg_sub_ofReal hz, arg_ofReal_sub hz]
  refine ⟨by linarith [Real.arctan_lt_pi_div_two ((z.re - t) / z.im),
    Real.arctan_lt_pi_div_two ((q - z.re) / z.im)], ?_⟩
  have h : Real.arctan (-((q - z.re) / z.im)) < Real.arctan ((z.re - t) / z.im) :=
    Real.arctan_strictMono (by rw [neg_div', div_lt_div_iff_of_pos_right hz]; linarith)
  rw [Real.arctan_neg] at h
  linarith

/-- Arguments of two triangles over `[t, q]` and `[t', q']` with the same apex. -/
theorem arg_add_sub_eq {t t' q q' K : ℝ} {z c : ℂ} (hz : 0 < z.im) (hc : 0 < c.im) (hK : 0 < K)
    (h1 : t < q) (h2 : t' < q')
    (he : (z - t) * (z - t') * K = c * (((q : ℂ) - z) * ((q' : ℂ) - z))) :
    arg (z - t) + arg (z - t') - arg ((q : ℂ) - z) - arg ((q' : ℂ) - z) = arg c := by
  obtain ⟨a1, b1⟩ := arg_sub_arg_lt_pi h1 hz
  obtain ⟨a2, b2⟩ := arg_sub_arg_lt_pi h2 hz
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  have hc1 : 0 ≤ arg c := arg_nonneg_iff.2 hc.le
  have hc2 : arg c < π := arg_lt_pi_iff.2 (Or.inr hc.ne')
  have hn : ∀ v : ℝ, (z - (v : ℂ)) ≠ 0 ∧ ((v : ℂ) - z) ≠ 0 := fun v =>
    ⟨slitPlane_ne_zero (sub_ofReal_mem_slitPlane hz v).1,
      slitPlane_ne_zero (sub_ofReal_mem_slitPlane hz v).2⟩
  have hK' : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK.ne'
  have hang := congrArg (fun v : ℂ => (arg v : Real.Angle)) he
  rw [arg_mul_coe_angle (mul_ne_zero (hn t).1 (hn t').1) hK',
    arg_mul_coe_angle (hn t).1 (hn t').1, arg_mul_coe_angle hc0 (mul_ne_zero (hn q).2 (hn q').2),
    arg_mul_coe_angle (hn q).2 (hn q').2, arg_ofReal_of_nonneg hK.le] at hang
  have h : ((arg (z - t) + arg (z - t') - arg ((q : ℂ) - z) - arg ((q' : ℂ) - z) : ℝ) :
      Real.Angle) = (arg c : Real.Angle) := by
    simp only [Real.Angle.coe_zero, add_zero] at hang
    simp only [Real.Angle.coe_sub, Real.Angle.coe_add, hang]
    abel
  obtain ⟨n, hn'⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have hn0 : n = 0 := by
    have h3 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h4 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
    have : n < 1 := by exact_mod_cast h3
    have : -1 < n := by exact_mod_cast h4
    omega
  rw [hn0] at hn'
  simp at hn'
  linarith

/-- The root in the upper half plane of the quadratic of the saddle point. -/
def saddle (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (l : Fin 6 → ℝ) : ℂ :=
  ((-quadB l : ℝ) + (24 * euclideanVolume p : ℝ) * I) / (2 * quadA l : ℝ)

namespace HasLengths

variable {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} {l : Fin 6 → ℝ} (h : HasLengths p l)
include h

/-- A face is at most as long as two pairs of opposite edges. -/
theorem face_le_pair (a : Fin 4) (b : Fin 3) : faceSum l a ≤ pairSum l b := by
  have h0 : dist (p 1) (p 2) = l 0 := h.dist_eq 0
  have h1 : dist (p 2) (p 0) = l 1 := h.dist_eq 1
  have h2 : dist (p 0) (p 1) = l 2 := h.dist_eq 2
  have h3 : dist (p 0) (p 3) = l 3 := h.dist_eq 3
  have h4 : dist (p 1) (p 3) = l 4 := h.dist_eq 4
  have h5 : dist (p 2) (p 3) = l 5 := h.dist_eq 5
  have t012 := dist_triangle (p 0) (p 1) (p 2)
  have t102 := dist_triangle (p 1) (p 0) (p 2)
  have t021 := dist_triangle (p 0) (p 2) (p 1)
  have t013 := dist_triangle (p 0) (p 1) (p 3)
  have t103 := dist_triangle (p 1) (p 0) (p 3)
  have t031 := dist_triangle (p 0) (p 3) (p 1)
  have t023 := dist_triangle (p 0) (p 2) (p 3)
  have t203 := dist_triangle (p 2) (p 0) (p 3)
  have t032 := dist_triangle (p 0) (p 3) (p 2)
  have t123 := dist_triangle (p 1) (p 2) (p 3)
  have t213 := dist_triangle (p 2) (p 1) (p 3)
  have t132 := dist_triangle (p 1) (p 3) (p 2)
  simp only [dist_comm (p 2) (p 1), dist_comm (p 1) (p 0), dist_comm (p 3) (p 1),
    dist_comm (p 3) (p 2), dist_comm (p 0) (p 2), h0, h1, h2, h3, h4, h5] at *
  fin_cases a <;> fin_cases b <;> simp [faceSum, pairSum] <;> linarith

theorem faceSum_pos (a : Fin 4) : 0 < faceSum l a := by
  have := h.pos
  fin_cases a <;> simp [faceSum] <;> linarith [this 0, this 1, this 2, this 3, this 4, this 5]

theorem gramDet_pos : 0 < gramDet l := by
  rw [← h.volume_sq]
  have := h.volume_pos
  positivity

theorem quadA_pos : 0 < quadA l := by
  have hC : 0 < ∏ a, faceSum l a := Finset.prod_pos fun a _ => h.faceSum_pos a
  nlinarith [two_mul_discriminant l, h.gramDet_pos, sq_nonneg (quadB l)]

theorem quad_pos (x : ℝ) : 0 < quad l x := by
  refine pos_of_mul_pos_right (show 0 < (4 * quadA l) * quad l x from ?_)
    (by linarith [h.quadA_pos])
  simp only [quad]
  nlinarith [two_mul_discriminant l, h.gramDet_pos, sq_nonneg (2 * quadA l * x + quadB l)]

theorem face_lt_pair (a : Fin 4) (b : Fin 3) : faceSum l a < pairSum l b := by
  refine (h.face_le_pair a b).lt_of_ne fun he => ?_
  have := quad_faceSum l a
  rw [Finset.prod_eq_zero (Finset.mem_univ b) (sub_eq_zero.2 he.symm), mul_zero] at this
  exact (h.quad_pos _).ne' this

omit h in
theorem saddle_re_im : (saddle p l).re = -quadB l / (2 * quadA l) ∧
    (saddle p l).im = 12 * euclideanVolume p / quadA l := by
  simp [saddle, -ofReal_mul, div_ofReal_re, div_ofReal_im]
  field_simp
  ring

theorem saddle_im_pos : 0 < (saddle p l).im := by
  rw [saddle_re_im.2]
  exact div_pos (by linarith [h.volume_pos]) h.quadA_pos

/-- The linear equation of the root. -/
theorem saddle_linear :
    2 * ((quadA l : ℝ) : ℂ) * saddle p l + ((quadB l : ℝ) : ℂ) =
      4 * ((6 * euclideanVolume p : ℝ) * I) := by
  have : ((quadA l : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h.quadA_pos.ne'
  rw [saddle]
  push_cast
  field_simp
  ring

theorem volume_I_sq :
    8 * (((6 * euclideanVolume p : ℝ) : ℂ) * I) ^ 2 = -((gramDet l : ℝ) : ℂ) := by
  rw [mul_pow, I_sq, ← h.volume_sq]
  push_cast
  ring

theorem sq_norm_sub_saddle (t : ℝ) : ‖(t : ℂ) - saddle p l‖ ^ 2 = quad l t / quadA l := by
  have hA := h.quadA_pos.ne'
  rw [Complex.sq_norm, normSq_apply, sub_re, sub_im, saddle_re_im.1, saddle_re_im.2, ofReal_re,
    ofReal_im, quad]
  field_simp
  linear_combination 2 * h.volume_sq + two_mul_discriminant l / 2

theorem log_norm_sub_saddle (t : ℝ) :
    Real.log ‖(t : ℂ) - saddle p l‖ = (Real.log (quad l t) - Real.log (quadA l)) / 2 := by
  rw [← Real.log_div (h.quad_pos t).ne' h.quadA_pos.ne', ← h.sq_norm_sub_saddle, Real.log_pow]
  push_cast
  ring

theorem saddlePoly_saddle : saddlePoly (faceSum l) (pairSum l) (saddle p l) = 0 := by
  have hA : ((quadA l : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h.quadA_pos.ne'
  have hq : (((quadA l : ℝ) : ℂ) * saddle p l ^ 2 + ((quadB l : ℝ) : ℂ) * saddle p l + ∏ a,
      ((faceSum l a : ℝ) : ℂ)) = 0 := by
    refine (mul_eq_zero.1 (show (8 * ((quadA l : ℝ) : ℂ)) * _ = 0 from ?_)).resolve_left
      (mul_ne_zero (by norm_num) hA)
    have hd := congrArg (fun x : ℝ => (x : ℂ)) (two_mul_discriminant l)
    push_cast at hd
    linear_combination (2 * (2 * ((quadA l : ℝ) : ℂ) * saddle p l + ((quadB l : ℝ) : ℂ) + 4 *
        ((6 * euclideanVolume p : ℝ) * I))) *
      h.saddle_linear + 4 * h.volume_I_sq - hd
  rw [← hq, saddlePoly]
  simp [quadA, quadB, Fin.prod_univ_four, Fin.prod_univ_three]
  have hs := congrArg (fun x : ℝ => (x : ℂ)) (sum_faceSum l)
  simp [Fin.sum_univ_four, Fin.sum_univ_three] at hs
  linear_combination -(saddle p l ^ 3) * hs

omit h in
theorem saddle_relabel (e : Fin 6) :
    saddle (p ∘ vertexRelabel e) (l ∘ edgeRelabel e) = saddle p l := by
  simp only [saddle, euclideanVolume_vertexRelabel, quadA_edgeRelabel, quadB_edgeRelabel]

/-- The edge `0` is seen from the saddle point under its exterior angle. -/
theorem euclideanExteriorAngle_zero_eq_arg :
    euclideanExteriorAngle p 0 =
      arg (saddle p l - faceSum l 0) + arg (saddle p l - faceSum l 1) -
        arg (((pairSum l 0 : ℝ) : ℂ) - saddle p l) -
        arg (((pairSum l 1 : ℝ) : ℂ) - saddle p l) := by
  rw [h.euclideanExteriorAngle_zero]
  refine (arg_add_sub_eq h.saddle_im_pos (by
      have := h.pos 0
      have := h.volume_pos
      simp
      positivity)
    (K := (pairSum l 0 - faceSum l 2) * (pairSum l 1 - faceSum l 2) *
      ((pairSum l 0 - faceSum l 3) * (pairSum l 1 - faceSum l 3)))
    (mul_pos (mul_pos (sub_pos.2 (h.face_lt_pair 2 0)) (sub_pos.2 (h.face_lt_pair 2 1)))
      (mul_pos (sub_pos.2 (h.face_lt_pair 3 0)) (sub_pos.2 (h.face_lt_pair 3 1))))
    (h.face_lt_pair 0 0) (h.face_lt_pair 1 1) ?_).symm
  have hA : quadA (fun e => (l e : ℂ)) = ((quadA l : ℝ) : ℂ) := by simp [quadA, faceSum, pairSum]
  have hB : quadB (fun e => (l e : ℂ)) = ((quadB l : ℝ) : ℂ) := by simp [quadB, faceSum, pairSum]
  have hG : gramDet (fun e => (l e : ℂ)) = ((gramDet l : ℝ) : ℂ) := by
    simp [gramDet, twiceDotUX, twiceDotUY, twiceDotXY]
  have hN : edgeDot (fun e => (l e : ℂ)) = ((edgeDot l : ℝ) : ℂ) := by
    simp [edgeDot, twiceDotUX, twiceDotUY, twiceDotXY]
  have hT (a : Fin 4) : faceSum (fun e => (l e : ℂ)) a = ((faceSum l a : ℝ) : ℂ) :=
    (faceSum_map ofReal_add l a).symm
  have hQ (b : Fin 3) : pairSum (fun e => (l e : ℂ)) b = ((pairSum l b : ℝ) : ℂ) :=
    (pairSum_map ofReal_add l b).symm
  have key := edge_identity (fun e => (l e : ℂ)) (z := saddle p l)
    (j := (6 * euclideanVolume p : ℝ) * I)
    (by rw [hA]; exact ofReal_ne_zero.2 h.quadA_pos.ne') (by rw [hA, hB]; exact h.saddle_linear)
    (by rw [hG]; exact h.volume_I_sq)
  simp only [hN, hT, hQ] at key
  push_cast at key ⊢
  linear_combination key

/-- The sum of the exterior angles with weights `f`, as a sum of arguments at the saddle point. -/
theorem sum_euclideanExteriorAngle (f : Fin 6 → ℝ) :
    ∑ e, f e * euclideanExteriorAngle p e =
      ∑ a, faceSum f a * arg (saddle p l - faceSum l a) -
        ∑ b, pairSum f b * arg (((pairSum l b : ℝ) : ℂ) - saddle p l) := by
  have key (e : Fin 6) := (h.relabel e).euclideanExteriorAngle_zero_eq_arg
  simp only [saddle_relabel] at key
  have hθ (e : Fin 6) : euclideanExteriorAngle p e =
    euclideanExteriorAngle (p ∘ vertexRelabel e) 0 := rfl
  simp only [hθ, key, Fin.sum_univ_six, Fin.sum_univ_four, Fin.sum_univ_three]
  simp [faceSum, pairSum, edgeRelabel]
  ring_nf

/-! ### Values at the saddle point -/

theorem log_norm_saddle_sub_faceSum (a : Fin 4) :
    Real.log ‖saddle p l - faceSum l a‖ =
      (Real.log (faceSum l a) + ∑ b, Real.log (pairSum l b - faceSum l a) -
        Real.log (quadA l)) / 2 := by
  rw [norm_sub_rev, h.log_norm_sub_saddle, quad_faceSum,
    Real.log_mul (h.faceSum_pos a).ne'
      (Finset.prod_ne_zero_iff.2 fun b _ => (sub_pos.2 (h.face_lt_pair a b)).ne'),
    Real.log_prod fun b _ => (sub_pos.2 (h.face_lt_pair a b)).ne']

theorem log_norm_pairSum_sub_saddle (b : Fin 3) :
    Real.log ‖((pairSum l b : ℝ) : ℂ) - saddle p l‖ =
      (∑ a, Real.log (pairSum l b - faceSum l a) - Real.log (quadA l)) / 2 := by
  rw [h.log_norm_sub_saddle, quad_pairSum,
    Real.log_prod fun a _ => (sub_pos.2 (h.face_lt_pair a b)).ne']

theorem log_norm_saddle :
    Real.log ‖saddle p l‖ = (∑ a, Real.log (faceSum l a) - Real.log (quadA l)) / 2 := by
  have h0 := h.log_norm_sub_saddle 0
  have e : quad l 0 = ∏ a, faceSum l a := by simp [quad]
  rw [ofReal_zero, zero_sub, norm_neg, e, Real.log_prod fun a _ => (h.faceSum_pos a).ne'] at h0
  exact h0

/-- The second derivative of the exponent at the saddle point. -/
theorem slope₂_saddle :
    slope₂ (faceSum l) (pairSum l) (saddle p l) =
      -(4 * ((6 * euclideanVolume p : ℝ) * I)) / ∏ a, (saddle p l - faceSum l a) := by
  have hz := h.saddle_im_pos
  have hT : ∀ a, saddle p l - faceSum l a ≠ 0 := fun a =>
    slitPlane_ne_zero (sub_ofReal_mem_slitPlane hz _).1
  have hQ : ∀ b, ((pairSum l b : ℝ) : ℂ) - saddle p l ≠ 0 := fun b =>
    slitPlane_ne_zero (sub_ofReal_mem_slitPlane hz _).2
  have h0 : saddle p l ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_im_pos hz)
  have hp := h.saddlePoly_saddle
  rw [saddlePoly] at hp
  set Y := ∏ a, (saddle p l - faceSum l a) with hY
  set X := saddle p l * ∏ b, (((pairSum l b : ℝ) : ℂ) - saddle p l) with hX
  have key : 2 * ((quadA l : ℝ) : ℂ) * saddle p l + ((quadB l : ℝ) : ℂ) =
      Y * ∑ a, (saddle p l - faceSum l a)⁻¹ +
        X * ((saddle p l)⁻¹ - ∑ b, (((pairSum l b : ℝ) : ℂ) - saddle p l)⁻¹) := by
    have hs := congrArg (fun x : ℝ => (x : ℂ)) (sum_faceSum l)
    simp [Fin.sum_univ_four, Fin.sum_univ_three] at hs
    simp only [hY, hX, Fin.prod_univ_four, Fin.prod_univ_three, Fin.sum_univ_four,
      Fin.sum_univ_three, quadA, quadB]
    have := hT 0
    have := hT 1
    have := hT 2
    have := hT 3
    have := hQ 0
    have := hQ 1
    have := hQ 2
    push_cast
    field_simp
    linear_combination (3 * saddle p l ^ 2) * hs
  rw [← h.saddle_linear, key, show X = -Y by linear_combination hp, slope₂,
    eq_div_iff (Finset.prod_ne_zero_iff.2 fun a _ => hT a), ← hY]
  ring

omit h in
theorem phase_saddle (h1 : slope₁ (faceSum l) (pairSum l) (saddle p l) = 0) :
    phase (faceSum l) (pairSum l) (saddle p l) =
      ∑ a, ((faceSum l a : ℝ) : ℂ) * log (saddle p l - faceSum l a) -
        ∑ b, ((pairSum l b : ℝ) : ℂ) * log (((pairSum l b : ℝ) : ℂ) - saddle p l) := by
  simp only [phase, slope₁, Fin.sum_univ_four, Fin.sum_univ_three] at h1 ⊢
  linear_combination saddle p l * h1

theorem re_phase_saddle (h1 : slope₁ (faceSum l) (pairSum l) (saddle p l) = 0) :
    (phase (faceSum l) (pairSum l) (saddle p l)).re = -triangleRate l := by
  rw [phase_saddle h1]
  simp only [sub_re, re_sum, re_ofReal_mul, log_re, h.log_norm_saddle_sub_faceSum,
    h.log_norm_pairSum_sub_saddle, triangleRate]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three]
  linear_combination (-(Real.log (quadA l)) / 2) * (by
    simpa [Fin.sum_univ_four, Fin.sum_univ_three] using sum_faceSum l :
      faceSum l 0 + faceSum l 1 + faceSum l 2 + faceSum l 3 =
        pairSum l 0 + pairSum l 1 + pairSum l 2)

theorem im_phase_saddle (h1 : slope₁ (faceSum l) (pairSum l) (saddle p l) = 0) :
    (phase (faceSum l) (pairSum l) (saddle p l)).im = ∑ e, l e * euclideanExteriorAngle p e := by
  rw [phase_saddle h1, h.sum_euclideanExteriorAngle]
  simp [im_sum, log_im]

/-- The leading term of Racah's sum at the saddle point, in the form of Ponzano and Regge. -/
theorem re_saddle_term (h1 : slope₁ (faceSum l) (pairSum l) (saddle p l) = 0)
    (h2 : (slope₂ (faceSum l) (pairSum l) (saddle p l)).re < 0) (k : ℝ) :
    (amp (faceSum l) (pairSum l) (saddle p l) *
        (2 * π / -slope₂ (faceSum l) (pairSum l) (saddle p l)) ^ (1 / 2 : ℂ) *
        exp (k * phase (faceSum l) (pairSum l) (saddle p l))).re =
      Real.exp (3 / 4 * ∑ a, Real.log (faceSum l a) -
          1 / 4 * ∑ a, ∑ b, Real.log (pairSum l b - faceSum l a) + Real.log π -
          Real.log (12 * π * euclideanVolume p) / 2 - k * triangleRate l) *
        Real.cos (∑ e, (k * l e + 1 / 2) * euclideanExteriorAngle p e + π / 4) := by
  have hz := h.saddle_im_pos
  have hV := h.volume_pos
  set ζ := saddle p l
  have hT : ∀ a, ζ - faceSum l a ≠ 0 := fun a =>
    slitPlane_ne_zero (sub_ofReal_mem_slitPlane hz _).1
  have hζ : ζ ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_im_pos hz)
  set s := ∑ a, arg (ζ - faceSum l a) with hs
  set σ := ∑ b, arg (((pairSum l b : ℝ) : ℂ) - ζ) with hσ
  -- the argument of the root
  have ho : arg ζ = s - σ - π := by
    have := congrArg im h1
    simp [slope₁, im_sum, log_im] at this
    linarith
  have hσneg : σ < 0 := Finset.sum_neg (fun b _ => arg_neg_iff.2 (by simpa using hz))
    Finset.univ_nonempty
  have hspos : 0 < s := Finset.sum_pos (fun a _ => lt_of_le_of_ne (arg_nonneg_iff.2
      (by simpa using hz.le))
    fun e => by simpa [hz.ne'] using ((arg_eq_zero_iff).1 e.symm).2) Finset.univ_nonempty
  have hs2 : s < 2 * π := by linarith [arg_le_pi ζ]
  -- the argument of minus the second derivative
  set β := -slope₂ (faceSum l) (pairSum l) ζ with hβ
  have hβ0 : 0 < β.re := by simpa [hβ] using h2
  have hβe : β = ((24 * euclideanVolume p : ℝ) : ℂ) * I / ∏ a, (ζ - faceSum l a) := by
    rw [hβ, h.slope₂_saddle, neg_div, neg_neg]
    push_cast
    ring
  have hβne : β ≠ 0 := fun e => by simp [e] at hβ0
  have hβn : Real.log ‖β‖ =
      Real.log (24 * euclideanVolume p) - ∑ a, Real.log ‖ζ - faceSum l a‖ := by
    rw [hβe, norm_div, norm_prod, Real.log_div (by simp [hV.ne'])
      (Finset.prod_ne_zero_iff.2 fun a _ => norm_ne_zero_iff.2 (hT a)),
      Real.log_prod fun a _ => norm_ne_zero_iff.2 (hT a)]
    simp [abs_of_pos hV]
  have hβa : arg β = π / 2 - s := by
    have hang : ((arg β + s : ℝ) : Real.Angle) = ((π / 2 : ℝ) : Real.Angle) := by
      have hprod : β * ∏ a, (ζ - faceSum l a) = ((24 * euclideanVolume p : ℝ) : ℂ) * I := by
        rw [hβe, div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun a _ => hT a)]
      have h4 := congrArg (fun v : ℂ => (arg v : Real.Angle)) hprod
      rw [arg_real_mul _ (by positivity), arg_I,
        arg_mul_coe_angle hβne (Finset.prod_ne_zero_iff.2 fun a _ => hT a), Fin.prod_univ_four,
        arg_mul_coe_angle (mul_ne_zero (mul_ne_zero (hT 0) (hT 1)) (hT 2)) (hT 3),
        arg_mul_coe_angle (mul_ne_zero (hT 0) (hT 1)) (hT 2),
        arg_mul_coe_angle (hT 0) (hT 1)] at h4
      rw [hs, Fin.sum_univ_four, ← h4]
      simp only [Real.Angle.coe_add]
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    have hb := abs_lt.1 ((abs_arg_lt_pi_div_two_iff).2 (Or.inl hβ0))
    have hn0 : n = 0 := by
      have h3 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h4 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
      have : n < 1 := by exact_mod_cast h3
      have : -1 < n := by exact_mod_cast h4
      omega
    rw [hn0] at hn
    simp at hn
    linarith
  -- everything as one exponential
  have hlog : log (2 * π / β) = ((Real.log (2 * π) - Real.log ‖β‖ : ℝ) : ℂ) - ((arg β : ℝ) : ℂ) *
      I := by
    have harg : arg β ≠ π := fun e => by
      have := (arg_eq_pi_iff.1 e).1
      linarith
    rw [div_eq_mul_inv, show (2 : ℂ) * π = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
      log_ofReal_mul (by positivity) (inv_ne_zero hβne), log_inv _ harg, log]
    push_cast
    ring
  have hexp : amp (faceSum l) (pairSum l) ζ * (2 * π / β) ^ (1 / 2 : ℂ) *
      exp (k * phase (faceSum l) (pairSum l) ζ) =
      exp (log ζ + (log ζ - ∑ a, log (ζ - faceSum l a) -
          ∑ b, log (((pairSum l b : ℝ) : ℂ) - ζ)) / 2 +
        (((Real.log (2 * π) - Real.log ‖β‖ : ℝ) : ℂ) - ((arg β : ℝ) : ℂ) * I) / 2 +
        k * phase (faceSum l) (pairSum l) ζ) := by
    rw [cpow_def_of_ne_zero (div_ne_zero (by simp [Real.pi_ne_zero]) hβne), hlog, amp, exp_add,
      exp_add, exp_add, exp_log hζ]
    congr 3
    ring
  rw [hexp, exp_re]
  congr 1
  · congr 1
    simp [re_sum, log_re]
    rw [show (phase (faceSum l) (pairSum l) ζ).re = _ from h.re_phase_saddle h1]
    rw [hβn, h.log_norm_saddle, Finset.sum_congr rfl fun a _ => h.log_norm_saddle_sub_faceSum a,
      Finset.sum_congr rfl fun b _ => h.log_norm_pairSum_sub_saddle b]
    rw [show 12 * π * euclideanVolume p = π * (12 * euclideanVolume p) by ring,
      show 24 * euclideanVolume p = 2 * (12 * euclideanVolume p) by ring,
      Real.log_mul Real.pi_ne_zero (by positivity), Real.log_mul two_ne_zero (by positivity),
      Real.log_mul two_ne_zero (show (12 * euclideanVolume p) ≠ 0 by positivity)]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three]
    ring
  · rw [← Real.cos_add_two_pi (_ : ℝ)]
    congr 1
    have hsum : ∑ e, (k * l e + 2⁻¹) * euclideanExteriorAngle p e =
        k * (∑ e, l e * euclideanExteriorAngle p e) + (3 * s - 4 * σ) / 2 := by
      have h2 := h.sum_euclideanExteriorAngle fun _ => 1
      simp only [one_mul] at h2
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, h2]
      rw [hs, hσ]
      simp [faceSum, pairSum, Fin.sum_univ_four, Fin.sum_univ_three]
      ring
    simp [im_sum, log_im, ← hs, ← hσ]
    rw [show (phase (faceSum l) (pairSum l) ζ).im = _ from h.im_phase_saddle h1, hsum, hβa, ho]
    ring

end HasLengths

end SharedLemmas.PonzanoRegge
