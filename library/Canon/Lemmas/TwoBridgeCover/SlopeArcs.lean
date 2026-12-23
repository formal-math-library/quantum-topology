import Canon.Lemmas.TwoBridgeCover.Glue
import Canon.Lemmas.TwoBridgeCover.RayChange

/-!
# Arcs of a given slope in the pillowcase

The pillowcase with the coordinates `x` and `y`, shrunk by the factor `√2`, touches the boundary of
the ball only in its four corners.  The two segments of slope `(a, c)` that start at the images of
`(0, 0)` and `(0, 1)` become two arcs in the ball.  For the slope `(1, 0)` they are the two chords.
For any slope with odd `a` they are, up to a change of depth, the image of the chords under the
cone of a torus map with first column `(a, c)`.

## Main definitions and results

* `Knot.TwoBridgeCover.slopeArcs`
* `Knot.TwoBridgeCover.slopeArcs_one_zero`
* `Knot.TwoBridgeCover.exists_isotopicB_refl_image_slopeArcs`
-/

open Metric Set Function

noncomputable section

namespace Knot.TwoBridgeCover

/-! ### The shrunk pillowcase -/

/-- The square of the norm of a point of the pillowcase. -/
theorem norm_sq_pillowVec (a b : Circle) :
    ‖pillowVec a b‖ ^ 2 = 1 + (a : ℂ).re ^ 2 * (b : ℂ).re ^ 2 := by
  have ha := circle_re_sq_add_im_sq a
  have hb := circle_re_sq_add_im_sq b
  rw [norm_sq_eq]
  simp only [pillowVec, vec_apply_zero, vec_apply_one, vec_apply_two, mul_pow]
  rw [show (a : ℂ).im ^ 2 = 1 - (a : ℂ).re ^ 2 by linarith,
    show (b : ℂ).im ^ 2 = 1 - (b : ℂ).re ^ 2 by linarith]
  ring

/-- The distance from the centre at which the shrunk pillowcase meets the ray of a point of the
sphere. -/
def pillowDepth (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ := (√2 * gauge q.1)⁻¹

/-- The depth of the pillowcase is continuous. -/
theorem continuous_pillowDepth : Continuous pillowDepth := by
  refine Continuous.inv₀ (continuous_const.mul (continuous_gauge.comp continuous_subtype_val))
    fun q => ?_
  have hq : q.1 ≠ 0 := ne_zero_of_mem_unit_sphere q
  exact mul_ne_zero (by positivity) (gauge_pos hq).ne'

/-- The depth of the pillowcase is positive. -/
theorem pillowDepth_pos (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : 0 < pillowDepth q :=
  inv_pos.2 (mul_pos (by positivity) (gauge_pos (ne_zero_of_mem_unit_sphere q)))

/-- The shrunk pillowcase lies in the ball. -/
theorem pillowDepth_le_one (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : pillowDepth q ≤ 1 := by
  have h := norm_sq_le_gaugeSq q.1
  rw [mem_sphere_zero_iff_norm.1 q.2, ← gauge_sq] at h
  refine inv_le_one_of_one_le₀ ?_
  rw [← sq_le_sq₀ zero_le_one (mul_nonneg (by positivity) (gauge_nonneg _)), mul_pow,
    Real.sq_sqrt zero_le_two]
  linarith

/-- The shrunk pillowcase meets the sphere in the corners. -/
theorem pillowDepth_eq_one_iff (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    pillowDepth q = 1 ↔ q ∈ corners := by
  have hg : gauge q.1 ^ 2 = (1 + √(1 - 4 * q.1 0 ^ 2 * q.1 1 ^ 2)) / 2 := by
    rw [gauge_sq, gaugeSq, mem_sphere_zero_iff_norm.1 q.2]
    norm_num
  have h1 : pillowDepth q = 1 ↔ gauge q.1 ^ 2 = 1 / 2 := by
    rw [pillowDepth, inv_eq_one, ← sq_eq_sq₀ (mul_nonneg (by positivity) (gauge_nonneg _))
      zero_le_one, mul_pow, Real.sq_sqrt zero_le_two]
    constructor <;> intro h <;> linarith
  have hs := sum_sq_sphere q
  have hle := four_mul_le q.1
  rw [mem_sphere_zero_iff_norm.1 q.2, one_pow, one_pow] at hle
  rw [h1, hg, corners, mem_ofPred_eq]
  constructor
  · intro h
    have h2 : √(1 - 4 * q.1 0 ^ 2 * q.1 1 ^ 2) = 0 := by linarith
    rw [Real.sqrt_eq_zero (by linarith)] at h2
    have h3 : (q.1 0 ^ 2 - q.1 1 ^ 2) ^ 2 + q.1 2 ^ 2 * (1 + q.1 0 ^ 2 + q.1 1 ^ 2) = 0 := by
      linear_combination h2 + (1 + q.1 0 ^ 2 + q.1 1 ^ 2) * hs
    have h4 : 0 ≤ q.1 2 ^ 2 * (1 + q.1 0 ^ 2 + q.1 1 ^ 2) := by positivity
    have h5 : q.1 0 ^ 2 - q.1 1 ^ 2 = 0 := by
      rw [← sq_eq_zero_iff]
      linarith [sq_nonneg (q.1 0 ^ 2 - q.1 1 ^ 2)]
    have h6 : q.1 2 ^ 2 * (1 + q.1 0 ^ 2 + q.1 1 ^ 2) = 0 := by
      linarith [sq_nonneg (q.1 0 ^ 2 - q.1 1 ^ 2)]
    have h7 : q.1 2 = 0 := by
      rcases mul_eq_zero.1 h6 with h | h
      · exact sq_eq_zero_iff.1 h
      · nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]
    refine ⟨h7, ?_, ?_⟩ <;> rw [h7] at hs <;> linarith
  · rintro ⟨h2, h0, h1⟩
    rw [h0, h1]
    norm_num

/-- The point of the shrunk pillowcase under a point of the torus. -/
def innerPillow (z : Circle × Circle) : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨(√2)⁻¹ • pillowVec z.1 z.2, by
    have h1 := circle_re_sq_add_im_sq z.1
    have h2 := circle_re_sq_add_im_sq z.2
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), norm_smul, mul_pow,
      norm_sq_pillowVec, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt zero_le_two]
    nlinarith [mul_le_one₀ (show (z.1 : ℂ).re ^ 2 ≤ 1 by nlinarith) (sq_nonneg (z.2 : ℂ).re)
      (show (z.2 : ℂ).re ^ 2 ≤ 1 by nlinarith)]⟩

/-- The shrunk pillowcase is a continuous image of the torus. -/
theorem continuous_innerPillow : Continuous innerPillow := by
  have hre : ∀ {f : Circle × Circle → Circle}, Continuous f → Continuous fun z => (f z : ℂ).re :=
    fun hf => Complex.continuous_re.comp (continuous_subtype_val.comp hf)
  have him : ∀ {f : Circle × Circle → Circle}, Continuous f → Continuous fun z => (f z : ℂ).im :=
    fun hf => Complex.continuous_im.comp (continuous_subtype_val.comp hf)
  exact ((continuous_vec (hre continuous_fst) (hre continuous_snd)
    ((him continuous_fst).mul (him continuous_snd))).const_smul (√2)⁻¹).subtype_mk _

/-- The shrunk pillowcase lies beneath the sphere. -/
theorem coe_innerPillow (z : Circle × Circle) :
    (innerPillow z).1 = pillowDepth (pillow z) • (pillow z).1 := by
  have hn : ‖pillowVec z.1 z.2‖ ≠ 0 := norm_ne_zero_iff.2 (pillowVec_ne_zero _ _)
  have hg : gauge (pillow z).1 = ‖pillowVec z.1 z.2‖⁻¹ := by
    rw [coe_pillow, gauge_smul (inv_nonneg.2 (norm_nonneg _)), gauge_pillowVec, mul_one]
  rw [pillowDepth, hg, coe_pillow, smul_smul]
  change (√2)⁻¹ • _ = _
  congr 1
  field_simp

/-- The points of the 3-sphere above and below the shrunk pillowcase, in coordinates. -/
theorem coe_hemisphere_innerPillow {e : ℝ} (he : e ^ 2 = 1) (x y : ℝ) :
    (hemisphere e he (innerPillow (Circle.exp (Real.pi * x), Circle.exp (Real.pi * y)))).1 =
      (√2)⁻¹ • !₂[Real.cos (Real.pi * x), Real.cos (Real.pi * y),
        e * √(1 - (Real.cos (Real.pi * x) * Real.cos (Real.pi * y)) ^ 2),
        Real.sin (Real.pi * x) * Real.sin (Real.pi * y)] := by
  have hre : ∀ u : ℝ, ((Circle.exp u : Circle) : ℂ).re = Real.cos u := fun u => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ∀ u : ℝ, ((Circle.exp u : Circle) : ℂ).im = Real.sin u := fun u => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hd : √(1 - ‖(innerPillow (Circle.exp (Real.pi * x), Circle.exp (Real.pi * y))).1‖ ^ 2) =
      (√2)⁻¹ * √(1 - (Real.cos (Real.pi * x) * Real.cos (Real.pi * y)) ^ 2) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by norm_num)]
    congr 1
    change 1 - ‖(√2)⁻¹ • pillowVec _ _‖ ^ 2 = _
    rw [norm_smul, mul_pow, norm_sq_pillowVec, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt zero_le_two, hre, hre]
    ring
  ext i
  fin_cases i
  · exact congrArg ((√2)⁻¹ * ·) (hre _)
  · exact congrArg ((√2)⁻¹ * ·) (hre _)
  · exact (congrArg (e * ·) hd).trans (mul_left_comm _ _ _)
  · exact congrArg ((√2)⁻¹ * ·) (congrArg₂ (· * ·) (him _) (him _))

/-! ### The arcs -/

/-- The two arcs on the shrunk pillowcase over the segments from `(0, 0)` to `(a, c)` and from
`(0, 1)` to `(a, c + 1)`. -/
def slopeArcs (a c : ℤ) : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, ∃ ε ∈ ({0, 1} : Set ℝ),
    x = innerPillow (Circle.exp (Real.pi * (a * t)), Circle.exp (Real.pi * (c * t + ε)))}

/-- The arcs of slope `(1, 0)` are the two chords. -/
theorem slopeArcs_one_zero : slopeArcs 1 0 = ballChords := by
  have hval : ∀ t ε : ℝ, Real.sin (Real.pi * ε) = 0 →
      (innerPillow (Circle.exp (Real.pi * ((1 : ℤ) * t)),
        Circle.exp (Real.pi * ((0 : ℤ) * t + ε)))).1 =
      vec (Real.cos (Real.pi * t) / √2) (Real.cos (Real.pi * ε) / √2) 0 := fun t ε hε => by
    ext i
    fin_cases i <;>
      simp [innerPillow, pillowVec, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hε,
        div_eq_inv_mul, -Complex.ofReal_mul]
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  ext x
  constructor
  · rintro ⟨t, -, ε, hε, rfl⟩
    have h : Real.sin (Real.pi * ε) = 0 ∧ Real.cos (Real.pi * ε) ^ 2 = 1 := by
      rcases hε with rfl | rfl <;> simp
    rw [ballChords, mem_preimage, hval t ε h.1, chords, mem_ofPred_eq, vec_apply_zero,
      vec_apply_one, vec_apply_two, div_pow, div_pow, hsq, h.2]
    exact ⟨rfl, rfl, by linarith [Real.cos_sq_le_one (Real.pi * t)]⟩
  · rintro ⟨h2, h1, h0⟩
    have h0' : (√2 * x.1 0) ^ 2 ≤ 1 := by
      rw [mul_pow, hsq]
      linarith
    have h1' : √2 * x.1 1 = 1 ∨ √2 * x.1 1 = -1 := by
      rw [← mul_self_eq_one_iff, ← sq, mul_pow, hsq]
      linarith
    obtain ⟨hl, hr⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h0')
    have hcos : Real.cos (Real.pi * (Real.arccos (√2 * x.1 0) / Real.pi)) = √2 * x.1 0 := by
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos hl hr]
    have hdiv : ∀ y : ℝ, √2 * y / √2 = y := fun y => by field_simp
    have ht : Real.arccos (√2 * x.1 0) / Real.pi ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
        (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩
    rcases h1' with h1' | h1'
    · refine ⟨_, ht, 0, by simp, Subtype.ext ?_⟩
      have e : 1 / √2 = x.1 1 := by rw [div_eq_iff (by positivity), mul_comm]; exact h1'.symm
      rw [hval _ 0 (by simp), hcos, hdiv, mul_zero, Real.cos_zero, e]
      exact (eq_vec x.1).trans (by rw [h2])
    · refine ⟨_, ht, 1, by simp, Subtype.ext ?_⟩
      have e : -1 / √2 = x.1 1 := by rw [div_eq_iff (by positivity), mul_comm]; exact h1'.symm
      rw [hval _ 1 (by simp), hcos, hdiv, mul_one, Real.cos_pi, e]
      exact (eq_vec x.1).trans (by rw [h2])

/-- For odd `a` the arcs of slope `(a, c)` in the lower half of the sphere are carried, with the
chords of the upper half fixed, to the image of the chords under the cone of a torus map. -/
theorem exists_isotopicB_refl_image_slopeArcs {a c : ℤ} (ha : Odd a) (hac : IsCoprime a c) :
    ∃ (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (b d : ℤ), h.IsotopicB (Homeomorph.refl _) ∧ IsTorusMap G a b c d ∧
        h '' (upper '' ballChords ∪ lower '' slopeArcs a c) =
          plat (Homeomorph.refl _) (Homeomorph.SphereCone.coneHomeomorph G) ∧
        (∀ q, h (upper q) = upper q) ∧
        ∀ y, SignType.sign ((h y).1 2) = SignType.sign (y.1 2) := by
  obtain ⟨b, d, hdet, hb⟩ : ∃ b d : ℤ, a * d - b * c = 1 ∧ Even b := by
    obtain ⟨u, v, huv⟩ := hac
    rcases Int.even_or_odd v with hv | hv
    · exact ⟨-v, u, by linarith, hv.neg⟩
    · exact ⟨a - v, u + c, by linarith, ha.sub_odd hv⟩
  have hd : Odd d := by
    have h : Odd (a * d) := by
      rw [show a * d = b * c + 1 by linarith]
      exact (hb.mul_right c).add_one
    exact (Int.odd_mul.1 h).2
  -- the torus map without translation
  obtain ⟨H, hH, hHb, hHp⟩ := exists_family_pillow (fun _ => torusFun a b c d 1 1)
    ((Continuous.prodMk (by fun_prop) (by fun_prop) : Continuous (torusFun a b c d 1 1)).comp
      continuous_snd)
    (fun _ => bijective_torusFun hdet) (fun _ => torusFun_inv (one_pow 2) (one_pow 2))
  let G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (H 0) (hHb 0))
      (hH.comp (Continuous.prodMk_right 0))
  have hGx : ∀ z, G (pillow z) = pillow (torusFun a b c d 1 1 z) := hHp 0
  have hG : IsTorusMap G a b c d := ⟨hdet, 1, 1, one_pow 2, one_pow 2, hGx⟩
  -- the change of depth
  obtain ⟨φ, hφb, hφ⟩ := exists_rayChange (ρ := pillowDepth) (ρ' := fun q => pillowDepth (G.symm q))
    continuous_pillowDepth (continuous_pillowDepth.comp G.symm.continuous) pillowDepth_pos
    (fun q => pillowDepth_pos _) pillowDepth_le_one (fun q => pillowDepth_le_one _) fun q => by
      rw [pillowDepth_eq_one_iff, pillowDepth_eq_one_iff]
      exact ⟨fun h => hG.symm.mapsTo_corners h, fun h => by
        simpa using hG.mapsTo_corners h⟩
  have hcone : ∀ z, φ (innerPillow (torusFun a b c d 1 1 z)) =
      Homeomorph.SphereCone.coneHomeomorph G (innerPillow z) := fun z => by
    have hpos := pillowDepth_pos (pillow z)
    have hn : ‖pillowDepth (pillow z) • (pillow z).1‖ = pillowDepth (pillow z) := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 (pillow z).2, mul_one, Real.norm_of_nonneg hpos.le]
    have h0 : pillowDepth (pillow z) • (pillow z).1 ≠ 0 :=
      smul_ne_zero hpos.ne' (ne_zero_of_mem_unit_sphere _)
    refine Subtype.ext ?_
    rw [hφ (pillow (torusFun a b c d 1 1 z)) _ (coe_innerPillow _), ← hGx, G.symm_apply_apply,
      Homeomorph.SphereCone.coneHomeomorph_apply, coe_innerPillow,
      Homeomorph.SphereCone.cone_of_ne_zero _ h0, hn]
    congr 3
    refine Subtype.ext ?_
    change _ = ‖pillowDepth (pillow z) • (pillow z).1‖⁻¹ • _
    rw [hn, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  have himg : φ '' slopeArcs a c =
      Homeomorph.SphereCone.coneHomeomorph G '' ballChords := by
    have htor : ∀ (t : ℝ), ∀ ε ∈ ({0, 1} : Set ℝ),
        torusFun a b c d 1 1 (Circle.exp (Real.pi * ((1 : ℤ) * t)),
          Circle.exp (Real.pi * ((0 : ℤ) * t + ε))) =
        (Circle.exp (Real.pi * (a * t)), Circle.exp (Real.pi * (c * t + ε))) := fun t ε hε => by
      obtain ⟨i, rfl⟩ := hb
      obtain ⟨j, rfl⟩ := hd
      have hw : Circle.exp (Real.pi * ε) * Circle.exp (Real.pi * ε) = 1 := by
        rw [← Circle.exp_add]
        rcases hε with rfl | rfl
        · simp
        · rw [mul_one, ← two_mul, Circle.exp_two_pi]
      have hpow : ∀ k : ℤ, Circle.exp (Real.pi * ((k : ℝ) * t)) =
          Circle.exp (Real.pi * t) ^ k := fun k => by
        rw [← Circle.exp_intCast_mul]
        congr 1
        ring
      simp only [torusFun, Int.cast_one, one_mul, Int.cast_zero, zero_mul, zero_add]
      rw [mul_add Real.pi, Circle.exp_add, hpow, hpow, zpow_add_one, two_mul, zpow_add, ← mul_zpow,
        zpow_add, ← mul_zpow, hw, one_zpow, one_zpow, mul_one, one_mul]
    rw [← slopeArcs_one_zero]
    ext x
    constructor
    · rintro ⟨_, ⟨t, ht, ε, hε, rfl⟩, rfl⟩
      exact ⟨_, ⟨t, ht, ε, hε, rfl⟩, by rw [← hcone, htor t ε hε]⟩
    · rintro ⟨_, ⟨t, ht, ε, hε, rfl⟩, rfl⟩
      exact ⟨_, ⟨t, ht, ε, hε, rfl⟩, by rw [← hcone, htor t ε hε]⟩
  obtain ⟨h, hh, hup, hlo⟩ := exists_isotopicB_refl_glue (Homeomorph.refl _) φ
    (A := Homeomorph.refl _) (fun q => rfl) hφb (Homeomorph.IsotopicB.refl _)
  refine ⟨h, G, b, d, hh, hG, ?_, hup, fun y => ?_⟩
  · rw [plat, image_union, image_image, image_image, ← himg]
    simp [hup, hlo, image_image]
  · rcases exists_upper_or_lower_eq y with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [hup]
      rfl
    by_cases hq : ‖q.1‖ = 1
    · obtain ⟨p, rfl⟩ : ∃ p, toBall p = q := ⟨⟨q.1, mem_sphere_zero_iff_norm.2 hq⟩, rfl⟩
      rw [hlo, hφb]
    · have hlt : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖x.1‖ ≠ 1 →
          SignType.sign ((lower x).1 2) = -1 := fun x hx => by
        have h1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) hx
        rw [hemisphere_apply_two, sign_neg]
        have h2 : 0 < √(1 - ‖x.1‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg x.1])
        linarith
      rw [hlo, hlt q hq, hlt]
      intro hx
      have h1 : φ q = toBall ⟨(φ q).1, mem_sphere_zero_iff_norm.2 hx⟩ := rfl
      rw [← hφb] at h1
      rw [φ.injective h1] at hq
      exact hq hx

end Knot.TwoBridgeCover
