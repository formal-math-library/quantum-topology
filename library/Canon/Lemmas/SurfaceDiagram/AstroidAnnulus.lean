/-
The map of the plane into the half-plane swept out by shrinking astroids.
-/
import Canon.Lemmas.SurfaceDiagram.Astroid
import Canon.Lemmas.SurfaceDiagram.RoundAnnulus

/-!
# Shrinking astroids

The astroids `(2 + r cos³ 2πs, r sin³ 2πs)` of the sizes `r = 1 / (1 + t ^ 2)` sweep out a map
of the plane into the closed half-plane `EuclideanHalfSpace 2`.  The map is smooth, has period
`1` in `s`, and on the strip `0 ≤ t ≤ 1` it takes the same value at two points only if they have
the same `t` and their `s` differ by an integer.  Its level `0` is the astroid of
`Canon.Lemmas.SurfaceDiagram.Astroid`, a closed curve with four cusps, so the map is not an
immersion of the strip: it shows that the immersion clause in the smooth annulus between two
curves cannot be left out.  The file does not import the notions of
`Canon.Surface.SmoothPrimitive`.

## Main results

* `Skein.SurfaceDiagram.contMDiff_astroidAnnulus`, `astroidAnnulus_add_one`,
  `eq_of_astroidAnnulus_eq`: the map is smooth, periodic, and injective modulo the period on the
  strip.
* `Skein.SurfaceDiagram.range_astroidAnnulus_zero`, `range_astroidAnnulus_one`: its level `0` is
  the astroid, its level `1` the astroid of half the size.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.SurfaceDiagram

/-- The map of the plane into the half-plane swept out by the astroids about `(2, 0)` of the
sizes `1 / (1 + t ^ 2)`: the point of parameters `(s, t)` is
`(2 + r cos³ 2πs, r sin³ 2πs)` with `r = 1 / (1 + t ^ 2)`. -/
def astroidAnnulus (q : ℝ × ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[2 + tangentRadius q.2 * Real.cos (2 * Real.pi * q.1) ^ 3,
      tangentRadius q.2 * Real.sin (2 * Real.pi * q.1) ^ 3], by
    have h := neg_one_le_cos_pow_three (2 * Real.pi * q.1)
    have h1 := tangentRadius_pos q.2
    have h2 := tangentRadius_le_one q.2
    simp only [Matrix.cons_val_zero]
    nlinarith [mul_nonneg h1.le (by linarith : (0 : ℝ) ≤ Real.cos (2 * Real.pi * q.1) ^ 3 + 1)]⟩

/-- The point of the plane under the point of parameters `(s, t)`. -/
theorem astroidAnnulus_val (q : ℝ × ℝ) :
    (astroidAnnulus q).1 =
      !₂[2 + tangentRadius q.2 * Real.cos (2 * Real.pi * q.1) ^ 3,
        tangentRadius q.2 * Real.sin (2 * Real.pi * q.1) ^ 3] :=
  rfl

/-- The first coordinate of the point of parameters `(s, t)`. -/
theorem astroidAnnulus_apply_zero (q : ℝ × ℝ) :
    (astroidAnnulus q).1 0 = 2 + tangentRadius q.2 * Real.cos (2 * Real.pi * q.1) ^ 3 :=
  rfl

/-- The second coordinate of the point of parameters `(s, t)`. -/
theorem astroidAnnulus_apply_one (q : ℝ × ℝ) :
    (astroidAnnulus q).1 1 = tangentRadius q.2 * Real.sin (2 * Real.pi * q.1) ^ 3 :=
  rfl

/-- The map swept out by the shrinking astroids is smooth. -/
theorem contMDiff_astroidAnnulus : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ astroidAnnulus := by
  have hρ : ContDiff ℝ ∞ tangentRadius :=
    contDiff_const.div (by fun_prop) fun t => by positivity
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => (astroidAnnulus q).1 := by
    simp only [astroidAnnulus_val]
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_const.add ((hρ.comp contDiff_snd).mul
        ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).pow 3))
    · exact (hρ.comp contDiff_snd).mul
        ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).pow 3)
  refine ((ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)).comp_contMDiff h.contMDiff
    fun q => ?_).congr fun q => ?_
  · exact ⟨astroidAnnulus q, rfl⟩
  · exact ((𝓡∂ 2).left_inv (astroidAnnulus q)).symm

/-- The map swept out by the shrinking astroids has period `1` in the first variable. -/
theorem astroidAnnulus_add_one (s t : ℝ) : astroidAnnulus (s + 1, t) = astroidAnnulus (s, t) := by
  apply Subtype.ext
  rw [astroidAnnulus_val, astroidAnnulus_val]
  simp only [mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- If the points `(r c³, r s³)` and `(r' c'³, r' s'³)` of two astroids about the origin, of
sizes `r` and `r' > 0`, are equal, where `c² + s² = c'² + s'² = 1`, then `r ≤ r'`. -/
theorem size_le_of_astroid_eq {r r' c s c' s' : ℝ} (hr' : 0 < r')
    (h1 : c ^ 2 + s ^ 2 = 1) (h1' : c' ^ 2 + s' ^ 2 = 1) (hc : r * c ^ 3 = r' * c' ^ 3)
    (hs : r * s ^ 3 = r' * s' ^ 3) : r ≤ r' := by
  by_contra hlt
  rw [not_le] at hlt
  have hA : c ^ 2 ≤ c' ^ 2 := by
    by_contra hA
    rw [not_le] at hA
    have h3 : (c' ^ 2) ^ 3 < (c ^ 2) ^ 3 := pow_lt_pow_left₀ hA (sq_nonneg c') (by norm_num)
    have h4 : (r * c ^ 3) ^ 2 = (r' * c' ^ 3) ^ 2 := by rw [hc]
    have h5 : r' ^ 2 < r ^ 2 := pow_lt_pow_left₀ hlt hr'.le (by norm_num)
    have h6 : 0 < (c ^ 2) ^ 3 := lt_of_le_of_lt (pow_nonneg (sq_nonneg c') 3) h3
    nlinarith [mul_pos (sub_pos.2 h5) h6, mul_pos (pow_pos hr' 2) (sub_pos.2 h3)]
  have hB : s ^ 2 ≤ s' ^ 2 := by
    by_contra hB
    rw [not_le] at hB
    have h3 : (s' ^ 2) ^ 3 < (s ^ 2) ^ 3 := pow_lt_pow_left₀ hB (sq_nonneg s') (by norm_num)
    have h4 : (r * s ^ 3) ^ 2 = (r' * s' ^ 3) ^ 2 := by rw [hs]
    have h5 : r' ^ 2 < r ^ 2 := pow_lt_pow_left₀ hlt hr'.le (by norm_num)
    have h6 : 0 < (s ^ 2) ^ 3 := lt_of_le_of_lt (pow_nonneg (sq_nonneg s') 3) h3
    nlinarith [mul_pos (sub_pos.2 h5) h6, mul_pos (pow_pos hr' 2) (sub_pos.2 h3)]
  have hcc : c ^ 2 = c' ^ 2 := by linarith
  have hss : s ^ 2 = s' ^ 2 := by linarith
  have h5 : r' ^ 2 < r ^ 2 := pow_lt_pow_left₀ hlt hr'.le (by norm_num)
  have h4 : (r * c ^ 3) ^ 2 = (r' * c' ^ 3) ^ 2 := by rw [hc]
  have h4' : (r * s ^ 3) ^ 2 = (r' * s' ^ 3) ^ 2 := by rw [hs]
  have hc0 : (r ^ 2 - r' ^ 2) * (c ^ 2) ^ 3 = 0 := by
    have : (c' ^ 2) ^ 3 = (c ^ 2) ^ 3 := by rw [hcc]
    nlinarith
  have hs0 : (r ^ 2 - r' ^ 2) * (s ^ 2) ^ 3 = 0 := by
    have : (s' ^ 2) ^ 3 = (s ^ 2) ^ 3 := by rw [hss]
    nlinarith
  have hne : r ^ 2 - r' ^ 2 ≠ 0 := (sub_pos.2 h5).ne'
  have hc2 : c ^ 2 = 0 := by
    have := (mul_eq_zero.1 hc0).resolve_left hne
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  have hs2 : s ^ 2 = 0 := by
    have := (mul_eq_zero.1 hs0).resolve_left hne
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  linarith

/-- On the strip `ℝ × [0, 1]` the map swept out by the shrinking astroids is injective modulo the
period: two points with the same image have the same second parameter, and first parameters that
differ by an integer. -/
theorem eq_of_astroidAnnulus_eq {s s' t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht' : t' ∈ Set.Icc (0 : ℝ) 1) (h : astroidAnnulus (s, t) = astroidAnnulus (s', t')) :
    t = t' ∧ ∃ k : ℤ, s' = s + k := by
  have h0 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 0) h
  have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) h
  simp only [astroidAnnulus_apply_zero, astroidAnnulus_apply_one] at h0 h1
  have h0' := add_left_cancel h0
  have hsc := Real.cos_sq_add_sin_sq (2 * Real.pi * s)
  have hsc' := Real.cos_sq_add_sin_sq (2 * Real.pi * s')
  have hr : tangentRadius t = tangentRadius t' :=
    le_antisymm
      (size_le_of_astroid_eq (tangentRadius_pos t') hsc hsc' h0' h1)
      (size_le_of_astroid_eq (tangentRadius_pos t) hsc' hsc h0'.symm h1.symm)
  obtain rfl := injOn_tangentRadius ht ht' hr
  refine ⟨rfl, exists_int_of_astroidParam_eq (Subtype.ext ?_)⟩
  rw [astroidParam_val, astroidParam_val]
  have hpos := (tangentRadius_pos t).ne'
  rw [mul_left_cancel₀ hpos h0', mul_left_cancel₀ hpos h1]

/-- The level `0` of the shrinking astroids is the astroid `(2 + cos³ t, sin³ t)`. -/
theorem range_astroidAnnulus_zero :
    (Set.range fun s => astroidAnnulus (s, 0)) =
      {x : EuclideanHalfSpace 2 |
        ∃ t : ℝ, x.1 0 = 2 + Real.cos t ^ 3 ∧ x.1 1 = Real.sin t ^ 3} := by
  rw [← astroid_eq]
  have h : (fun s => astroidAnnulus (s, 0)) = astroidParam := by
    funext s
    apply Subtype.ext
    rw [astroidAnnulus_val, astroidParam_val]
    simp [tangentRadius]
  rw [h]
  rfl

/-- The level `1` of the shrinking astroids is the astroid of half the size,
`(2 + cos³ t / 2, sin³ t / 2)`. -/
theorem range_astroidAnnulus_one :
    (Set.range fun s => astroidAnnulus (s, 1)) =
      {x : EuclideanHalfSpace 2 |
        ∃ t : ℝ, x.1 0 = 2 + Real.cos t ^ 3 / 2 ∧ x.1 1 = Real.sin t ^ 3 / 2} := by
  have hr : tangentRadius 1 = 1 / 2 := by norm_num [tangentRadius]
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨2 * Real.pi * s, ?_, ?_⟩
    · rw [astroidAnnulus_apply_zero, hr]
      ring
    · rw [astroidAnnulus_apply_one, hr]
      ring
  · rintro ⟨t, h0, h1⟩
    refine ⟨t / (2 * Real.pi), Subtype.ext ?_⟩
    have ht : 2 * Real.pi * (t / (2 * Real.pi)) = t := by
      field_simp
    ext i
    fin_cases i
    · change (astroidAnnulus (t / (2 * Real.pi), 1)).1 0 = x.1 0
      rw [astroidAnnulus_apply_zero, hr, h0, ht]
      ring
    · change (astroidAnnulus (t / (2 * Real.pi), 1)).1 1 = x.1 1
      rw [astroidAnnulus_apply_one, hr, h1, ht]
      ring

end Skein.SurfaceDiagram
