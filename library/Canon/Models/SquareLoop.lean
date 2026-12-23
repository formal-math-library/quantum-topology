import Mathlib.Analysis.SpecialFunctions.Complex.Log

open Real Set Metric

namespace SquareLoop

/-- The point `(cos 2πt, sin 2πt)` of the round unit circle.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
noncomputable def circ (t : ℝ) : ℝ × ℝ := (cos (2 * π * t), sin (2 * π * t))

/-- The point `circ t` pushed radially onto the unit sphere of the sup norm, the boundary of the
square `[-1, 1]²`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
noncomputable def sq (t : ℝ) : ℝ × ℝ := ‖circ t‖⁻¹ • circ t

/-- The round circle misses the origin.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem norm_circ_pos (t : ℝ) : 0 < ‖circ t‖ := by
  refine norm_pos_iff.2 fun h ↦ ?_
  have h1 : cos (2 * π * t) = 0 := congrArg Prod.fst h
  have h2 : sin (2 * π * t) = 0 := congrArg Prod.snd h
  have := sin_sq_add_cos_sq (2 * π * t)
  rw [h1, h2] at this
  norm_num at this

/-- The round circle is continuous.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem continuous_circ : Continuous circ := by unfold circ; fun_prop

/-- The square loop is continuous.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem continuous_sq : Continuous sq :=
  ((continuous_norm.comp continuous_circ).inv₀ fun t ↦ (norm_circ_pos t).ne').smul
    continuous_circ

/-- The square loop has period `1`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem sq_add_one (t : ℝ) : sq (t + 1) = sq t := by
  have h : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
  simp only [sq, circ, h, cos_add_two_pi, sin_add_two_pi]

/-- The square loop lies on the unit sphere of the sup norm.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem norm_sq (t : ℝ) : ‖sq t‖ = 1 := by
  rw [sq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_circ_pos t).ne']

/-- The round circle is injective on `[0, 1)`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem circ_injOn : InjOn circ (Ico 0 1) := by
  intro t ht t' ht' h
  simp only [mem_Ico] at ht ht'
  simp only [circ, Prod.mk.injEq] at h
  have he : Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * π * t' : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, h.1, h.2]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have him := congrArg Complex.im hn
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.mul_im, Complex.mul_re,
    Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero,
    zero_mul, add_zero, Complex.I_im, mul_one, Complex.I_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, sub_self] at him
  have h0 : (2 * π) * (t - t' - n) = 0 := by linear_combination him
  have htt : t - t' - n = 0 := (mul_eq_zero.1 h0).resolve_left (by positivity)
  have hn1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  have hn2 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
  have : n = 0 := by omega
  subst this
  simpa only [Int.cast_zero, sub_zero, sub_eq_zero] using htt

/-- The square loop is injective on `[0, 1)`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem sq_injOn : InjOn sq (Ico 0 1) := by
  intro t ht t' ht' h
  refine circ_injOn ht ht' ?_
  have ha := norm_circ_pos t
  have hb := norm_circ_pos t'
  have h1 : ‖circ t‖⁻¹ * cos (2 * π * t) = ‖circ t'‖⁻¹ * cos (2 * π * t') :=
    congrArg Prod.fst h
  have h2 : ‖circ t‖⁻¹ * sin (2 * π * t) = ‖circ t'‖⁻¹ * sin (2 * π * t') :=
    congrArg Prod.snd h
  have hx := inv_pos.2 ha
  have hy := inv_pos.2 hb
  have e1 := sin_sq_add_cos_sq (2 * π * t)
  have e2 := sin_sq_add_cos_sq (2 * π * t')
  have hsq : ‖circ t‖⁻¹ ^ 2 = ‖circ t'‖⁻¹ ^ 2 := by
    have : (‖circ t‖⁻¹ * cos (2 * π * t)) ^ 2 + (‖circ t‖⁻¹ * sin (2 * π * t)) ^ 2 =
        (‖circ t'‖⁻¹ * cos (2 * π * t')) ^ 2 + (‖circ t'‖⁻¹ * sin (2 * π * t')) ^ 2 := by
      rw [h1, h2]
    linear_combination this - ‖circ t‖⁻¹ ^ 2 * e1 + ‖circ t'‖⁻¹ ^ 2 * e2
  have hxy : ‖circ t‖⁻¹ = ‖circ t'‖⁻¹ := by
    nlinarith [sq_nonneg (‖circ t‖⁻¹ - ‖circ t'‖⁻¹), sq_nonneg (‖circ t‖⁻¹ + ‖circ t'‖⁻¹)]
  rw [hxy] at h1 h2
  simp only [circ, Prod.mk.injEq]
  exact ⟨mul_left_cancel₀ hy.ne' h1, mul_left_cancel₀ hy.ne' h2⟩

/-- Every point of the unit sphere of the sup norm is on the square loop.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem exists_sq_eq {u : ℝ × ℝ} (hu : ‖u‖ = 1) : ∃ t, sq t = u := by
  set z : ℂ := ⟨u.1, u.2⟩ with hzdef
  have hz : z ≠ 0 := by
    intro h
    have h1 : u.1 = 0 := congrArg Complex.re h
    have h2 : u.2 = 0 := congrArg Complex.im h
    have : u = 0 := Prod.ext h1 h2
    rw [this, norm_zero] at hu
    exact zero_ne_one hu
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  refine ⟨Complex.arg z / (2 * π), ?_⟩
  have harg : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by
    field_simp
  have hc : circ (Complex.arg z / (2 * π)) = ‖z‖⁻¹ • u := by
    simp only [circ, harg, Complex.cos_arg hz, Complex.sin_arg]
    ext <;> simp [z, div_eq_inv_mul]
  rw [sq, hc, norm_smul, hu, norm_inv, norm_norm, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ hzn.ne', one_smul]

/-- The square loop sweeps exactly the unit sphere of the sup norm.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem range_sq : range sq = sphere 0 1 := by
  ext u
  simp only [mem_range, mem_sphere_zero_iff_norm]
  exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ norm_sq t, exists_sq_eq⟩

/-- The square annulus swept by the loop: the point at parameter `(t, s)`, of sup distance
`m + w s` from the centre `c`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
noncomputable def sweep (c : ℝ × ℝ) (m w : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  c + (m + w * q.2) • sq q.1

/-- The sweep is continuous.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem continuous_sweep (c : ℝ × ℝ) (m w : ℝ) : Continuous (sweep c m w) :=
  continuous_const.add ((continuous_const.add (continuous_const.mul continuous_snd)).smul
    (continuous_sq.comp continuous_fst))

/-- The sweep has period `1` in its first variable.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem sweep_add_one (c : ℝ × ℝ) (m w t s : ℝ) :
    sweep c m w (t + 1, s) = sweep c m w (t, s) := by
  simp only [sweep, sq_add_one]

/-- The sup distance of a swept point from the centre.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem norm_sweep_sub {c : ℝ × ℝ} {m w : ℝ} {q : ℝ × ℝ} (h : 0 ≤ m + w * q.2) :
    ‖sweep c m w q - c‖ = m + w * q.2 := by
  rw [sweep, add_sub_cancel_left, norm_smul, norm_sq, mul_one, Real.norm_of_nonneg h]

/-- The sweep is injective on `[0, 1) × [-1, 1]` when `0 < w < m`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem sweep_injOn {c : ℝ × ℝ} {m w : ℝ} (hw : 0 < w) (hm : w < m) :
    InjOn (sweep c m w) (Ico 0 1 ×ˢ Icc (-1) 1) := by
  rintro ⟨t, s⟩ ⟨ht, hs⟩ ⟨t', s'⟩ ⟨ht', hs'⟩ h
  simp only [mem_Icc] at hs hs'
  have hr : 0 < m + w * s := by nlinarith
  have hr' : 0 < m + w * s' := by nlinarith
  have hn : ‖sweep c m w (t, s) - c‖ = ‖sweep c m w (t', s') - c‖ := by rw [h]
  rw [norm_sweep_sub hr.le, norm_sweep_sub hr'.le] at hn
  have hss : s = s' := by
    have : w * (s - s') = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hw.ne')
  subst hss
  simp only [sweep, add_right_inj] at h
  have htt : t = t' := sq_injOn ht ht' (smul_right_injective _ hr.ne' h)
  rw [htt]

/-- The sweep of `univ × [-1, 1]` is the square annulus `m - w ≤ ‖p - c‖ ≤ m + w`, for
`0 < w < m`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem image_sweep {c : ℝ × ℝ} {m w : ℝ} (hw : 0 < w) (hm : w < m) :
    sweep c m w '' (univ ×ˢ Icc (-1) 1) = {p | m - w ≤ ‖p - c‖ ∧ ‖p - c‖ ≤ m + w} := by
  ext p
  simp only [mem_image, mem_prod, mem_univ, true_and, mem_Icc, mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨t, s, hs, rfl⟩
    have hr : 0 ≤ m + w * s := by nlinarith
    rw [norm_sweep_sub (q := (t, s)) hr]
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    have hpos : 0 < ‖p - c‖ := by linarith
    obtain ⟨t, ht⟩ := exists_sq_eq (u := ‖p - c‖⁻¹ • (p - c)) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne'])
    refine ⟨t, (‖p - c‖ - m) / w, ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hw]; linarith
    · rw [div_le_iff₀ hw]; linarith
    · have : m + w * ((‖p - c‖ - m) / w) = ‖p - c‖ := by field_simp; ring
      simp only [sweep, this, ht, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul,
        add_sub_cancel]

end SquareLoop
