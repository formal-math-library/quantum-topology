import Canon.Models.Trefoil.R3.Statement

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace TrefoilR3.SphereMaps

open TrefoilR3

/-- The first complex coordinate `x₀ + i x₁` of a point of `S³`. -/
def cA (x : 𝕊³) : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩

/-- The second complex coordinate `x₂ + i x₃` of a point of `S³`. -/
def cB (x : 𝕊³) : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩

/-- The involution `v ↦ i v̄` of the complex plane. -/
def kap (v : ℂ) : ℂ := Complex.I * (starRingEnd ℂ) v

/-- For `m` real and `v` on the unit circle, `‖v − m‖ = ‖1 − m v‖`. -/
theorem norm_sub_real_eq (m : ℝ) (v : Circle) : ‖(v : ℂ) - m‖ = ‖1 - (m : ℂ) * v‖ := by
  have hv := Circle.normSq_coe v
  rw [Complex.normSq_apply] at hv
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im]
  linear_combination (1 - m ^ 2) * hv

/-- For `|m| < 1` and `v` on the unit circle, `1 − m v ≠ 0`. -/
theorem one_sub_mul_ne_zero {m : ℝ} (hm : |m| < 1) (v : Circle) : 1 - (m : ℂ) * v ≠ 0 := by
  intro h
  have h1 : (m : ℂ) * v = 1 := by linear_combination -h
  have h2 := congrArg norm h1
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_one] at h2
  linarith

/-- The Blaschke factor `v ↦ (v − m)/(1 − m v)` as a map of the circle to itself. -/
def blaschkeFun (m : ℝ) (hm : |m| < 1) (v : Circle) : Circle :=
  ⟨((v : ℂ) - m) / (1 - (m : ℂ) * v), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, norm_sub_real_eq, div_self (norm_ne_zero_iff.2 (one_sub_mul_ne_zero hm v))])⟩

/-- The value of the Blaschke factor as a complex number. -/
theorem coe_blaschkeFun (m : ℝ) (hm : |m| < 1) (v : Circle) :
    (blaschkeFun m hm v : ℂ) = ((v : ℂ) - m) / (1 - (m : ℂ) * v) := rfl

/-- The Blaschke factor with parameter `−m` undoes the one with parameter `m`. -/
theorem blaschkeFun_neg_blaschkeFun (m : ℝ) (hm : |m| < 1) (hm' : |-m| < 1) (v : Circle) :
    blaschkeFun (-m) hm' (blaschkeFun m hm v) = v := by
  apply Subtype.ext
  show (((blaschkeFun m hm v : ℂ)) - ((-m : ℝ) : ℂ)) / (1 - ((-m : ℝ) : ℂ) * blaschkeFun m hm v)
    = v
  rw [coe_blaschkeFun]
  have hd := one_sub_mul_ne_zero hm v
  have hm2 : (1 : ℂ) - (m : ℂ) ^ 2 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.zero_re] at h'
    have : m ^ 2 < 1 := by
      have := sq_abs m
      nlinarith [abs_nonneg m]
    linarith
  have e1 : ((v : ℂ) - m) / (1 - (m : ℂ) * v) - ((-m : ℝ) : ℂ)
      = v * ((1 - (m : ℂ) ^ 2) / (1 - (m : ℂ) * v)) := by
    rw [mul_div_assoc', eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
    push_cast
    ring
  have e2 : 1 - ((-m : ℝ) : ℂ) * (((v : ℂ) - m) / (1 - (m : ℂ) * v))
      = (1 - (m : ℂ) ^ 2) / (1 - (m : ℂ) * v) := by
    rw [eq_div_iff hd, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hd]
    push_cast
    ring
  rw [e1, e2]
  exact mul_div_cancel_right₀ _ (div_ne_zero hm2 hd)

/-- The Blaschke factor `v ↦ (v − m)/(1 − m v)`, `|m| < 1`, as a homeomorphism of the circle. -/
def blaschkeHomeo (m : ℝ) (hm : |m| < 1) : Circle ≃ₜ Circle where
  toFun := blaschkeFun m hm
  invFun := blaschkeFun (-m) (by rwa [abs_neg])
  left_inv v := blaschkeFun_neg_blaschkeFun m hm _ v
  right_inv v := by
    have h := blaschkeFun_neg_blaschkeFun (-m) (by rwa [abs_neg]) (by rwa [neg_neg]) v
    simpa only [neg_neg] using h
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.sub continuous_const).div
      (continuous_const.sub (continuous_const.mul continuous_subtype_val))
      (fun v => one_sub_mul_ne_zero hm v)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.sub continuous_const).div
      (continuous_const.sub (continuous_const.mul continuous_subtype_val))
      (fun v => one_sub_mul_ne_zero (by rwa [abs_neg]) v)

/-- The map `v ↦ i v̄` keeps the unit circle. -/
theorem kap_mem (v : Circle) : kap v ∈ Submonoid.unitSphere ℂ := by
  refine mem_sphere_zero_iff_norm.2 ?_
  rw [kap, norm_mul, Complex.norm_I, Complex.norm_conj, Circle.norm_coe, one_mul]

/-- The map `v ↦ i v̄` applied twice is the identity. -/
theorem kap_kap (v : ℂ) : kap (kap v) = v := by
  simp only [kap, map_mul, Complex.conj_I, Complex.conj_conj]
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- The involution `v ↦ i v̄` as a homeomorphism of the circle. -/
def kapHomeo : Circle ≃ₜ Circle where
  toFun v := ⟨kap v, kap_mem v⟩
  invFun v := ⟨kap v, kap_mem v⟩
  left_inv v := Subtype.ext (kap_kap v)
  right_inv v := Subtype.ext (kap_kap v)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.mul (Complex.continuous_conj.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.mul (Complex.continuous_conj.comp continuous_subtype_val)

/-- The modulus `m₀ = 2 − √3` has absolute value below one. -/
theorem abs_m0_lt_one : |m0| < 1 := by
  rw [abs_of_pos pin_m0.1]
  exact pin_m0.2.1

/-- (H2) The map `v ↦ (κ v − m₀)/(1 − m₀ κ v)` is a homeomorphism of the circle. -/
theorem exists_blaschke_kap :
    ∃ φ : Circle ≃ₜ Circle, ∀ v : Circle, (φ v : ℂ) = (kap v - m0) / (1 - m0 * kap v) :=
  ⟨kapHomeo.trans (blaschkeHomeo m0 abs_m0_lt_one), fun _ => rfl⟩

section Normalize

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An invertible linear map sends a point of the unit sphere to a nonzero vector. -/
theorem map_sphere_ne_zero (L : E ≃L[ℝ] E) (x : Metric.sphere (0 : E) 1) : L x ≠ 0 :=
  (L.map_eq_zero_iff).not.2 (ne_zero_of_mem_unit_sphere x)

/-- Normalizing a positive multiple of a vector gives the normalized vector. -/
theorem normalize_smul {c : ℝ} (hc : 0 < c) (v : E) : ‖c • v‖⁻¹ • (c • v) = ‖v‖⁻¹ • v := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ hc.ne', one_mul]

/-- The normalized image of a point of the unit sphere under an invertible linear map. -/
def normalizeFun (L : E ≃L[ℝ] E) (x : Metric.sphere (0 : E) 1) : Metric.sphere (0 : E) 1 :=
  ⟨‖L x‖⁻¹ • L x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (map_sphere_ne_zero L x))⟩

/-- Normalizing after the inverse map undoes the normalized map. -/
theorem normalizeFun_symm (L : E ≃L[ℝ] E) (x : Metric.sphere (0 : E) 1) :
    normalizeFun L.symm (normalizeFun L x) = x := by
  apply Subtype.ext
  have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have hc : 0 < ‖L x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (map_sphere_ne_zero L x))
  show ‖L.symm (‖L x‖⁻¹ • L x)‖⁻¹ • L.symm (‖L x‖⁻¹ • L x) = x
  rw [map_smul, L.symm_apply_apply, normalize_smul hc, hx, inv_one, one_smul]

/-- The continuity of the normalized map. -/
theorem continuous_normalizeFun (L : E ≃L[ℝ] E) : Continuous (normalizeFun L) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun x : Metric.sphere (0 : E) 1 => L x :=
    L.continuous.comp continuous_subtype_val
  exact (h1.norm.inv₀ fun x => norm_ne_zero_iff.2 (map_sphere_ne_zero L x)).smul h1

/-- The map `x ↦ L x / ‖L x‖` of the unit sphere, for `L` invertible linear, as a
homeomorphism. -/
def normalizeHomeo (L : E ≃L[ℝ] E) : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1 where
  toFun := normalizeFun L
  invFun := normalizeFun L.symm
  left_inv := normalizeFun_symm L
  right_inv x := by simpa using normalizeFun_symm L.symm x
  continuous_toFun := continuous_normalizeFun L
  continuous_invFun := continuous_normalizeFun L.symm

end Normalize

/-- The linear map `diag (1, 1, √3, √3)` of `ℝ⁴` with its inverse. -/
def stretchLin : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := !₂[x 0, x 1, √3 * x 2, √3 * x 3]
  invFun y := !₂[y 0, y 1, (√3)⁻¹ * y 2, (√3)⁻¹ * y 3]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv x := by
    have h : √3 ≠ 0 := by positivity
    ext i
    fin_cases i <;> simp [h]
  right_inv y := by
    have h : √3 ≠ 0 := by positivity
    ext i
    fin_cases i <;> simp [h]

/-- The value of the linear map `diag (1, 1, √3, √3)`. -/
theorem stretchLin_apply (x : EuclideanSpace ℝ (Fin 4)) :
    stretchLin x = !₂[x 0, x 1, √3 * x 2, √3 * x 3] := rfl

/-- The stretch `x ↦ L x / ‖L x‖` of `S³`, `L = diag (1, 1, √3, √3)`. -/
def stretchHomeo : 𝕊³ ≃ₜ 𝕊³ := normalizeHomeo (LinearEquiv.toContinuousLinearEquiv stretchLin)

/-- The value of the stretch as a vector of `ℝ⁴`. -/
theorem coe_stretchHomeo (x : 𝕊³) :
    (stretchHomeo x : EuclideanSpace ℝ (Fin 4)) = ‖stretchLin x‖⁻¹ • stretchLin x := rfl

/-- (H3) The stretch `x ↦ L x / ‖L x‖`, `L = diag (1, 1, √3, √3)`, carries the torus
`‖cA‖² = 3/4` of `S³` to the Clifford torus, scaling `cA` by `√(2/3)` and `cB` by `√2`. -/
theorem exists_stretch : ∃ N : 𝕊³ ≃ₜ 𝕊³, ∀ x, ‖cA x‖ ^ 2 = 3 / 4 →
    cA (N x) = ((√(2 / 3) : ℝ) : ℂ) * cA x ∧ cB (N x) = ((√2 : ℝ) : ℂ) * cB x := by
  refine ⟨stretchHomeo, fun x hx => ?_⟩
  have h1 : ‖(x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]
  rw [norm_sq_four] at h1
  have hA : (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2
      = 3 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply] at hx
    change (x : EuclideanSpace ℝ (Fin 4)) 0 * (x : EuclideanSpace ℝ (Fin 4)) 0
      + (x : EuclideanSpace ℝ (Fin 4)) 1 * (x : EuclideanSpace ℝ (Fin 4)) 1 = 3 / 4 at hx
    linear_combination hx
  have h3 := sqrt3_sq
  have hL : ‖stretchLin x‖ = √(3 / 2) := by
    have hpos : 0 < ‖stretchLin x‖ := norm_pos_iff.2
      (map_sphere_ne_zero (LinearEquiv.toContinuousLinearEquiv stretchLin) x)
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos hpos, ← sq, norm_sq_four, stretchLin_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    linear_combination ((x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2
      + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) * h3 + 3 * h1 - 2 * hA
  have e1 : (√(3 / 2))⁻¹ = √(2 / 3) := by
    rw [← Real.sqrt_inv]
    norm_num
  have e2 : √(2 / 3) * √3 = √2 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hN : ∀ i, (stretchHomeo x : EuclideanSpace ℝ (Fin 4)) i
      = √(2 / 3) * stretchLin x i := by
    intro i
    rw [coe_stretchHomeo, hL, e1]
    rfl
  constructor
  · apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact hN 0
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact hN 1
  · apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      change (stretchHomeo x : EuclideanSpace ℝ (Fin 4)) 2 = _
      rw [hN, ← e2, mul_assoc]
      rfl
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      change (stretchHomeo x : EuclideanSpace ℝ (Fin 4)) 3 = _
      rw [hN, ← e2, mul_assoc]
      rfl

/-- The direction `b / ‖b‖` of a nonzero complex number, as a point of the circle. -/
def dirC (b : ℂ) (hb : b ≠ 0) : Circle :=
  ⟨b / (‖b‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hb)])⟩

/-- A nonzero complex number is its norm times its direction. -/
theorem eq_norm_mul_dirC (b : ℂ) (hb : b ≠ 0) : b = (‖b‖ : ℂ) * (dirC b hb : ℂ) := by
  have h : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hb)
  show b = (‖b‖ : ℂ) * (b / (‖b‖ : ℂ))
  rw [mul_div_cancel₀ _ h]

/-- The twist of the plane by a homeomorphism `φ` of the circle: `b ↦ ‖b‖ φ (b/‖b‖)`,
`0 ↦ 0`. -/
def twistC (φ : Circle ≃ₜ Circle) (b : ℂ) : ℂ :=
  if hb : b = 0 then 0 else (‖b‖ : ℂ) * (φ (dirC b hb) : ℂ)

/-- The twist fixes the origin. -/
theorem twistC_zero (φ : Circle ≃ₜ Circle) : twistC φ 0 = 0 := dif_pos rfl

/-- The twist at a nonzero point. -/
theorem twistC_of_ne (φ : Circle ≃ₜ Circle) (b : ℂ) (hb : b ≠ 0) :
    twistC φ b = (‖b‖ : ℂ) * (φ (dirC b hb) : ℂ) := dif_neg hb

/-- The twist sends `r v`, `r > 0`, `v` on the circle, to `r φ(v)`. -/
theorem twistC_mul (φ : Circle ≃ₜ Circle) {r : ℝ} (hr : 0 < r) (v : Circle) :
    twistC φ ((r : ℂ) * v) = (r : ℂ) * (φ v : ℂ) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hb : (r : ℂ) * v ≠ 0 := mul_ne_zero hr' (Circle.coe_ne_zero v)
  have hn : ‖(r : ℂ) * v‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hd : dirC _ hb = v := by
    apply Subtype.ext
    show (r : ℂ) * v / (‖(r : ℂ) * v‖ : ℂ) = v
    rw [hn, mul_div_cancel_left₀ _ hr']
  rw [twistC_of_ne φ _ hb, hd, hn]

/-- The twist keeps the norm. -/
theorem norm_twistC (φ : Circle ≃ₜ Circle) (b : ℂ) : ‖twistC φ b‖ = ‖b‖ := by
  by_cases hb : b = 0
  · rw [hb, twistC_zero]
  · rw [twistC_of_ne φ b hb, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]

/-- The twist by `φ⁻¹` undoes the twist by `φ`. -/
theorem twistC_symm (φ : Circle ≃ₜ Circle) (b : ℂ) : twistC φ.symm (twistC φ b) = b := by
  by_cases hb : b = 0
  · rw [hb, twistC_zero, twistC_zero]
  · rw [twistC_of_ne φ b hb, twistC_mul φ.symm (norm_pos_iff.2 hb),
      Homeomorph.symm_apply_apply, ← eq_norm_mul_dirC]

/-- The twist is continuous: off the origin it is a composition of continuous maps, and at the
origin it keeps the norm. -/
theorem continuous_twistC (φ : Circle ≃ₜ Circle) : Continuous (twistC φ) := by
  rw [continuous_iff_continuousAt]
  intro b
  by_cases hb : b = 0
  · subst hb
    rw [ContinuousAt, twistC_zero]
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp_rw [norm_twistC]
    simpa using (continuous_norm (E := ℂ)).tendsto 0
  · refine ContinuousOn.continuousAt ?_ (isOpen_ne.mem_nhds hb)
    rw [continuousOn_iff_continuous_domRestrict]
    have hn : Continuous fun c : {c : ℂ | c ≠ 0} => ((‖(c : ℂ)‖ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp continuous_subtype_val.norm
    have hd : Continuous fun c : {c : ℂ | c ≠ 0} => dirC c c.2 := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_subtype_val.div hn
        (fun c => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 c.2))
    have e : {c : ℂ | c ≠ 0}.domRestrict (twistC φ)
        = fun c : {c : ℂ | c ≠ 0} => ((‖(c : ℂ)‖ : ℝ) : ℂ) * (φ (dirC c c.2) : ℂ) :=
      funext fun c => twistC_of_ne φ c c.2
    rw [e]
    exact hn.mul (continuous_subtype_val.comp (φ.continuous.comp hd))

/-- The twist of the plane by a homeomorphism of the circle, as a homeomorphism. -/
def twistHomeo (φ : Circle ≃ₜ Circle) : ℂ ≃ₜ ℂ where
  toFun := twistC φ
  invFun := twistC φ.symm
  left_inv := twistC_symm φ
  right_inv b := by simpa using twistC_symm φ.symm b
  continuous_toFun := continuous_twistC φ
  continuous_invFun := continuous_twistC φ.symm

/-- Replace the second complex coordinate `x₂ + i x₃` of a point of `ℝ⁴` by its image under a
map of the plane. -/
def liftB (T : ℂ → ℂ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[x 0, x 1, (T ⟨x 2, x 3⟩).re, (T ⟨x 2, x 3⟩).im]

/-- A norm-preserving map of the second coordinate keeps the norm of `ℝ⁴`. -/
theorem norm_liftB (T : ℂ → ℂ) (hT : ∀ b, ‖T b‖ = ‖b‖) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖liftB T x‖ = ‖x‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  have h2 : ‖T ⟨x 2, x 3⟩‖ ^ 2 = ‖(⟨x 2, x 3⟩ : ℂ)‖ ^ 2 := by rw [hT]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply (T _), Complex.normSq_mk] at h2
  rw [norm_sq_four, norm_sq_four, liftB]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  linear_combination h2

/-- Lifting a map and then its inverse gives back the point. -/
theorem liftB_liftB (T T' : ℂ → ℂ) (h : ∀ b, T' (T b) = b) (x : EuclideanSpace ℝ (Fin 4)) :
    liftB T' (liftB T x) = x := by
  have e : (⟨(liftB T x) 2, (liftB T x) 3⟩ : ℂ) = T ⟨x 2, x 3⟩ := Complex.ext rfl rfl
  show !₂[(liftB T x) 0, (liftB T x) 1, (T' ⟨(liftB T x) 2, (liftB T x) 3⟩).re,
    (T' ⟨(liftB T x) 2, (liftB T x) 3⟩).im] = x
  rw [e, h]
  ext i
  fin_cases i <;> rfl

/-- Lifting a continuous map of the plane gives a continuous map of `ℝ⁴`. -/
theorem continuous_liftB (T : ℂ → ℂ) (hT : Continuous T) : Continuous (liftB T) := by
  have e : (fun x : EuclideanSpace ℝ (Fin 4) => (⟨x 2, x 3⟩ : ℂ))
      = fun x => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp
  have hmk : Continuous fun x : EuclideanSpace ℝ (Fin 4) => (⟨x 2, x 3⟩ : ℂ) := by
    rw [e]
    fun_prop
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 4) => T ⟨x 2, x 3⟩ := hT.comp hmk
  unfold liftB
  fun_prop

/-- The map of `S³` given by a norm-preserving map of the second coordinate. -/
def liftSphere (T : ℂ → ℂ) (hT : ∀ b, ‖T b‖ = ‖b‖) (x : 𝕊³) : 𝕊³ :=
  ⟨liftB T x, mem_sphere_zero_iff_norm.2
    ((norm_liftB T hT x).trans (mem_sphere_zero_iff_norm.1 x.2))⟩

/-- The twist of `S³` by a homeomorphism `φ` of the circle: `(a, b) ↦ (a, ‖b‖ φ (b/‖b‖))`. -/
def twistSphere (φ : Circle ≃ₜ Circle) : 𝕊³ ≃ₜ 𝕊³ where
  toFun := liftSphere (twistC φ) (norm_twistC φ)
  invFun := liftSphere (twistC φ.symm) (norm_twistC φ.symm)
  left_inv x := Subtype.ext (liftB_liftB _ _ (twistC_symm φ) x)
  right_inv x := Subtype.ext (liftB_liftB _ _ (fun b => by simpa using twistC_symm φ.symm b) x)
  continuous_toFun :=
    ((continuous_liftB _ (continuous_twistC φ)).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_liftB _ (continuous_twistC φ.symm)).comp continuous_subtype_val).subtype_mk _

/-- (H1) The twist: for every homeomorphism `φ` of the circle there is a homeomorphism of `S³`
that keeps `cA` and sends `cB = r v` (`r > 0`, `v` on the circle) to `r φ(v)`. -/
theorem exists_twist (φ : Circle ≃ₜ Circle) : ∃ Θ : 𝕊³ ≃ₜ 𝕊³, ∀ x, cA (Θ x) = cA x ∧
    ∀ (r : ℝ) (v : Circle), 0 < r → cB x = r * (v : ℂ) → cB (Θ x) = r * (φ v : ℂ) := by
  refine ⟨twistSphere φ, fun x => ⟨Complex.ext rfl rfl, fun r v hr h => ?_⟩⟩
  show (⟨(twistC φ (cB x)).re, (twistC φ (cB x)).im⟩ : ℂ) = _
  rw [Complex.eta, h, twistC_mul φ hr]

end TrefoilR3.SphereMaps
