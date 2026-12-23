import Canon.NumberTheory.Automorphic.JacquetLanglands.ZetaKernel

noncomputable section

namespace ZetaKernelSanity

open MeasureTheory QuaternionAlgebra Matrix Matrix.GeneralLinearGroup
open scoped NNReal Quaternion Pointwise

instance : MeasurableSingletonClass ℝˣ :=
  ⟨fun u => MeasurableSpace.measurableSet_comap.2
    ⟨{(u : ℝ)}, measurableSet_singleton _, Set.ext fun v => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Units.ext_iff]⟩⟩

instance : MeasurableSingletonClass (ℝˣ ⧸ (⊥ : Subgroup ℝˣ)) := by
  refine ⟨fun t => ?_⟩
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective t
  have h : (QuotientGroup.mk : ℝˣ → ℝˣ ⧸ (⊥ : Subgroup ℝˣ)) ⁻¹'
      {(u : ℝˣ ⧸ (⊥ : Subgroup ℝˣ))} = {u} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.eq, Subgroup.mem_bot,
      inv_mul_eq_one]
  exact measurableSet_quotient.2 (by rw [h]; exact measurableSet_singleton u :
    MeasurableSet ((QuotientGroup.mk : ℝˣ → ℝˣ ⧸ (⊥ : Subgroup ℝˣ)) ⁻¹'
      {(u : ℝˣ ⧸ (⊥ : Subgroup ℝˣ))}))

theorem out_mk_bot (u : ℝˣ) : Quotient.out (u : ℝˣ ⧸ (⊥ : Subgroup ℝˣ)) = u := by
  obtain ⟨⟨h, hh⟩, H⟩ := QuotientGroup.mk_out_eq_mul (⊥ : Subgroup ℝˣ) u
  rw [Subgroup.mem_bot] at hh
  subst hh
  simpa only [mul_one] using H

/-- `|u|` on `ℝˣ`. -/
def absHom : ℝˣ →* ℝ≥0 := (nnnormHom : ℝ →*₀ ℝ≥0).toMonoidHom.comp (Units.coeHom ℝ)

theorem absHom_apply (u : ℝˣ) : (absHom u : ℝ) = |(u : ℝ)| := by
  simp only [absHom, nnnormHom, MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk,
    Function.comp_apply, Units.coeHom_apply, coe_nnnorm, Real.norm_eq_abs]

/-- The quasi-character `u ↦ u` of `ℝˣ`. -/
def realChar : ℝˣ →* ℂˣ := Units.map Complex.ofRealHom.toMonoidHom

theorem realChar_apply (u : ℝˣ) : ((realChar u : ℂˣ) : ℂ) = ((u : ℝ) : ℂ) := rfl

/-- `2 ∈ ℝˣ`. -/
def two : ℝˣ := Units.mk0 2 two_ne_zero

/-- `4 ∈ ℝˣ`. -/
def four : ℝˣ := Units.mk0 4 four_ne_zero

/-- `|2| = 2` for the Haar modulus of `ℝ`: `2 • [0, 1] = [0, 2]`. -/
theorem distribHaarChar_two : distribHaarChar ℝ two = 2 := by
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := (volume : Measure ℝ))
    (s := Set.Icc (0 : ℝ) 1) (by simp only [Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      ne_eq, one_ne_zero, not_false_eq_true]) (by simp only [Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, ne_eq, ENNReal.one_ne_top, not_false_eq_true]) ?_
  have h : two • Set.Icc (0 : ℝ) 1 = (2 : ℝ) • Set.Icc (0 : ℝ) 1 := rfl
  rw [h, Measure.addHaar_smul, Module.finrank_self, pow_one]
  norm_num

/-- The representation `π(g) = (v ↦ g v)` of `ℝˣ` on `ℂ` (the character `u ↦ u`). -/
def mulRep : Representation ℂ ℝˣ ℂ :=
  (Algebra.lmul ℂ ℂ).toMonoidHom.comp ((Units.coeHom ℂ).comp realChar)

theorem mulRep_apply (g : ℝˣ) (v : ℂ) : mulRep g v = ((g : ℝ) : ℂ) * v := rfl

/-- The indicator of `{c}` on `ℝ`. -/
def pt (c : ℝ) : ℝ → ℂ := fun x => if x = c then 1 else 0

theorem tsum_nonzero_pt_two :
    (∑' ξ : {ξ : ℤ // ξ ≠ 0}, pt 2 (Int.castRingHom ℝ (ξ : ℤ) * algebraMap ℝ ℝ (two : ℝ))) = 1 := by
  rw [tsum_eq_single ⟨1, one_ne_zero⟩]
  · simp only [pt, eq_intCast, Int.cast_one, Algebra.algebraMap_self, two, Units.val_mk0,
      RingHom.id_apply, one_mul, ↓reduceIte]
  · rintro ⟨ξ, hξ⟩ hne
    have h : (ξ : ℝ) * 2 ≠ 2 := by
      intro h
      have h1 : (ξ : ℝ) = 1 := by linarith
      exact hne (Subtype.ext (by exact_mod_cast h1))
    simp only [pt, eq_intCast, Algebra.algebraMap_self, two, Units.val_mk0, RingHom.id_apply, h,
      ↓reduceIte]

theorem two_inv_mul_mul_two (x : ℝ) :
    ((two⁻¹ : ℝˣ) : ℝ) * x * algebraMap ℝ ℝ (two : ℝ) * ((1 : ℝˣ) : ℝ) = x := by
  simp only [two, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one, mul_one,
    Algebra.algebraMap_self_apply]
  ring

theorem tsum_units_pt_one : (∑' ξ : ℤˣ, pt 1 (Int.castRingHom ℝ (ξ : ℤ))) = 1 := by
  rw [tsum_fintype, Fintype.sum_eq_single 1]
  · simp only [pt, Units.val_one, eq_intCast, Int.cast_one, ↓reduceIte]
  · intro ξ hξ
    have h : ((ξ : ℤ) : ℝ) ≠ 1 := by
      intro h
      have h' : (ξ : ℤ) = 1 := by exact_mod_cast h
      exact hξ (Units.ext (h'.trans Units.val_one.symm))
    simp only [pt, eq_intCast, h, ↓reduceIte]

/-- `diag(2, 1)` in `GL(2, F)`. -/
def diagTwoOne (F : Type*) [Field F] [NeZero (2 : F)] : GL (Fin 2) F :=
  ⟨!![2, 0; 0, 1], !![2⁻¹, 0; 0, 1],
    by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      simp only [ne_eq, NeZero.ne (2 : F), not_false_eq_true, mul_inv_cancel₀, mul_zero, add_zero,
        mul_one, zero_mul, zero_add],
    by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      simp only [ne_eq, NeZero.ne (2 : F), not_false_eq_true, inv_mul_cancel₀, mul_zero, add_zero,
        mul_one, zero_mul, zero_add]⟩

/-- `h_v = 1` for the split algebra `M' = M(2, ℚ)` at the place `F_v = ℚ`. Catches a flipped sign.
Catalogue: nt-not-local-sign-hv-distinguishing-split-and-ramified-places-of-a. -/
theorem localSign_matrix : localSign ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ = 1 := by
  rw [localSign, if_pos ⟨Algebra.TensorProduct.lid ℚ (Matrix (Fin 2) (Fin 2) ℚ)⟩]

/-- `h_∞ = -1` for Hamilton's quaternions `ℍ` over `ℝ` (a division algebra, not `M(2, ℝ)`).
Catches a constant sign and a flipped sign.
Catalogue: nt-not-local-sign-hv-distinguishing-split-and-ramified-places-of-a. -/
theorem localSign_hamilton : localSign ℝ ℍ[ℝ] ℝ = -1 := by
  rw [localSign, if_neg]
  rintro ⟨e⟩
  let e' : ℍ[ℝ] ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ := (Algebra.TensorProduct.lid ℝ ℍ[ℝ]).symm.trans e
  have hN : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 0, 0] = 0 := by
    rw [Matrix.mul_fin_two]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [mul_zero, add_zero, mul_one, Fin.zero_eta, Fin.isValue, Fin.mk_one, of_apply,
        cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Matrix.zero_apply]
  have h0 : e'.symm !![0, 1; 0, 0] * e'.symm !![0, 1; 0, 0] = 0 := by
    rw [← map_mul, hN, map_zero]
  have h1 : e'.symm !![0, 1; 0, 0] = e'.symm 0 := by rw [mul_self_eq_zero.1 h0, map_zero]
  have h2 := congrArg (fun x : Matrix (Fin 2) (Fin 2) ℝ => x 0 1) (e'.symm.injective h1)
  simp only [Fin.isValue, of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero,
    Matrix.zero_apply, one_ne_zero] at h2

/-- Against `δ_4` on `ℝˣ`, `Φ(x) = x`, `F = 1`, `|ν| = |·|`: `Z(α^{1/2+1/2}, Φ, F) = 4 · 4 = 16`.
Catches the exponent `s - 1/2` (`4`) or `-s - 1/2` (`1`) and `Φ` read at `g⁻¹` (`4`).
Catalogue: nt-con-global-zeta-integral-z-f-s-1-2-f-for-a-matrix-coefficient-fu. -/
theorem zetaIntegral_dirac_four :
    zetaIntegral (Measure.dirac four) absHom (fun x : ℝ => (x : ℂ)) (fun _ => 1) (1 / 2) = 16 := by
  rw [QuaternionAlgebra.zetaIntegral, integral_dirac, absHom_apply]
  norm_num [four]

/-- Against `δ_4`, `Φ = 1`, `F(g) = g`: `Z(α, Φ, F̃) = F(4⁻¹) · 4 = 1`. Catches `F̃ = F` (`16`).
Catalogue: nt-con-global-zeta-integral-z-f-s-1-2-f-for-a-matrix-coefficient-fu. -/
theorem zetaIntegralInv_dirac_four :
    zetaIntegralInv (Measure.dirac four) absHom (fun _ => 1) (fun g : ℝˣ => ((g : ℝ) : ℂ))
      (1 / 2) = 1 := by
  rw [zetaIntegralInv, QuaternionAlgebra.zetaIntegral, integral_dirac, absHom_apply]
  norm_num [four]

/-- Against `δ_4`, `Φ(x) = x`, `π` trivial on `ℂ`, `u = 1`, `ũ = id`, `L = 2`: `Ξ = 16 / 2 = 8`.
Catches `Z · L` (`32`) and an unnormalised `Ξ = Z` (`16`).
Catalogue: nt-not-normalised-local-zeta-factor-s-v-uv-v. -/
theorem normalisedLocalZeta_dirac_four :
    normalisedLocalZeta (Measure.dirac four) absHom (fun x : ℝ => (x : ℂ)) (fun _ _ => 2)
      (Representation.trivial ℂ ℝˣ ℂ) 1 LinearMap.id (1 / 2) = 8 := by
  rw [normalisedLocalZeta, QuaternionAlgebra.zetaIntegral, integral_dirac, absHom_apply]
  norm_num [four]

/-- Against `δ_4`, `Φ = 1`, `π(g) = (v ↦ g v)` on `ℂ`, `u = 1`, `ũ = id`, `L = 2`:
`Ξ(1/2) = ũ(π(4)u) · |4|¹ / 2 = 4 · 4 / 2 = 8`. Catches the matrix coefficient read at `g⁻¹`
(`ũ(π(g⁻¹)u)`, `1/2`) and a dropped `π` (`ũ(u)`, `2`).
Catalogue: nt-not-normalised-local-zeta-factor-s-v-uv-v. -/
theorem normalisedLocalZeta_mulRep_dirac_four :
    normalisedLocalZeta (Measure.dirac four) absHom (fun _ => 1) (fun _ _ => 2) mulRep 1
      LinearMap.id (1 / 2) = 8 := by
  rw [normalisedLocalZeta, QuaternionAlgebra.zetaIntegral, integral_dirac, absHom_apply]
  norm_num [four, mulRep_apply]

/-- `θ(0, 1_{2}) = Σ_{ξ ≠ 0} 1_{2}(2ξ) · |2|¹ = 2`. Catches `|a|^{s+1/2}` (`√2`) and `|a|^{2s}`
(`1`).
Catalogue: nt-con-theta-series-tate-hecke-zeta-function-proof-via-poisson-summ. -/
theorem thetaSeries_pt_two :
    thetaSeries (⊥ : Subgroup ℝˣ) (Measure.dirac ((two : ℝˣ) : ℝˣ ⧸ (⊥ : Subgroup ℝˣ))) absHom
      (Int.castRingHom ℝ) 1 (pt 2) 0 = 2 := by
  rw [thetaSeries, thetaSeriesWeighted, integral_dirac, out_mk_bot, absHom_apply,
    tsum_nonzero_pt_two]
  norm_num [two]

/-- `θ(0, 1_{0}) = 0`: the sum omits `ξ = 0`. Catches a sum over all of `M'` (value `2`).
Catalogue: nt-con-theta-series-tate-hecke-zeta-function-proof-via-poisson-summ. -/
theorem thetaSeries_pt_zero :
    thetaSeries (⊥ : Subgroup ℝˣ) (Measure.dirac ((two : ℝˣ) : ℝˣ ⧸ (⊥ : Subgroup ℝˣ))) absHom
      (Int.castRingHom ℝ) 1 (pt 0) 0 = 0 := by
  rw [thetaSeries, thetaSeriesWeighted, integral_dirac, out_mk_bot]
  have h : ∀ ξ : {ξ : ℤ // ξ ≠ 0},
      pt 0 (Int.castRingHom ℝ (ξ : ℤ) * algebraMap ℝ ℝ (two : ℝ)) = 0 := by
    rintro ⟨ξ, hξ⟩
    simp only [pt, eq_intCast, Algebra.algebraMap_self, two, Units.val_mk0, RingHom.id_apply,
      mul_eq_zero, Int.cast_eq_zero, hξ, OfNat.ofNat_ne_zero, or_self, ↓reduceIte]
  rw [tsum_congr h, tsum_zero]
  simp only [MonoidHom.one_apply, Units.val_one, mul_one, mul_zero, zero_add, Complex.cpow_one,
    zero_mul, Complex.ofReal_one]

/-- With `η(u) = u`: `θ̃(0, 1_{2}) = η(2)⁻¹ · 2 = 1`. Catches `θ̃` built with `η` (`4`).
Catalogue: nt-con-theta-series-tate-hecke-zeta-function-proof-via-poisson-summ. -/
theorem thetaSeriesInv_pt_two :
    thetaSeriesInv (⊥ : Subgroup ℝˣ) (Measure.dirac ((two : ℝˣ) : ℝˣ ⧸ (⊥ : Subgroup ℝˣ)))
      absHom (Int.castRingHom ℝ) realChar (pt 2) 0 = 1 := by
  rw [thetaSeriesInv, thetaSeries, thetaSeriesWeighted, integral_dirac, out_mk_bot, absHom_apply,
    tsum_nonzero_pt_two]
  norm_num [two, realChar_apply]

/-- The cut-off `w(t) = t` enters at `|a| = 2`: `θ_w(0, 1_{2}) = 2 · 2 = 4`. Catches `w(|a|⁻¹)`
(`1`) and a dropped cut-off (`2`).
Catalogue: nt-con-theta-series-tate-hecke-zeta-function-proof-via-poisson-summ. -/
theorem thetaSeriesWeighted_id_pt_two :
    thetaSeriesWeighted (⊥ : Subgroup ℝˣ)
      (Measure.dirac ((two : ℝˣ) : ℝˣ ⧸ (⊥ : Subgroup ℝˣ))) absHom (Int.castRingHom ℝ) 1 (pt 2)
      (fun t => t) 0 = 4 := by
  rw [thetaSeriesWeighted, integral_dirac, out_mk_bot, absHom_apply, tsum_nonzero_pt_two]
  norm_num [two]

/-- `K_Φ(2, 1, 1/2) = |2|⁻¹ · Σ_{ξ = ±1} 1_{1}(2⁻¹ξ·2) · |2|² = 2`. Catches `Φ(h₁ξah₂)` (`0`)
and `|ν(h₁)|^{s+1/2}` (`8`).
Catalogue: nt-con-automorphic-kernels-k-h1-h2-s-and-k-h1-h2-s-unfolding-the-qu. -/
theorem automorphicKernel_two_one :
    automorphicKernel (⊥ : Subgroup ℝˣ) (Measure.dirac ((two : ℝˣ) : ℝˣ ⧸ (⊥ : Subgroup ℝˣ)))
      absHom (Int.castRingHom ℝ) 1 (pt 1) absHom two 1 (1 / 2) = 2 := by
  rw [automorphicKernel, integral_dirac, out_mk_bot]
  simp only [two_inv_mul_mul_two, tsum_units_pt_one, absHom_apply]
  norm_num [two, Complex.cpow_neg_one]

/-- With `η(u) = u`: `K̃_Φ(2, 1, 1/2) = 2⁻¹ · η(2)⁻¹ · 4 = 1`. Catches `K̃` built with `η` (`4`).
Catalogue: nt-con-automorphic-kernels-k-h1-h2-s-and-k-h1-h2-s-unfolding-the-qu. -/
theorem automorphicKernelInv_two_one :
    automorphicKernelInv (⊥ : Subgroup ℝˣ)
      (Measure.dirac ((two : ℝˣ) : ℝˣ ⧸ (⊥ : Subgroup ℝˣ))) absHom (Int.castRingHom ℝ) realChar
      (pt 1) absHom two 1 (1 / 2) = 1 := by
  rw [automorphicKernelInv, automorphicKernel, integral_dirac, out_mk_bot]
  simp only [two_inv_mul_mul_two, tsum_units_pt_one, absHom_apply]
  norm_num [two, Complex.cpow_neg_one, realChar_apply]

/-- `₁Φ_g(E₀₁) = Φ(g E₀₁)` with `g = diag(2, 1)`, `Φ = (0,1)`-entry: `2`. Catches `Φ(h x g)` (`1`).
Catalogue: nt-not-notation-h-g-for-the-translate-x-gxh. -/
theorem translate_diag_entry :
    translate (fun x : Matrix (Fin 2) (Fin 2) ℚ => ((x 0 1 : ℚ) : ℂ)) 1 (diagTwoOne ℚ)
      !![0, 1; 0, 0] = 2 := by
  simp only [translate, diagTwoOne, cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons,
    head_cons, smul_cons, smul_eq_mul, mul_zero, mul_one, smul_empty, tail_cons, zero_smul,
    empty_vecMul, add_zero, one_smul, zero_add, empty_mul, Equiv.symm_apply_apply, Units.val_one,
    Fin.isValue, of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero, Rat.cast_ofNat]

/-- `h'(hΦg)g' = h h'Φ g g'`: translating twice multiplies `g`'s on the left and `h`'s on the right.
Catches the opposite order of either factor.
Catalogue: nt-not-notation-h-g-for-the-translate-x-gxh. -/
theorem translate_translate (Φ : Matrix (Fin 2) (Fin 2) ℚ → ℂ) (h g h' g' : GL (Fin 2) ℚ) :
    translate (translate Φ h g) h' g' = translate Φ (h' * h) (g * g') := by
  funext x
  simp only [translate, Units.val_mul, mul_assoc]

/-- With `dx = δ_1`, `φ_Φ(3, 5) = Φ((3 1; 0 5))`; for `Φ` the `(0,1)`-entry it is `1`. Catches
integration over the lower-left entry (`0`).
Catalogue: nt-con-the-partial-integral-a1-a2-attached-to-in-s-a-and-the-godeme. -/
theorem godementPartialIntegral_upper :
    godementPartialIntegral (Measure.dirac (1 : ℝ)) (fun x => ((x 0 1 : ℝ) : ℂ)) (3, 5) = 1 := by
  rw [godementPartialIntegral, integral_dirac]
  simp only [Fin.isValue, of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero,
    Complex.ofReal_one]

/-- `φ_Φ(3, 5)` for `Φ(x) = x₀₀ + 10 x₁₁` is `53`. Catches `a₁, a₂` swapped (`35`).
Catalogue: nt-con-the-partial-integral-a1-a2-attached-to-in-s-a-and-the-godeme. -/
theorem godementPartialIntegral_diag :
    godementPartialIntegral (Measure.dirac (1 : ℝ))
      (fun x => ((x 0 0 : ℝ) : ℂ) + 10 * ((x 1 1 : ℝ) : ℂ)) (3, 5) = 53 := by
  rw [godementPartialIntegral, integral_dirac]
  norm_num

/-- `K = GL(2, ℝ)`, `dx = δ_1`, `d×a = δ_2`, `μ₁(u) = u`, `μ₂ = 1`, `Φ(x) = x₀₀ x₀₁ x₁₁`,
`h = 1`, `g = diag(2, 1)`, `s = 0`: `K_Φ(h, g, 0) = Φ((2 1; 0 2) g) μ₁(2) = 16`. Catches
`Φ(g x h⁻¹)` (`32`) and `Φ(g⁻¹ x h)` (`4`).
Catalogue: nt-con-the-kernels-k-h-g-s-and-k-h-g-s-on-k-k. -/
theorem principalSeriesKernel_dirac :
    principalSeriesKernel (Measure.dirac (1 : ℝ)) (Measure.dirac two) ⊤ realChar 1
      (fun x => ((x 0 0 * x 0 1 * x 1 1 : ℝ) : ℂ)) 1 ⟨diagTwoOne ℝ, Subgroup.mem_top _⟩ 0
      = 16 := by
  rw [principalSeriesKernel, integral_dirac, integral_dirac, godementPartialIntegral,
    integral_dirac]
  simp only [translate, OneMemClass.coe_one, inv_one, Units.val_one, two, Units.val_mk0, one_mul,
    diagTwoOne, Fin.isValue, cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons,
    smul_cons, smul_eq_mul, mul_zero, smul_empty, tail_cons, one_smul, empty_vecMul, add_zero,
    add_cons, zero_add, empty_add_empty, zero_smul, mul_one, empty_mul, Equiv.symm_apply_apply,
    of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat, realChar_apply, Complex.cpow_zero, MonoidHom.one_apply]
  norm_num

/-- The same data at `s = 1`, with `|2| = distribHaarChar ℝ 2 = 2`:
`K_Φ(h, g, 1) = 16 · |2| · |2| = 64`. Catches a dropped `|a|^s` (`16`), `|a|^{-s}` (`4`),
`|a|^{s+1/2}` (`128`) and the modulus `|a|²` of `ℂ` in place of `|a|` (`256`).
Catalogue: nt-con-the-kernels-k-h-g-s-and-k-h-g-s-on-k-k. -/
theorem principalSeriesKernel_dirac_one :
    principalSeriesKernel (Measure.dirac (1 : ℝ)) (Measure.dirac two) ⊤ realChar 1
      (fun x => ((x 0 0 * x 0 1 * x 1 1 : ℝ) : ℂ)) 1 ⟨diagTwoOne ℝ, Subgroup.mem_top _⟩ 1
      = 64 := by
  rw [principalSeriesKernel, integral_dirac, integral_dirac, godementPartialIntegral,
    integral_dirac, distribHaarChar_two]
  simp only [translate, OneMemClass.coe_one, inv_one, Units.val_one, two, Units.val_mk0, one_mul,
    diagTwoOne, Fin.isValue, cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons,
    smul_cons, smul_eq_mul, mul_zero, smul_empty, tail_cons, one_smul, empty_vecMul, add_zero,
    add_cons, zero_add, empty_add_empty, zero_smul, mul_one, empty_mul, Equiv.symm_apply_apply,
    of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat, realChar_apply, NNReal.coe_ofNat, Complex.cpow_one, MonoidHom.one_apply]
  norm_num

/-- The same data: `K̃_Φ(h, g, 0) = 8 · μ₁(2)⁻¹ = 4`. Catches `K̃` built with `μ₁, μ₂` (`16`).
Catalogue: nt-con-the-kernels-k-h-g-s-and-k-h-g-s-on-k-k. -/
theorem principalSeriesKernelInv_dirac :
    principalSeriesKernelInv (Measure.dirac (1 : ℝ)) (Measure.dirac two) ⊤ realChar 1
      (fun x => ((x 0 0 * x 0 1 * x 1 1 : ℝ) : ℂ)) 1 ⟨diagTwoOne ℝ, Subgroup.mem_top _⟩ 0
      = 4 := by
  rw [principalSeriesKernelInv, principalSeriesKernel, integral_dirac, integral_dirac,
    godementPartialIntegral, integral_dirac]
  simp only [translate, OneMemClass.coe_one, inv_one, Units.val_one, two, Units.val_mk0, one_mul,
    diagTwoOne, Fin.isValue, cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons,
    smul_cons, smul_eq_mul, mul_zero, smul_empty, tail_cons, one_smul, empty_vecMul, add_zero,
    add_cons, zero_add, empty_add_empty, zero_smul, mul_one, empty_mul, Equiv.symm_apply_apply,
    of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, realChar_apply, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, mul_inv_cancel_right₀, Complex.cpow_zero,
    MonoidHom.one_apply]
  norm_num

end ZetaKernelSanity
