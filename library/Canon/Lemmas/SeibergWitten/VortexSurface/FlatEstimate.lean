/-
Lower bounds for the linearised Seiberg-Witten equations at a flat vortex in dimension four.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.ModeDistance
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatAdjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.PlaneEstimate

/-!
# The linear estimates at a flat vortex

The linearised Seiberg-Witten equations at a flat vortex of width `ρ⁻¹` bound the fields that are
orthogonal to the translations in all normal planes, with one constant for all scales. A mode of the
second type may be added to the values, and enters with the constant one. The formal adjoint bounds
the distance from the modes of the second type.

## Main results

* `SeibergWitten.VortexSurface.exists_le_flatHessian`: the estimate for the linearised equations.
* `SeibergWitten.VortexSurface.exists_norm_sub_flatComode_le`: the estimate for the adjoint.
-/

open Complex MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {κ : ℝ} {g : ℂ → ℝ} {v n : Fin 3 → ℝ} {τ ν w : ℍ[ℝ]}

/-- The partial derivatives of a smooth family. -/
private theorem fderiv_partial {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {x : ℂ → ℂ → W}
    (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2) (b z : ℂ) :
    fderiv ℝ (fun a => x a z) b =
        (fderiv ℝ (fun p : ℂ × ℂ => x p.1 p.2) (b, z)).comp (.inl ℝ ℂ ℂ) ∧
      fderiv ℝ (x b) z = (fderiv ℝ (fun p : ℂ × ℂ => x p.1 p.2) (b, z)).comp (.inr ℝ ℂ ℂ) := by
  have h := (hx.differentiable (by simp) (b, z)).hasFDerivAt
  exact ⟨(h.comp b (f := fun a => (a, z)) (hasFDerivAt_prodMk_left b z)).fderiv,
    (h.comp z (f := fun a => (b, a)) (hasFDerivAt_prodMk_right b z)).fderiv⟩

/-- The square of the length of a pair and its covariant derivatives in the plane. -/
private def planeDensity (q : ℂ → ℂ) (x : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ) : ℝ :=
  ‖x z‖ ^ 2 + ‖fderiv ℝ (fun w => x w 0) z‖ ^ 2 + ‖del q (fun w => x w 1) z‖ ^ 2 +
    ‖dbar q (fun w => x w 1) z‖ ^ 2

/-- The density is continuous and has compact support. -/
private theorem continuous_planeDensity {q : ℂ → ℂ} (hq : Continuous q)
    {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2)
    (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2) :
    Continuous (fun p : ℂ × ℂ => planeDensity q (x p.1) p.2) ∧
      HasCompactSupport fun p : ℂ × ℂ => planeDensity q (x p.1) p.2 := by
  have h1 (p : ℂ × ℂ) (i : Fin 2) : fderiv ℝ (fun w => x p.1 w i) p.2 =
      ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).comp
        ((fderiv ℝ (fun p : ℂ × ℂ => x p.1 p.2) p).comp (.inr ℝ ℂ ℂ)) := by
    rw [← (fderiv_partial hx p.1 p.2).2]
    ext u
    exact VortexLine.fderiv_coordinate
      ((hx.comp (contDiff_prodMk_right p.1)).differentiable (by simp) p.2) i u
  have h2 := hx.continuous_fderiv (by simp)
  have h3 := hx.continuous
  have h4 (u : ℂ) (i : Fin 2) :
      Continuous fun p : ℂ × ℂ => fderiv ℝ (fun w => x p.1 w i) p.2 u := by
    simp only [h1]
    exact ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).continuous.comp
      (h2.clm_apply continuous_const)
  have h5 (i : Fin 2) : Continuous fun p : ℂ × ℂ => x p.1 p.2 i :=
    (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp h3
  have h6 : Continuous fun p : ℂ × ℂ => fderiv ℝ (fun w => x p.1 w 0) p.2 := by
    simp only [h1]
    exact continuous_const.clm_comp (h2.clm_comp continuous_const)
  refine ⟨?_, .intro hxc fun p hp => ?_⟩
  · simp only [planeDensity, del, dbar, wirtinger, wirtingerBar]
    have h7 := h4 1 1
    have h8 := h4 I 1
    have h9 := h5 1
    fun_prop
  · have h7 : fderiv ℝ (fun p : ℂ × ℂ => x p.1 p.2) p = 0 := by
      by_contra h8
      exact hp (support_fderiv_subset ℝ h8)
    have h8 : x p.1 p.2 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun p : ℂ × ℂ => x p.1 p.2) hp
    simp [planeDensity, del, dbar, wirtinger, wirtingerBar, h1, h7, h8]

/-- The derivatives in the base are continuous and have compact support. -/
private theorem continuous_baseDensity {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {x : ℂ → ℂ → W} (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2)
    (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2) :
    Continuous (fun p : ℂ × ℂ => ‖fderiv ℝ (fun a => x a p.2) p.1‖ ^ 2) ∧
      HasCompactSupport fun p : ℂ × ℂ => ‖fderiv ℝ (fun a => x a p.2) p.1‖ ^ 2 := by
  simp only [fun p : ℂ × ℂ => (fderiv_partial hx p.1 p.2).1]
  exact ⟨((hx.continuous_fderiv (by simp)).clm_comp continuous_const).norm.pow 2,
    (hxc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ × ℂ →L[ℝ] W => ‖L.comp (.inl ℝ ℂ ℂ)‖ ^ 2)
      (by simp)⟩

/-- The ordinary derivatives are bounded by the covariant ones. -/
private theorem norm_fderiv_sq_le {q : ℂ → ℂ} {x : ℂ → EuclideanSpace ℂ (Fin 2)} {z : ℂ} {Q : ℝ}
    (hx : DifferentiableAt ℝ x z) (hQ : ‖q z‖ ≤ Q) :
    ‖fderiv ℝ x z‖ ^ 2 ≤ (2 + 3 * Q ^ 2) * planeDensity q x z := by
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans hQ
  set a := ‖fderiv ℝ (fun w => x w 0) z‖ with ha
  set d := ‖del q (fun w => x w 1) z‖ with hd
  set e := ‖dbar q (fun w => x w 1) z‖ with he
  set m := ‖x z 1‖ with hm
  have h1 : ‖fderiv ℝ (fun w => x w 1) z‖ ≤ d / 2 + e / 2 + Q * m := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have h2 : wirtinger (fun w => x w 1) z =
        (del q (fun w => x w 1) z + I * conj (q z) * x z 1) / 2 := by
      rw [del]
      ring
    have h3 : wirtingerBar (fun w => x w 1) z =
        (dbar q (fun w => x w 1) z + I * q z * x z 1) / 2 := by
      rw [dbar]
      ring
    have h4 : ‖wirtinger (fun w => x w 1) z‖ ≤ (d + Q * m) / 2 := by
      rw [h2, norm_div, Complex.norm_ofNat]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_conj]
      gcongr
    have h5 : ‖wirtingerBar (fun w => x w 1) z‖ ≤ (e + Q * m) / 2 := by
      rw [h3, norm_div, Complex.norm_ofNat]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_I, one_mul]
      gcongr
    rw [fderiv_apply_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_conj, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u)
  have h2 : ‖fderiv ℝ x z‖ ^ 2 ≤ a ^ 2 + ‖fderiv ℝ (fun w => x w 1) z‖ ^ 2 := by
    have h3 : 0 ≤ a ^ 2 + ‖fderiv ℝ (fun w => x w 1) z‖ ^ 2 := by positivity
    refine (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _
      (Real.sqrt_nonneg (a ^ 2 + ‖fderiv ℝ (fun w => x w 1) z‖ ^ 2)) fun u => ?_) 2).trans_eq
        (Real.sq_sqrt h3)
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt h3, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      ← VortexLine.fderiv_coordinate hx, ← VortexLine.fderiv_coordinate hx, add_mul, ← mul_pow,
      ← mul_pow]
    gcongr
    · exact (fderiv ℝ (fun w => x w 0) z).le_opNorm u
    · exact (fderiv ℝ (fun w => x w 1) z).le_opNorm u
  have h3 : m ^ 2 ≤ ‖x z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h5 : (d / 2 + e / 2 + Q * m) ^ 2 ≤ d ^ 2 + e ^ 2 + 3 * Q ^ 2 * m ^ 2 := by
    nlinarith [sq_nonneg (d / 2 - e / 2), sq_nonneg (d / 2 - Q * m), sq_nonneg (e / 2 - Q * m),
      sq_nonneg d, sq_nonneg e]
  have h6 : 3 * Q ^ 2 * m ^ 2 ≤ 3 * Q ^ 2 * ‖x z‖ ^ 2 := by gcongr
  have h7 : planeDensity q x z = ‖x z‖ ^ 2 + a ^ 2 + d ^ 2 + e ^ 2 := rfl
  rw [h7]
  nlinarith [mul_nonneg (sq_nonneg Q) (sq_nonneg a), mul_nonneg (sq_nonneg Q) (sq_nonneg d),
    mul_nonneg (sq_nonneg Q) (sq_nonneg e), sq_nonneg a, sq_nonneg d, sq_nonneg e, sq_nonneg ‖x z‖]

/-- Integrals of functions in lengths `ρ⁻¹`. -/
private theorem integral_scaled {ρ : ℝ} (hρ : 0 < ρ) (F : ℂ → ℝ) :
    ∫ z : ℂ, F (ρ * z) = (ρ ^ 2)⁻¹ * ∫ z, F z := by
  have h := Measure.integral_comp_smul volume F ρ
  simp only [finrank_real_complex, real_smul, smul_eq_mul] at h
  rw [h, abs_of_pos (by positivity)]

/-- A field is a family of pairs of the plane in lengths `ρ⁻¹`. -/
private theorem exists_isometry_eq
    (L : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) ≃ₗᵢ[ℝ] SpinorPair) {ρ : ℝ}
    (hρ : 0 < ρ) {V : ℂ → ℂ → SpinorPair} (hV : ContDiff ℝ ∞ fun p : ℂ × ℂ => V p.1 p.2)
    (hc : HasCompactSupport fun p : ℂ × ℂ => V p.1 p.2) :
    ∃ x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) ∧
      HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) ∧
      HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) ∧
      ∀ b z, V b z = L (WithLp.toLp 2 (x b (ρ * z), y b (ρ * z))) := by
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  set e : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 ρ⁻¹ (inv_ne_zero hρ.ne')) : ℂ ≃L[ℝ] ℂ)
  have he (p : ℂ × ℂ) : e p = (p.1, ρ⁻¹ • p.2) := rfl
  set F : ℂ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) := fun p =>
    L.symm (V (e p).1 (e p).2)
  have hF : ContDiff ℝ ∞ F := L.symm.contDiff.comp (hV.comp e.contDiff)
  have hFc : HasCompactSupport F :=
    (hc.comp_homeomorph e.toHomeomorph).comp_left (g := L.symm) (map_zero _)
  have hL := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℂ (Fin 2))
    (EuclideanSpace ℂ (Fin 2))).contDiff (n := ∞).comp hF
  refine ⟨fun b z => (F (b, z)).fst, fun b z => (F (b, z)).snd, hL.fst, hL.snd,
    hFc.comp_left (g := fun p : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) =>
      p.fst) rfl,
    hFc.comp_left (g := fun p : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) =>
      p.snd) rfl,
    fun b z => ?_⟩
  have h1 : L (F (b, ρ * z)) = V b z := by
    simp only [F, he, LinearIsometryEquiv.apply_symm_apply]
    congr 1
    rw [real_smul, ofReal_inv, inv_mul_cancel_left₀ hρ']
  exact h1.symm

/-- A linear map on pairs is bounded by its restrictions. -/
private theorem norm_sq_le_inl_inr {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : ℂ × ℂ →L[ℝ] W) :
    ‖L‖ ^ 2 ≤ 2 * (‖L.comp (.inl ℝ ℂ ℂ)‖ ^ 2 + ‖L.comp (.inr ℝ ℂ ℂ)‖ ^ 2) := by
  have h1 : ‖L‖ ≤ ‖L.comp (.inl ℝ ℂ ℂ)‖ + ‖L.comp (.inr ℝ ℂ ℂ)‖ := by
    refine L.opNorm_le_bound (by positivity) fun p => ?_
    have h2 : L p = L.comp (.inl ℝ ℂ ℂ) p.1 + L.comp (.inr ℝ ℂ ℂ) p.2 := by
      simp [← map_add]
    rw [h2, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (((L.comp (.inl ℝ ℂ ℂ)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _)))
      (((L.comp (.inr ℝ ℂ ℂ)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _))))
  nlinarith [norm_nonneg L, sq_nonneg (‖L.comp (.inl ℝ ℂ ℂ)‖ - ‖L.comp (.inr ℝ ℂ ℂ)‖)]

/-- The slices of an integrable function. -/
private theorem integrable_slice {F : ℂ → ℂ → ℝ} (hF : Continuous (fun p : ℂ × ℂ => F p.1 p.2) ∧
    HasCompactSupport fun p : ℂ × ℂ => F p.1 p.2) (b : ℂ) : Integrable (F b) :=
  (hF.1.comp (.prodMk_right b)).integrable_of_hasCompactSupport
    (hF.2.comp_isClosedEmbedding (.of_isEmbedding_isClosedMap (isEmbedding_prodMkRight b)
      (isClosedMap_prodMk_left b)))

/-- The density of a pair in a plane and along the base. -/
private theorem continuous_density {q : ℂ → ℂ} (hq : Continuous q)
    {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2)
    (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2)
    (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2)
    (hyc : HasCompactSupport fun p : ℂ × ℂ => y p.1 p.2) (ρ : ℝ) :
    Continuous (fun p : ℂ × ℂ => ‖fderiv ℝ (fun a => x a p.2) p.1‖ ^ 2 +
        ‖fderiv ℝ (fun a => y a p.2) p.1‖ ^ 2 +
          ρ ^ 2 * (planeDensity q (x p.1) p.2 + planeDensity q (y p.1) p.2)) ∧
      HasCompactSupport fun p : ℂ × ℂ => ‖fderiv ℝ (fun a => x a p.2) p.1‖ ^ 2 +
        ‖fderiv ℝ (fun a => y a p.2) p.1‖ ^ 2 +
          ρ ^ 2 * (planeDensity q (x p.1) p.2 + planeDensity q (y p.1) p.2) := by
  have e1 := continuous_baseDensity hx hxc
  have e2 := continuous_baseDensity hy hyc
  have e3 := continuous_planeDensity hq hx hxc
  have e4 := continuous_planeDensity hq hy hyc
  exact ⟨(e1.1.add e2.1).add (continuous_const.mul (e3.1.add e4.1)),
    (e1.2.add e2.2).add ((e3.2.add e4.2).mul_left (f := fun _ => ρ ^ 2))⟩

/-- The density of a field. -/
private theorem continuous_fieldDensity {V : ℂ → ℂ → SpinorPair}
    (hV : ContDiff ℝ ∞ fun p : ℂ × ℂ => V p.1 p.2)
    (hVc : HasCompactSupport fun p : ℂ × ℂ => V p.1 p.2) (ρ : ℝ) :
    Continuous (fun p : ℂ × ℂ => ρ ^ 2 * ‖V p.1 p.2‖ ^ 2 +
        ‖fderiv ℝ (fun p : ℂ × ℂ => V p.1 p.2) (p.1, p.2)‖ ^ 2) ∧
      HasCompactSupport fun p : ℂ × ℂ => ρ ^ 2 * ‖V p.1 p.2‖ ^ 2 +
        ‖fderiv ℝ (fun p : ℂ × ℂ => V p.1 p.2) (p.1, p.2)‖ ^ 2 :=
  ⟨(continuous_const.mul (hV.continuous.norm.pow 2)).add
      ((hV.continuous_fderiv (by simp)).norm.pow 2),
    ((hVc.comp_left (g := fun a : SpinorPair => ‖a‖ ^ 2) (by simp)).mul_left
      (f := fun _ => ρ ^ 2)).add ((hVc.fderiv (𝕜 := ℝ)).comp_left
        (g := fun L : ℂ × ℂ →L[ℝ] SpinorPair => ‖L‖ ^ 2) (by
          show ‖(0 : ℂ × ℂ →L[ℝ] SpinorPair)‖ ^ 2 = 0
          rw [ContinuousLinearMap.opNorm_zero, sq, zero_mul]))⟩

/-- Squares of continuous functions with compact support. -/
private theorem integrable_norm_sq_mul {u : ℂ → ℂ} (hu : Continuous u) (hc : HasCompactSupport u)
    (M : ℝ) : Integrable fun b => ‖u b‖ ^ 2 * M := by
  have h1 : HasCompactSupport fun b => ‖u b‖ ^ 2 :=
    hc.norm.comp_left (g := fun r : ℝ => r ^ 2) (by simp)
  have h2 : Continuous fun b => ‖u b‖ ^ 2 := hu.norm.pow 2
  exact (h2.integrable_of_hasCompactSupport h1).mul_const M

section Scaled

variable (h : IsFlatFrame v n τ ν w)
include h

/-- The scalar product with a translation. -/
private theorem inner_flatPair (m x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪flatPair v n τ ν w m 0, flatPair v n τ ν w x y⟫ = (inner ℂ m x).re := by
  refine (h.pairIsometry.inner_map_map (WithLp.toLp 2 (m, 0)) (WithLp.toLp 2 (x, y))).trans ?_
  rw [WithLp.prod_inner_apply]
  simp [PiLp.inner_apply, Fin.sum_univ_two, Complex.inner]

/-- The length of a pair of linear maps. -/
private theorem norm_sq_le_of_flatPair {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : W →L[ℝ] SpinorPair} {S T : W →L[ℝ] EuclideanSpace ℂ (Fin 2)}
    (hL : ∀ u, L u = flatPair v n τ ν w (S u) (T u)) : ‖L‖ ^ 2 ≤ ‖S‖ ^ 2 + ‖T‖ ^ 2 := by
  have h0 : 0 ≤ ‖S‖ ^ 2 + ‖T‖ ^ 2 := by positivity
  refine (pow_le_pow_left₀ (norm_nonneg _) (L.opNorm_le_bound
    (Real.sqrt_nonneg (‖S‖ ^ 2 + ‖T‖ ^ 2)) fun u => ?_) 2).trans_eq (Real.sq_sqrt h0)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt h0, hL, h.norm_flatPair_sq, add_mul, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm u) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm u) 2)

/-- The density of a field in terms of pairs. -/
private theorem density_le {ρ Q : ℝ} {q : ℂ → ℂ} (hQ : ∀ z, ‖q z‖ ≤ Q) {V : ℂ → ℂ → SpinorPair}
    {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hV : ContDiff ℝ ∞ fun p : ℂ × ℂ => V p.1 p.2)
    (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2)
    (hVxy : ∀ b z, V b z = flatPair v n τ ν w (x b (ρ * z)) (y b (ρ * z))) (b z : ℂ) :
    ρ ^ 2 * ‖V b z‖ ^ 2 + ‖fderiv ℝ (fun p : ℂ × ℂ => V p.1 p.2) (b, z)‖ ^ 2 ≤
      (2 * (2 + 3 * Q ^ 2) + 2) * (‖fderiv ℝ (fun a => x a (ρ * z)) b‖ ^ 2 +
        ‖fderiv ℝ (fun a => y a (ρ * z)) b‖ ^ 2 +
          ρ ^ 2 * (planeDensity q (x b) (ρ * z) + planeDensity q (y b) (ρ * z))) := by
  obtain ⟨h2, h3, h4, h5⟩ := fderiv_family (hx.differentiable (by simp)) ρ b z
  obtain ⟨h6, h7, h8, h9⟩ := fderiv_family (hy.differentiable (by simp)) ρ b z
  have h10 : (fun a => V a z) = fun a => flatPair v n τ ν w (x a (ρ * z)) (y a (ρ * z)) :=
    funext fun a => hVxy a z
  have h11 : V b = fun z => flatPair v n τ ν w (x b (ρ * z)) (y b (ρ * z)) :=
    funext fun z => hVxy b z
  have h12 := norm_sq_le_inl_inr (fderiv ℝ (fun p : ℂ × ℂ => V p.1 p.2) (b, z))
  rw [← (fderiv_partial hV b z).1, ← (fderiv_partial hV b z).2] at h12
  have h13 := norm_sq_le_of_flatPair h (L := fderiv ℝ (fun a => V a z) b) fun u => by
    rw [h10]
    exact fderiv_flatPair h2 h6 u
  have h14 := norm_sq_le_of_flatPair h (L := fderiv ℝ (V b) z) (S := ρ • fderiv ℝ (x b) (ρ * z))
    (T := ρ • fderiv ℝ (y b) (ρ * z)) fun u => by
      rw [h11, fderiv_flatPair h4 h8, h5, h9]
      rfl
  rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs] at h14
  have h15 := norm_fderiv_sq_le h3 (hQ (ρ * z))
  have h16 := norm_fderiv_sq_le h7 (hQ (ρ * z))
  have h17 : ‖V b z‖ ^ 2 ≤ planeDensity q (x b) (ρ * z) + planeDensity q (y b) (ρ * z) := by
    rw [hVxy, h.norm_flatPair_sq, planeDensity, planeDensity]
    refine add_le_add ?_ ?_ <;> exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  set P := planeDensity q (x b) (ρ * z) + planeDensity q (y b) (ρ * z) with hP
  set B := ‖fderiv ℝ (fun a => x a (ρ * z)) b‖ ^ 2 + ‖fderiv ℝ (fun a => y a (ρ * z)) b‖ ^ 2
  have hP0 : 0 ≤ P := (sq_nonneg _).trans h17
  have hB0 : 0 ≤ B := by positivity
  have h18 : ‖fderiv ℝ (x b) (ρ * z)‖ ^ 2 + ‖fderiv ℝ (y b) (ρ * z)‖ ^ 2 ≤ (2 + 3 * Q ^ 2) * P := by
    rw [hP, mul_add]
    exact add_le_add h15 h16
  have h19 := mul_le_mul_of_nonneg_left h18 (sq_nonneg ρ)
  have h20 := mul_le_mul_of_nonneg_left h17 (sq_nonneg ρ)
  have h21 : 0 ≤ (2 + 3 * Q ^ 2) * B := by positivity
  have h22 : 0 ≤ ρ ^ 2 * P := by positivity
  linarith

/-- The norm of a field in terms of pairs. -/
private theorem integral_density_le {ρ Q : ℝ} (hρ : 0 < ρ) {q : ℂ → ℂ} (hq : Continuous q)
    (hQ : ∀ z, ‖q z‖ ≤ Q) {V : ℂ → ℂ → SpinorPair} {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hV : ContDiff ℝ ∞ fun p : ℂ × ℂ => V p.1 p.2)
    (hVc : HasCompactSupport fun p : ℂ × ℂ => V p.1 p.2)
    (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2)
    (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2)
    (hyc : HasCompactSupport fun p : ℂ × ℂ => y p.1 p.2)
    (hVxy : ∀ b z, V b z = flatPair v n τ ν w (x b (ρ * z)) (y b (ρ * z))) :
    ∫ b, ∫ z, (ρ ^ 2 * ‖V b z‖ ^ 2 + ‖fderiv ℝ (fun p : ℂ × ℂ => V p.1 p.2) (b, z)‖ ^ 2) ≤
      (ρ ^ 2)⁻¹ * ((2 * (2 + 3 * Q ^ 2) + 2) * ∫ b, ∫ z, (‖fderiv ℝ (fun a => x a z) b‖ ^ 2 +
        ‖fderiv ℝ (fun a => y a z) b‖ ^ 2 +
          ρ ^ 2 * (planeDensity q (x b) z + planeDensity q (y b) z))) := by
  have h5 := continuous_density hq hx hy hxc hyc ρ
  have h7 := continuous_fieldDensity hV hVc ρ
  have h6 := h5.1.integrable_of_hasCompactSupport h5.2 (μ := volume.prod volume)
    |>.integral_prod_left
  have h8 := h7.1.integrable_of_hasCompactSupport h7.2 (μ := volume.prod volume)
    |>.integral_prod_left
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono h8 ((h6.const_mul _).const_mul _) fun b => ?_
  dsimp only
  rw [← integral_const_mul, ← integral_scaled hρ]
  refine integral_mono (integrable_slice (F := fun b z => ρ ^ 2 * ‖V b z‖ ^ 2 +
    ‖fderiv ℝ (fun p : ℂ × ℂ => V p.1 p.2) (b, z)‖ ^ 2) h7 b) ?_ fun z =>
      density_le h hQ hV hx hy hVxy b z
  exact ((integrable_slice (F := fun b z => ‖fderiv ℝ (fun a => x a z) b‖ ^ 2 +
    ‖fderiv ℝ (fun a => y a z) b‖ ^ 2 + ρ ^ 2 * (planeDensity q (x b) z + planeDensity q (y b) z))
      h5 b).const_mul _).comp_smul hρ.ne'

/-- A field that is orthogonal to the translations is so in terms of pairs. -/
private theorem integral_inner_eq_zero (hg : IsProfile κ g) {ρ : ℝ} (hρ : 0 < ρ)
    {V : ℂ → SpinorPair} {x y : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : Continuous x)
    (hxc : HasCompactSupport x) (hVxy : ∀ z, V z = flatPair v n τ ν w (x (ρ * z)) (y (ρ * z)))
    (hm : ∀ a, ∫ z, ⟪flatMode κ g ρ v n ν w a z, V z⟫ = 0) :
    ∫ z, inner ℂ (translationMode κ (realConnection g) (profileSection g) z) (x z) = 0 := by
  set m := translationMode κ (realConnection g) (profileSection g)
  have hi : Integrable fun z => inner ℂ (m z) (x z) :=
    (hg.isVortex.contDiff_translationMode.continuous.inner hx).integrable_of_hasCompactSupport
      (hxc.mono fun z hz h0 => hz (by simp_all))
  have h5 (a : ℂ) : (a * ∫ z, inner ℂ (m z) (x z)).re = 0 := by
    have h6 := hm a
    simp only [h.flatMode_eq hg hρ, hVxy, inner_flatPair h] at h6
    have h7 := integral_scaled hρ fun z => (inner ℂ ((ρ * conj a) • m z) (x z)).re
    have h8 : ∫ z, (inner ℂ ((ρ * conj a) • m z) (x z)).re =
        ρ * (a * ∫ z, inner ℂ (m z) (x z)).re := by
      simp only [inner_smul_left, map_mul, conj_ofReal, conj_conj]
      refine (reCLM.integral_comp_comm (hi.const_mul (ρ * a : ℂ))).trans ?_
      rw [integral_const_mul, reCLM_apply, mul_assoc, re_ofReal_mul]
    rw [h6, h8, ← mul_assoc] at h7
    exact (mul_eq_zero.1 h7.symm).resolve_left (by positivity)
  have h6 := h5 1
  have h7 := h5 I
  rw [one_mul] at h6
  rw [I_mul_re, neg_eq_zero] at h7
  exact Complex.ext h6 h7

/-- The size of a mode of the second type. -/
private theorem integral_flatComode (hg : IsProfile κ g) {ρ : ℝ} (hρ : 0 < ρ) (k : ℂ → ℂ) :
    ∫ b, ∫ z, ‖flatComode κ g ρ v n τ ν w (k b) z‖ ^ 2 = (ρ ^ 2)⁻¹ * ∫ b, ‖ρ * conj (k b)‖ ^ 2 *
      ∫ z, ‖translationMode κ (realConnection g) (profileSection g) z‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_scaled hρ]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [h.flatComode_eq hg hρ, h.norm_flatCopair_sq, norm_zero, norm_smul, mul_pow]
  ring

/-- The size of the linearised equations in terms of pairs. -/
private theorem integral_flatHessian_add (hg : IsProfile κ g) {ρ : ℝ} (hρ : 0 < ρ)
    {V : ℂ → ℂ → SpinorPair} {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2)
    (hVxy : ∀ b z, V b z = flatPair v n τ ν w (x b (ρ * z)) (y b (ρ * z))) (k : ℂ → ℂ) :
    ∫ b, ∫ z, ‖flatHessian 1 v n τ ν (flatForm g ρ v ν) (flatSpinor κ g ρ n w) V b z +
        flatComode κ g ρ v n τ ν w (k b) z‖ ^ 2 = (ρ ^ 2)⁻¹ *
      ∫ b, ∫ z, (‖fderiv ℝ (fun b => x b z) b 1 + I • fderiv ℝ (fun b => x b z) b I +
          (ρ : ℂ) • adjointLinearised κ (realConnection g) (profileSection g) (y b) z +
            (ρ * conj (k b)) • translationMode κ (realConnection g) (profileSection g) z‖ ^ 2 +
        ‖fderiv ℝ (fun b => y b z) b 1 - I • fderiv ℝ (fun b => y b z) b I +
          (ρ : ℂ) • linearised κ (realConnection g) (profileSection g) (x b) z‖ ^ 2) := by
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  dsimp only
  rw [← integral_scaled hρ]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [h.flatHessian_eq hg hρ (hx.differentiable (by simp)) (hy.differentiable (by simp)) hVxy,
    h.flatComode_eq hg hρ, ← flatCopair_add, h.norm_flatCopair_sq, add_zero, add_comm]

end Scaled

/-- **The linear estimate at a flat vortex** in quaternions, with the constant one for the modes. -/
theorem exists_le_flatHessian (hg : IsProfile κ g) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (v n : Fin 3 → ℝ) (τ ν w : ℍ[ℝ]) (ρ : ℝ), v ⬝ᵥ v = 1 → n ⬝ᵥ n = 1 →
      ‖τ‖ = 1 → ‖ν‖ = 1 → ‖w‖ = 1 → ⟪τ, ν⟫ = 0 → ⟪imQ v * τ, ν⟫ = 0 → imQ v * w = w * imQ n →
      0 < ρ → ∀ (V : ℂ → ℂ → SpinorPair) (k : ℂ → ℂ), ContDiff ℝ ∞ (fun p : ℂ × ℂ => V p.1 p.2) →
      HasCompactSupport (fun p : ℂ × ℂ => V p.1 p.2) → Continuous k → HasCompactSupport k →
      (∀ b h, ∫ z, ⟪flatMode κ g ρ v n ν w h z, V b z⟫ = 0) →
      (∫ b, ∫ z, ‖flatComode κ g ρ v n τ ν w (k b) z‖ ^ 2) + c * ∫ b, ∫ z, (ρ ^ 2 * ‖V b z‖ ^ 2 +
          ‖fderiv ℝ (fun p : ℂ × ℂ => V p.1 p.2) (b, z)‖ ^ 2) ≤
        ∫ b, ∫ z, ‖flatHessian 1 v n τ ν (flatForm g ρ v ν) (flatSpinor κ g ρ n w) V b z +
          flatComode κ g ρ v n τ ν w (k b) z‖ ^ 2 := by
  obtain ⟨c, hc, hle⟩ := exists_le_plane hg.isVortex hκ (hg.integral_eq hκ)
  obtain ⟨Q, hQ⟩ := hg.exists_bound hκ 0
  simp only [norm_iteratedFDeriv_zero] at hQ
  have hC : 0 < 2 * (2 + 3 * Q ^ 2) + 2 := by positivity
  refine ⟨c / (2 * (2 + 3 * Q ^ 2) + 2), by positivity,
    fun v n τ ν w ρ hv hn hτ hν hw h1 h2 h3 hρ V k hV hVc hk hkc hm => ?_⟩
  have h : IsFlatFrame v n τ ν w := ⟨hv, hn, hτ, hν, hw, h1, h2, h3⟩
  obtain ⟨x, y, hx, hy, hxc, hyc, hVxy⟩ := exists_isometry_eq h.pairIsometry hρ hV hVc
  have huc : Continuous fun b => (ρ * conj (k b) : ℂ) :=
    continuous_const.mul (continuous_conj.comp hk)
  have hus : HasCompactSupport fun b => (ρ * conj (k b) : ℂ) :=
    hkc.comp_left (g := fun a : ℂ => (ρ * conj a : ℂ)) (by simp)
  have h4 := hle ρ x y _ hx hy hxc hyc huc hus fun b => integral_inner_eq_zero h hg hρ
    (hx.continuous.comp (.prodMk_right b)) (hxc.comp_isClosedEmbedding
      (.of_isEmbedding_isClosedMap (isEmbedding_prodMkRight b) (isClosedMap_prodMk_left b)))
    (hVxy b) (hm b)
  have hq := hg.isVortex.contDiff_connection.continuous
  have h5 := integral_density_le h hρ hq (fun z => (hQ z).1) hV hVc hx hy hxc hyc hVxy
  rw [integral_flatComode h hg hρ k, integral_flatHessian_add h hg hρ hx hy hVxy k]
  have h6 := continuous_density hq hx hy hxc hyc ρ
  have h7 := h6.1.integrable_of_hasCompactSupport h6.2 (μ := volume.prod volume)
    |>.integral_prod_left
  have h8 := integrable_norm_sq_mul huc hus
    (∫ z, ‖translationMode κ (realConnection g) (profileSection g) z‖ ^ 2)
  have h9 := integral_add h8 (h7.const_mul c)
  rw [integral_const_mul] at h9
  have h10 : c / (2 * (2 + 3 * Q ^ 2) + 2) * ∫ b, ∫ z, (ρ ^ 2 * ‖V b z‖ ^ 2 +
      ‖fderiv ℝ (fun p : ℂ × ℂ => V p.1 p.2) (b, z)‖ ^ 2) ≤ (ρ ^ 2)⁻¹ * (c *
        ∫ b, ∫ z, (‖fderiv ℝ (fun a => x a z) b‖ ^ 2 + ‖fderiv ℝ (fun a => y a z) b‖ ^ 2 +
          ρ ^ 2 * (planeDensity (realConnection g) (x b) z +
            planeDensity (realConnection g) (y b) z))) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    refine (mul_le_mul_of_nonneg_left h5 hc.le).trans_eq ?_
    ring
  refine (add_le_add_right h10 _).trans ?_
  rw [← mul_add, ← h9]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Eq.le ?_).trans h4
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  dsimp only
  congr 2
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only [planeDensity]
  ring

/-- The component along the translations is a smooth function of the base point. -/
private theorem contDiff_component {m : ℂ → EuclideanSpace ℂ (Fin 2)} (hm : ContDiff ℝ ∞ m)
    {y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2)
    (hyc : HasCompactSupport fun p : ℂ × ℂ => y p.1 p.2) :
    ContDiff ℝ ∞ (fun b => ∫ z, inner ℂ (m z) (y b z)) ∧
      HasCompactSupport fun b => ∫ z, inner ℂ (m z) (y b z) := by
  obtain ⟨R, -, hR⟩ := hyc.exists_pos_le_norm
  constructor
  · rw [← contDiffOn_univ]
    refine AngularForm.contDiffOn_integral (μ := volume) (R := fun _ => R) isOpen_univ
      (((hm.comp contDiff_snd).inner ℂ hy).contDiffOn) continuousOn_const fun b _ z h0 => ?_
    by_contra h1
    exact h0 (by rw [show y b z = 0 from hR (b, z) ((not_le.1 h1).le.trans (le_max_right _ _)),
      inner_zero_right])
  · refine .intro (isCompact_closedBall (0 : ℂ) R) fun b hb => ?_
    rw [mem_closedBall_zero_iff, not_le] at hb
    simp [fun z => show y b z = 0 from hR (b, z) (hb.le.trans (le_max_left _ _))]

/-- The linearised equation and its adjoint in all fibres. -/
private theorem integral_linearised_le_reflected {q α : ℂ → ℂ} (hv : IsVortex κ q α) (ρ : ℝ)
    {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2)
    (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2)
    (hyc : HasCompactSupport fun p : ℂ × ℂ => y p.1 p.2) :
    Integrable (fun b => (∫ z, ‖adjointLinearised κ q α (x b) z‖ ^ 2) +
        ∫ z, ‖linearised κ q α (y b) z‖ ^ 2) ∧
      ρ ^ 2 * ∫ b, ((∫ z, ‖adjointLinearised κ q α (x b) z‖ ^ 2) +
        ∫ z, ‖linearised κ q α (y b) z‖ ^ 2) ≤
      ∫ b, ∫ z, (‖-fderiv ℝ (fun b => y b z) b 1 + I • fderiv ℝ (fun b => y b z) b I +
          (ρ : ℂ) • adjointLinearised κ q α (x b) z‖ ^ 2 +
        ‖-fderiv ℝ (fun b => x b z) b 1 - I • fderiv ℝ (fun b => x b z) b I +
          (ρ : ℂ) • linearised κ q α (y b) z‖ ^ 2) := by
  set e : ℂ ≃ₗᵢ[ℝ] ℂ := conjLIE.trans (LinearIsometryEquiv.neg ℝ)
  have he (b : ℂ) : e b = -conj b := rfl
  have h1 {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2) :
      ContDiff ℝ ∞ fun p : ℂ × ℂ => x (e p.1) p.2 :=
    hx.comp ((e.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have h2 {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
      (hx : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2) :
      HasCompactSupport fun p : ℂ × ℂ => x (e p.1) p.2 :=
    hx.comp_homeomorph (e.toHomeomorph.prodCongr (.refl ℂ))
  have h3 {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2)
      (b z u : ℂ) : fderiv ℝ (fun b => x (e b) z) b u = fderiv ℝ (fun b => x b z) (e b) (e u) := by
    have h4 : DifferentiableAt ℝ (fun b => x b z) (e b) :=
      (hx.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
    exact congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2) => L u)
      (h4.hasFDerivAt.comp b e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  obtain ⟨h5, h6⟩ := integral_linearised_le (x := fun b => y (e b)) (y := fun b => x (e b)) hv ρ
    (h1 hy) (h1 hx) (h2 hyc) (h2 hxc)
  simp only [h3 hx, h3 hy, he 1, he I, map_one, conj_I, neg_neg, map_neg] at h6
  have h7 := e.measurePreserving
  have h8 := e.toHomeomorph.measurableEmbedding
  have h9 (F : ℂ → ℝ) : ∫ b, F (e b) = ∫ b, F b := h7.integral_comp h8 F
  refine ⟨(h7.integrable_comp_emb h8).1 h5, ?_⟩
  rw [h9 fun b => (∫ z, ‖adjointLinearised κ q α (x b) z‖ ^ 2) +
    ∫ z, ‖linearised κ q α (y b) z‖ ^ 2] at h6
  exact h6.trans_eq (h9 fun b => ∫ z, (‖-fderiv ℝ (fun b => y b z) b 1 +
    I • fderiv ℝ (fun b => y b z) b I + (ρ : ℂ) • adjointLinearised κ q α (x b) z‖ ^ 2 +
      ‖-fderiv ℝ (fun b => x b z) b 1 - I • fderiv ℝ (fun b => x b z) b I +
        (ρ : ℂ) • linearised κ q α (y b) z‖ ^ 2))

/-- The distance of a field in a fibre from a mode of the second type. -/
private theorem integral_norm_sub_flatComode (h : IsFlatFrame v n τ ν w) (hg : IsProfile κ g)
    (hκ : 0 < κ) {ρ : ℝ} (hρ : 0 < ρ) {U : ℂ → SpinorPair} {x y : ℂ → EuclideanSpace ℂ (Fin 2)}
    (hx : MemLp x 2) (hy : MemLp y 2)
    (hU : ∀ z, U z = flatCopair v n τ ν w (x (ρ * z)) (y (ρ * z))) (a : ℂ) :
    ∫ z, ‖U z - flatComode κ g ρ v n τ ν w (conj a / ρ) z‖ ^ 2 = (ρ ^ 2)⁻¹ * ((∫ z, ‖x z‖ ^ 2) +
      ∫ z, ‖y z - a • translationMode κ (realConnection g) (profileSection g) z‖ ^ 2) := by
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have h1 :
      MemLp (fun z => y z - a • translationMode κ (realConnection g) (profileSection g) z) 2 :=
    hy.sub ((hg.isVortex.memLp_translationMode hκ).const_smul a)
  rw [← integral_add ((memLp_two_iff_integrable_sq_norm hx.1).1 hx)
    ((memLp_two_iff_integrable_sq_norm h1.1).1 h1), ← integral_scaled hρ]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h2 : ρ * conj (conj a / ρ) = a := by
    rw [map_div₀, conj_conj, conj_ofReal, mul_div_cancel₀ _ hρ']
  have h3 : flatCopair v n τ ν w (x (ρ * z)) (y (ρ * z)) -
      flatCopair v n τ ν w 0 (a • translationMode κ (realConnection g) (profileSection g) (ρ * z)) =
        flatCopair v n τ ν w (x (ρ * z))
          (y (ρ * z) - a • translationMode κ (realConnection g) (profileSection g) (ρ * z)) := by
    rw [sub_eq_iff_eq_add, ← flatCopair_add, add_zero, sub_add_cancel]
  dsimp only
  rw [hU, h.flatComode_eq hg hρ, h2, h3, h.norm_flatCopair_sq]

/-- The size of the adjoint operator in terms of pairs. -/
private theorem integral_adjointHessian (h : IsFlatFrame v n τ ν w) (hg : IsProfile κ g) {ρ : ℝ}
    (hρ : 0 < ρ) {U : ℂ → ℂ → SpinorPair} {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2)
    (hU : ∀ b z, U b z = flatCopair v n τ ν w (x b (ρ * z)) (y b (ρ * z))) :
    ∫ b, ∫ z, ‖flatHessian (-1) v n τ ν (flatForm g ρ v ν) (flatSpinor κ g ρ n w) U b z‖ ^ 2 =
      (ρ ^ 2)⁻¹ * ∫ b, ∫ z, (‖-fderiv ℝ (fun b => y b z) b 1 + I • fderiv ℝ (fun b => y b z) b I +
          (ρ : ℂ) • adjointLinearised κ (realConnection g) (profileSection g) (x b) z‖ ^ 2 +
        ‖-fderiv ℝ (fun b => x b z) b 1 - I • fderiv ℝ (fun b => x b z) b I +
          (ρ : ℂ) • linearised κ (realConnection g) (profileSection g) (y b) z‖ ^ 2) := by
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  dsimp only
  rw [← integral_scaled hρ]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [h.adjointHessian_eq hg hρ (hx.differentiable (by simp)) (hy.differentiable (by simp)) hU,
    h.norm_flatPair_sq]

/-- The estimate in one fibre. -/
private theorem exists_fibre_le (hg : IsProfile κ g) (hκ : 0 < κ) :
    ∃ C, 0 < C ∧ ∀ x y : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ x → ContDiff ℝ ∞ y →
      HasCompactSupport x → HasCompactSupport y →
      (∫ z, ‖x z‖ ^ 2) + ∫ z, ‖y z - ((∫ z, inner ℂ
        (translationMode κ (realConnection g) (profileSection g) z) (y z)) /
          (∫ z, ‖translationMode κ (realConnection g) (profileSection g) z‖ ^ 2 : ℝ)) •
            translationMode κ (realConnection g) (profileSection g) z‖ ^ 2 ≤
        C * ((∫ z, ‖adjointLinearised κ (realConnection g) (profileSection g) x z‖ ^ 2) +
          ∫ z, ‖linearised κ (realConnection g) (profileSection g) y z‖ ^ 2) := by
  obtain ⟨C, hC, h1⟩ := hg.isVortex.exists_integral_norm_sub_smul_le hκ (hg.integral_eq hκ)
  obtain ⟨c, hc, h2⟩ := exists_le_adjointLinearised hκ (∫ z, (1 - ‖profileSection g z‖ ^ 2))
  refine ⟨c⁻¹ + C, by positivity, fun x y hx hy hxc hyc => ?_⟩
  have h3 := h2 hg.isVortex le_rfl x hx hxc
  have h4 := integrable_graph hg.isVortex.contDiff_connection hx hxc
  have h5 : ∫ z, ‖x z‖ ^ 2 ≤
      c⁻¹ * ∫ z, ‖adjointLinearised κ (realConnection g) (profileSection g) x z‖ ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) h3
    refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) h4 (ae_of_all _ fun z => ?_)
    dsimp only
    simp only [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have h6 : 0 ≤ ∫ z, ‖adjointLinearised κ (realConnection g) (profileSection g) x z‖ ^ 2 :=
    integral_nonneg fun z => by positivity
  have h7 : 0 ≤ ∫ z, ‖linearised κ (realConnection g) (profileSection g) y z‖ ^ 2 :=
    integral_nonneg fun z => by positivity
  have h8 := mul_nonneg hC.le h6
  have h9 := mul_nonneg (inv_nonneg.2 hc.le) h7
  refine (add_le_add h5 (h1 y hy hyc)).trans ?_
  linarith

/-- **The adjoint operator at a flat vortex** is large off the modes of the second type. -/
theorem exists_norm_sub_flatComode_le (hg : IsProfile κ g) (hκ : 0 < κ) :
    ∃ C : ℝ, ∀ (v n : Fin 3 → ℝ) (τ ν w : ℍ[ℝ]) (ρ : ℝ), v ⬝ᵥ v = 1 → n ⬝ᵥ n = 1 →
      ‖τ‖ = 1 → ‖ν‖ = 1 → ‖w‖ = 1 → ⟪τ, ν⟫ = 0 → ⟪imQ v * τ, ν⟫ = 0 → imQ v * w = w * imQ n →
      0 < ρ → ∀ U : ℂ → ℂ → SpinorPair, ContDiff ℝ ∞ (fun p : ℂ × ℂ => U p.1 p.2) →
      HasCompactSupport (fun p : ℂ × ℂ => U p.1 p.2) → ∃ k : ℂ → ℂ, ContDiff ℝ ∞ k ∧
        HasCompactSupport k ∧ ρ ^ 2 * ∫ b, ∫ z, ‖U b z - flatComode κ g ρ v n τ ν w (k b) z‖ ^ 2 ≤
          C * ∫ b, ∫ z,
            ‖flatHessian (-1) v n τ ν (flatForm g ρ v ν) (flatSpinor κ g ρ n w) U b z‖ ^ 2 := by
  obtain ⟨C, hC, hle⟩ := exists_fibre_le hg hκ
  have hm := hg.isVortex.contDiff_translationMode
  have hq := hg.isVortex.contDiff_connection
  have hα := hg.isVortex.contDiff_section
  refine ⟨C, fun v n τ ν w ρ hv hn hτ hν hw h1 h2 h3 hρ U hU hUc => ?_⟩
  have h : IsFlatFrame v n τ ν w := ⟨hv, hn, hτ, hν, hw, h1, h2, h3⟩
  obtain ⟨x, y, hx, hy, hxc, hyc, hUxy⟩ := exists_isometry_eq h.copairIsometry hρ hU hUc
  obtain ⟨ha, hac⟩ := contDiff_component hm hy hyc
  set N : ℂ := ofReal (∫ z, ‖translationMode κ (realConnection g) (profileSection g) z‖ ^ 2)
  refine ⟨fun b => conj ((∫ z, inner ℂ (translationMode κ (realConnection g) (profileSection g) z)
    (y b z)) / N) / ρ, (conjCLE.contDiff.comp (ha.div_const N)).div_const _,
    hac.comp_left (g := fun a : ℂ => conj (a / N) / ρ) (by simp), ?_⟩
  rw [integral_adjointHessian h hg hρ hx hy hUxy]
  have hs {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2)
      (b : ℂ) : HasCompactSupport (x b) :=
    hx.comp_isClosedEmbedding (.of_isEmbedding_isClosedMap (isEmbedding_prodMkRight b)
      (isClosedMap_prodMk_left b))
  have h4 (b : ℂ) := integral_norm_sub_flatComode h hg hκ hρ
    ((contDiff_slice hx b).continuous.memLp_of_hasCompactSupport (hs hxc b))
    ((contDiff_slice hy b).continuous.memLp_of_hasCompactSupport (hs hyc b)) (hUxy b)
  simp only [h4]
  rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  obtain ⟨h5, h6⟩ := integral_linearised_le_reflected hg.isVortex ρ hx hy hxc hyc
  refine (integral_mono_of_nonneg (ae_of_all _ fun b => by positivity) (h5.const_mul C)
    (ae_of_all _ fun b => hle _ _ (contDiff_slice hx b) (contDiff_slice hy b) (hs hxc b)
      (hs hyc b))).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  exact h6

end SeibergWitten.VortexSurface
