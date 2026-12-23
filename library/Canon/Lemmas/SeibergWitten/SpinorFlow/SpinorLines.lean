/-
Coordinates of spinors in two complex lines.
-/
import Canon.Lemmas.EmbeddedContact.Index.PositiveFrame
import Canon.Lemmas.EmbeddedContact.ManyValued.Transfer
import Canon.Lemmas.SeibergWitten.LargeField.CurvatureExcess
import Canon.Lemmas.SeibergWitten.LargeField.Phase
import Canon.Lemmas.SeibergWitten.SpinorFlow.PathDegree
import Canon.Lemmas.SeibergWitten.SpinorFlow.UnitSpinors
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Spinors as pairs of complex numbers

A unit vector `v` splits the spinors into the two complex lines `v a = a n` and `v b = -b n`. Unit
vectors of these lines give complex coordinates, which are negative.

## Main results

* `SeibergWitten.SpinorFlow.exists_lineEquiv`: these coordinates.
-/

open Filter Module Quaternion Topology
open scoped RealInnerProductSpace Matrix
open EmbeddedContact (det_eq_re_im pairBasis pairBasis_eq)
open FurtherProofs.PropertyP (quaternionBasis)

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {v n : Fin 3 → ℝ} {φ ψ a b : ℍ[ℝ]}

/-- The determinant of two spinors and their multiples. -/
theorem det_quaternionBasis_pair (n : Fin 3 → ℝ) (φ ψ : ℍ[ℝ]) :
    quaternionBasis.det ![φ, -(φ * imQ n), ψ, -(ψ * imQ n)] =
      ⟪φ * imQ n, ψ⟫ ^ 2 - n ⬝ᵥ n * (‖φ‖ ^ 2 * ‖ψ‖ ^ 2 - ⟪φ, ψ⟫ ^ 2) := by
  have h1 : quaternionBasis.toMatrix ![φ, -(φ * imQ n), ψ, -(ψ * imQ n)] =
      Matrix.of fun i j => ![![φ.re, φ.imI, φ.imJ, φ.imK],
        ![φ.imI * n 0 + φ.imJ * n 1 + φ.imK * n 2, -(φ.re * n 0 + φ.imJ * n 2 - φ.imK * n 1),
          -(φ.re * n 1 - φ.imI * n 2 + φ.imK * n 0), -(φ.re * n 2 + φ.imI * n 1 - φ.imJ * n 0)],
        ![ψ.re, ψ.imI, ψ.imJ, ψ.imK],
        ![ψ.imI * n 0 + ψ.imJ * n 1 + ψ.imK * n 2, -(ψ.re * n 0 + ψ.imJ * n 2 - ψ.imK * n 1),
          -(ψ.re * n 1 - ψ.imI * n 2 + ψ.imK * n 0), -(ψ.re * n 2 + ψ.imI * n 1 - ψ.imJ * n 0)]]
        j i := by
    ext i j
    rw [Basis.toMatrix_apply, FurtherProofs.PropertyP.coe_quaternionBasis_repr]
    fin_cases i <;> fin_cases j <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  have h2 (x : ℍ[ℝ]) : ‖x‖ ^ 2 = x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  rw [Basis.det_apply, h1, h2, h2]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, dotProduct,
    Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- A map from the plane to the spinors with a complex determinant is injective. -/
theorem injective_of_im_spinorInner_ne_zero {D : ℂ →L[ℝ] ℍ[ℝ]}
    (h : (spinorInner n (D Complex.I) (D 1)).im ≠ 0) : Function.Injective D := by
  have h1 (φ ψ : ℍ[ℝ]) : (spinorInner n ψ φ).im = -⟪φ * imQ n, ψ⟫ := by
    rw [spinorInner_eq_spinorQuotient, LargeField.spinorQuotient]
  have h2 (φ : ℍ[ℝ]) : ⟪φ * imQ n, φ⟫ = 0 := by
    have h := LargeField.inner_mul_imQ n φ φ
    rw [real_inner_comm (φ * imQ n) φ] at h
    exact self_eq_neg.1 h
  rw [h1, neg_ne_zero] at h
  refine (injective_iff_map_eq_zero D).2 fun z hz => ?_
  have h3 : D z = z.re • D 1 + z.im • D Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.re_add_im]
  have h4 : ⟪D 1 * imQ n, D z⟫ = z.im * ⟪D 1 * imQ n, D Complex.I⟫ := by
    rw [h3, inner_add_right, real_inner_smul_right, real_inner_smul_right, h2, mul_zero, zero_add]
  have h5 : ⟪D z * imQ n, D Complex.I⟫ = z.re * ⟪D 1 * imQ n, D Complex.I⟫ := by
    rw [h3, add_mul, smul_mul_assoc, smul_mul_assoc, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, h2, mul_zero, add_zero]
  rw [hz, inner_zero_right, eq_comm, mul_eq_zero] at h4
  rw [hz, zero_mul, inner_zero_left, eq_comm, mul_eq_zero] at h5
  exact Complex.ext (h5.resolve_right h) (h4.resolve_right h)

/-- **Unit spinors of the two lines** give complex coordinates, which are negative. -/
theorem exists_lineEquiv (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (hφ : imQ v * φ = φ * imQ n)
    (hψ : imQ v * ψ = -(ψ * imQ n)) (h1 : ‖φ‖ = 1) (h2 : ‖ψ‖ = 1) :
    ∃ L : (ℂ × ℂ) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3),
      (∀ c, L c = realAndVector (spinorSMul n c.1 φ + spinorSMul n c.2 ψ)) ∧
        (quaternionBasis.map realAndVector).det (L ∘ pairBasis) < 0 := by
  let f : ℂ × ℂ →ₗ[ℝ] ℍ[ℝ] :=
    { toFun c := spinorSMul n c.1 φ + spinorSMul n c.2 ψ
      map_add' c d := by
        simp only [spinorSMul_eq_sub, Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im]
        module
      map_smul' r c := by
        simp only [spinorSMul_eq_sub, Prod.smul_fst, Prod.smul_snd, Complex.smul_re,
          Complex.smul_im, smul_eq_mul, RingHom.id_apply]
        module }
  have h3 : quaternionBasis.det (f ∘ pairBasis) = -1 := by
    have h4 : f ∘ pairBasis = ![φ, -(φ * imQ n), ψ, -(ψ * imQ n)] := by
      rw [pairBasis_eq]
      funext i
      fin_cases i <;> simp [f, spinorSMul]
    have h5 : imQ v * (φ * imQ n) = φ * imQ n * imQ n := by rw [← mul_assoc, hφ]
    rw [h4, det_quaternionBasis_pair, inner_eq_zero_of_lines hv hn hφ hψ,
      inner_eq_zero_of_lines hv hn h5 hψ, hn, h1, h2]
    norm_num
  have h4 : (quaternionBasis.map realAndVector).det ((realAndVector.toLinearMap ∘ₗ f) ∘ pairBasis) =
      -1 := by
    rw [Basis.det_map, ← h3]
    rfl
  let L := LinearEquiv.ofIsUnitDet (f := realAndVector.toLinearMap ∘ₗ f) (v := pairBasis)
    (v' := quaternionBasis.map realAndVector) (by
      refine (congrArg IsUnit (Eq.trans ?_ h4)).mpr isUnit_one.neg
      rw [Basis.det_apply]
      congr 1
      ext i j
      rw [LinearMap.toMatrix_apply, Basis.toMatrix_apply]
      rfl)
  exact ⟨L.toContinuousLinearEquiv, fun c => rfl, lt_of_eq_of_lt h4 (by norm_num)⟩

/-- The coordinates of a spinor in unit spinors of the two lines. -/
theorem spinorSMul_spinorInner (n n' : Fin 3 → ℝ) (a φ : ℍ[ℝ]) :
    spinorSMul n' (spinorInner n a φ) φ = ⟪φ, a⟫ • φ + ⟪φ * imQ n, a⟫ • (φ * imQ n') := by
  rw [spinorSMul_eq_sub, spinorInner_eq_spinorQuotient, LargeField.spinorQuotient]
  simp

theorem continuous_spinorForm (φ : ℍ[ℝ]) : Continuous (spinorForm φ) := by
  refine continuous_clm_apply.2 fun χ => ?_
  have h := continuous_imQ
  simp only [spinorForm, sub_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  fun_prop

/-- The linear map that vanishes on the line `v χ = -χ n`. -/
def lineMap (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ q.1) + (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imQ q.2)

theorem lineMap_apply (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (χ : ℍ[ℝ]) :
    lineMap q χ = imQ q.1 * χ + χ * imQ q.2 := rfl

theorem continuous_lineMap : Continuous lineMap := by
  refine continuous_clm_apply.2 fun χ => ?_
  have h := continuous_imQ
  simp only [lineMap_apply]
  fun_prop

/-- The determinant of a map from the plane to the line `v χ = -χ n`. -/
theorem det_spinorForm_comp (hn : n ⬝ᵥ n = 1) (hψ : imQ v * ψ = -(ψ * imQ n)) (h1 : ‖ψ‖ = 1)
    {D : ℂ →L[ℝ] ℍ[ℝ]} (hD : ∀ h, imQ v * D h = -(D h * imQ n)) :
    ((spinorForm ψ n).comp D).det = (spinorInner n (D Complex.I) (D 1)).im := by
  rw [← spinorSMul_spinorInner_self hn hψ h1 (hD Complex.I),
    ← spinorSMul_spinorInner_self hn hψ h1 (hD 1), spinorInner_spinorSMul_spinorSMul hn h1,
    det_eq_re_im]
  simp only [ContinuousLinearMap.comp_apply, spinorForm_apply, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The line has complex dimension one. -/
theorem finrank_ker_lineMap_le (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) :
    finrank ℝ (lineMap (v, n)).ker ≤ 2 := by
  obtain ⟨ψ, h1, hψ⟩ := exists_unit_spinor_neg hv hn
  let S : ℂ →ₗ[ℝ] ℍ[ℝ] :=
    (Complex.reCLM.smulRight ψ - Complex.imCLM.smulRight (ψ * imQ n) : ℂ →L[ℝ] ℍ[ℝ])
  have h2 : (lineMap (v, n)).ker ≤ LinearMap.range S := fun χ hχ => by
    have h3 : imQ v * χ + χ * imQ n = 0 := hχ
    refine ⟨spinorInner n χ ψ, Eq.trans ?_
      (spinorSMul_spinorInner_self hn hψ h1 (eq_neg_of_add_eq_zero_left h3))⟩
    rw [spinorSMul_eq_sub]
    rfl
  refine (Submodule.finrank_mono h2).trans (S.finrank_range_le.trans_eq ?_)
  exact Complex.finrank_real_complex

/-- **In nearby lines** the coordinates are nearly the same. -/
theorem eventually_norm_sub_lt {X : Type*} [TopologicalSpace X] {v n : X → Fin 3 → ℝ} {p : X}
    (hv : ContinuousAt v p) (hn : ContinuousAt n p) (hv1 : v p ⬝ᵥ v p = 1)
    (hn1 : ∀ q, n q ⬝ᵥ n q = 1)
    (hφ : imQ (v p) * φ = φ * imQ (n p)) (hψ : imQ (v p) * ψ = -(ψ * imQ (n p))) (h1 : ‖φ‖ = 1)
    (h2 : ‖ψ‖ = 1) : ∀ᶠ q in 𝓝 p, ∀ a b : ℍ[ℝ], imQ (v q) * a = a * imQ (n q) →
      imQ (v q) * b = -(b * imQ (n q)) → a + b ≠ 0 →
        ‖spinorSMul (n p) (spinorInner (n q) a φ) φ +
          spinorSMul (n p) (spinorInner (n q) b ψ) ψ - (a + b)‖ < ‖a + b‖ := by
  let A (q : X) (χ : ℍ[ℝ]) := LargeField.alphaPart (v q) (n q) χ
  let B (q : X) (χ : ℍ[ℝ]) := LargeField.betaPart (v q) (n q) χ
  let R (q : X) (χ : ℍ[ℝ]) : ℍ[ℝ] := spinorSMul (n p) (spinorInner (n q) (A q χ) φ) φ +
    spinorSMul (n p) (spinorInner (n q) (B q χ) ψ) ψ - χ
  have hR (χ : ℍ[ℝ]) : R p χ = 0 := by
    have h3 : spinorSMul (n p) (spinorInner (n p) (A p χ) φ) φ = A p χ := by
      rw [spinorInner_eq_spinorQuotient]
      exact LargeField.spinorSMul_spinorQuotient (hn1 p) hφ
        (LargeField.imQ_mul_alphaPart hv1 (hn1 p)) h1
    have h4 : spinorSMul (n p) (spinorInner (n p) (B p χ) ψ) ψ = B p χ :=
      spinorSMul_spinorInner_self (hn1 p) hψ h2 (LargeField.imQ_mul_betaPart hv1 (hn1 p))
    simp only [R, h3, h4, A, B, LargeField.alphaPart_add_betaPart, sub_self]
  have hc (χ : ℍ[ℝ]) : ContinuousAt (fun x : X × ℍ[ℝ] => R x.1 x.2) (p, χ) := by
    have h3 : ContinuousAt (fun x : X × ℍ[ℝ] => imQ (v x.1)) (p, χ) :=
      continuous_imQ.continuousAt.comp (hv.comp (f := Prod.fst) continuousAt_fst)
    have h4 : ContinuousAt (fun x : X × ℍ[ℝ] => imQ (n x.1)) (p, χ) :=
      continuous_imQ.continuousAt.comp (hn.comp (f := Prod.fst) continuousAt_fst)
    simp only [R, spinorSMul_spinorInner, A, B, LargeField.alphaPart, LargeField.betaPart]
    fun_prop
  have h3 : ∀ᶠ q in 𝓝 p, ∀ χ ∈ Metric.sphere (0 : ℍ[ℝ]) 1, ‖R q χ‖ < 1 := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun χ _ => ?_
    have h4 := (hc χ).norm
    exact h4.eventually (gt_mem_nhds (by simp [hR]))
  filter_upwards [h3] with q hq a b ha hb hab
  have h5 : imQ (v q) * a * imQ (n q) = -a := by
    rw [ha, mul_assoc, imQ_mul_self_of_dotProduct_self (hn1 q), mul_neg_one]
  have h6 : imQ (v q) * b * imQ (n q) = b := by
    rw [hb, neg_mul, mul_assoc, imQ_mul_self_of_dotProduct_self (hn1 q), mul_neg_one, neg_neg]
  have hA : A q (‖a + b‖⁻¹ • (a + b)) = ‖a + b‖⁻¹ • a := by
    simp only [A, LargeField.alphaPart, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h5, h6]
    module
  have hB : B q (‖a + b‖⁻¹ • (a + b)) = ‖a + b‖⁻¹ • b := by
    simp only [B, LargeField.betaPart, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h5, h6]
    module
  have h4 := hq (‖a + b‖⁻¹ • (a + b)) (by simpa using norm_smul_inv_norm (𝕜 := ℝ) hab)
  have h5 : R q (‖a + b‖⁻¹ • (a + b)) = ‖a + b‖⁻¹ • (spinorSMul (n p) (spinorInner (n q) a φ) φ +
      spinorSMul (n p) (spinorInner (n q) b ψ) ψ - (a + b)) := by
    simp only [R, hA, hB, spinorSMul_spinorInner, inner_smul_right]
    module
  rw [h5, norm_smul, norm_inv, norm_norm, inv_mul_lt_one₀ (norm_pos_iff.2 hab)] at h4
  exact h4

end SeibergWitten.SpinorFlow
