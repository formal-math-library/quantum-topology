/-
The derivative at the pair of the poles of the inverse of the two rulings of the quadric, read
in the flat chart.
-/
import Canon.Lemmas.Manifold3.Quadric.RulingMaps
import Canon.Lemmas.Manifold3.Quadric.PoleParam
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The derivative of the inverse of the rulings at the pair of the poles

The inverse `rulingInv` of the two rulings of the quadric, composed with the map `w` of the
quadric to `ℝ⁴` (`Manifold3.Quadric.flatMap`) and with the two parametrisations `northParam`
and `southParam` of neighbourhoods of the poles, is a map `ℝ⁴ → ℝ⁴`. At the point
`(4/5, 3/5, 2/5, 1/5)`, which goes to the pair of the poles, its derivative is the automorphism
`q ↦ (1/32) (q₀ + q₁ - q₂ + q₃, q₀ - q₁ - q₂ - q₃, -q₀ + q₁ - q₂ - q₃, q₀ + q₁ + q₂ - q₃)`.

## Main results

* `Manifold3.Quadric.hasFDerivAt_flatMap_rulingInv_apply`: the four coordinates of the
  derivative of `flatMap ∘ rulingInv` along two maps to `ℝ³` which take the values `e₃` and
  `-e₃` at a point.
* `Manifold3.Quadric.hasFDerivAt_flatMap_rulingInv`: the derivative at
  `(4/5, 3/5, 2/5, 1/5)` is the automorphism `Manifold3.Quadric.rulingDerivEquiv`.
* `Manifold3.Quadric.det_rulingDerivEquiv_neg`: this automorphism reverses orientation.
-/

noncomputable section

namespace Manifold3

namespace Quadric

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a quotient by a function with value `2` and derivative zero. -/
theorem hasFDerivAt_div_two {f s : E → ℝ} {f' : E →L[ℝ] ℝ} {c : E}
    (hf : HasFDerivAt f f' c) (hs : HasFDerivAt s (0 : E →L[ℝ] ℝ) c) (es : s c = 2) :
    HasFDerivAt (fun q => f q / s q) ((1 / 2 : ℝ) • f') c := by
  have hne : s c ≠ 0 := by
    rw [es]
    exact two_ne_zero
  have h1 : HasFDerivAt (fun q => (s q)⁻¹) (0 : E →L[ℝ] ℝ) c := by
    have h := (hasDerivAt_inv hne).comp_hasFDerivAt c hs
    rwa [smul_zero] at h
  have h2 := hf.fun_mul h1
  rw [smul_zero, zero_add, es] at h2
  have h3 : (fun q => f q / s q) = fun q => f q * (s q)⁻¹ := funext fun q => div_eq_mul_inv _ _
  rw [h3]
  exact h2.congr_fderiv (by rw [one_div])

/-- The derivative of a product with a function with value `1` and derivative zero. -/
theorem hasFDerivAt_mul_of_eq_one {r f : E → ℝ} {f' : E →L[ℝ] ℝ} {c : E}
    (hr : HasFDerivAt r (0 : E →L[ℝ] ℝ) c) (er : r c = 1) (hf : HasFDerivAt f f' c) :
    HasFDerivAt (fun q => r q * f q) f' c := by
  have h := hr.fun_mul hf
  rwa [er, one_smul, smul_zero, add_zero] at h

/-- The normalising factor `1 / √(1 + f² + g²)` has derivative zero where `f` and `g` vanish. -/
theorem hasFDerivAt_inv_sqrt_one_add {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {c : E}
    (hf : HasFDerivAt f f' c) (hg : HasFDerivAt g g' c) (ef : f c = 0) (eg : g c = 0) :
    HasFDerivAt (fun q => (Real.sqrt (1 + f q ^ 2 + g q ^ 2))⁻¹) (0 : E →L[ℝ] ℝ) c := by
  have h1 : HasFDerivAt (fun q => 1 + f q ^ 2 + g q ^ 2) (0 : E →L[ℝ] ℝ) c := by
    have h := ((hf.pow 2).const_add 1).fun_add (hg.pow 2)
    refine h.congr_fderiv ?_
    rw [ef, eg]
    simp
  have e1 : 1 + f c ^ 2 + g c ^ 2 = 1 := by
    rw [ef, eg]
    norm_num
  have h2 := h1.sqrt (by rw [e1]; exact one_ne_zero)
  rw [smul_zero] at h2
  have h3 := (hasDerivAt_inv (x := Real.sqrt (1 + f c ^ 2 + g c ^ 2))
    (by rw [e1, Real.sqrt_one]; exact one_ne_zero)).comp_hasFDerivAt c h2
  rwa [smul_zero] at h3

/-- The four coordinates of the derivative of `flatMap ∘ rulingInv` along two maps to `ℝ³`
which take the values `e₃` and `-e₃` at a point and whose third coordinates have derivative
zero there. -/
theorem hasFDerivAt_flatMap_rulingInv_apply {x0 x1 x2 y0 y1 y2 : E → ℝ}
    {x0' x1' y0' y1' : E →L[ℝ] ℝ} {c : E}
    (hx0 : HasFDerivAt x0 x0' c) (hx1 : HasFDerivAt x1 x1' c)
    (hx2 : HasFDerivAt x2 (0 : E →L[ℝ] ℝ) c)
    (hy0 : HasFDerivAt y0 y0' c) (hy1 : HasFDerivAt y1 y1' c)
    (hy2 : HasFDerivAt y2 (0 : E →L[ℝ] ℝ) c)
    (ex0 : x0 c = 0) (ex1 : x1 c = 0) (ex2 : x2 c = 1)
    (ey0 : y0 c = 0) (ey1 : y1 c = 0) (ey2 : y2 c = -1) :
    HasFDerivAt (fun q => flatMap (rulingInv !₂[x0 q, x1 q, x2 q] !₂[y0 q, y1 q, y2 q]) 0)
        ((1 / 2 : ℝ) • (x0' - y0' + x1' + y1')) c ∧
      HasFDerivAt (fun q => flatMap (rulingInv !₂[x0 q, x1 q, x2 q] !₂[y0 q, y1 q, y2 q]) 1)
        ((1 / 2 : ℝ) • (x0' - y0' - x1' - y1')) c ∧
      HasFDerivAt (fun q => flatMap (rulingInv !₂[x0 q, x1 q, x2 q] !₂[y0 q, y1 q, y2 q]) 2)
        ((1 / 2 : ℝ) • (x1' - y1' - x0' - y0')) c ∧
      HasFDerivAt (fun q => flatMap (rulingInv !₂[x0 q, x1 q, x2 q] !₂[y0 q, y1 q, y2 q]) 3)
        ((1 / 2 : ℝ) • (x0' + y0' + x1' - y1')) c := by
  have hs : HasFDerivAt (fun q => 1 - (x0 q * y0 q + x1 q * y1 q + x2 q * y2 q))
      (0 : E →L[ℝ] ℝ) c := by
    have h := (((hx0.fun_mul hy0).fun_add (hx1.fun_mul hy1)).fun_add
      (hx2.fun_mul hy2)).const_sub 1
    refine h.congr_fderiv ?_
    rw [ex0, ex1, ey0, ey1]
    simp
  have es : 1 - (x0 c * y0 c + x1 c * y1 c + x2 c * y2 c) = 2 := by
    rw [ex0, ex1, ex2, ey0, ey1, ey2]
    norm_num
  have ha0 := hasFDerivAt_div_two (hx0.fun_sub hy0) hs es
  have ha1 := hasFDerivAt_div_two (hx1.fun_sub hy1) hs es
  have ha2 := hasFDerivAt_div_two (hx2.fun_sub hy2) hs es
  have hb0 := hasFDerivAt_div_two ((hx1.fun_mul hy2).fun_sub (hx2.fun_mul hy1)) hs es
  have hb1 := hasFDerivAt_div_two ((hx2.fun_mul hy0).fun_sub (hx0.fun_mul hy2)) hs es
  have hb2 := hasFDerivAt_div_two ((hx0.fun_mul hy1).fun_sub (hx1.fun_mul hy0)) hs es
  have k0 : HasFDerivAt
      (fun q => flatMap (rulingInv !₂[x0 q, x1 q, x2 q] !₂[y0 q, y1 q, y2 q]) 0) _ c :=
    ((hb2.const_sub 1).fun_mul ha0).fun_sub (ha2.fun_mul hb0)
  have k1 : HasFDerivAt
      (fun q => flatMap (rulingInv !₂[x0 q, x1 q, x2 q] !₂[y0 q, y1 q, y2 q]) 1) _ c :=
    ((hb2.const_sub 1).fun_mul hb0).fun_add (ha2.fun_mul ha0)
  have k2 : HasFDerivAt
      (fun q => flatMap (rulingInv !₂[x0 q, x1 q, x2 q] !₂[y0 q, y1 q, y2 q]) 2) _ c :=
    ((hb2.const_sub 1).fun_mul ha1).fun_sub (ha2.fun_mul hb1)
  have k3 : HasFDerivAt
      (fun q => flatMap (rulingInv !₂[x0 q, x1 q, x2 q] !₂[y0 q, y1 q, y2 q]) 3) _ c :=
    ((hb2.const_sub 1).fun_mul hb1).fun_add (ha2.fun_mul ha1)
  rw [es, ex0, ex1, ex2, ey0, ey1, ey2] at k0 k1 k2 k3
  refine ⟨k0.congr_fderiv ?_, k1.congr_fderiv ?_, k2.congr_fderiv ?_, k3.congr_fderiv ?_⟩
  · ext v
    simp
    ring
  · ext v
    simp
    ring
  · ext v
    simp
    ring
  · ext v
    simp
    ring

end Abstract

/-- The automorphism `q ↦ (1/32) (q₀ + q₁ - q₂ + q₃, q₀ - q₁ - q₂ - q₃, -q₀ + q₁ - q₂ - q₃,
q₀ + q₁ + q₂ - q₃)` of `ℝ⁴`, with inverse eight times its transpose matrix of signs. -/
def rulingDerivEquiv : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[(q 0 + q 1 - q 2 + q 3) / 32, (q 0 - q 1 - q 2 - q 3) / 32,
        (-q 0 + q 1 - q 2 - q 3) / 32, (q 0 + q 1 + q 2 - q 3) / 32]
      map_add' := fun q q' => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r q => by
        ext i
        fin_cases i <;> simp <;> ring
      invFun := fun w => !₂[8 * (w 0 + w 1 - w 2 + w 3), 8 * (w 0 - w 1 + w 2 + w 3),
        8 * (-w 0 - w 1 - w 2 + w 3), 8 * (w 0 - w 1 - w 2 - w 3)]
      left_inv := fun q => by
        ext i
        fin_cases i <;> simp <;> ring
      right_inv := fun w => by
        ext i
        fin_cases i <;> simp <;> ring }

/-- The values of the automorphism `rulingDerivEquiv`. -/
theorem rulingDerivEquiv_apply (q : EuclideanSpace ℝ (Fin 4)) :
    rulingDerivEquiv q = !₂[(q 0 + q 1 - q 2 + q 3) / 32, (q 0 - q 1 - q 2 - q 3) / 32,
      (-q 0 + q 1 - q 2 - q 3) / 32, (q 0 + q 1 + q 2 - q 3) / 32] :=
  rfl

/-- The derivative of a centred and scaled coordinate of `ℝ⁴`. -/
theorem hasFDerivAt_sub_div_sixteen (i : Fin 4) (m : ℝ) (c : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) => (q i - m) / 16)
      ((1 / 16 : ℝ) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) c := by
  have h : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) => q i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) c :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
  have h2 := (h.sub_const m).mul_const (1 / 16 : ℝ)
  simp only [div_eq_mul_inv, one_mul] at h2 ⊢
  exact h2

/-- The automorphism `rulingDerivEquiv` reverses orientation: its determinant is negative. -/
theorem det_rulingDerivEquiv_neg :
    LinearMap.det (rulingDerivEquiv.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0 := by
  have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (rulingDerivEquiv.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      !![1 / 32, 1 / 32, -1 / 32, 1 / 32; 1 / 32, -1 / 32, -1 / 32, -1 / 32;
        -1 / 32, 1 / 32, -1 / 32, -1 / 32; 1 / 32, 1 / 32, 1 / 32, -1 / 32] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, rulingDerivEquiv_apply]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, hM,
    Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  norm_num

/-- **The derivative of the product parametrisation at the centre.** The map
`q ↦ flatMap (rulingInv (northParam (q₀, q₁)) (southParam (q₂, q₃)))` of `ℝ⁴` has the derivative
`rulingDerivEquiv` at the point `(4/5, 3/5, 2/5, 1/5)`. -/
theorem hasFDerivAt_flatMap_rulingInv :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 4) =>
        flatMap (rulingInv (northParam !₂[q 0, q 1] : EuclideanSpace ℝ (Fin 3))
          (southParam !₂[q 2, q 3] : EuclideanSpace ℝ (Fin 3))))
      (rulingDerivEquiv : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      !₂[4 / 5, 3 / 5, 2 / 5, 1 / 5] := by
  have hp0 := hasFDerivAt_sub_div_sixteen 0 (4 / 5) !₂[4 / 5, 3 / 5, 2 / 5, 1 / 5]
  have hp1 := hasFDerivAt_sub_div_sixteen 1 (3 / 5) !₂[4 / 5, 3 / 5, 2 / 5, 1 / 5]
  have hp2 := hasFDerivAt_sub_div_sixteen 2 (2 / 5) !₂[4 / 5, 3 / 5, 2 / 5, 1 / 5]
  have hp3 := hasFDerivAt_sub_div_sixteen 3 (1 / 5) !₂[4 / 5, 3 / 5, 2 / 5, 1 / 5]
  have e0 : ((!₂[4 / 5, 3 / 5, 2 / 5, 1 / 5] : EuclideanSpace ℝ (Fin 4)) 0 - 4 / 5) / 16 = 0 := by
    simp
  have e1 : ((!₂[4 / 5, 3 / 5, 2 / 5, 1 / 5] : EuclideanSpace ℝ (Fin 4)) 1 - 3 / 5) / 16 = 0 := by
    simp
  have e2 : ((!₂[4 / 5, 3 / 5, 2 / 5, 1 / 5] : EuclideanSpace ℝ (Fin 4)) 2 - 2 / 5) / 16 = 0 := by
    simp
  have e3 : ((!₂[4 / 5, 3 / 5, 2 / 5, 1 / 5] : EuclideanSpace ℝ (Fin 4)) 3 - 1 / 5) / 16 = 0 := by
    simp
  have hr := hasFDerivAt_inv_sqrt_one_add hp0 hp1 e0 e1
  have hr' := hasFDerivAt_inv_sqrt_one_add hp2 hp3 e2 e3
  have er : (Real.sqrt (1 +
      (((!₂[4 / 5, 3 / 5, 2 / 5, 1 / 5] : EuclideanSpace ℝ (Fin 4)) 0 - 4 / 5) / 16) ^ 2 +
      (((!₂[4 / 5, 3 / 5, 2 / 5, 1 / 5] : EuclideanSpace ℝ (Fin 4)) 1 - 3 / 5) / 16) ^ 2))⁻¹ =
      1 := by
    rw [e0, e1]
    simp
  have er' : (Real.sqrt (1 +
      (((!₂[4 / 5, 3 / 5, 2 / 5, 1 / 5] : EuclideanSpace ℝ (Fin 4)) 2 - 2 / 5) / 16) ^ 2 +
      (((!₂[4 / 5, 3 / 5, 2 / 5, 1 / 5] : EuclideanSpace ℝ (Fin 4)) 3 - 1 / 5) / 16) ^ 2))⁻¹ =
      1 := by
    rw [e2, e3]
    simp
  obtain ⟨k0, k1, k2, k3⟩ := hasFDerivAt_flatMap_rulingInv_apply
    (hasFDerivAt_mul_of_eq_one hr er hp0) (hasFDerivAt_mul_of_eq_one hr er hp1)
    (hasFDerivAt_mul_of_eq_one hr er (hasFDerivAt_const (1 : ℝ) _))
    (hasFDerivAt_mul_of_eq_one hr' er' hp2) (hasFDerivAt_mul_of_eq_one hr' er' hp3)
    (hasFDerivAt_mul_of_eq_one hr' er' (hasFDerivAt_const (-1 : ℝ) _))
    (by rw [er, e0, mul_zero]) (by rw [er, e1, mul_zero]) (by rw [er, mul_one])
    (by rw [er', e2, mul_zero]) (by rw [er', e3, mul_zero]) (by rw [er', one_mul])
  have hfun : (fun q : EuclideanSpace ℝ (Fin 4) =>
      flatMap (rulingInv (northParam !₂[q 0, q 1] : EuclideanSpace ℝ (Fin 3))
        (southParam !₂[q 2, q 3] : EuclideanSpace ℝ (Fin 3)))) = fun q =>
      flatMap (rulingInv
        !₂[(Real.sqrt (1 + ((q 0 - 4 / 5) / 16) ^ 2 + ((q 1 - 3 / 5) / 16) ^ 2))⁻¹ *
            ((q 0 - 4 / 5) / 16),
          (Real.sqrt (1 + ((q 0 - 4 / 5) / 16) ^ 2 + ((q 1 - 3 / 5) / 16) ^ 2))⁻¹ *
            ((q 1 - 3 / 5) / 16),
          (Real.sqrt (1 + ((q 0 - 4 / 5) / 16) ^ 2 + ((q 1 - 3 / 5) / 16) ^ 2))⁻¹ * 1]
        !₂[(Real.sqrt (1 + ((q 2 - 2 / 5) / 16) ^ 2 + ((q 3 - 1 / 5) / 16) ^ 2))⁻¹ *
            ((q 2 - 2 / 5) / 16),
          (Real.sqrt (1 + ((q 2 - 2 / 5) / 16) ^ 2 + ((q 3 - 1 / 5) / 16) ^ 2))⁻¹ *
            ((q 3 - 1 / 5) / 16),
          (Real.sqrt (1 + ((q 2 - 2 / 5) / 16) ^ 2 + ((q 3 - 1 / 5) / 16) ^ 2))⁻¹ * (-1)]) := by
    funext q
    rw [coe_northParam, coe_southParam]
    congr 2
    · exact ext_three rfl rfl rfl
    · exact ext_three rfl rfl rfl
  rw [hfun, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine k0.congr_fderiv ?_
    ext v
    simp [rulingDerivEquiv_apply]
    ring
  · refine k1.congr_fderiv ?_
    ext v
    simp [rulingDerivEquiv_apply]
    ring
  · refine k2.congr_fderiv ?_
    ext v
    simp [rulingDerivEquiv_apply]
    ring
  · refine k3.congr_fderiv ?_
    ext v
    simp [rulingDerivEquiv_apply]
    ring

end Quadric

end Manifold3
