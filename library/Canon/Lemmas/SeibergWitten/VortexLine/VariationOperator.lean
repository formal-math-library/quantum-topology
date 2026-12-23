/-
The extended Hessian at the variations of a vortex along a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.OperatorBound
import Canon.Lemmas.SeibergWitten.VortexLine.TubeOperator

/-!
# The extended Hessian at variations of a vortex

Let the linearised equation on a space of variations `M s` of a vortex along a closed orbit be
`s' = A s`, with the second parts `N s`. At the cut-off field with the parts `M s` and `N s` the
extended Hessian of a pair near the vortex is `i M (s' - A s)`, up to an error without powers of the
length `ρ`.

## Main results

* `SeibergWitten.VortexLine.norm_operatorFirst_sub_le`: the first part.
* `SeibergWitten.VortexLine.norm_operatorSecond_le`: the second part.
-/

open Complex StableMappingClass.Moduli SeibergWitten.PlaneVortex
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ} {q α : ℂ → ℂ} {φ : ℂ → ℝ} {z : ℂ}

private theorem norm_pair_le (a b : ℂ) : ‖(!₂[a, b] : EuclideanSpace ℂ (Fin 2))‖ ≤ ‖a‖ + ‖b‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  show ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ _
  nlinarith [norm_nonneg a, norm_nonneg b]

/-! ### Products with real functions -/

section Product

variable {ν : ℝ} {μ : ℂ} {x y : ℂ → EuclideanSpace ℂ (Fin 2)}

private theorem fderiv_smul_apply (hφ : DifferentiableAt ℝ φ z) (hx : DifferentiableAt ℝ x z)
    (i : Fin 2) (v : ℂ) : fderiv ℝ (fun w => φ w * x w i) z v =
      φ z * fderiv ℝ (fun w => x w i) z v + fderiv ℝ φ z v * x z i := by
  have h : DifferentiableAt ℝ (fun w => x w i) z :=
    ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars
      ℝ).differentiableAt.comp z hx
  simp only [← real_smul]
  rw [fderiv_fun_smul hφ h]
  simp

private theorem transport_smul (hφ : DifferentiableAt ℝ φ z) (hx : DifferentiableAt ℝ x z) :
    transport q ν μ (fun w => φ w • x w) z =
      φ z • transport q ν μ x z + fderiv ℝ φ z (flow ν μ z) • x z := by
  have h (i : Fin 2) := fderiv_smul_apply hφ hx i (flow ν μ z)
  ext i
  fin_cases i
  · simp [transport]
    linear_combination h 0
  · simp [transport, along_eq]
    linear_combination h 1

private theorem cotransport_smul (hφ : DifferentiableAt ℝ φ z) (hx : DifferentiableAt ℝ x z) :
    cotransport q ν μ (fun w => φ w • x w) z =
      φ z • cotransport q ν μ x z + fderiv ℝ φ z (flow ν μ z) • x z := by
  have h (i : Fin 2) := fderiv_smul_apply hφ hx i (flow ν μ z)
  ext i
  fin_cases i
  · simp [cotransport]
    linear_combination h 0
  · simp [cotransport, along_eq]
    linear_combination h 1

private theorem norm_fderiv_add_le (φ : ℂ → ℝ) (z : ℂ) {a : ℂ} (ha : ‖a‖ = 1) (b : ℂ) :
    ‖(fderiv ℝ φ z 1 : ℂ) * b + a * (fderiv ℝ φ z I * b)‖ ≤ 2 * ‖fderiv ℝ φ z‖ * ‖b‖ := by
  have h (v : ℂ) (hv : ‖v‖ = 1) : ‖(fderiv ℝ φ z v : ℂ)‖ * ‖b‖ ≤ ‖fderiv ℝ φ z‖ * ‖b‖ := by
    gcongr
    simpa [hv] using (fderiv ℝ φ z).le_opNorm v
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, ha, one_mul]
  linarith [h 1 norm_one, h I norm_I]

private theorem norm_le_of_apply {f x : EuclideanSpace ℂ (Fin 2)} {C : ℝ} (hC : 0 ≤ C)
    (h0 : ‖f 0‖ ≤ 2 * C * ‖x 0‖) (h1 : ‖f 1‖ ≤ 2 * C * ‖x 1‖) : ‖f‖ ≤ 4 * C * ‖x‖ := by
  have h2 : f = !₂[f 0, f 1] := by
    ext i
    fin_cases i <;> rfl
  have h3 (i : Fin 2) := mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) hC
  rw [h2]
  linarith [norm_pair_le (f 0) (f 1), h3 0, h3 1]

/-- The commutator of the linearised equation with a function. -/
private theorem norm_linearised_smul_sub_le (hφ : DifferentiableAt ℝ φ z)
    (hx : DifferentiableAt ℝ x z) :
    ‖linearised κ q α (fun w => φ w • x w) z - φ z • linearised κ q α x z‖ ≤
      4 * ‖fderiv ℝ φ z‖ * ‖x z‖ := by
  have h (i : Fin 2) := fderiv_smul_apply hφ hx i
  refine norm_le_of_apply (norm_nonneg _) ?_ ?_
  · convert norm_fderiv_add_le φ z (a := -I) (by simp) (x z 0) using 2
    simp [linearised, wirtinger]
    linear_combination h 0 1 - I * h 0 I
  · convert norm_fderiv_add_le φ z norm_I (x z 1) using 2
    simp [linearised, dbar, wirtingerBar]
    linear_combination h 1 1 + I * h 1 I

/-- The commutator of the adjoint of the linearised equation with a function. -/
private theorem norm_adjointLinearised_smul_sub_le (hφ : DifferentiableAt ℝ φ z)
    (hx : DifferentiableAt ℝ x z) :
    ‖adjointLinearised κ q α (fun w => φ w • x w) z - φ z • adjointLinearised κ q α x z‖ ≤
      4 * ‖fderiv ℝ φ z‖ * ‖x z‖ := by
  have h (i : Fin 2) := fderiv_smul_apply hφ hx i
  rw [norm_sub_rev]
  refine norm_le_of_apply (norm_nonneg _) ?_ ?_
  · convert norm_fderiv_add_le φ z norm_I (x z 0) using 2
    simp [adjointLinearised, wirtingerBar]
    linear_combination h 0 1 + I * h 0 I
  · convert norm_fderiv_add_le φ z (a := -I) (by simp) (x z 1) using 2
    simp [adjointLinearised, del, wirtinger]
    linear_combination h 1 1 - I * h 1 I

end Product

/-! ### Bounds for the terms of the extended Hessian -/

section Terms

variable {ν : ℝ} {μ : ℂ} {y : ℂ → EuclideanSpace ℂ (Fin 2)}

private theorem norm_bracketFirst_le (hκ : 0 ≤ κ) (x y : EuclideanSpace ℂ (Fin 2)) :
    ‖bracketFirst κ x y‖ ≤ 3 * √(2 * κ) * (‖x‖ * ‖y‖) := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ((norm_bracketFirst_sq_le hκ x y).trans ?_)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [mul_nonneg hκ (mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖))]

private theorem norm_cotransport_le (hy : DifferentiableAt ℝ y z) : ‖cotransport q ν μ y z‖ ≤
    2 * ‖fderiv ℝ y z‖ * ‖flow ν μ z‖ + (‖q z‖ * ‖flow ν μ z‖ + |ν|) * ‖y z‖ := by
  have h (i : Fin 2) : ‖fderiv ℝ (fun w => y w i) z (flow ν μ z)‖ ≤
      ‖fderiv ℝ y z‖ * ‖flow ν μ z‖ := by
    rw [fderiv_coordinate hy]
    exact (PiLp.norm_apply_le _ i).trans ((fderiv ℝ y z).le_opNorm _)
  have h1 : ‖y z 1‖ ≤ ‖y z‖ := PiLp.norm_apply_le (y z) 1
  have h2 : ‖((conj (q z) * flow ν μ z).re : ℂ)‖ ≤ ‖q z‖ * ‖flow ν μ z‖ := by
    rw [norm_real, ← RCLike.norm_conj (q z), ← norm_mul]
    exact abs_re_le_norm _
  refine (norm_pair_le _ _).trans ?_
  rw [along_eq]
  have h3 : ‖fderiv ℝ (fun w => y w 1) z (flow ν μ z) -
      I * ((conj (q z) * flow ν μ z).re : ℝ) * y z 1 - I * ν * y z 1‖ ≤
        ‖fderiv ℝ y z‖ * ‖flow ν μ z‖ + ‖q z‖ * ‖flow ν μ z‖ * ‖y z‖ + |ν| * ‖y z‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (h 1) ?_)) ?_)
    · rw [norm_mul, norm_mul, norm_I, one_mul]
      exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  linarith [h 0]

private theorem norm_bilinear_le (x y x' y' : EuclideanSpace ℂ (Fin 2)) :
    ‖(!₂[I * (conj (x 1) * x' 1 - y 1 * conj (y' 1)),
      -(I * (x 0 * x' 1 + x' 0 * x 1 + conj (y 0) * y' 1 + conj (y' 0) * y 1))] :
        EuclideanSpace ℂ (Fin 2))‖ ≤ 3 * (‖x‖ * ‖x'‖ + ‖y‖ * ‖y'‖) := by
  have h (x y : EuclideanSpace ℂ (Fin 2)) (i j : Fin 2) : ‖x i‖ * ‖y j‖ ≤ ‖x‖ * ‖y‖ :=
    mul_le_mul (PiLp.norm_apply_le x i) (PiLp.norm_apply_le y j) (norm_nonneg _) (norm_nonneg _)
  refine (norm_pair_le _ _).trans ?_
  rw [norm_neg, norm_mul, norm_mul, norm_I, one_mul, one_mul]
  have h1 := norm_sub_le (conj (x 1) * x' 1) (y 1 * conj (y' 1))
  have h2 := norm_add_le (x 0 * x' 1 + x' 0 * x 1 + conj (y 0) * y' 1) (conj (y' 0) * y 1)
  have h3 := norm_add_le (x 0 * x' 1 + x' 0 * x 1) (conj (y 0) * y' 1)
  have h4 := norm_add_le (x 0 * x' 1) (x' 0 * x 1)
  simp only [norm_mul, RCLike.norm_conj] at h1 h2 h3 h4
  linarith [h x x' 1 1, h y y' 1 1, h x x' 0 1, h x x' 1 0, h y y' 0 1, h y y' 1 0,
    mul_comm ‖x' 0‖ ‖x 1‖, mul_comm ‖y' 0‖ ‖y 1‖]

private theorem norm_operatorSecond_le_add {ν : ℝ → ℝ} {μ : ℝ → ℂ} {ρ t : ℝ}
    {x y x' y' : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hρ : 0 ≤ ρ) :
    ‖operatorSecond κ q α ρ ν μ x y x' y' t z‖ ≤ ρ * ‖linearised κ q α (x' t) z‖ +
      3 * √(2 * κ) * (ρ * ‖x t z‖ * ‖x' t z‖ + ρ * ‖y t z‖ * ‖y' t z‖) +
        (‖deriv (fun s => y' s z) t‖ + ‖cotransport q (ν t) (μ t) (y' t) z‖) := by
  have h := mul_le_mul_of_nonneg_left (norm_bilinear_le (x t z) (y t z) (x' t z) (y' t z))
    (mul_nonneg hρ (Real.sqrt_nonneg (2 * κ)))
  rw [operatorSecond]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [smul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_real, Real.norm_of_nonneg hρ]
    · rw [norm_smul, norm_smul, norm_real, norm_real, Real.norm_of_nonneg hρ,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
      linarith
  · rw [norm_smul, norm_I, one_mul]
    exact norm_add_le _ _

end Terms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ℝ → ℝ} {μ : ℝ → ℂ} {ρ t : ℝ}
  {x y : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {M : ℂ → E →L[ℝ] EuclideanSpace ℂ (Fin 2)}
  {N : ℝ × ℂ → E →L[ℝ] EuclideanSpace ℂ (Fin 2)} {η : EuclideanSpace ℂ (Fin 2)} {s : ℝ → E} {a : E}

/-! ### Families of linear maps at moving vectors -/

private theorem hasDerivAt_family (hN : DifferentiableAt ℝ N (t, z)) (hs : DifferentiableAt ℝ s t) :
    HasDerivAt (fun r => N (r, z) (s r))
      (fderiv ℝ N (t, z) (1, 0) (s t) + N (t, z) (deriv s t)) t :=
  (HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, z)) t hN.hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t z))).clm_apply hs.hasDerivAt

private theorem norm_deriv_family_le (hN : DifferentiableAt ℝ N (t, z))
    (hs : DifferentiableAt ℝ s t) : ‖deriv (fun r => N (r, z) (s r)) t‖ ≤
      ‖fderiv ℝ N (t, z)‖ * ‖s t‖ + ‖N (t, z)‖ * ‖deriv s t‖ := by
  have h := (fderiv ℝ N (t, z)).le_opNorm (1, 0)
  rw [Prod.norm_mk, norm_zero, norm_one, max_eq_left zero_le_one, mul_one] at h
  rw [(hasDerivAt_family hN hs).deriv]
  exact (norm_add_le _ _).trans (add_le_add (((fderiv ℝ N (t, z) (1, 0)).le_opNorm _).trans
    (by gcongr)) ((N (t, z)).le_opNorm _))

private theorem hasFDerivAt_family (hN : DifferentiableAt ℝ N (t, z)) (v : E) :
    HasFDerivAt (fun w => N (t, w) v)
      (((fderiv ℝ N (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)).flip v) z := by
  simpa using (hN.hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z)).clm_apply
    (hasFDerivAt_const v z)

private theorem norm_fderiv_family_le (hN : DifferentiableAt ℝ N (t, z)) (v : E) :
    ‖fderiv ℝ (fun w => N (t, w) v) z‖ ≤ ‖fderiv ℝ N (t, z)‖ * ‖v‖ := by
  rw [(hasFDerivAt_family hN v).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h := (fderiv ℝ N (t, z) (0, w)).le_opNorm v
  have h' := (fderiv ℝ N (t, z)).le_opNorm (0, w)
  rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg w)] at h'
  calc _ ≤ ‖fderiv ℝ N (t, z)‖ * ‖w‖ * ‖v‖ := h.trans (by gcongr)
    _ = _ := by ring

/-! ### The first part -/

private theorem operatorFirst_eq (hM : DifferentiableAt ℝ M z) (hφ : DifferentiableAt ℝ φ z)
    (hs : DifferentiableAt ℝ s t)
    (hN : adjointLinearised κ q α (fun w => N (t, w) (s t)) z + bracketFirst κ (M z (s t)) η +
      I • (transport q (ν t) (μ t) (fun w => M w (s t)) z + M z a) = 0) :
    operatorFirst κ q α ρ ν μ x y (fun r w => (ρ * φ w) • M w (s r))
        (fun r w => φ w • N (r, w) (s r)) t z - (ρ * φ z) • I • M z (deriv s t - a) =
      I • (ρ * fderiv ℝ φ z (flow (ν t) (μ t) z)) • M z (s t) +
      (ρ • (adjointLinearised κ q α (fun w => φ w • N (t, w) (s t)) z -
          φ z • adjointLinearised κ q α (fun w => N (t, w) (s t)) z) +
        ((ρ * φ z) • bracketFirst κ (x t z) (N (t, z) (s t)) +
          (ρ * φ z) • bracketFirst κ (M z (s t)) (ρ • y t z - η))) := by
  have h1 : deriv (fun r => (ρ * φ z) • M z (s r)) t = (ρ * φ z) • M z (deriv s t) :=
    (((M z).hasFDerivAt.comp_hasDerivAt t hs.hasDerivAt).const_smul (ρ * φ z)).deriv
  have h2 : transport q (ν t) (μ t) (fun w => (ρ * φ w) • M w (s t)) z =
      (ρ * φ z) • transport q (ν t) (μ t) (fun w => M w (s t)) z +
        (ρ * fderiv ℝ φ z (flow (ν t) (μ t) z)) • M z (s t) := by
    rw [transport_smul (hφ.const_mul ρ) (hM.clm_apply (differentiableAt_const _)),
      fderiv_const_mul hφ]
    rfl
  have h3 (c : ℝ) (x y : EuclideanSpace ℂ (Fin 2)) :
      bracketFirst κ (c • x) y = c • bracketFirst κ x y := by
    ext i
    fin_cases i <;> simp [bracketFirst] <;> ring
  have h4 (c : ℝ) (x y : EuclideanSpace ℂ (Fin 2)) :
      bracketFirst κ x (c • y) = c • bracketFirst κ x y := by
    ext i
    fin_cases i <;> simp [bracketFirst] <;> ring
  have h5 (x y y' : EuclideanSpace ℂ (Fin 2)) :
      bracketFirst κ x (y - y') = bracketFirst κ x y - bracketFirst κ x y' := by
    ext i
    fin_cases i <;> simp [bracketFirst] <;> ring
  rw [operatorFirst, h1, h2, h3, h4, h5, h4, map_sub]
  simp only [← Complex.coe_smul, ofReal_mul] at hN ⊢
  linear_combination (norm := module) ((ρ : ℂ) * φ z) • hN

variable {A : ℝ} (hA : 1 ≤ A) (hκA : 3 * √(2 * κ) ≤ A) (hρ : 1 ≤ ρ)
  (hM : DifferentiableAt ℝ M z) (hNz : DifferentiableAt ℝ N (t, z)) (hφ : DifferentiableAt ℝ φ z)
  (hs : DifferentiableAt ℝ s t) (hφ2 : ρ ^ 2 * ‖fderiv ℝ φ z‖ ≤ A * ‖z‖) (hν : |ν t| ≤ A / 2)
  (hμ : ‖μ t‖ ≤ A / 2) (hx : ρ ^ 2 * (|φ z| * ‖x t z‖) ≤ A)
  (hy : ρ * (|φ z| * ‖ρ • y t z - η‖) ≤ A)
include hA hκA hρ hM hNz hφ hs hφ2 hν hμ hx hy

/-- **The first part of the extended Hessian** at a cut-off variation with its correction. -/
theorem norm_operatorFirst_sub_le (hκ : 0 ≤ κ)
    (hN : adjointLinearised κ q α (fun w => N (t, w) (s t)) z + bracketFirst κ (M z (s t)) η +
      I • (transport q (ν t) (μ t) (fun w => M w (s t)) z + M z a) = 0) :
    ‖operatorFirst κ q α ρ ν μ x y (fun r w => (ρ * φ w) • M w (s r))
        (fun r w => φ w • N (r, w) (s r)) t z - (ρ * φ z) • I • M z (deriv s t - a)‖ ≤
      7 * A ^ 2 * ((1 + ‖z‖) ^ 2 * (‖M z‖ + ‖N (t, z)‖) * ‖s t‖) := by
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  have hρ2 : ρ ≤ ρ ^ 2 := le_self_pow₀ hρ two_ne_zero
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hA2 : A ≤ A ^ 2 := le_self_pow₀ hA two_ne_zero
  have h1 : ρ * ‖fderiv ℝ φ z‖ ≤ A * ‖z‖ :=
    (mul_le_mul_of_nonneg_right hρ2 (norm_nonneg _)).trans hφ2
  have h2 : ρ * (|φ z| * ‖x t z‖) ≤ A :=
    (mul_le_mul_of_nonneg_right hρ2 (by positivity)).trans hx
  have h3 : ‖N (t, z) (s t)‖ ≤ ‖N (t, z)‖ * ‖s t‖ := (N (t, z)).le_opNorm _
  have h3' : ‖M z (s t)‖ ≤ ‖M z‖ * ‖s t‖ := (M z).le_opNorm _
  have h4 : ‖flow (ν t) (μ t) z‖ ≤ A * ‖z‖ := (norm_flow_le hν hμ le_rfl).trans_eq (by ring)
  have hz := norm_nonneg z
  set W := (1 + ‖z‖) ^ 2 with hW
  have hW0 : W = 1 + 2 * ‖z‖ + ‖z‖ * ‖z‖ := by rw [hW]; ring
  have hW1 : ‖z‖ * ‖z‖ ≤ W := by linarith
  have hW2 : ‖z‖ ≤ W := by linarith [mul_nonneg hz hz]
  have hW3 : 1 ≤ W := by linarith [mul_nonneg hz hz]
  rw [operatorFirst_eq hM hφ hs hN]
  have e1 : ‖I • (ρ * fderiv ℝ φ z (flow (ν t) (μ t) z)) • M z (s t)‖ ≤
      A ^ 2 * (W * ‖M z‖ * ‖s t‖) := by
    rw [norm_smul, norm_I, one_mul, norm_smul, norm_mul, Real.norm_of_nonneg hρ0]
    calc _ ≤ ρ * (‖fderiv ℝ φ z‖ * ‖flow (ν t) (μ t) z‖) * (‖M z‖ * ‖s t‖) := by
          gcongr
          exact (fderiv ℝ φ z).le_opNorm _
      _ = (ρ * ‖fderiv ℝ φ z‖) * ‖flow (ν t) (μ t) z‖ * (‖M z‖ * ‖s t‖) := by ring
      _ ≤ (A * ‖z‖) * (A * ‖z‖) * (‖M z‖ * ‖s t‖) := by gcongr
      _ = A ^ 2 * (‖z‖ * ‖z‖ * ‖M z‖ * ‖s t‖) := by ring
      _ ≤ _ := by gcongr
  have e2 : ‖ρ • (adjointLinearised κ q α (fun w => φ w • N (t, w) (s t)) z -
      φ z • adjointLinearised κ q α (fun w => N (t, w) (s t)) z)‖ ≤
        4 * A ^ 2 * (W * ‖N (t, z)‖ * ‖s t‖) := by
    rw [norm_smul, Real.norm_of_nonneg hρ0]
    calc _ ≤ ρ * (4 * ‖fderiv ℝ φ z‖ * (‖N (t, z)‖ * ‖s t‖)) := by
          gcongr
          exact (norm_adjointLinearised_smul_sub_le hφ
            (hasFDerivAt_family hNz (s t)).differentiableAt).trans (by gcongr)
      _ = 4 * (ρ * ‖fderiv ℝ φ z‖) * (‖N (t, z)‖ * ‖s t‖) := by ring
      _ ≤ 4 * (A * ‖z‖) * (‖N (t, z)‖ * ‖s t‖) := by gcongr
      _ = 4 * A * (‖z‖ * ‖N (t, z)‖ * ‖s t‖) := by ring
      _ ≤ _ := by gcongr
  have e3 : ‖(ρ * φ z) • bracketFirst κ (x t z) (N (t, z) (s t))‖ ≤
      A ^ 2 * (W * ‖N (t, z)‖ * ‖s t‖) := by
    rw [norm_smul, norm_mul, Real.norm_of_nonneg hρ0, Real.norm_eq_abs]
    calc _ ≤ ρ * |φ z| * (A * (‖x t z‖ * (‖N (t, z)‖ * ‖s t‖))) := by
          gcongr
          exact (norm_bracketFirst_le hκ _ _).trans (by gcongr)
      _ = A * (ρ * (|φ z| * ‖x t z‖)) * (1 * ‖N (t, z)‖ * ‖s t‖) := by ring
      _ ≤ A * A * (W * ‖N (t, z)‖ * ‖s t‖) := by gcongr
      _ = _ := by ring
  have e4 : ‖(ρ * φ z) • bracketFirst κ (M z (s t)) (ρ • y t z - η)‖ ≤
      A ^ 2 * (W * ‖M z‖ * ‖s t‖) := by
    rw [norm_smul, norm_mul, Real.norm_of_nonneg hρ0, Real.norm_eq_abs]
    calc _ ≤ ρ * |φ z| * (A * (‖M z‖ * ‖s t‖ * ‖ρ • y t z - η‖)) := by
          gcongr
          exact (norm_bracketFirst_le hκ _ _).trans (by gcongr)
      _ = A * (ρ * (|φ z| * ‖ρ • y t z - η‖)) * (1 * ‖M z‖ * ‖s t‖) := by ring
      _ ≤ A * A * (W * ‖M z‖ * ‖s t‖) := by gcongr
      _ = _ := by ring
  refine ((norm_add_le _ _).trans (add_le_add e1 ((norm_add_le _ _).trans
    (add_le_add e2 ((norm_add_le _ _).trans (add_le_add e3 e4)))))).trans ?_
  have h6 : 0 ≤ A ^ 2 * (W * ‖M z‖ * ‖s t‖) := by positivity
  have h7 : 0 ≤ A ^ 2 * (W * ‖N (t, z)‖ * ‖s t‖) := by positivity
  linarith

/-- **The second part of the extended Hessian** at a cut-off variation with its correction. -/
theorem norm_operatorSecond_le (hM0 : linearised κ q α (fun w => M w (s t)) z = 0)
    (hφ1 : |φ z| ≤ 1) (hq : ‖q z‖ ≤ A) (hη : ‖η‖ ≤ A) :
    ‖operatorSecond κ q α ρ ν μ x y (fun r w => (ρ * φ w) • M w (s r))
        (fun r w => φ w • N (r, w) (s r)) t z‖ ≤
      16 * A ^ 2 * ((1 + ‖z‖) ^ 2 *
        (‖M z‖ + ‖N (t, z)‖ + ‖fderiv ℝ N (t, z)‖) * (‖s t‖ + ‖deriv s t‖)) := by
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hz := norm_nonneg z
  set W := (1 + ‖z‖) ^ 2 with hW
  have hW0 : W = 1 + 2 * ‖z‖ + ‖z‖ * ‖z‖ := by rw [hW]; ring
  have hW1 : ‖z‖ * ‖z‖ ≤ W := by linarith
  have hW2 : ‖z‖ ≤ W := by linarith [mul_nonneg hz hz]
  have hW3 : 1 ≤ W := by linarith [mul_nonneg hz hz]
  set S := W * (‖M z‖ + ‖N (t, z)‖ + ‖fderiv ℝ N (t, z)‖) * (‖s t‖ + ‖deriv s t‖) with hS
  have hS0 : 0 ≤ S := by positivity
  have g (b : ℝ) (hb : b ≤ ‖M z‖ + ‖N (t, z)‖ + ‖fderiv ℝ N (t, z)‖) :
      W * b * ‖s t‖ ≤ S := by
    rw [hS]
    gcongr
    exact le_add_of_nonneg_right (norm_nonneg _)
  have g1 : W * ‖M z‖ * ‖s t‖ ≤ S :=
    g _ (by linarith [norm_nonneg (N (t, z)), norm_nonneg (fderiv ℝ N (t, z))])
  have g2 : W * ‖N (t, z)‖ * ‖s t‖ ≤ S :=
    g _ (by linarith [norm_nonneg (M z), norm_nonneg (fderiv ℝ N (t, z))])
  have g3 : W * ‖fderiv ℝ N (t, z)‖ * ‖s t‖ ≤ S :=
    g _ (by linarith [norm_nonneg (M z), norm_nonneg (N (t, z))])
  refine (norm_operatorSecond_le_add hρ0).trans ?_
  have f1 : ρ * ‖linearised κ q α (fun w => (ρ * φ w) • M w (s t)) z‖ ≤ 4 * A * S := by
    have h := norm_linearised_smul_sub_le (κ := κ) (q := q) (α := α) (hφ.const_mul ρ)
      (hM.clm_apply (differentiableAt_const (s t)))
    rw [hM0, smul_zero, sub_zero, fderiv_const_mul hφ, norm_smul, Real.norm_of_nonneg hρ0] at h
    calc _ ≤ ρ * (4 * (ρ * ‖fderiv ℝ φ z‖) * (‖M z‖ * ‖s t‖)) := by
          gcongr
          exact h.trans (by gcongr; exact (M z).le_opNorm _)
      _ = 4 * (ρ ^ 2 * ‖fderiv ℝ φ z‖) * (‖M z‖ * ‖s t‖) := by ring
      _ ≤ 4 * (A * ‖z‖) * (‖M z‖ * ‖s t‖) := by gcongr
      _ = 4 * A * (‖z‖ * ‖M z‖ * ‖s t‖) := by ring
      _ ≤ 4 * A * (W * ‖M z‖ * ‖s t‖) := by gcongr
      _ ≤ _ := by gcongr
  have f2 : ρ * ‖x t z‖ * ‖(ρ * φ z) • M z (s t)‖ + ρ * ‖y t z‖ * ‖φ z • N (t, z) (s t)‖ ≤
      3 * A * S := by
    have h5 : ρ * (|φ z| * ‖y t z‖) ≤ 2 * A := by
      have h6 : ρ * ‖y t z‖ ≤ ‖η‖ + ‖ρ • y t z - η‖ := by
        rw [← Real.norm_of_nonneg hρ0, ← norm_smul, Real.norm_of_nonneg hρ0]
        exact norm_le_norm_add_norm_sub' _ _
      have h7 : |φ z| * ‖η‖ ≤ 1 * A := by gcongr
      have h8 : |φ z| * ‖ρ • y t z - η‖ ≤ A := (le_mul_of_one_le_left (by positivity) hρ).trans hy
      linarith [mul_le_mul_of_nonneg_left h6 (abs_nonneg (φ z))]
    rw [norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg hρ0, Real.norm_eq_abs]
    calc _ ≤ ρ * ‖x t z‖ * (ρ * |φ z| * (‖M z‖ * ‖s t‖)) +
          ρ * ‖y t z‖ * (|φ z| * (‖N (t, z)‖ * ‖s t‖)) := by
          gcongr
          · exact (M z).le_opNorm _
          · exact (N (t, z)).le_opNorm _
      _ = (ρ ^ 2 * (|φ z| * ‖x t z‖)) * (1 * ‖M z‖ * ‖s t‖) +
          (ρ * (|φ z| * ‖y t z‖)) * (1 * ‖N (t, z)‖ * ‖s t‖) := by ring
      _ ≤ A * (W * ‖M z‖ * ‖s t‖) + 2 * A * (W * ‖N (t, z)‖ * ‖s t‖) := by gcongr
      _ ≤ A * S + 2 * A * S := by gcongr
      _ = _ := by ring
  have hA2 : A ≤ A ^ 2 := le_self_pow₀ hA two_ne_zero
  have f3 : ‖deriv (fun r => φ z • N (r, z) (s r)) t‖ ≤ A ^ 2 * S := by
    have h := norm_deriv_family_le hNz hs
    have h1 : 0 ≤ W * (‖M z‖ * (‖s t‖ + ‖deriv s t‖) + ‖N (t, z)‖ * ‖s t‖ +
      ‖fderiv ℝ N (t, z)‖ * ‖deriv s t‖) := by positivity
    have h2 : deriv (fun r => φ z • N (r, z) (s r)) t = φ z • deriv (fun r => N (r, z) (s r)) t :=
      ((hasDerivAt_family hNz hs).differentiableAt.hasDerivAt.const_smul (φ z)).deriv
    rw [h2, norm_smul, Real.norm_eq_abs]
    calc _ ≤ 1 * (‖fderiv ℝ N (t, z)‖ * ‖s t‖ + ‖N (t, z)‖ * ‖deriv s t‖) := by gcongr
      _ ≤ W * (‖fderiv ℝ N (t, z)‖ * ‖s t‖ + ‖N (t, z)‖ * ‖deriv s t‖) := by gcongr
      _ ≤ S := by rw [hS]; linarith
      _ ≤ _ := le_mul_of_one_le_left hS0 (hA.trans hA2)
  have f4 : ‖cotransport q (ν t) (μ t) (fun w => φ w • N (t, w) (s t)) z‖ ≤ 8 * A ^ 2 * S := by
    have hd := hasFDerivAt_family hNz (s t)
    have h1 := norm_cotransport_le (q := q) (ν := ν t) (μ := μ t) hd.differentiableAt
    have h2 := norm_fderiv_family_le hNz (s t)
    have h3 := (N (t, z)).le_opNorm (s t)
    have h4 : ‖flow (ν t) (μ t) z‖ ≤ A * ‖z‖ := (norm_flow_le hν hμ le_rfl).trans_eq (by ring)
    have h5 : |ν t| ≤ A := by linarith
    have h6 : ‖fderiv ℝ φ z‖ ≤ A * ‖z‖ :=
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hρ)).trans hφ2
    rw [cotransport_smul hφ hd.differentiableAt]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs]
    calc _ ≤ 1 * (2 * (‖fderiv ℝ N (t, z)‖ * ‖s t‖) * (A * ‖z‖) +
            (A * (A * ‖z‖) + A) * (‖N (t, z)‖ * ‖s t‖)) +
          (A * ‖z‖) * (A * ‖z‖) * (‖N (t, z)‖ * ‖s t‖) := by
          gcongr
          · exact h1.trans (by gcongr)
          · exact ((fderiv ℝ φ z).le_opNorm _).trans (by gcongr)
      _ = 2 * A * (‖z‖ * ‖fderiv ℝ N (t, z)‖ * ‖s t‖) + A ^ 2 * (‖z‖ * ‖N (t, z)‖ * ‖s t‖) +
          A * (1 * ‖N (t, z)‖ * ‖s t‖) + A ^ 2 * (‖z‖ * ‖z‖ * ‖N (t, z)‖ * ‖s t‖) := by ring
      _ ≤ 2 * A ^ 2 * (W * ‖fderiv ℝ N (t, z)‖ * ‖s t‖) + A ^ 2 * (W * ‖N (t, z)‖ * ‖s t‖) +
          A ^ 2 * (W * ‖N (t, z)‖ * ‖s t‖) + A ^ 2 * (W * ‖N (t, z)‖ * ‖s t‖) := by gcongr
      _ ≤ 2 * A ^ 2 * S + A ^ 2 * S + A ^ 2 * S + A ^ 2 * S := by gcongr
      _ ≤ _ := by linarith [mul_nonneg (sq_nonneg A) hS0]
  calc _ ≤ 4 * A * S + A * (3 * A * S) + (A ^ 2 * S + 8 * A ^ 2 * S) := by gcongr
    _ ≤ 4 * (A * A) * S + A * (3 * A * S) + (A ^ 2 * S + 8 * A ^ 2 * S) := by
        gcongr
        exact le_mul_of_one_le_left hA0 hA
    _ = _ := by ring

end SeibergWitten.VortexLine
