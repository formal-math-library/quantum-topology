/-
The Pontryagin integral of the tautological line of the complex projective plane.
-/
import Canon.Lemmas.Kirby.ProjectivePlane
import Canon.Lemmas.Manifold.WedgeAt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The projection on the tautological line over an affine chart

At `x ∈ ℝ⁴ = ℂ²` let `v` be the affine vector and `p = v v* / |v|²` the projection on its line.
With `w` the part of `dv u` orthogonal to `v` one has `dp u = (w v* + v w*) / |v|²`, so that
`p (dp a) (dp b) = h (a, b) p` for the hermitian form `h` of Fubini and Study, and the alternating
sum `tr (p dp dp dp dp)` on the coordinate frame is `-8 det h = -8 / (1 + |x|²)³`.

## Main definitions

* `Manifold.PlaneProjection.projection`: the projection `p`.
* `Manifold.PlaneProjection.projectionDeriv`: its derivative, entry by entry.
* `Manifold.PlaneProjection.chernDensity`: the alternating sum of `tr (p dp dp dp dp)`.

## Main results

* `Manifold.PlaneProjection.chernDensity_eq`: its value.
* `Manifold.PlaneProjection.integrable_chernDensity`, `integral_chernDensity`: its integral
  over the chart is `-4 π²`.
-/

open Matrix MeasureTheory Set Filter
open scoped ContDiff Topology ComplexConjugate Real

noncomputable section

namespace Manifold.PlaneProjection

/-- Four-space. -/
private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

open Kirby (toR4 toR4_symm_apply)
open Kirby.ProjectivePlane (vec)

/-- The affine vector at a point of the chart. -/
def affineVec (x : E₄) : Fin 3 → ℂ :=
  vec 2 (toR4.symm x)

/-- The projection on the line of the affine vector. -/
def projection (x : E₄) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((∑ i, ‖affineVec x i‖ ^ 2 : ℝ) : ℂ)⁻¹ • vecMulVec (affineVec x) (star (affineVec x))

/-- The derivative of the projection at `x` along `u`. -/
def projectionDeriv (x u : E₄) : Matrix (Fin 3) (Fin 3) ℂ :=
  of fun i j => fderiv ℝ (fun y => projection y i j) x u

/-- The alternating sum of `tr (p dp dp dp dp)` on the coordinate frame. -/
def chernDensity (x : E₄) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (projection x * projectionDeriv x (EuclideanSpace.single (σ 0) 1) *
      projectionDeriv x (EuclideanSpace.single (σ 1) 1) *
      projectionDeriv x (EuclideanSpace.single (σ 2) 1) *
      projectionDeriv x (EuclideanSpace.single (σ 3) 1)).trace

/-- The affine vector in coordinates. -/
theorem affineVec_eq (x : E₄) : affineVec x = ![⟨x 0, x 1⟩, ⟨x 2, x 3⟩, 1] := by
  rw [affineVec, toR4_symm_apply]
  funext i
  fin_cases i <;> simp [vec, Fin.insertNth, Fin.succAboveCases]

/-- The linear part of the affine vector. -/
def affineLinear (u : E₄) : Fin 3 → ℂ :=
  ![⟨u 0, u 1⟩, ⟨u 2, u 3⟩, 0]

/-- The affine vector along a line. -/
theorem affineVec_add_smul (x u : E₄) (t : ℝ) :
    affineVec (x + t • u) = affineVec x + t • affineLinear u := by
  rw [affineVec_eq, affineVec_eq, affineLinear]
  funext i
  fin_cases i <;> apply Complex.ext <;> simp

/-- The squared length of the affine vector. -/
theorem sum_norm_sq_affineVec (x : E₄) : ∑ i, ‖affineVec x i‖ ^ 2 = 1 + ‖x‖ ^ 2 := by
  simp [affineVec_eq, Fin.sum_univ_three, Fin.sum_univ_four, Complex.sq_norm, Complex.normSq_apply,
    EuclideanSpace.norm_sq_eq]
  ring

/-- The affine vector paired with itself. -/
theorem star_dotProduct_affineVec (x : E₄) :
    star (affineVec x) ⬝ᵥ affineVec x = ((∑ i, ‖affineVec x i‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- The squared length is not zero. -/
theorem sum_norm_sq_affineVec_ne_zero (x : E₄) :
    ((∑ i, ‖affineVec x i‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, sum_norm_sq_affineVec]
  positivity

/-- The part of the linear part orthogonal to the affine vector. -/
def normalVec (x u : E₄) : Fin 3 → ℂ :=
  affineLinear u - (((∑ i, ‖affineVec x i‖ ^ 2 : ℝ) : ℂ)⁻¹ *
    (star (affineVec x) ⬝ᵥ affineLinear u)) • affineVec x

/-- It is orthogonal to the affine vector. -/
theorem star_dotProduct_normalVec (x u : E₄) : star (affineVec x) ⬝ᵥ normalVec x u = 0 := by
  rw [normalVec, dotProduct_sub, dotProduct_smul, star_dotProduct_affineVec, smul_eq_mul,
    mul_right_comm, inv_mul_cancel₀ (sum_norm_sq_affineVec_ne_zero x), one_mul, sub_self]

/-- The entries of the projection are differentiable. -/
theorem differentiableAt_projection (x : E₄) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y => projection y i j) x := by
  have hv : ∀ k, DifferentiableAt ℝ (fun y : E₄ => affineVec y k) x := fun k => by
    have h : ContDiff ℝ ∞ fun y : E₄ => affineVec y k :=
      ((Kirby.ProjectivePlane.contDiff_vec 2 k).restrict_scalars ℝ).comp toR4.symm.contDiff
    exact (h.differentiable (by simp)) x
  have hs' : DifferentiableAt ℝ (fun y : E₄ => ∑ i, ‖affineVec y i‖ ^ 2) x :=
    DifferentiableAt.fun_sum (u := Finset.univ) fun k _ => (hv k).norm_sq ℝ
  have hs : DifferentiableAt ℝ (fun y : E₄ => ((∑ i, ‖affineVec y i‖ ^ 2 : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hs'
  simp only [projection, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  exact (hs.inv (sum_norm_sq_affineVec_ne_zero x)).mul
    ((hv i).mul (Complex.conjCLE.differentiableAt.comp x (hv j)))

/-- **The derivative of the projection.** -/
theorem projectionDeriv_eq (x u : E₄) :
    projectionDeriv x u = ((∑ i, ‖affineVec x i‖ ^ 2 : ℝ) : ℂ)⁻¹ •
      (vecMulVec (normalVec x u) (star (affineVec x)) +
        vecMulVec (affineVec x) (star (normalVec x u))) := by
  ext i j
  rw [projectionDeriv, of_apply,
    ← (differentiableAt_projection x i j).lineDeriv_eq_fderiv]
  refine HasLineDerivAt.lineDeriv (?_ : HasDerivAt _ _ _)
  have hv : ∀ k, HasDerivAt (fun t : ℝ => affineVec (x + t • u) k) (affineLinear u k) 0 :=
    fun k => by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (affineLinear u k)).const_add (affineVec x k)
    rw [one_smul] at h
    refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp [affineVec_add_smul]
  have hc : ∀ k, HasDerivAt (fun t : ℝ => conj (affineVec (x + t • u) k))
      (conj (affineLinear u k)) 0 := fun k =>
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hv k)
  have hs : HasDerivAt (fun t : ℝ => ((∑ k, ‖affineVec (x + t • u) k‖ ^ 2 : ℝ) : ℂ))
      (star (affineVec x) ⬝ᵥ affineLinear u + star (affineLinear u) ⬝ᵥ affineVec x) 0 := by
    have e : (fun t : ℝ => ((∑ k, ‖affineVec (x + t • u) k‖ ^ 2 : ℝ) : ℂ)) =
        fun t : ℝ => ∑ k, conj (affineVec (x + t • u) k) * affineVec (x + t • u) k := by
      funext t
      exact (star_dotProduct_affineVec (x + t • u)).symm
    rw [e]
    refine (HasDerivAt.fun_sum fun k _ => (hc k).fun_mul (hv k)).congr_deriv ?_
    simp [dotProduct, Finset.sum_add_distrib, add_comm]
  have h := (hs.fun_inv (by simpa using sum_norm_sq_affineVec_ne_zero x)).fun_mul
    ((hv i).fun_mul (hc j))
  simp only [zero_smul, add_zero] at h
  refine h.congr_deriv ?_
  have hS := sum_norm_sq_affineVec_ne_zero x
  have hconj : conj (star (affineVec x) ⬝ᵥ affineLinear u) =
      star (affineLinear u) ⬝ᵥ affineVec x := by
    simp [dotProduct, mul_comm]
  simp only [normalVec, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.star_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, RCLike.star_def, map_sub, map_mul, map_inv₀, Complex.conj_ofReal,
    hconj]
  field_simp
  ring

/-- The hermitian form of Fubini and Study. -/
def fubiniStudy (x a b : E₄) : ℂ :=
  ((∑ i, ‖affineVec x i‖ ^ 2 : ℝ) : ℂ)⁻¹ * (star (normalVec x a) ⬝ᵥ normalVec x b)

/-- The projection times a derivative. -/
theorem projection_mul_deriv (x a : E₄) :
    projection x * projectionDeriv x a = ((∑ i, ‖affineVec x i‖ ^ 2 : ℝ) : ℂ)⁻¹ •
      vecMulVec (affineVec x) (star (normalVec x a)) := by
  have hS := sum_norm_sq_affineVec_ne_zero x
  rw [projection, projectionDeriv_eq, smul_mul_smul_comm, Matrix.mul_add, vecMulVec_mul_vecMulVec,
    vecMulVec_mul_vecMulVec, star_dotProduct_normalVec, star_dotProduct_affineVec, zero_smul,
    vecMulVec_zero, zero_add, vecMulVec_smul, smul_smul]
  congr 1
  field_simp

/-- The projection times two derivatives is the form times the projection. -/
theorem projection_mul_deriv_mul_deriv (x a b : E₄) :
    projection x * projectionDeriv x a * projectionDeriv x b =
      fubiniStudy x a b • projection x := by
  have ha : star (normalVec x a) ⬝ᵥ affineVec x = 0 := by
    rw [star_dotProduct, star_dotProduct_normalVec, star_zero]
  rw [projection_mul_deriv, projectionDeriv_eq, projection, fubiniStudy, smul_mul_smul_comm,
    Matrix.mul_add, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, ha, zero_smul,
    vecMulVec_zero, add_zero, vecMulVec_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- The projection has trace one. -/
theorem trace_projection (x : E₄) : (projection x).trace = 1 := by
  rw [projection, trace_smul, trace_vecMulVec, dotProduct_comm, star_dotProduct_affineVec,
    smul_eq_mul, inv_mul_cancel₀ (sum_norm_sq_affineVec_ne_zero x)]

/-- The trace of the projection and four derivatives. -/
theorem trace_projection_mul_derivs (x a b c d : E₄) :
    (projection x * projectionDeriv x a * projectionDeriv x b * projectionDeriv x c *
      projectionDeriv x d).trace = fubiniStudy x a b * fubiniStudy x c d := by
  rw [projection_mul_deriv_mul_deriv, smul_mul, smul_mul, projection_mul_deriv_mul_deriv,
    trace_smul, trace_smul, trace_projection]
  simp

/-- The form in the two complex coordinates. -/
theorem fubiniStudy_eq (x a b : E₄) :
    fubiniStudy x a b = ((1 + ‖x‖ ^ 2 : ℝ) : ℂ)⁻¹ *
      (star (affineLinear a) ⬝ᵥ affineLinear b -
        ((1 + ‖x‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((star (affineLinear a) ⬝ᵥ affineVec x) *
          (star (affineVec x) ⬝ᵥ affineLinear b))) := by
  have ha : star (normalVec x a) ⬝ᵥ affineVec x = 0 := by
    rw [star_dotProduct, star_dotProduct_normalVec, star_zero]
  rw [fubiniStudy, sum_norm_sq_affineVec]
  congr 1
  conv_lhs => rw [normalVec.eq_def x b, dotProduct_sub, dotProduct_smul, ha, smul_zero, sub_zero,
    normalVec.eq_def x a, star_sub, star_smul, sub_dotProduct, smul_dotProduct]
  rw [sum_norm_sq_affineVec, smul_eq_mul, star_mul', star_inv₀, ← star_dotProduct]
  simp only [RCLike.star_def, Complex.conj_ofReal]
  ring

/-- **The alternating sum.** -/
theorem chernDensity_eq (x : E₄) : chernDensity x = -8 / ((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ 3 := by
  have hS : ((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  simp only [chernDensity, trace_projection_mul_derivs]
  rw [Manifold.sum_perm_four fun s => fubiniStudy x (EuclideanSpace.single (s 0) 1)
    (EuclideanSpace.single (s 1) 1) * fubiniStudy x (EuclideanSpace.single (s 2) 1)
      (EuclideanSpace.single (s 3) 1)]
  have hn : ((1 + ‖x‖ ^ 2 : ℝ) : ℂ) = 1 + (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 +
      (x 3 : ℂ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [add_assoc]
  have hz : ∀ s t : ℝ, (⟨s, t⟩ : ℂ) = (s : ℂ) + (t : ℂ) * Complex.I := fun s t => by
    apply Complex.ext <;> simp
  obtain ⟨S, hSdef⟩ : ∃ S, ((1 + ‖x‖ ^ 2 : ℝ) : ℂ) = S := ⟨_, rfl⟩
  simp only [fubiniStudy_eq, hSdef] at hS ⊢
  rw [hSdef] at hn
  simp [affineVec_eq, affineLinear, dotProduct, Fin.sum_univ_three, hz]
  field_simp
  subst hn
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The integral of the radial profile of the density. -/
theorem integral_radial_profile :
    IntegrableOn (fun y : ℝ => y ^ 3 / (1 + y ^ 2) ^ 3) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), y ^ 3 / (1 + y ^ 2) ^ 3 = 1 / 4 := by
  set g : ℝ → ℝ := fun y => (1 / 4) * (y ^ 2 / (1 + y ^ 2)) ^ 2 with hg
  have hne : ∀ y : ℝ, (1 : ℝ) + y ^ 2 ≠ 0 := fun y => (by positivity : (0 : ℝ) < 1 + y ^ 2).ne'
  have hd : ∀ y : ℝ, HasDerivAt g (y ^ 3 / (1 + y ^ 2) ^ 3) y := fun y => by
    refine ((((hasDerivAt_pow 2 y).fun_div ((hasDerivAt_pow 2 y).const_add 1) (hne y)).fun_pow
      2).const_mul (1 / 4)).congr_deriv ?_
    have := hne y
    push_cast
    simp only [pow_one]
    field_simp
    ring
  have hlim : Tendsto g atTop (𝓝 (1 / 4)) := by
    have h : Tendsto (fun y : ℝ => 1 - (1 + y ^ 2)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
        (tendsto_pow_atTop two_ne_zero))).const_sub (1 : ℝ)
    have h2 := (h.pow 2).const_mul (1 / 4 : ℝ)
    rw [one_pow, mul_one] at h2
    refine h2.congr fun y => ?_
    have := hne y
    simp only [hg]
    field_simp
    ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg (hd 0).continuousAt.continuousWithinAt
    (fun y _ => hd y) (fun y hy => by have : (0 : ℝ) < y := hy; positivity) hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (hd 0).continuousAt.continuousWithinAt
    (fun y _ => hd y) (fun y hy => by have : (0 : ℝ) < y := hy; positivity) hlim]
  simp [hg]

/-- The density is integrable over the chart. -/
theorem integrable_chernDensity : Integrable chernDensity := by
  have h : Integrable fun x : E₄ => -8 * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by
    refine Integrable.const_mul ?_ _
    refine (integrable_fun_norm_addHaar volume (f := fun r : ℝ => ((1 + r ^ 2) ^ 3)⁻¹)).2 ?_
    refine integral_radial_profile.1.congr_fun (fun y _ => ?_) measurableSet_Ioi
    simp [div_eq_mul_inv]
  refine (Complex.ofRealCLM.integrable_comp h).congr (.of_forall fun x => ?_)
  simp only [chernDensity_eq, Complex.ofRealCLM_apply]
  push_cast
  ring

/-- **The integral over the chart is `-4 π²`.** -/
theorem integral_chernDensity : ∫ x : E₄, chernDensity x = -4 * (π : ℂ) ^ 2 := by
  have e : chernDensity = fun x : E₄ => ((-8 * ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ : ℝ) : ℂ) := by
    funext x
    rw [chernDensity_eq]
    push_cast
    ring
  have hball : (volume : Measure E₄).real (Metric.ball 0 1) = π ^ 2 / 2 := by
    have hG : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
      rw [show ((4 : ℝ) / 2 + 1) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    have hp : √π ^ 4 = π ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp [hG, hp, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ π ^ 2 / 2)]
  rw [e, integral_complex_ofReal, integral_const_mul,
    integral_fun_norm_addHaar volume fun r : ℝ => ((1 + r ^ 2) ^ 3)⁻¹, hball,
    finrank_euclideanSpace_fin]
  have h : ∫ y in Ioi (0 : ℝ), y ^ (4 - 1) • ((1 + y ^ 2) ^ 3)⁻¹ = 1 / 4 := by
    rw [← integral_radial_profile.2]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ => by simp [div_eq_mul_inv]
  rw [h]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

end Manifold.PlaneProjection

end
