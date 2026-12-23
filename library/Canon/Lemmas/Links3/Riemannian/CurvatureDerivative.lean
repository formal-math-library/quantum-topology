/-
The first covariant derivative of the curvature tensor of the product of a surface and a line.
-/
import Canon.Lemmas.Links3.Riemannian.TensorInner
import Canon.Lemmas.Links3.Riemannian.WarpedRicci
import Canon.Published3.Riemannian.RiemannTensor

/-!
# The derivative of the curvature tensor of a surface

* `Published3.Riemannian.SurfaceTimesLine.tensorNormSq_covariantDerivative`: for the metric `dr² +
  f(r)² dμ² + dλ²`, the product of a surface with the Gauss curvature `K = -f''/f` and a line, the
  derivative of the curvature tensor has the squared norm `4 K'(r)²`.
-/

open Riemannian (warpedMetric christoffel E3)

namespace Published3.Riemannian.SurfaceTimesLine

/-- The matrix of the area form of the first two coordinates. -/
def ε : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; -1, 0, 0; 0, 0, 0]

variable {f : ℝ → ℝ} {y : E3}

/-- The curvature tensor of `dr² + f(r)² dμ² + dλ²`. -/
theorem riemannTensor_eq (hf : ContDiffAt ℝ 2 f (y 0)) (hf0 : f (y 0) ≠ 0) (I : Fin 4 → Fin 3) :
    riemannTensor (warpedMetric f fun _ => 1) I y =
      deriv (deriv f) (y 0) * f (y 0) * (ε (I 0) (I 1) * ε (I 2) (I 3)) := by
  rw [riemannTensor, Warped.curvature_apply hf contDiffAt_const hf0 one_ne_zero]
  have h : ∀ i j : Fin 3, EuclideanSpace.single i (1 : ℝ) 0 * EuclideanSpace.single j (1 : ℝ) 1 -
      EuclideanSpace.single i (1 : ℝ) 1 * EuclideanSpace.single j (1 : ℝ) 0 = ε i j := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [ε]
  simp only [h, deriv_const', deriv_const]
  have h' : ε (I 3) (I 2) = -ε (I 2) (I 3) := by
    generalize I 3 = i
    generalize I 2 = j
    fin_cases i <;> fin_cases j <;> simp [ε]
  rw [h']
  ring

/-- The area form of the surface is parallel. -/
theorem sum_christoffel (hf : DifferentiableAt ℝ f (y 0)) (hf0 : f (y 0) ≠ 0) (a i j : Fin 3) :
    ∑ m, christoffel (warpedMetric f fun _ => 1) y (EuclideanSpace.single a 1)
        (EuclideanSpace.single i 1) m * ε m j +
      ∑ m, christoffel (warpedMetric f fun _ => 1) y (EuclideanSpace.single a 1)
        (EuclideanSpace.single j 1) m * ε i m =
      deriv f (y 0) / f (y 0) * (if a = 0 then 1 else 0) * ε i j := by
  simp only [Warped.christoffel_eq hf (differentiableAt_const _) hf0 one_ne_zero,
    _root_.Riemannian.warpedChristoffel, Fin.sum_univ_three]
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [ε]

/-- The derivative of the curvature tensor of `dr² + f(r)² dμ² + dλ²`. -/
theorem covariantDerivative_riemannTensor (hf : ContDiffAt ℝ 3 f (y 0)) (hf0 : f (y 0) ≠ 0)
    (I : Fin 5 → Fin 3) :
    covariantDerivative (warpedMetric f fun _ => 1)
        (riemannTensor (warpedMetric f fun _ => 1)) I y =
      deriv (fun r => deriv (deriv f) r / f r) (y 0) * f (y 0) ^ 2 *
        ((if I 0 = 0 then 1 else 0) * (ε (I 1) (I 2) * ε (I 3) (I 4))) := by
  have hf2 : ContDiffAt ℝ 2 (deriv f) (y 0) := hf.derivWithin (m := 2) (by norm_num)
  have h1 : HasDerivAt f (deriv f (y 0)) (y 0) := (hf.differentiableAt (by simp)).hasDerivAt
  have h3 : HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) (y 0)) (y 0) :=
    (_root_.Riemannian.differentiableAt_deriv_of_contDiffAt hf2).hasDerivAt
  have hK : deriv (fun r => deriv (deriv f) r / f r) (y 0) * f (y 0) ^ 2 =
      deriv (deriv (deriv f)) (y 0) * f (y 0) - deriv (deriv f) (y 0) * deriv f (y 0) := by
    rw [(h3.fun_div h1 hf0).deriv]
    field_simp
  have hp : HasFDerivAt (fun z : E3 => z 0) (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).hasFDerivAt
  have hc : ContinuousAt (fun z : E3 => z 0) y := hp.continuousAt
  have hd : HasFDerivAt (riemannTensor (warpedMetric f fun _ => 1) (Fin.tail I))
      ((ε (I 1) (I 2) * ε (I 3) (I 4)) •
        ((deriv (deriv (deriv f)) (y 0) * f (y 0) + deriv (deriv f) (y 0) * deriv f (y 0)) •
          (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ))) y := by
    have h := ((h3.mul h1).comp_hasFDerivAt y hp).mul_const (ε (I 1) (I 2) * ε (I 3) (I 4))
    refine h.congr_of_eventuallyEq ?_
    have he : ∀ᶠ z in nhds y, ContDiffAt ℝ 2 f (z 0) ∧ f (z 0) ≠ 0 :=
      hc.eventually (((hf.of_le (by norm_num)).eventually (by simp)).and
        (hf.continuousAt.eventually_ne hf0))
    exact he.mono fun z hz => riemannTensor_eq hz.1 hz.2 _
  have hr := riemannTensor_eq (hf.of_le (by norm_num)) hf0
  have hs := sum_christoffel h1.differentiableAt hf0 (I 0)
  have hm : ∀ (F G : Fin 3 → ℝ) (c : ℝ), ∑ k, F k * (c * G k) = c * ∑ k, F k * G k :=
    fun F G c => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
  have e : ∀ (F : Fin 3 → ℝ), ∑ k, F k * riemannTensor (warpedMetric f fun _ => 1)
        (Function.update (Fin.tail I) 0 k) y =
        deriv (deriv f) (y 0) * f (y 0) * ε (I 3) (I 4) * ∑ k, F k * ε k (I 2) ∧
      ∑ k, F k * riemannTensor (warpedMetric f fun _ => 1) (Function.update (Fin.tail I) 1 k) y =
        deriv (deriv f) (y 0) * f (y 0) * ε (I 3) (I 4) * ∑ k, F k * ε (I 1) k ∧
      ∑ k, F k * riemannTensor (warpedMetric f fun _ => 1) (Function.update (Fin.tail I) 2 k) y =
        deriv (deriv f) (y 0) * f (y 0) * ε (I 1) (I 2) * ∑ k, F k * ε k (I 4) ∧
      ∑ k, F k * riemannTensor (warpedMetric f fun _ => 1) (Function.update (Fin.tail I) 3 k) y =
        deriv (deriv f) (y 0) * f (y 0) * ε (I 1) (I 2) * ∑ k, F k * ε (I 3) k := fun F => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [← hm]
      refine Finset.sum_congr rfl fun k _ => congrArg _ ((hr _).trans ?_)
      simp [Fin.tail]
      ring
  rw [covariantDerivative, hd.fderiv, Fin.sum_univ_four, hK, (e _).1, (e _).2.1, (e _).2.2.1,
    (e _).2.2.2, show Fin.tail I 0 = I 1 from rfl, show Fin.tail I 1 = I 2 from rfl,
    show Fin.tail I 2 = I 3 from rfl, show Fin.tail I 3 = I 4 from rfl]
  have hi : (EuclideanSpace.single (I 0) (1 : ℝ)) 0 = if I 0 = 0 then 1 else 0 := by
    simp [eq_comm]
  simp only [_root_.smul_apply, smul_eq_mul, PiLp.proj_apply, hi]
  have hq : f (y 0) * (deriv f (y 0) / f (y 0)) = deriv f (y 0) := mul_div_cancel₀ _ hf0
  linear_combination -(deriv (deriv f) (y 0) * f (y 0) * ε (I 3) (I 4)) * hs (I 1) (I 2) -
    deriv (deriv f) (y 0) * f (y 0) * ε (I 1) (I 2) * hs (I 3) (I 4) -
    2 * deriv (deriv f) (y 0) * (if I 0 = 0 then 1 else 0) * ε (I 1) (I 2) * ε (I 3) (I 4) * hq

/-- The derivative of the curvature tensor of `dr² + f(r)² dμ² + dλ²` has the squared norm `4
K'(r)²`, where `K = -f''/f` is the Gauss curvature of the surface `dr² + f(r)² dμ²`. -/
theorem tensorNormSq_covariantDerivative (hf : ContDiffAt ℝ 3 f (y 0)) (hf0 : f (y 0) ≠ 0) :
    tensorNormSq (warpedMetric f fun _ => 1) (covariantDerivative (warpedMetric f fun _ => 1)
      (riemannTensor (warpedMetric f fun _ => 1))) y =
      4 * deriv (fun r => -(deriv (deriv f) r / f r)) (y 0) ^ 2 := by
  set c : Fin 3 → ℝ := ![1, (f (y 0))⁻¹, 1] with hc
  have hb : ∀ i j : Fin 3, warpedMetric f (fun _ => 1) y (c i • EuclideanSpace.single i 1)
      (c j • EuclideanSpace.single j 1) = if i = j then 1 else 0 := fun i j => by
    rw [_root_.Riemannian.warpedMetric_apply]
    fin_cases i <;> fin_cases j <;> simp [hc]
    field_simp
  have hK : ∀ K : Fin 5 → Fin 3, CovariantTensor.toForm (covariantDerivative
      (warpedMetric f fun _ => 1) (riemannTensor (warpedMetric f fun _ => 1))) y
        (fun s => c (K s) • EuclideanSpace.single (K s) 1) =
      deriv (fun r => deriv (deriv f) r / f r) (y 0) *
        ((if K 0 = 0 then 1 else 0) * (ε (K 1) (K 2) * ε (K 3) (K 4))) := fun K => by
    have hε : ∀ i j, c i * c j * ε i j * f (y 0) = ε i j := fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hc, hf0, ε]
    have h0 : (if K 0 = 0 then (1 : ℝ) else 0) * c (K 0) = if K 0 = 0 then 1 else 0 := by
      split_ifs with h
      · simp [h, hc]
      · simp
    rw [MultilinearMap.map_smul_univ, CovariantTensor.toForm_single,
      covariantDerivative_riemannTensor hf hf0, Fin.prod_univ_five, smul_eq_mul]
    conv_rhs => rw [← h0, ← hε (K 1), ← hε (K 3)]
    ring
  rw [tensorNormSq, CovariantTensor.tensorInner_eq_sum hb]
  have hε : ∑ i, ∑ j, ε i j ^ 2 = 2 := by
    simp [Fin.sum_univ_three, ε]
    norm_num
  have h2 : ∀ K : Fin 5 → Fin 3, deriv (fun r => deriv (deriv f) r / f r) (y 0) *
        ((if K 0 = 0 then 1 else 0) * (ε (K 1) (K 2) * ε (K 3) (K 4))) *
      (deriv (fun r => deriv (deriv f) r / f r) (y 0) *
        ((if K 0 = 0 then 1 else 0) * (ε (K 1) (K 2) * ε (K 3) (K 4)))) =
      deriv (fun r => deriv (deriv f) r / f r) (y 0) ^ 2 * ((if K 0 = 0 then 1 else 0) *
        (ε (K 1) (K 2) ^ 2 * ε (K 3) (K 4) ^ 2)) := fun K => by
    split_ifs <;> ring
  simp only [hK, h2, deriv.fun_neg, ← Finset.mul_sum, CovariantTensor.sum_cons]
  change _ * ∑ a : Fin 3, ∑ i, ∑ j, ∑ k, ∑ l, ∑ _ : Fin 0 → Fin 3,
    (if a = 0 then (1 : ℝ) else 0) * (ε i j ^ 2 * ε k l ^ 2) = _
  simp only [Finset.univ_unique, Finset.sum_singleton, ← Finset.mul_sum, ← Finset.sum_mul, hε]
  simp
  ring

end Published3.Riemannian.SurfaceTimesLine
