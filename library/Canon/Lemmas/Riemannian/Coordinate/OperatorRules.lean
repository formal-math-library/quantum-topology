/-
Rules of calculus for the coordinate gradient, Hessian and Laplacian.
-/
import Canon.Lemmas.Riemannian.Coordinate.PartialDeriv

/-!
# Rules of calculus in coordinates

Linearity, product rule and chain rule for the partial derivatives, the Hessian, the Laplacian
and the inner product of differentials of `Riemannian.Coord`. The Christoffel symbols enter
these rules linearly, so no property of the metric is used except where stated.
-/

open scoped ContDiff Topology
open Filter

namespace Riemannian.Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
  {f h k : Space n → ℝ}

/-- The partial derivative of a pointwise sum. -/
theorem pd_pi_add (hf : DifferentiableAt ℝ f y) (hh : DifferentiableAt ℝ h y) (i : Fin n) :
    pd i (f + h) y = pd i f y + pd i h y :=
  pd_add hf hh i

/-- The partial derivative of a pointwise difference. -/
theorem pd_pi_sub (hf : DifferentiableAt ℝ f y) (hh : DifferentiableAt ℝ h y) (i : Fin n) :
    pd i (f - h) y = pd i f y - pd i h y :=
  pd_sub hf hh i

/-- The partial derivative of a pointwise product. -/
theorem pd_pi_mul (hf : DifferentiableAt ℝ f y) (hh : DifferentiableAt ℝ h y) (i : Fin n) :
    pd i (f * h) y = pd i f y * h y + f y * pd i h y :=
  pd_mul hf hh i

/-- The partial derivative of a multiple. -/
theorem pd_const_smul (hf : DifferentiableAt ℝ f y) (c : ℝ) (i : Fin n) :
    pd i (c • f) y = c * pd i f y :=
  pd_const_mul hf c i

/-- The chain rule for a partial derivative, with the derivative given. -/
theorem pd_comp_hasDerivAt {φ : ℝ → ℝ} {d : ℝ} (hf : DifferentiableAt ℝ f y)
    (hφ : HasDerivAt φ d (f y)) (i : Fin n) : pd i (φ ∘ f) y = d * pd i f y := by
  rw [show φ ∘ f = fun z => φ (f z) from rfl, pd_comp hf hφ.differentiableAt, hφ.deriv]

/-- A function smooth on an open set is differentiable near each of its points. -/
theorem eventually_differentiableAt (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U) :
    ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
  (hU.eventually_mem hy).mono fun _ hz => differentiableAt_of_contDiffOn hU hf hz

/-- The inner product of differentials is symmetric. -/
theorem gradInner_comm (hg : IsMetricOn g U) (f h : Space n → ℝ) (y : Space n) :
    gradInner g f h y = gradInner g h f y := by
  unfold gradInner
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ginv_symm hg y j i]
  ring

/-- The inner product of differentials is additive in the second function. -/
theorem gradInner_add_right (hh : DifferentiableAt ℝ h y) (hk : DifferentiableAt ℝ k y) :
    gradInner g f (h + k) y = gradInner g f h y + gradInner g f k y := by
  simp [gradInner, pd_pi_add hh hk, mul_add, Finset.sum_add_distrib]

/-- The inner product of differentials respects differences in the second function. -/
theorem gradInner_sub_right (hh : DifferentiableAt ℝ h y) (hk : DifferentiableAt ℝ k y) :
    gradInner g f (h - k) y = gradInner g f h y - gradInner g f k y := by
  simp [gradInner, pd_pi_sub hh hk, mul_sub, Finset.sum_sub_distrib]

/-- The inner product of differentials is linear in the second function. -/
theorem gradInner_const_smul_right (hh : DifferentiableAt ℝ h y) (c : ℝ) :
    gradInner g f (c • h) y = c * gradInner g f h y := by
  simp only [gradInner, pd_const_smul hh, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The inner product of differentials against a constant vanishes. -/
@[simp] theorem gradInner_const_right (c : ℝ) : gradInner g f (fun _ => c) y = 0 := by
  simp [gradInner, pd_const]

/-- The product rule for the inner product of differentials. -/
theorem gradInner_mul_right (hh : DifferentiableAt ℝ h y) (hk : DifferentiableAt ℝ k y) :
    gradInner g f (h * k) y = k y * gradInner g f h y + h y * gradInner g f k y := by
  simp only [gradInner, pd_pi_mul hh hk, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The chain rule for the inner product of differentials, in the first function. -/
theorem gradInner_comp_left {φ : ℝ → ℝ} {d : ℝ} (hf : DifferentiableAt ℝ f y)
    (hφ : HasDerivAt φ d (f y)) : gradInner g (φ ∘ f) h y = d * gradInner g f h y := by
  simp only [gradInner, pd_comp_hasDerivAt hf hφ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The chain rule for the inner product of differentials, in the second function. -/
theorem gradInner_comp_right {φ : ℝ → ℝ} {d : ℝ} (hh : DifferentiableAt ℝ h y)
    (hφ : HasDerivAt φ d (h y)) : gradInner g f (φ ∘ h) y = d * gradInner g f h y := by
  simp only [gradInner, pd_comp_hasDerivAt hh hφ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The Hessian is additive. -/
theorem hess_add (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U) (hy : y ∈ U)
    (i j : Fin n) : hess g (f + h) i j y = hess g f i j y + hess g h i j y := by
  have hd := fun {e : Space n → ℝ} (he : ContDiffOn ℝ ∞ e U) (m : Fin n) =>
    differentiableAt_of_contDiffOn hU (contDiffOn_pd hU he m) hy
  have e : pd j (f + h) =ᶠ[𝓝 y] pd j f + pd j h :=
    ((eventually_differentiableAt hU hf hy).and (eventually_differentiableAt hU hh hy)).mono
      fun z hz => pd_pi_add hz.1 hz.2 j
  simp only [hess, cov1, pd_congr e i, pd_pi_add (hd hf j) (hd hh j),
    pd_pi_add (differentiableAt_of_contDiffOn hU hf hy) (differentiableAt_of_contDiffOn hU hh hy),
    mul_add, Finset.sum_add_distrib]
  ring

/-- The Hessian respects multiples. -/
theorem hess_const_smul (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U) (c : ℝ)
    (i j : Fin n) : hess g (c • f) i j y = c * hess g f i j y := by
  have e : pd j (c • f) =ᶠ[𝓝 y] c • pd j f :=
    (eventually_differentiableAt hU hf hy).mono fun z hz => pd_const_smul hz c j
  simp only [hess, cov1, pd_congr e i,
    pd_const_smul (differentiableAt_of_contDiffOn hU (contDiffOn_pd hU hf j) hy),
    pd_const_smul (differentiableAt_of_contDiffOn hU hf hy), mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by ring

/-- The product rule for the Hessian. -/
theorem hess_mul (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U) (hy : y ∈ U)
    (i j : Fin n) : hess g (f * h) i j y = hess g f i j y * h y + f y * hess g h i j y +
      pd i f y * pd j h y + pd j f y * pd i h y := by
  have hd := fun {e : Space n → ℝ} (he : ContDiffOn ℝ ∞ e U) =>
    differentiableAt_of_contDiffOn hU he hy
  have hp := fun {e : Space n → ℝ} (he : ContDiffOn ℝ ∞ e U) (m : Fin n) =>
    hd (contDiffOn_pd hU he m)
  have e : pd j (f * h) =ᶠ[𝓝 y] pd j f * h + f * pd j h :=
    ((eventually_differentiableAt hU hf hy).and (eventually_differentiableAt hU hh hy)).mono
      fun z hz => pd_pi_mul hz.1 hz.2 j
  simp only [hess, cov1, pd_congr e i, pd_pi_add ((hp hf j).mul (hd hh)) ((hd hf).mul (hp hh j)),
    pd_pi_mul (hp hf j) (hd hh), pd_pi_mul (hd hf) (hp hh j), pd_pi_mul (hd hf) (hd hh), mul_add,
    Finset.sum_add_distrib, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  simp only [mul_comm (f y), mul_assoc]
  ring

/-- The chain rule for the Hessian. -/
theorem hess_comp {φ φ' : ℝ → ℝ} {d : ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U)
    (hφ : ∀ᶠ s in 𝓝 (f y), HasDerivAt φ (φ' s) s) (hφ' : HasDerivAt φ' d (f y)) (i j : Fin n) :
    hess g (φ ∘ f) i j y = φ' (f y) * hess g f i j y + d * (pd i f y * pd j f y) := by
  have hdf := differentiableAt_of_contDiffOn hU hf hy
  have hp := differentiableAt_of_contDiffOn hU (contDiffOn_pd hU hf j) hy
  have e : pd j (φ ∘ f) =ᶠ[𝓝 y] (φ' ∘ f) * pd j f :=
    ((eventually_differentiableAt hU hf hy).and
      (hdf.continuousAt.eventually hφ)).mono fun z hz => pd_comp_hasDerivAt hz.1 hz.2 j
  simp only [hess, cov1, pd_congr e i, pd_comp_hasDerivAt hdf hφ.self_of_nhds,
    pd_pi_mul (hφ'.differentiableAt.comp y hdf) hp, pd_comp_hasDerivAt hdf hφ', mul_sub, Finset.mul_sum,
    Function.comp_apply]
  simp only [mul_left_comm _ (φ' (f y))]
  ring

/-- The Laplacian is additive. -/
theorem lap_add (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U) (hy : y ∈ U) :
    lap g (f + h) y = lap g f y + lap g h y := by
  simp [lap, hess_add hU hf hh hy, mul_add, Finset.sum_add_distrib]

/-- The Laplacian respects multiples. -/
theorem lap_const_smul (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U) (c : ℝ) :
    lap g (c • f) y = c * lap g f y := by
  simp only [lap, hess_const_smul hU hf hy, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The Laplacian respects differences. -/
theorem lap_sub (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U) (hy : y ∈ U) :
    lap g (f - h) y = lap g f y - lap g h y := by
  have hn : ContDiffOn ℝ ∞ ((-1 : ℝ) • h) U := hh.const_smul (-1 : ℝ)
  rw [show f - h = f + (-1 : ℝ) • h by module, lap_add hU hf hn hy,
    lap_const_smul hU hh hy]
  ring

/-- The Laplacian of a constant vanishes. -/
@[simp] theorem lap_const (c : ℝ) : lap g (fun _ => c) y = 0 := by
  have h : ∀ j : Fin n, pd j (fun _ : Space n => c) = fun _ => 0 := fun j => funext (pd_const j c)
  simp [lap, hess, cov1, h, pd_const]

/-- The product rule for the Laplacian. -/
theorem lap_mul (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U)
    (hy : y ∈ U) :
    lap g (f * h) y = lap g f y * h y + f y * lap g h y + 2 * gradInner g f h y := by
  rw [two_mul, show gradInner g f h y + gradInner g f h y =
    gradInner g f h y + gradInner g h f y by rw [gradInner_comm hg h f]]
  simp only [lap, gradInner, hess_mul hg.isOpen hf hh hy, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The chain rule for the Laplacian. -/
theorem lap_comp {φ φ' : ℝ → ℝ} {d : ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U)
    (hφ : ∀ᶠ s in 𝓝 (f y), HasDerivAt φ (φ' s) s) (hφ' : HasDerivAt φ' d (f y)) :
    lap g (φ ∘ f) y = φ' (f y) * lap g f y + d * gradInner g f f y := by
  simp only [lap, gradInner, hess_comp hU hf hy hφ hφ', Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Riemannian.Coord
