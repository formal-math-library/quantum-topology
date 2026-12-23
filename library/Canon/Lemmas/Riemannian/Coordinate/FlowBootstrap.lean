/-
The bilinear relations of a Ricci flow in a chart that drive the bootstrap of its derivatives.
-/
import Canon.Lemmas.Riemannian.Coordinate.RicciEvolution
import Canon.Lemmas.Riemannian.FlowLimit.Bootstrap
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The bootstrap data of a flow in coordinates

For a Ricci flow `G t` in coordinates, in any dimension, the Christoffel symbols, the inverse metric
and the covariant derivatives of the Ricci tensor satisfy

* `∂Γ/∂t = g⁻¹ * ∇Ric`, `∂g⁻¹ = Γ * g⁻¹`, `∂ ∇^m Ric = ∇^(m+1) Ric + Γ * ∇^m Ric`,

all bilinear. This is the input of `SmoothLimit.BootstrapData`.

* `Riemannian.Coord.gammaVal`, `ginvVal`, `ricJetVal`: the tuples of these components at a point.
* `Riemannian.Coord.IsFlowOn.bootstrapData`: the data.
-/

open scoped ContDiff Topology
open Set

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

variable {n : ℕ}

/-- The tuple `Γ^k_ij` at a point. -/
noncomputable def gammaVal (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n) :
    Fin n → Fin n → Fin n → ℝ :=
  fun k i j => gamma g k i j y

/-- The tuple `g^ij` at a point. -/
noncomputable def ginvVal (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n) :
    Fin n → Fin n → ℝ :=
  fun i j => ginv g i j y

/-- The tuple of the components of `∇^m Ric` at a point. -/
noncomputable def ricJetVal (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (m : ℕ)
    (y : Space n) : (Fin (2 + m) → Fin n) → ℝ :=
  fun a => covIter g m (ricComp g) a y

section Maps

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The linear map with given values on the standard basis, as a continuous linear map in the
values. -/
noncomputable def dirCLM (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (Fin n → X) →L[ℝ] Space n →L[ℝ] X :=
  ∑ i, (ContinuousLinearMap.smulRightL ℝ (Space n) X (EuclideanSpace.proj i)).comp
    (ContinuousLinearMap.proj i)

/-- The value of `dirCLM`. -/
theorem dirCLM_apply (F : Fin n → X) (v : Space n) : dirCLM X F v = ∑ i, v i • F i := by
  simp [dirCLM]

/-- A linear map is given by its values on the standard basis. -/
theorem eq_dirCLM (L : Space n →L[ℝ] X) : L = dirCLM X fun i => L (vec i) := by
  ext v
  rw [dirCLM_apply]
  conv_lhs => rw [← sum_smul_vec v]
  simp

end Maps

/-- The expression of the rate of the Christoffel symbols in `g⁻¹` and `∇Ric`. -/
noncomputable def rateMap (n : ℕ) :
    (Fin n → Fin n → ℝ) →L[ℝ] ((Fin 3 → Fin n) → ℝ) →L[ℝ] Fin n → Fin n → Fin n → ℝ :=
  (LinearMap.mk₂ ℝ
    (fun (G : Fin n → Fin n → ℝ) (A : (Fin 3 → Fin n) → ℝ) =>
      fun k i j => ∑ l, G k l * -(A ![i, j, l] + A ![j, i, l] - A ![l, i, j]))
    (fun G G' A => by funext k i j; simp [add_mul, Finset.sum_add_distrib])
    (fun c G A => by funext k i j; simp [Finset.mul_sum, mul_assoc])
    (fun G A A' => by
      funext k i j
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring)
    (fun c G A => by
      funext k i j
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring)).toContinuousBilinearMap

/-- The expression of the space derivative of `g⁻¹` in `Γ` and `g⁻¹`. -/
noncomputable def ginvMap (n : ℕ) :
    (Fin n → Fin n → Fin n → ℝ) →L[ℝ] (Fin n → Fin n → ℝ) →L[ℝ]
      Space n →L[ℝ] Fin n → Fin n → ℝ :=
  (LinearMap.mk₂ ℝ
    (fun (γ : Fin n → Fin n → Fin n → ℝ) (G : Fin n → Fin n → ℝ) => dirCLM (n := n) _
      fun i a b => -∑ m, γ a i m * G m b - ∑ m, γ b i m * G a m)
    (fun γ γ' G => by
      rw [← map_add]; congr 1; funext i a b
      simp [add_mul, Finset.sum_add_distrib]; ring)
    (fun c γ G => by
      rw [← map_smul]; congr 1; funext i a b
      simp [mul_sub, Finset.mul_sum, mul_assoc])
    (fun γ G G' => by
      rw [← map_add]; congr 1; funext i a b
      simp [mul_add, Finset.sum_add_distrib]; ring)
    (fun c γ G => by
      rw [← map_smul]; congr 1; funext i a b
      simp [mul_sub, Finset.mul_sum, mul_left_comm])).toContinuousBilinearMap

/-- The linear part of the space derivative of a tensor: the covariant derivative. -/
noncomputable def shiftMap (n m : ℕ) :
    ((Fin (m + 1) → Fin n) → ℝ) →L[ℝ] Space n →L[ℝ] (Fin m → Fin n) → ℝ :=
  (dirCLM (n := n) _).comp (ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (Fin.cons i a : Fin (m + 1) → Fin n))

/-- The bilinear part of the space derivative of a tensor: the Christoffel terms. -/
noncomputable def christoffelMap (n m : ℕ) :
    (Fin n → Fin n → Fin n → ℝ) →L[ℝ] ((Fin m → Fin n) → ℝ) →L[ℝ]
      Space n →L[ℝ] (Fin m → Fin n) → ℝ :=
  (LinearMap.mk₂ ℝ
    (fun (γ : Fin n → Fin n → Fin n → ℝ) (A : (Fin m → Fin n) → ℝ) => dirCLM (n := n) _
      fun i a => ∑ s, ∑ l, γ l i (a s) * A (Function.update a s l))
    (fun γ γ' A => by
      rw [← map_add]; congr 1; funext i a
      simp [add_mul, Finset.sum_add_distrib])
    (fun c γ A => by
      rw [← map_smul]; congr 1; funext i a
      simp [Finset.mul_sum, mul_assoc])
    (fun γ A A' => by
      rw [← map_add]; congr 1; funext i a
      simp [mul_add, Finset.sum_add_distrib])
    (fun c γ A => by
      rw [← map_smul]; congr 1; funext i a
      simp [Finset.mul_sum, mul_left_comm])).toContinuousBilinearMap

variable {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ} {U : Set (Space n)}
  {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {y : Space n}

/-- The covariant derivative of the Ricci components in both notations. -/
theorem cov_ricComp_apply (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (i j l : Fin n)
    (y : Space n) : cov g (ricComp g) ![i, j, l] y = cov2 g (ric g) i j l y := by
  simp [cov, cov2, ricComp, Fin.tail, Fin.sum_univ_two, sub_sub]
  rfl

/-- The space derivative of the inverse metric. -/
theorem fderiv_ginvVal (hg : IsMetricOn g U) (hy : y ∈ U) :
    fderiv ℝ (ginvVal g) y = ginvMap n (gammaVal g y) (ginvVal g y) := by
  have hd : ∀ a b, DifferentiableAt ℝ (ginv g a b) y := fun a b =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ginv hg a b) hy
  rw [eq_dirCLM (fderiv ℝ (ginvVal g) y)]
  refine congrArg (dirCLM _) (funext fun i => funext fun a => funext fun b => ?_)
  have h : HasFDerivAt (ginvVal g)
      (ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b => fderiv ℝ (ginv g a b) y) y :=
    hasFDerivAt_pi.2 fun a => hasFDerivAt_pi.2 fun b => (hd a b).hasFDerivAt
  rw [h.fderiv]
  exact pd_ginv hg hy i a b

/-- The space derivative of the components of a tensor. -/
theorem fderiv_components (hg : IsMetricOn g U) {m : ℕ} {S : Comp n m}
    (hS : ∀ a, ContDiffOn ℝ ∞ (S a) U) (hy : y ∈ U) :
    fderiv ℝ (fun z a => S a z) y = shiftMap n m (fun a => cov g S a y) +
      christoffelMap n m (gammaVal g y) (fun a => S a y) := by
  rw [eq_dirCLM (fderiv ℝ (fun z a => S a z) y)]
  change _ = dirCLM _ _ + dirCLM _ _
  rw [← map_add]
  refine congrArg (dirCLM _) (funext fun i => funext fun a => ?_)
  have h : HasFDerivAt (fun z a => S a z)
      (ContinuousLinearMap.pi fun a => fderiv ℝ (S a) y) y :=
    hasFDerivAt_pi.2 fun a => (differentiableAt_of_contDiffOn hg.isOpen (hS a) hy).hasFDerivAt
  rw [h.fderiv]
  simp [cov, gammaVal, pd]

/-- **The bootstrap data of a Ricci flow in coordinates.** -/
noncomputable def IsFlowOn.bootstrapData (hG : IsFlowOn G I U) (hI : I.OrdConnected)
    (hI' : I.Nontrivial) {b T : ℝ} (hsub : Ioo b T ⊆ I) :
    SmoothLimit.BootstrapData U b T (fun t => gammaVal (G t)) (fun t => ginvVal (G t))
      (fun m t => ricJetVal (G t) m) where
  B := rateMap n
  LG := ginvMap n
  J m := shiftMap n (2 + m)
  L m := christoffelMap n (2 + m)
  isOpen := (hG.isMetricOn 0).isOpen
  smoothΓ := (contDiffOn_pi.2 fun k => contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
    (hG.isMetricFamilyOn hI hI').contDiffOn_gamma k i j).mono (prod_mono hsub subset_rfl)
  smoothG t _ := contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
    contDiffOn_ginv (hG.isMetricOn t) i j
  smoothA m _ t _ := contDiffOn_pi.2 fun a =>
    contDiffOn_covIter (hG.isMetricOn t) (contDiffOn_ricComp (hG.isMetricOn t)) m a
  timeΓ t ht y hy := hasDerivAt_pi.2 fun k => hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    have h := (hG.hasDerivWithinAt_gamma hI hI' (hsub ht) hy k i j).hasDerivAt
      (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) hsub)
    refine h.congr_deriv ?_
    simp only [rateMap, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply, gammaRate,
      gammaRateLower, ginvVal]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← cov_ricComp_apply, ← cov_ricComp_apply, ← cov_ricComp_apply]
    rfl
  spaceG t _ y hy := fderiv_ginvVal (hG.isMetricOn t) hy
  spaceA m _ t _ y hy := fderiv_components (hG.isMetricOn t) (m := 2 + m)
    (S := covIter (G t) m (ricComp (G t)))
    (contDiffOn_covIter (hG.isMetricOn t) (contDiffOn_ricComp (hG.isMetricOn t)) m) hy

end Coord

end Riemannian
