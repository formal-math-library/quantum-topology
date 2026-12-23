/-
The covariant derivative of a tensor field on vector fields.
-/
import Canon.Lemmas.Links3.Riemannian.TensorForm
import Canon.Lemmas.Riemannian.CurvatureTensor
import Canon.Published3.Riemannian.CovariantTensor

/-!
# The covariant derivative on vector fields

* `Published3.Riemannian.CovariantTensor.toForm_covariantDerivative`: the value of `∇S` on constant
  vector fields.
* `Published3.Riemannian.CovariantTensor.fderiv_toForm`: the product rule
  `u (S(X₁, …, Xₘ)) = (∇S)(u, X₁, …, Xₘ) + ∑ₛ S(X₁, …, ∇ᵤ Xₛ, …, Xₘ)`.
-/

open Riemannian (christoffel christoffelCLM christoffelCLM_apply IsMetricOn)

namespace Published3.Riemannian.CovariantTensor

variable {n m : ℕ}

/-- A vector is the sum of its coordinates times the standard basis vectors. -/
theorem sum_smul_single (v : EuclideanSpace ℝ (Fin n)) :
    ∑ k, v k • EuclideanSpace.single k (1 : ℝ) = v := by
  simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v

/-- The Christoffel symbols of two vectors in terms of those of the standard basis. -/
theorem christoffel_eq_sum (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y u v : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    christoffel g y u v k = ∑ a, ∑ i, u a * v i *
      christoffel g y (EuclideanSpace.single a 1) (EuclideanSpace.single i 1) k := by
  conv_lhs => rw [← christoffelCLM_apply, ← sum_smul_single u, ← sum_smul_single v]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    christoffelCLM_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

/-- The Christoffel symbols of two fixed vectors are differentiable. -/
theorem differentiableAt_christoffel {g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))} (hg : IsMetricOn g U)
    (hy : y ∈ U) (u v : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun z => christoffel g z u v) y :=
  ((hg.differentiableAt_christoffelCLM hy).clm_apply (differentiableAt_const u)).clm_apply
    (differentiableAt_const v)

/-- The Christoffel symbols in terms of the coordinates of the second vector. -/
theorem christoffel_right_sum (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y u v : EuclideanSpace ℝ (Fin n)) (l : Fin n) :
    christoffel g y u v l = ∑ k, v k * christoffel g y u (EuclideanSpace.single k 1) l := by
  conv_lhs => rw [← christoffelCLM_apply, ← sum_smul_single v]
  simp

/-- Sums over a family of indices and one more index may be taken with the index of a given
place exchanged with the additional one. -/
theorem sum_update_comm (s : Fin m) (F : (Fin m → Fin n) → Fin n → ℝ) :
    ∑ I : Fin m → Fin n, ∑ k, F I k = ∑ I : Fin m → Fin n, ∑ k, F (Function.update I s k) (I s) := by
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (Function.update p.1 s p.2, p.1 s))
    (fun p => (Function.update p.1 s p.2, p.1 s)) ?_ ?_ ?_ ?_ ?_ <;> simp

/-- A product in which one index is exchanged. -/
theorem prod_update_right (v : Fin m → EuclideanSpace ℝ (Fin n)) (I : Fin m → Fin n) (s : Fin m)
    (k : Fin n) :
    ∏ t, v t (Function.update I s k t) = v s k * ∏ t ∈ Finset.univ.erase s, v t (I t) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), Function.update_self]
  exact congrArg _ (Finset.prod_congr rfl fun t ht => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)])

/-- A product in which one vector is exchanged. -/
theorem prod_update_left (v : Fin m → EuclideanSpace ℝ (Fin n)) (I : Fin m → Fin n) (s : Fin m)
    (w : EuclideanSpace ℝ (Fin n)) :
    ∏ t, Function.update v s w t (I t) = w (I s) * ∏ t ∈ Finset.univ.erase s, v t (I t) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), Function.update_self]
  exact congrArg _ (Finset.prod_congr rfl fun t ht => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)])

/-- A sum over families of `m + 1` indices, taken over the first index and the others. -/
theorem sum_cons (F : (Fin (m + 1) → Fin n) → ℝ) :
    ∑ J : Fin (m + 1) → Fin n, F J = ∑ a, ∑ I : Fin m → Fin n, F (Fin.cons a I) := by
  rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
  rfl

variable (g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

/-- The value of the covariant derivative on constant vector fields. -/
theorem toForm_covariantDerivative (S : CovariantTensor n m)
    (y u : EuclideanSpace ℝ (Fin n)) (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    toForm (covariantDerivative g S) y (Fin.cons u v) =
      (∑ I : Fin m → Fin n, fderiv ℝ (S I) y u * ∏ s, v s (I s)) -
        ∑ s, S.toForm y (Function.update v s (christoffel g y u (v s))) := by
  rw [toForm_apply, sum_cons]
  simp only [covariantDerivative, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.tail_cons, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    conv_rhs => rw [← sum_smul_single u, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by simp only [map_smul, smul_eq_mul]; ring
  · calc _ = ∑ s, ∑ a, ∑ I : Fin m → Fin n, ∑ k,
          christoffel g y (EuclideanSpace.single a 1) (EuclideanSpace.single (I s) 1) k *
            S (Function.update I s k) y * (u a * ∏ t, v t (I t)) := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ s, ∑ a, ∑ I : Fin m → Fin n, ∑ k,
          christoffel g y (EuclideanSpace.single a 1) (EuclideanSpace.single k 1) (I s) *
            S I y * (u a * (v s k * ∏ t ∈ Finset.univ.erase s, v t (I t))) := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
          rw [sum_update_comm s]
          simp only [Function.update_self, Function.update_idem, Function.update_eq_self,
            prod_update_right]
      _ = _ := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [toForm_apply, Finset.sum_comm]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [prod_update_left, christoffel_eq_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring

/-- The product rule for a covariant tensor field on vector fields. -/
theorem fderiv_toForm {S : CovariantTensor n m} {y : EuclideanSpace ℝ (Fin n)}
    (hS : ∀ I, DifferentiableAt ℝ (S I) y)
    {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ s, DifferentiableAt ℝ (X s) y) (u : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z => S.toForm z fun s => X s z) y u =
      toForm (covariantDerivative g S) y (Fin.cons u fun s => X s y) +
        ∑ s, S.toForm y (Function.update (fun t => X t y) s
          (fderiv ℝ (X s) y u + christoffel g y u (X s y))) := by
  have hc : ∀ s i, HasFDerivAt (fun z => X s z i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp (fderiv ℝ (X s) y)) y :=
    fun s i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp y
      (hX s).hasFDerivAt
  have hd : HasFDerivAt (fun z => S.toForm z fun s => X s z)
      (∑ I : Fin m → Fin n, (S I y • (∑ s, (∏ t ∈ Finset.univ.erase s, X t y (I t)) •
        (EuclideanSpace.proj (I s) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp (fderiv ℝ (X s) y)) +
          (∏ s, X s y (I s)) • fderiv ℝ (S I) y)) y := by
    simp only [toForm_apply]
    refine HasFDerivAt.fun_sum fun I _ => (hS I).hasFDerivAt.mul ?_
    exact HasFDerivAt.finsetProd fun s _ => hc s (I s)
  rw [hd.fderiv, toForm_covariantDerivative]
  simp only [MultilinearMap.map_update_add, Finset.sum_add_distrib]
  have h1 : ∀ s, S.toForm y (Function.update (fun t => X t y) s (fderiv ℝ (X s) y u)) =
      ∑ I : Fin m → Fin n, S I y * ((∏ t ∈ Finset.univ.erase s, X t y (I t)) *
        fderiv ℝ (X s) y u (I s)) := fun s => by
    rw [toForm_apply]
    exact Finset.sum_congr rfl fun I _ => by rw [prod_update_left, mul_comm (_ : ℝ) (∏ t ∈ _, _)]
  simp only [h1, _root_.sum_apply, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, PiLp.proj_apply]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_comm (fderiv ℝ _ y u)]
  ring

end Published3.Riemannian.CovariantTensor
