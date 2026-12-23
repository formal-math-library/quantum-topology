import Canon.Models.QuantumSl2.SimpleBraiding

noncomputable section

open TensorProduct Finset

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ}

variable (q) in
/-- The tail `Θ'_N = ∑_{t < N} c_{t+1} / [t+1]! F^t ⊗ E^{(t+1)}`, so `Θ_N = 1 + (F ⊗ 1) Θ'_N`. -/
def thetaTail (N : ℕ) : U q ⊗[k] U q :=
  ∑ t ∈ range N, (thetaCoeff q (t + 1) * (qFact q (t + 1))⁻¹) • ((gen .F ^ t) ⊗ₜ divE q (t + 1))

/-- `theta q N = 1 + (gen .F ⊗ₜ 1) * thetaTail q N`. -/
theorem theta_eq_one_add (N : ℕ) :
    theta q N = 1 + (gen .F ⊗ₜ 1) * thetaTail q N := by
  rw [theta, sum_range_succ', thetaTail, mul_sum, add_comm]
  congr 1
  · simp only [thetaCoeff_zero, divF, divE, qFact, pow_zero, inv_one, one_smul,
      Algebra.TensorProduct.one_def]
  · refine sum_congr rfl fun t _ => ?_
    rw [mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← pow_succ', divF,
      smul_tmul', smul_smul]
    exact (smul_tmul' _ _ _).symm

/-- `Commute (gen .F ⊗ₜ (1 : U q)) (thetaTail q N)`. -/
theorem commute_F_thetaTail (N : ℕ) : Commute (gen .F ⊗ₜ (1 : U q)) (thetaTail q N) := by
  refine Commute.sum_right _ _ _ fun t _ => Commute.smul_right ?_ _
  rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← pow_succ', ← pow_succ]

/-- `simpleRep q n (gen .F ^ (n + 1)) = 0`. -/
theorem simpleRep_F_pow_eq_zero (n : ℕ) :
    simpleRep q n (gen .F ^ (n + 1)) = 0 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  rw [map_pow, simpleRep_gen]
  exact Simple.opF_pow_apply_eq_zero (n + 1) v i i.2

variable (s : kˣ) (m n : ℕ)

/-- The action of `(F ⊗ 1) Θ'_{m+n}` on `V_m ⊗ V_n` is nilpotent. -/
theorem isNilpotent_thetaOp_tail : IsNilpotent
    (pairOp s m n (gen .F ⊗ₜ 1) * pairOp s m n (thetaTail (s ^ 2) (m + n))) := by
  refine Commute.isNilpotent_mul_right ((commute_F_thetaTail _).map _) ⟨m + 1, ?_⟩
  rw [← map_pow, Algebra.TensorProduct.tmul_pow, one_pow, pairRep_tmul_eq,
    simpleRep_F_pow_eq_zero, TensorProduct.map_zero_left]

/-- `Θ` acts on `V_m ⊗ V_n` by a unipotent, hence invertible, operator. -/
theorem isUnit_thetaOp : IsUnit (thetaOp s m n) := by
  have h : thetaOp s m n =
      1 + pairOp s m n (gen .F ⊗ₜ 1) * pairOp s m n (thetaTail (s ^ 2) (m + n)) := by
    rw [thetaOp, theta_eq_one_add, map_add, map_one, map_mul]
  rw [h]
  exact IsNilpotent.isUnit_one_add (R := Module.End k (Simple k m ⊗[k] Simple k n))
    (isNilpotent_thetaOp_tail s m n)

/-- `diagFactor s m n * diagFactor s⁻¹ m n = 1`. -/
theorem diagFactor_mul_inv : diagFactor s m n * diagFactor s⁻¹ m n = 1 := by
  refine (tensorBasis m n).ext fun p => ?_
  rw [Module.End.mul_apply, diagFactor_basis, map_smul, diagFactor_basis, smul_smul,
    Module.End.one_apply, diagCoeff, diagCoeff, inv_zpow', ← Units.val_mul, ← zpow_add]
  simp

/-- `s^{H ⊗ H}` is invertible, with inverse `(s⁻¹)^{H ⊗ H}`. -/
theorem isUnit_diagFactor : IsUnit (diagFactor s m n) :=
  ⟨⟨_, _, diagFactor_mul_inv s m n, by simpa using diagFactor_mul_inv s⁻¹ m n⟩, rfl⟩

/-- The source's braiding `c : V_m ⊗ V_n → V_n ⊗ V_m` is bijective, for every `s`. -/
theorem braiding_bijective : Function.Bijective (braiding s m n : Simple k m ⊗[k] _ → _) := by
  rw [braiding, LinearMap.coe_comp, LinearMap.coe_comp]
  exact (TensorProduct.comm k _ _).bijective.comp
    (((Module.End.isUnit_iff _).1 (isUnit_diagFactor s m n)).comp
      ((Module.End.isUnit_iff _).1 (isUnit_thetaOp s m n)))

end UqSl2
