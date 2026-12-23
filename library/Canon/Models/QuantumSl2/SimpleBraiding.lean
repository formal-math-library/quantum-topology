import Canon.Models.QuantumSl2.QuasiRMatrixComm


noncomputable section

open TensorProduct Finset

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ}

namespace Simple

variable {n : ℕ}

theorem opK_single (j : Fin (n + 1)) :
    opK q n (Pi.single j 1) = wt q n j • (Pi.single j 1 : Simple k n) := by
  funext i
  simp only [opK_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h <;> simp [h]

theorem opKinv_single (j : Fin (n + 1)) :
    opKinv q n (Pi.single j 1) = wt q⁻¹ n j • (Pi.single j 1 : Simple k n) := by
  funext i
  simp only [opKinv_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h <;> simp [h]

theorem opE_single (j : Fin (n + 1)) : opE q n (Pi.single j 1) =
    if h : 0 < (j : ℕ) then qInt q j • (Pi.single ⟨j - 1, by omega⟩ 1 : Simple k n) else 0 := by
  funext i
  simp only [opE_apply, up]
  split_ifs with h1 h2 h2
  · simp only [Pi.single_apply, Pi.smul_apply, smul_eq_mul, Fin.ext_iff]
    split_ifs with h3 h4 h4 <;> first | (exfalso; omega) | rw [h3] | simp
  · simp only [Pi.single_apply, Pi.zero_apply, Fin.ext_iff]
    split_ifs with h3 <;> first | (exfalso; omega) | simp
  · simp only [Pi.single_apply, Pi.smul_apply, smul_eq_mul, Fin.ext_iff, mul_zero]
    split_ifs with h3 <;> first | (exfalso; omega) | simp
  · simp

theorem opF_single (j : Fin (n + 1)) : opF q n (Pi.single j 1) =
    if h : (j : ℕ) + 1 < n + 1 then qInt q (n - j) • (Pi.single ⟨j + 1, h⟩ 1 : Simple k n)
      else 0 := by
  funext i
  simp only [opF_apply, down]
  split_ifs with h1 h2 h2
  · simp only [Pi.single_apply, Pi.smul_apply, smul_eq_mul, Fin.ext_iff]
    split_ifs with h3 h4 h4 <;> first | (exfalso; omega) |
      rw [show n + 1 - (i : ℕ) = n - j by omega] | simp
  · simp only [Pi.single_apply, Pi.zero_apply, Fin.ext_iff]
    split_ifs with h3 <;> first | (exfalso; omega) | simp
  · simp only [Pi.single_apply, Pi.smul_apply, smul_eq_mul, Fin.ext_iff, mul_zero]
    split_ifs with h3 <;> first | (exfalso; omega) | simp
  · simp

theorem opE_pow_apply_eq_zero (r : ℕ) (v : Simple k n) (i : Fin (n + 1)) (h : n < i + r) :
    (opE q n ^ r) v i = 0 := by
  induction r generalizing i with
  | zero => exact absurd h (by have := i.2; omega)
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, opE_apply, up]
    split_ifs with h1
    · rw [ih ⟨i + 1, h1⟩ (by simp only; omega), mul_zero]
    · rw [mul_zero]

theorem opF_pow_apply_eq_zero (r : ℕ) (v : Simple k n) (i : Fin (n + 1)) (h : (i : ℕ) < r) :
    (opF q n ^ r) v i = 0 := by
  induction r generalizing i with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, opF_apply, down]
    split_ifs with h1
    · rw [ih ⟨i - 1, by omega⟩ (by simp only; omega), mul_zero]
    · rw [mul_zero]

end Simple

theorem simpleRep_divE_eq_zero {n r : ℕ} (h : n < r) : simpleRep q n (divE q r) = 0 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  rw [divE, map_smul, map_pow, simpleRep_gen, LinearMap.smul_apply]
  change ((qFact q r)⁻¹ • (Simple.opE q n ^ r) v) i = 0
  rw [Pi.smul_apply, Simple.opE_pow_apply_eq_zero r v i (by omega), smul_zero]

theorem simpleRep_divF_eq_zero {n r : ℕ} (h : n < r) : simpleRep q n (divF q r) = 0 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  rw [divF, map_smul, map_pow, simpleRep_gen, LinearMap.smul_apply]
  change ((qFact q r)⁻¹ • (Simple.opF q n ^ r) v) i = 0
  rw [Pi.smul_apply, Simple.opF_pow_apply_eq_zero r v i (by have := i.2; omega), smul_zero]


section Diag

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem pairRep_tmul_eq (ρ : U q →ₐ[k] Module.End k V) (σ : U q →ₐ[k] Module.End k W)
    (x y : U q) : pairRep ρ σ (x ⊗ₜ y) = TensorProduct.map (ρ x) (σ y) :=
  TensorProduct.ext' fun v w => by rw [pairRep_tmul, TensorProduct.map_tmul]

end Diag

theorem diagFactor_single (s : kˣ) {m n : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1)) :
    diagFactor s m n ((Pi.single i 1 : Simple k m) ⊗ₜ (Pi.single j 1 : Simple k n)) =
      diagCoeff s m n i j • ((Pi.single i 1 : Simple k m) ⊗ₜ (Pi.single j 1 : Simple k n)) := by
  rw [← tensorBasis_apply, diagFactor_basis]

theorem wt_sq (s : kˣ) (n i : ℕ) :
    Simple.wt (s ^ 2) n i = ((s ^ (2 * ((n : ℤ) - 2 * i)) : kˣ) : k) := by
  rw [Simple.wt, ← zpow_natCast, ← zpow_mul]; rfl

theorem wt_inv_sq (s : kˣ) (n i : ℕ) :
    Simple.wt (s ^ 2)⁻¹ n i = ((s ^ (-(2 * ((n : ℤ) - 2 * i))) : kˣ) : k) := by
  rw [Simple.wt, ← zpow_natCast, ← zpow_neg_one, ← zpow_mul, ← zpow_mul]; congr 2; ring

theorem val_zpow_mul (s : kˣ) (a b : ℤ) :
    ((s ^ a : kˣ) : k) * ((s ^ b : kˣ) : k) = ((s ^ (a + b) : kˣ) : k) := by
  rw [zpow_add, Units.val_mul]

variable (s : kˣ) (m n : ℕ)

abbrev pairOp : U (s ^ 2) ⊗[k] U (s ^ 2) →ₐ[k] Module.End k (Simple k m ⊗[k] Simple k n) :=
  pairRep (simpleRep (s ^ 2) m) (simpleRep (s ^ 2) n)

theorem diag_E_one : diagFactor s m n ∘ₗ pairOp s m n (gen .E ⊗ₜ 1) =
    pairOp s m n (gen .E ⊗ₜ gen .K) ∘ₗ diagFactor s m n := by
  refine (tensorBasis m n).ext fun p => ?_
  obtain ⟨i, j⟩ := p
  simp only [LinearMap.comp_apply, tensorBasis_apply, diagFactor_single, map_smul, pairRep_tmul,
    map_one, simpleRep_gen, Simple.gen, Simple.opE_single, Simple.opK_single, Module.End.one_apply]
  split_ifs with h
  · simp only [← smul_tmul', tmul_smul, map_smul, diagFactor_single, smul_smul]
    congr 1
    rw [diagCoeff, diagCoeff, wt_sq, mul_comm, ← mul_assoc, val_zpow_mul]
    congr 3
    push_cast [Nat.cast_sub (show 1 ≤ (i : ℕ) by omega)]; ring
  · simp

theorem diag_Kinv_E : diagFactor s m n ∘ₗ pairOp s m n (gen .Kinv ⊗ₜ gen .E) =
    pairOp s m n (1 ⊗ₜ gen .E) ∘ₗ diagFactor s m n := by
  refine (tensorBasis m n).ext fun p => ?_
  obtain ⟨i, j⟩ := p
  simp only [LinearMap.comp_apply, tensorBasis_apply, diagFactor_single, map_smul, pairRep_tmul,
    map_one, simpleRep_gen, Simple.gen, Simple.opE_single, Simple.opKinv_single,
    Module.End.one_apply]
  split_ifs with h
  · simp only [← smul_tmul', tmul_smul, map_smul, diagFactor_single, smul_smul]
    congr 1
    rw [diagCoeff, diagCoeff, wt_inv_sq]
    rw [mul_assoc, val_zpow_mul, mul_comm]
    congr 3
    push_cast [Nat.cast_sub (show 1 ≤ (j : ℕ) by omega)]; ring
  · simp

theorem diag_one_F : diagFactor s m n ∘ₗ pairOp s m n (1 ⊗ₜ gen .F) =
    pairOp s m n (gen .Kinv ⊗ₜ gen .F) ∘ₗ diagFactor s m n := by
  refine (tensorBasis m n).ext fun p => ?_
  obtain ⟨i, j⟩ := p
  simp only [LinearMap.comp_apply, tensorBasis_apply, diagFactor_single, map_smul, pairRep_tmul,
    map_one, simpleRep_gen, Simple.gen, Simple.opF_single, Simple.opKinv_single,
    Module.End.one_apply]
  split_ifs with h
  · simp only [← smul_tmul', tmul_smul, map_smul, diagFactor_single, smul_smul]
    congr 1
    rw [diagCoeff, diagCoeff, wt_inv_sq]
    rw [mul_left_comm, val_zpow_mul]
    congr 3
    push_cast; ring
  · simp

theorem diag_F_K : diagFactor s m n ∘ₗ pairOp s m n (gen .F ⊗ₜ gen .K) =
    pairOp s m n (gen .F ⊗ₜ 1) ∘ₗ diagFactor s m n := by
  refine (tensorBasis m n).ext fun p => ?_
  obtain ⟨i, j⟩ := p
  simp only [LinearMap.comp_apply, tensorBasis_apply, diagFactor_single, map_smul, pairRep_tmul,
    map_one, simpleRep_gen, Simple.gen, Simple.opF_single, Simple.opK_single,
    Module.End.one_apply]
  split_ifs with h
  · simp only [← smul_tmul', tmul_smul, map_smul, diagFactor_single, smul_smul]
    congr 1
    rw [diagCoeff, diagCoeff, wt_sq]
    rw [mul_right_comm, val_zpow_mul]
    congr 3
    push_cast; ring
  · simp

theorem diag_K_K : diagFactor s m n ∘ₗ pairOp s m n (gen .K ⊗ₜ gen .K) =
    pairOp s m n (gen .K ⊗ₜ gen .K) ∘ₗ diagFactor s m n := by
  refine (tensorBasis m n).ext fun p => ?_
  obtain ⟨i, j⟩ := p
  simp only [LinearMap.comp_apply, tensorBasis_apply, diagFactor_single, map_smul, pairRep_tmul,
    simpleRep_gen, Simple.gen, Simple.opK_single, ← smul_tmul', tmul_smul, smul_smul]
  congr 1
  ring


theorem comm_pairOp (x y : U (s ^ 2)) (v : Simple k m ⊗[k] Simple k n) :
    TensorProduct.comm k _ _ (pairOp s m n (x ⊗ₜ y) v) =
      pairOp s n m (y ⊗ₜ x) (TensorProduct.comm k _ _ v) := by
  rw [pairRep_tmul_eq, pairRep_tmul_eq]
  exact (TensorProduct.map_comm _ _ v).symm

theorem pairOp_bdry : pairOp s m n (thetaBdry (s ^ 2) (m + n)) = 0 := by
  simp only [thetaBdry, map_smul, map_sub, pairRep_tmul_eq,
    simpleRep_divE_eq_zero (show n < m + n + 1 by omega), TensorProduct.map_zero_right]
  simp

theorem pairOp_bdryF : pairOp s m n (thetaBdryF (s ^ 2) (m + n)) = 0 := by
  simp only [thetaBdryF, map_smul, map_sub, pairRep_tmul_eq,
    simpleRep_divF_eq_zero (show m < m + n + 1 by omega), TensorProduct.map_zero_left]
  simp

abbrev tensorOp : U (s ^ 2) →ₐ[k] Module.End k (Simple k m ⊗[k] Simple k n) :=
  tensorRep (simpleRep (s ^ 2) m) (simpleRep (s ^ 2) n)

theorem thetaOp_tensorOp (x : U (s ^ 2)) (y bd : U (s ^ 2) ⊗[k] U (s ^ 2))
    (h : theta (s ^ 2) (m + n) * comulL (s ^ 2) x - y * theta (s ^ 2) (m + n) = bd)
    (hb : pairOp s m n bd = 0) (v : Simple k m ⊗[k] Simple k n) :
    thetaOp s m n (tensorOp s m n x v) = pairOp s m n y (thetaOp s m n v) := by
  have h' : theta (s ^ 2) (m + n) * comulL (s ^ 2) x = y * theta (s ^ 2) (m + n) + bd := by
    rw [← h]; abel
  rw [thetaOp, tensorOp, tensorRep, AlgHom.comp_apply, ← Module.End.mul_apply, ← map_mul, h',
    map_add, hb, add_zero, map_mul, Module.End.mul_apply]

theorem braiding_E (hs : qFact (s ^ 2) (m + n + 1) ≠ 0) (v : Simple k m ⊗[k] Simple k n) :
    braiding s m n (tensorOp s m n (gen .E) v) = tensorOp s n m (gen .E) (braiding s m n v) := by
  rw [braiding, LinearMap.comp_apply, LinearMap.comp_apply,
    thetaOp_tensorOp s m n _ _ _ (theta_comulL_E hs) (pairOp_bdry s m n), map_add,
    LinearMap.add_apply, map_add, ← LinearMap.comp_apply (diagFactor s m n),
    ← LinearMap.comp_apply (diagFactor s m n), diag_Kinv_E, diag_E_one, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, comm_pairOp, comm_pairOp, tensorOp,
    tensorRep, AlgHom.comp_apply, comulL_E, map_add, LinearMap.add_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact add_comm _ _

theorem braiding_F (hs : qFact (s ^ 2) (m + n + 1) ≠ 0) (v : Simple k m ⊗[k] Simple k n) :
    braiding s m n (tensorOp s m n (gen .F) v) = tensorOp s n m (gen .F) (braiding s m n v) := by
  rw [braiding, LinearMap.comp_apply, LinearMap.comp_apply,
    thetaOp_tensorOp s m n _ _ _ (theta_comulL_F hs) (pairOp_bdryF s m n), map_add,
    LinearMap.add_apply, map_add, ← LinearMap.comp_apply (diagFactor s m n),
    ← LinearMap.comp_apply (diagFactor s m n), diag_one_F, diag_F_K, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, comm_pairOp, comm_pairOp, tensorOp,
    tensorRep, AlgHom.comp_apply, comulL_F, map_add, LinearMap.add_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact add_comm _ _

theorem braiding_K (v : Simple k m ⊗[k] Simple k n) :
    braiding s m n (tensorOp s m n (gen .K) v) = tensorOp s n m (gen .K) (braiding s m n v) := by
  have h : theta (s ^ 2) (m + n) * comulL (s ^ 2) (gen .K) -
      comulL (s ^ 2) (gen .K) * theta (s ^ 2) (m + n) = 0 := by
    rw [theta_comulL_K]; abel
  rw [braiding, LinearMap.comp_apply, LinearMap.comp_apply,
    thetaOp_tensorOp s m n _ _ _ h (map_zero _), comulL_K,
    ← LinearMap.comp_apply (diagFactor s m n), diag_K_K, LinearMap.comp_apply,
    LinearEquiv.coe_coe, comm_pairOp, tensorOp, tensorRep, AlgHom.comp_apply, comulL_K]
  rfl

theorem braiding_Kinv (v : Simple k m ⊗[k] Simple k n) :
    braiding s m n (tensorOp s m n (gen .Kinv) v) =
      tensorOp s n m (gen .Kinv) (braiding s m n v) := by
  have h1 : tensorOp s n m (gen .Kinv) (tensorOp s n m (gen .K) (braiding s m n
      (tensorOp s m n (gen .Kinv) v))) = braiding s m n (tensorOp s m n (gen .Kinv) v) := by
    rw [← Module.End.mul_apply, ← map_mul, Kinv_mul_K, map_one, Module.End.one_apply]
  rw [← h1, ← braiding_K, ← Module.End.mul_apply, ← map_mul, K_mul_Kinv, map_one,
    Module.End.one_apply]

theorem braiding_comm (hs : qFact (s ^ 2) (m + n + 1) ≠ 0) (x : U (s ^ 2))
    (v : Simple k m ⊗[k] Simple k n) :
    braiding s m n (tensorOp s m n x v) = tensorOp s n m x (braiding s m n v) := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel (s ^ 2)) x
  induction y using FreeAlgebra.induction generalizing v with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 g =>
    cases g
    · exact braiding_E s m n hs v
    · exact braiding_F s m n hs v
    · exact braiding_K s m n v
    · exact braiding_Kinv s m n v
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply, ha, hb, map_mul, Module.End.mul_apply]
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb, map_add, LinearMap.add_apply]


theorem qFact_genericSq_ne_zero (n : ℕ) : qFact (genericUnit ^ 2) n ≠ 0 :=
  qFact_ne_zero (fun m hm => by
    rw [Units.val_pow_eq_pow_val, ← pow_mul]; exact genericUnit_pow_ne_one (by omega)) n

theorem braiding_comm_generic (m n : ℕ) (x : U (genericUnit ^ 2))
    (v : Simple (RatFunc ℚ) m ⊗[RatFunc ℚ] Simple (RatFunc ℚ) n) :
    braiding genericUnit m n (tensorOp genericUnit m n x v) =
      tensorOp genericUnit n m x (braiding genericUnit m n v) :=
  braiding_comm genericUnit m n (qFact_genericSq_ne_zero _) x v

theorem braiding_braiding_ne_id_generic :
    braiding genericUnit 1 1 ∘ₗ braiding genericUnit 1 1 ≠
      (LinearMap.id : Module.End (RatFunc ℚ) (Simple (RatFunc ℚ) 1 ⊗[RatFunc ℚ] _)) :=
  braiding_braiding_ne_id (genericUnit_pow_ne_one (by norm_num))

end UqSl2
