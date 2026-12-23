import Canon.Models.QuantumSl2.SimpleModules


noncomputable section

open TensorProduct Finset

namespace UqSl2

universe u v w

variable {k : Type u} [Field k] {q : kˣ}

variable (q) in
def comulL : U q →ₐ[k] U q ⊗[k] U q :=
  (Algebra.TensorProduct.comm k (U q) (U q)).toAlgHom.comp (comulAlgHom q)

theorem comulL_E : comulL q (gen .E) = gen .K ⊗ₜ gen .E + gen .E ⊗ₜ 1 := by
  simp [comulL, comulAlgHom, comulGen]

theorem comulL_F : comulL q (gen .F) = 1 ⊗ₜ gen .F + gen .F ⊗ₜ gen .Kinv := by
  simp [comulL, comulAlgHom, comulGen]

theorem comulL_K : comulL q (gen .K) = gen .K ⊗ₜ gen .K := by
  simp [comulL, comulAlgHom, comulGen]

theorem comulL_Kinv : comulL q (gen .Kinv) = gen .Kinv ⊗ₜ gen .Kinv := by
  simp [comulL, comulAlgHom, comulGen]

section Rep

variable {V : Type v} {W : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

def pairRep (ρ : U q →ₐ[k] Module.End k V) (σ : U q →ₐ[k] Module.End k W) :
    U q ⊗[k] U q →ₐ[k] Module.End k (V ⊗[k] W) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp (Algebra.TensorProduct.map ρ σ)

def tensorRep (ρ : U q →ₐ[k] Module.End k V) (σ : U q →ₐ[k] Module.End k W) :
    U q →ₐ[k] Module.End k (V ⊗[k] W) :=
  (pairRep ρ σ).comp (comulL q)

theorem pairRep_tmul (ρ : U q →ₐ[k] Module.End k V) (σ : U q →ₐ[k] Module.End k W)
    (x y : U q) (v : V) (w : W) : pairRep ρ σ (x ⊗ₜ y) (v ⊗ₜ w) = ρ x v ⊗ₜ σ y w := by
  rw [pairRep, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply]
  exact AlgebraTensorModule.map_tmul _ _ _ _
end Rep

variable (q) in
def thetaCoeff (t : ℕ) : k :=
  (q : k) ^ (t * (t - 1) / 2) * ((q : k) - (q : k)⁻¹) ^ t * qFact q t

variable (q) in
def theta (N : ℕ) : U q ⊗[k] U q :=
  ∑ t ∈ range (N + 1), thetaCoeff q t • (divF q t ⊗ₜ divE q t)

theorem thetaCoeff_zero : thetaCoeff q 0 = 1 := by simp [thetaCoeff, qFact]

theorem thetaCoeff_succ (t : ℕ) : thetaCoeff q (t + 1) =
    thetaCoeff q t * qInt q (t + 1) * (q : k) ^ t * ((q : k) - (q : k)⁻¹) := by
  have h : (t + 1) * (t + 1 - 1) / 2 = t * (t - 1) / 2 + t := by
    have e : (t + 1) * (t + 1 - 1) = t * (t - 1) + 2 * t := by
      rcases t with _ | t
      · rfl
      · simp only [Nat.add_sub_cancel]; ring
    rw [e, Nat.add_mul_div_left _ _ two_pos]
  rw [thetaCoeff, thetaCoeff, h, pow_add, pow_succ, qFact_succ]
  ring

def tensorBasis (m n : ℕ) :
    Module.Basis (Fin (m + 1) × Fin (n + 1)) k (Simple k m ⊗[k] Simple k n) :=
  (Pi.basisFun k _).tensorProduct (Pi.basisFun k _)

def diagCoeff (s : kˣ) (m n i j : ℕ) : k :=
  ((s ^ (((m : ℤ) - 2 * i) * ((n : ℤ) - 2 * j)) : kˣ) : k)

def diagFactor (s : kˣ) (m n : ℕ) : Module.End k (Simple k m ⊗[k] Simple k n) :=
  (tensorBasis m n).constr k fun p => diagCoeff s m n p.1 p.2 • tensorBasis m n p

def thetaOp (s : kˣ) (m n : ℕ) : Module.End k (Simple k m ⊗[k] Simple k n) :=
  pairRep (simpleRep (s ^ 2) m) (simpleRep (s ^ 2) n) (theta (s ^ 2) (m + n))

def braiding (s : kˣ) (m n : ℕ) :
    Simple k m ⊗[k] Simple k n →ₗ[k] Simple k n ⊗[k] Simple k m :=
  (TensorProduct.comm k _ _).toLinearMap ∘ₗ diagFactor s m n ∘ₗ thetaOp s m n

def twistScalar (s : kˣ) (n : ℕ) : k := ((s ^ (n * (n + 2)) : kˣ) : k)

theorem twistScalar_zero (s : kˣ) : twistScalar s 0 = 1 := by simp [twistScalar]

theorem twistScalar_add (s : kˣ) (m n : ℕ) :
    twistScalar s (m + n) =
      ((s ^ (2 * (m : ℤ) * n) : kˣ) : k) * twistScalar s m * twistScalar s n := by
  simp only [twistScalar, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
  congr 2; push_cast; ring


theorem Simple.opE_single_zero (n : ℕ) : Simple.opE q n (Pi.single 0 1) = 0 := by
  funext i
  simp only [Simple.opE_apply, Simple.up, Pi.zero_apply]
  split_ifs with h
  · rw [Pi.single_apply, if_neg (fun h' => absurd (congrArg Fin.val h') (by simp)), mul_zero]
  · rw [mul_zero]

theorem simpleRep_divE_single_zero (n : ℕ) {t : ℕ} (ht : t ≠ 0) :
    simpleRep q n (divE q t) (Pi.single 0 1) = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
  rw [divE, map_smul, map_pow, simpleRep_gen, LinearMap.smul_apply, pow_succ,
    Module.End.mul_apply]
  change _ • (Simple.opE q n ^ t) (Simple.opE q n (Pi.single 0 1)) = 0
  rw [Simple.opE_single_zero, map_zero, smul_zero]

theorem tensorBasis_apply (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    tensorBasis m n (i, j) = (Pi.single i 1 : Simple k m) ⊗ₜ (Pi.single j 1 : Simple k n) := by
  rw [tensorBasis, Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]

theorem thetaOp_top (s : kˣ) (m n : ℕ) :
    thetaOp s m n (tensorBasis m n (0, 0)) = (tensorBasis m n (0, 0) : Simple k m ⊗[k] _) := by
  rw [thetaOp, theta, map_sum, LinearMap.sum_apply, Finset.sum_eq_single 0]
  · simp only [thetaCoeff_zero, divF, divE, qFact, pow_zero, inv_one, one_smul]
    rw [← Algebra.TensorProduct.one_def, map_one, Module.End.one_apply]
  · intro t _ ht
    rw [map_smul, LinearMap.smul_apply, tensorBasis_apply, pairRep_tmul,
      simpleRep_divE_single_zero n ht, tmul_zero, smul_zero]
  · intro h; simp at h

theorem diagFactor_basis (s : kˣ) (m n : ℕ) (p : Fin (m + 1) × Fin (n + 1)) :
    diagFactor s m n (tensorBasis m n p) = diagCoeff s m n p.1 p.2 • tensorBasis m n p := by
  rw [diagFactor, Module.Basis.constr_basis]

theorem braiding_top (s : kˣ) (m n : ℕ) :
    braiding s m n (tensorBasis m n (0, 0)) =
      ((s ^ ((m : ℤ) * n) : kˣ) : k) • (tensorBasis n m (0, 0) : Simple k n ⊗[k] _) := by
  rw [braiding, LinearMap.comp_apply, LinearMap.comp_apply, thetaOp_top, diagFactor_basis,
    LinearEquiv.coe_coe, map_smul, tensorBasis_apply, tensorBasis_apply, TensorProduct.comm_tmul]
  simp [diagCoeff]

theorem braiding_braiding_top (s : kˣ) (m n : ℕ) :
    braiding s n m (braiding s m n (tensorBasis m n (0, 0))) =
      ((s ^ (2 * (m : ℤ) * n) : kˣ) : k) • (tensorBasis m n (0, 0) : Simple k m ⊗[k] _) := by
  rw [braiding_top, map_smul, braiding_top, smul_smul, ← Units.val_mul, ← zpow_add,
    mul_comm (n : ℤ)]
  ring_nf

theorem braiding_braiding_ne_id {s : kˣ} (hs : (s : k) ^ 2 ≠ 1) :
    braiding s 1 1 ∘ₗ braiding s 1 1 ≠ (LinearMap.id : Module.End k (Simple k 1 ⊗[k] _)) := by
  intro h
  have h1 := congrArg (fun f => f (tensorBasis 1 1 (0, 0))) h
  simp only [LinearMap.comp_apply, braiding_braiding_top, LinearMap.id_apply] at h1
  have h3 := congrArg (fun v => (tensorBasis 1 1).repr v (0, 0)) h1
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at h3
  apply hs
  simpa using h3

end UqSl2
