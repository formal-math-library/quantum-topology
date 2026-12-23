/-
The vector representation of `SL₃` as an object of `Rep_q(G)`.
-/
import Canon.QuantumGroup.LusztigRep
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Lemmas.QuantumGroup.ReductiveModels
import Canon.Lemmas.QuantumGroup.Sl3VectorRestricted
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.RestrictedMatrixRep

/-!
# The vector representation of `SL₃` in `Rep_q(G)`

Let `k` be a commutative ring and `q` a unit of `k`.  The vector representation of the quantum
group of `SL₃` is the free module `k³` with basis `e_0, e_1, e_2` of the weights
`ε_0 = ϖ_1`, `ε_1 = ϖ_2 - ϖ_1`, `ε_2 = -ϖ_2` (`Sl3Vector.weightCoord`), on which
`E_0 e_1 = e_0`, `E_1 e_2 = e_1`, `F_0 e_0 = e_1`, `F_1 e_1 = e_2`, the divided powers
`E_i^(n)`, `F_i^(n)` with `n ≥ 2` vanish, and `K_μ e_a = q ^ ⟨ε_a, μ⟩ e_a` for every coweight
`μ`.

* `ReductiveDatum.sl3Torus v μ`: the diagonal matrix of `K_μ`.
* `ReductiveDatum.sl3VectorUqRep q hq`: the representation of the quantum group of `SL₃` over a
  field, with torus the coweight lattice of `SL₃`.
* `ReductiveDatum.sl3VectorMatrixRep k q`: its specialisation to the restricted quantum group
  at any unit of any commutative ring, with the matrices of the divided powers
  (`sl3VectorMatrixRep_E`, `sl3VectorMatrixRep_F`), of the `K_μ` (`sl3VectorMatrixRep_K`) and of
  the binomial elements (`sl3VectorMatrixRep_kBinomial`).
* `LusztigRep.sl3Vector k q`: the object of `Rep_q(SL₃)`; `LusztigRep.sl3Vector_rho_E`,
  `LusztigRep.sl3Vector_rho_F`, `LusztigRep.sl3Vector_proj`: its divided powers and the
  projections onto its graded pieces are the matrices `WeightData.nat3E`, `WeightData.nat3F`,
  `WeightData.nat3W`.
-/

universe u

namespace QuantumGroup

namespace ReductiveDatum

open Matrix WeightData

section Torus

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The weights of the basis vectors of the vector representation of `SL₃` differ by the simple
roots: `ε_i = α_i + ε_(i+1)`. -/
theorem sl3_weightCoord_castSucc (i : Fin 2) :
    Sl3Vector.weightCoord i.castSucc = sl3.root i + Sl3Vector.weightCoord i.succ := by
  fin_cases i <;> decide

/-- The matrix of `K_μ`, for a coweight `μ` of `SL₃`, in the vector representation: the
diagonal matrix with the entries `v ^ ⟨ε_a, μ⟩`. -/
def sl3Torus (μ : (Fin 2 → ℤ) →+ ℤ) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal fun a => ((v ^ μ (Sl3Vector.weightCoord a) : Rˣ) : R)

/-- The matrix of `K_0` is the identity. -/
theorem sl3Torus_zero : sl3Torus v 0 = 1 := by
  rw [sl3Torus, ← Matrix.diagonal_one]
  congr 1
  funext a
  rw [AddMonoidHom.zero_apply, zpow_zero, Units.val_one]

/-- The matrix of `K_(μ + ν)` is the product of those of `K_μ` and `K_ν`. -/
theorem sl3Torus_add (μ ν : (Fin 2 → ℤ) →+ ℤ) :
    sl3Torus v (μ + ν) = sl3Torus v μ * sl3Torus v ν := by
  rw [sl3Torus, sl3Torus, sl3Torus, Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  rw [← Units.val_mul, ← zpow_add, AddMonoidHom.add_apply]

/-- The matrix of `E_i` in the vector representation is a matrix unit. -/
theorem sl3_E_eq_single (i : Fin 2) :
    (Sl3Vector.E i : Matrix (Fin 3) (Fin 3) R) = Matrix.single i.castSucc i.succ 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [Sl3Vector.E, Matrix.single]

/-- The matrix of `F_i` in the vector representation is a matrix unit. -/
theorem sl3_F_eq_single (i : Fin 2) :
    (Sl3Vector.F i : Matrix (Fin 3) (Fin 3) R) = Matrix.single i.succ i.castSucc 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [Sl3Vector.F, Matrix.single]

/-- `K_μ E_i = v ^ ⟨α_i, μ⟩ E_i K_μ` in the vector representation of `SL₃`. -/
theorem sl3Torus_mul_E (μ : (Fin 2 → ℤ) →+ ℤ) (i : Fin 2) :
    sl3Torus v μ * Sl3Vector.E i =
      ((v ^ μ (sl3.root i) : Rˣ) : R) • (Sl3Vector.E i * sl3Torus v μ) := by
  rw [sl3_E_eq_single, sl3Torus]
  ext a b
  rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.single_apply]
  split_ifs with h
  · rw [← h.1, ← h.2, sl3_weightCoord_castSucc, map_add, zpow_add, Units.val_mul, mul_one,
      one_mul, smul_eq_mul]
  · rw [mul_zero, zero_mul, smul_zero]

/-- `K_μ F_i = v ^ (-⟨α_i, μ⟩) F_i K_μ` in the vector representation of `SL₃`. -/
theorem sl3Torus_mul_F (μ : (Fin 2 → ℤ) →+ ℤ) (i : Fin 2) :
    sl3Torus v μ * Sl3Vector.F i =
      ((v ^ (-μ (sl3.root i)) : Rˣ) : R) • (Sl3Vector.F i * sl3Torus v μ) := by
  rw [sl3_F_eq_single, sl3Torus]
  ext a b
  rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.single_apply]
  split_ifs with h
  · rw [← h.1, ← h.2, sl3_weightCoord_castSucc, map_add, mul_one, one_mul, smul_eq_mul,
      ← Units.val_mul, ← zpow_add, neg_add_cancel_left]
  · rw [mul_zero, zero_mul, smul_zero]

/-- The matrix of `K_i = K_(α_i^∨)` is `Sl3Vector.K v i`. -/
theorem sl3Torus_root (i : Fin 2) : sl3Torus v (sl3.latticeDatum.root i) = Sl3Vector.K v i := by
  have hd : ∀ j, (CartanDatum.typeA 2).d j = 1 := fun _ => rfl
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [sl3Torus, Sl3Vector.K, Sl3Vector.weightCoord, simplyConnected, Matrix.diagonal, hd]

/-- The matrix of `K_i⁻¹ = K_(-α_i^∨)` is `Sl3Vector.Kinv v i`. -/
theorem sl3Torus_neg_root (i : Fin 2) :
    sl3Torus v (-sl3.latticeDatum.root i) = Sl3Vector.Kinv v i := by
  have hd : ∀ j, (CartanDatum.typeA 2).d j = 1 := fun _ => rfl
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [sl3Torus, Sl3Vector.Kinv, Sl3Vector.weightCoord, simplyConnected, Matrix.diagonal, hd]

/-- Ring homomorphisms carry the matrix of `K_μ` at `v` to the matrix of `K_μ` at the image of
`v`. -/
theorem map_sl3Torus {S : Type*} [CommRing S] (f : R →+* S) (μ : (Fin 2 → ℤ) →+ ℤ) :
    (sl3Torus v μ).map f = sl3Torus (Units.map (f : R →* S) v) μ := by
  rw [sl3Torus, sl3Torus, Matrix.diagonal_map (map_zero f)]
  congr 1
  funext a
  rw [← map_zpow]
  rfl

end Torus

section Generic

variable {k : Type*} [Field k] (q : kˣ) (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0)

/-- The vector representation of the quantum group of `SL₃` over a field, with torus the
coweight lattice of `SL₃`: `E_i`, `F_i` go to the matrix units `Sl3Vector.E i`,
`Sl3Vector.F i` and `K_μ` to the diagonal matrix `sl3Torus q μ`. -/
noncomputable def sl3VectorUqRep :
    Uq k q sl3.latticeDatum →ₐ[k] Matrix (Fin 3) (Fin 3) k :=
  Uq.lift (fun i => Sl3Vector.E i) (fun i => Sl3Vector.F i) (sl3Torus q) (sl3Torus_zero q)
    (fun μ ν => (sl3Torus_add q μ ν).symm) (fun μ i => sl3Torus_mul_E q μ i)
    (fun μ i => sl3Torus_mul_F q μ i)
    (fun i => by
      rw [show q ^ sl3.cartan.d i = q from pow_one q, sl3Torus_root,
        sl3Torus_neg_root, ← Sl3Vector.commutator, smul_smul, inv_mul_cancel₀ hq, one_smul])
    (fun i j hij => Sl3Vector.E_mul_F_of_ne hij)
    (fun i j hij => by
      have hn : sl3.cartan.serreExp i j = 2 := by
        revert i j
        decide
      rw [hn]
      exact Sl3Vector.qSerre_two_eq_zero _ _ _ (Sl3Vector.E_mul_E_self i)
        (Sl3Vector.E_mul_E_mul_E i j))
    (fun i j hij => by
      have hn : sl3.cartan.serreExp i j = 2 := by
        revert i j
        decide
      rw [hn]
      exact Sl3Vector.qSerre_two_eq_zero _ _ _ (Sl3Vector.F_mul_F_self i)
        (Sl3Vector.F_mul_F_mul_F i j))

/-- The vector representation sends `E_i` to the matrix `Sl3Vector.E i`. -/
theorem sl3VectorUqRep_E (i : Fin 2) :
    sl3VectorUqRep q hq (Uq.E k q sl3.latticeDatum i) = Sl3Vector.E i :=
  Uq.lift_E _ _ _ _ _ _ _ _ _ _ _ i

/-- The vector representation sends `F_i` to the matrix `Sl3Vector.F i`. -/
theorem sl3VectorUqRep_F (i : Fin 2) :
    sl3VectorUqRep q hq (Uq.F k q sl3.latticeDatum i) = Sl3Vector.F i :=
  Uq.lift_F _ _ _ _ _ _ _ _ _ _ _ i

/-- The vector representation sends `K_μ` to the diagonal matrix `sl3Torus q μ`. -/
theorem sl3VectorUqRep_K (μ : (Fin 2 → ℤ) →+ ℤ) :
    sl3VectorUqRep q hq (Uq.K k q sl3.latticeDatum μ) = sl3Torus q μ :=
  Uq.lift_K _ _ _ _ _ _ _ _ _ _ _ μ

/-- The vector representation sends the binomial element `[K_i; c choose t]` to the diagonal
matrix of the Gaussian binomial coefficients `[⟨ε_a, α_i^∨⟩ + c choose t]`, when `q` is not a
root of unity. -/
theorem sl3VectorUqRep_kBinom (hv : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : Fin 2) (c : ℤ) (t : ℕ) :
    sl3VectorUqRep q hq (kBinom (q ^ sl3.cartan.d i)
        (Uq.K k q sl3.latticeDatum (sl3.latticeDatum.root i))
        (Uq.K k q sl3.latticeDatum (-sl3.latticeDatum.root i)) c t) =
      Matrix.diagonal fun a =>
        qBinomialInt (q ^ sl3.cartan.d i) (Sl3Vector.weightCoord a i + c) t := by
  have hd : q ^ sl3.cartan.d i = q := pow_one q
  have h1 : sl3Torus q (sl3.latticeDatum.root i) =
      Matrix.diagonal fun a => ((q ^ Sl3Vector.weightCoord a i : kˣ) : k) := by
    rw [sl3Torus]
    congr 1
    funext a
    rw [latticeDatum_root, AddMonoidHom.smul_apply]
    simp [simplyConnected, show (CartanDatum.typeA 2).d i = 1 from rfl]
  have h2 : sl3Torus q (-sl3.latticeDatum.root i) =
      Matrix.diagonal fun a => ((q ^ (-Sl3Vector.weightCoord a i) : kˣ) : k) := by
    rw [sl3Torus]
    congr 1
    funext a
    rw [latticeDatum_root, AddMonoidHom.neg_apply, AddMonoidHom.smul_apply]
    simp [simplyConnected, show (CartanDatum.typeA 2).d i = 1 from rfl]
  rw [map_kBinom, sl3VectorUqRep_K, sl3VectorUqRep_K, hd, h1, h2]
  exact Sl3Vector.kBinom_diagonal hv (fun a => Sl3Vector.weightCoord a i) c t

end Generic

section Restricted

/-- The vector representation of the generic quantum group of `SL₃`, over `ℚ(X)`. -/
noncomputable abbrev sl3VectorGenericRep :
    Uq (RatFunc ℚ) (genericParameter ℚ) sl3.latticeDatum →ₐ[RatFunc ℚ]
      Matrix (Fin 3) (Fin 3) (RatFunc ℚ) :=
  sl3VectorUqRep (genericParameter ℚ) Sl3Vector.genericParameter_sub_inv_ne_zero

/-- The generic vector representation sends the divided power `E_i^(m)` to the matrix `nat3E`
over `ℤ[X, X⁻¹]`. -/
theorem sl3VectorGenericRep_dividedPower_E (i : Fin 2) (m : ℕ) :
    sl3VectorGenericRep (dividedPowerB (genericParameter ℚ ^ sl3.cartan.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) sl3.latticeDatum i) m) =
      (nat3E (laurentSubalgebra ℤ ℚ) i m).map
        (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [map_dividedPower, sl3VectorUqRep_E, Sl3Vector.dividedPower_E, Sl3Vector.map_nat3E]

/-- The generic vector representation sends the divided power `F_i^(m)` to the matrix `nat3F`
over `ℤ[X, X⁻¹]`. -/
theorem sl3VectorGenericRep_dividedPower_F (i : Fin 2) (m : ℕ) :
    sl3VectorGenericRep (dividedPowerB (genericParameter ℚ ^ sl3.cartan.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) sl3.latticeDatum i) m) =
      (nat3F (laurentSubalgebra ℤ ℚ) i m).map
        (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [map_dividedPower, sl3VectorUqRep_F, Sl3Vector.dividedPower_F, Sl3Vector.map_nat3F]

/-- The generic vector representation sends `K_μ` to a diagonal matrix over `ℤ[X, X⁻¹]`. -/
theorem sl3VectorGenericRep_K (μ : (Fin 2 → ℤ) →+ ℤ) :
    sl3VectorGenericRep (Uq.K (RatFunc ℚ) (genericParameter ℚ) sl3.latticeDatum μ) =
      (sl3Torus (laurentUnit ℤ ℚ) μ).map (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [sl3VectorUqRep_K, map_sl3Torus, map_laurentUnit]

/-- The generic vector representation sends the binomial element `[K_i; c choose t]` to a
diagonal matrix over `ℤ[X, X⁻¹]`. -/
theorem sl3VectorGenericRep_kBinom (i : Fin 2) (c : ℤ) (t : ℕ) :
    sl3VectorGenericRep (kBinom (genericParameter ℚ ^ sl3.cartan.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) sl3.latticeDatum (sl3.latticeDatum.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) sl3.latticeDatum (-sl3.latticeDatum.root i))
        c t) =
      (Matrix.diagonal fun a => qBinomialInt (laurentUnit ℤ ℚ ^ sl3.cartan.d i)
        (Sl3Vector.weightCoord a i + c) t).map
          (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [sl3VectorUqRep_kBinom _ _ (fun n hn => genericParameter_pow_ne_one ℚ hn),
    Matrix.diagonal_map (map_zero _)]
  congr 1
  funext a
  rw [map_qBinomialInt, map_pow, map_laurentUnit]

variable (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The vector representation of the restricted quantum group of `SL₃` at a unit `ζ` of a
commutative ring `B`, in matrices of size three over `B`: the specialisation of the vector
representation of the generic quantum group. -/
noncomputable def sl3VectorMatrixRep :
    RestrictedUq sl3.latticeDatum B ζ →ₐ[B] Matrix (Fin 3) (Fin 3) B :=
  RestrictedUq.matrixRep _ sl3VectorGenericRep
    (fun i m => mem_integralMatrices.mpr ⟨_, (sl3VectorGenericRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (sl3VectorGenericRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (sl3VectorGenericRep_K μ).symm⟩) B ζ

/-- The vector representation sends the divided power `E_i^(m)` to the matrix `nat3E`. -/
theorem sl3VectorMatrixRep_E (i : Fin 2) (m : ℕ) :
    sl3VectorMatrixRep B ζ (RestrictedUq.E sl3.latticeDatum B ζ i m) = nat3E B i m := by
  have h := RestrictedUq.matrixRep_one_tmul _ sl3VectorGenericRep
    (fun i m => mem_integralMatrices.mpr ⟨_, (sl3VectorGenericRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (sl3VectorGenericRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (sl3VectorGenericRep_K μ).symm⟩) B ζ
    ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, m, rfl⟩))⟩ (nat3E (laurentSubalgebra ℤ ℚ) i m)
    (sl3VectorGenericRep_dividedPower_E i m)
  rw [Sl3Vector.map_nat3E] at h
  exact h

/-- The vector representation sends the divided power `F_i^(m)` to the matrix `nat3F`. -/
theorem sl3VectorMatrixRep_F (i : Fin 2) (m : ℕ) :
    sl3VectorMatrixRep B ζ (RestrictedUq.F sl3.latticeDatum B ζ i m) = nat3F B i m := by
  have h := RestrictedUq.matrixRep_one_tmul _ sl3VectorGenericRep
    (fun i m => mem_integralMatrices.mpr ⟨_, (sl3VectorGenericRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (sl3VectorGenericRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (sl3VectorGenericRep_K μ).symm⟩) B ζ
    ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, m, rfl⟩))⟩ (nat3F (laurentSubalgebra ℤ ℚ) i m)
    (sl3VectorGenericRep_dividedPower_F i m)
  rw [Sl3Vector.map_nat3F] at h
  exact h

/-- The vector representation sends `K_μ` to the diagonal matrix with the entries
`ζ ^ ⟨ε_a, μ⟩`. -/
theorem sl3VectorMatrixRep_K (μ : (Fin 2 → ℤ) →+ ℤ) :
    sl3VectorMatrixRep B ζ (RestrictedUq.K sl3.latticeDatum B ζ μ) = sl3Torus ζ μ := by
  have h := RestrictedUq.matrixRep_one_tmul _ sl3VectorGenericRep
    (fun i m => mem_integralMatrices.mpr ⟨_, (sl3VectorGenericRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (sl3VectorGenericRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (sl3VectorGenericRep_K μ).symm⟩) B ζ
    ⟨_, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩ (sl3Torus (laurentUnit ℤ ℚ) μ)
    (sl3VectorGenericRep_K μ)
  rw [map_sl3Torus, map_specialization_laurentUnit B ζ] at h
  exact h

/-- The vector representation sends the binomial element `[K_i; c choose t]` to the diagonal
matrix of the Gaussian binomial coefficients `[⟨ε_a, α_i^∨⟩ + c choose t]` at `ζ`. -/
theorem sl3VectorMatrixRep_kBinomial (i : Fin 2) (c : ℤ) (t : ℕ) :
    sl3VectorMatrixRep B ζ (RestrictedUq.kBinomial sl3.latticeDatum B ζ i c t) =
      Matrix.diagonal fun a =>
        qBinomialInt (ζ ^ sl3.cartan.d i) (Sl3Vector.weightCoord a i + c) t := by
  have h := RestrictedUq.matrixRep_one_tmul _ sl3VectorGenericRep
    (fun i m => mem_integralMatrices.mpr ⟨_, (sl3VectorGenericRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (sl3VectorGenericRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (sl3VectorGenericRep_K μ).symm⟩) B ζ
    ⟨_, Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) sl3.latticeDatum ℤ i
      (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (sl3.cartan.d_pos i).ne') c t⟩ _
    (sl3VectorGenericRep_kBinom i c t)
  rw [Matrix.diagonal_map (map_zero _)] at h
  refine h.trans ?_
  congr 1
  funext a
  rw [map_qBinomialInt, map_pow, map_specialization_laurentUnit B ζ]

end Restricted

section Action

open RestrictedUq

variable (k : Type*) [CommRing k] (q : kˣ)

/-- The vector representation of the restricted quantum group of `SL₃`, as an action on
`k³`. -/
noncomputable def sl3VectorRep :
    RestrictedUq sl3.latticeDatum k q →ₐ[k] Module.End k (Fin 3 → k) :=
  (Matrix.toLinAlgEquiv' :
    Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k)).toAlgHom.comp
      (sl3VectorMatrixRep k q)

/-- The action on the vector representation is the multiplication by the matrices. -/
theorem sl3VectorRep_apply (a : RestrictedUq sl3.latticeDatum k q) (v : Fin 3 → k) :
    sl3VectorRep k q a v = (sl3VectorMatrixRep k q a).mulVec v :=
  rfl

/-- On the vector representation of `SL₃`, `K_μ` multiplies the vectors of degree `x` by
`q ^ ⟨x, μ⟩`. -/
theorem sl3VectorRep_K_apply (μ : (Fin 2 → ℤ) →+ ℤ) (x : Fin 2 → ℤ) (v : Fin 3 → k)
    (hv : v ∈ coordDegree k Sl3Vector.weightCoord x) :
    sl3VectorRep k q (K sl3.latticeDatum k q μ) v = ((q ^ μ x : kˣ) : k) • v := by
  rw [sl3VectorRep_apply, sl3VectorMatrixRep_K, sl3Torus]
  funext j
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hj : Sl3Vector.weightCoord j = x
  · rw [hj]
  · rw [hv j hj, mul_zero, mul_zero]

/-- On the vector representation of `SL₃`, `[K_i; c choose t]` multiplies the vectors of degree
`x` by the Gaussian binomial coefficient `[⟨x, α_i^∨⟩ + c choose t]` at `q ^ d i`. -/
theorem sl3VectorRep_kBinomial_apply (i : Fin 2) (c : ℤ) (t : ℕ) (x : Fin 2 → ℤ)
    (v : Fin 3 → k) (hv : v ∈ coordDegree k Sl3Vector.weightCoord x) :
    sl3VectorRep k q (kBinomial sl3.latticeDatum k q i c t) v =
      qBinomialInt (q ^ sl3.cartan.d i) (sl3.coroot i x + c) t • v := by
  rw [sl3VectorRep_apply, sl3VectorMatrixRep_kBinomial]
  funext j
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hj : Sl3Vector.weightCoord j = x
  · rw [← hj]
    rfl
  · rw [hv j hj, mul_zero, mul_zero]

/-- On the vector representation of `SL₃`, `E_i^(r)` sends the vectors of degree `x` to vectors
of degree `x + r α_i`. -/
theorem sl3VectorRep_E_mem (i : Fin 2) (r : ℕ) (x : Fin 2 → ℤ) (v : Fin 3 → k)
    (hv : v ∈ coordDegree k Sl3Vector.weightCoord x) :
    sl3VectorRep k q (E sl3.latticeDatum k q i r) v ∈
      coordDegree k Sl3Vector.weightCoord (x + r • sl3.root i) := by
  rw [sl3VectorRep_apply, sl3VectorMatrixRep_E]
  match r with
  | 0 =>
    rw [show nat3E k i 0 = 1 from rfl, Matrix.one_mulVec, zero_smul, add_zero]
    exact hv
  | 1 =>
    intro a ha
    rw [one_smul] at ha
    change ∑ b, (Matrix.single i.castSucc i.succ (1 : k)) a b * v b = 0
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.single_apply]
    split_ifs with h
    · have hb : Sl3Vector.weightCoord b ≠ x := by
        intro hb
        apply ha
        rw [← h.1, ← h.2] at *
        rw [sl3_weightCoord_castSucc, hb, add_comm]
      rw [hv b hb, mul_zero]
    · rw [zero_mul]
  | r + 2 =>
    rw [show nat3E k i (r + 2) = 0 from rfl, Matrix.zero_mulVec]
    exact Submodule.zero_mem _

/-- On the vector representation of `SL₃`, `F_i^(r)` sends the vectors of degree `x` to vectors
of degree `x - r α_i`. -/
theorem sl3VectorRep_F_mem (i : Fin 2) (r : ℕ) (x : Fin 2 → ℤ) (v : Fin 3 → k)
    (hv : v ∈ coordDegree k Sl3Vector.weightCoord x) :
    sl3VectorRep k q (F sl3.latticeDatum k q i r) v ∈
      coordDegree k Sl3Vector.weightCoord (x - r • sl3.root i) := by
  rw [sl3VectorRep_apply, sl3VectorMatrixRep_F]
  match r with
  | 0 =>
    rw [show nat3F k i 0 = 1 from rfl, Matrix.one_mulVec, zero_smul, sub_zero]
    exact hv
  | 1 =>
    intro a ha
    rw [one_smul] at ha
    change ∑ b, (Matrix.single i.succ i.castSucc (1 : k)) a b * v b = 0
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.single_apply]
    split_ifs with h
    · have hb : Sl3Vector.weightCoord b ≠ x := by
        intro hb
        apply ha
        rw [← h.1, ← hb, ← h.2, sl3_weightCoord_castSucc, add_sub_cancel_left]
      rw [hv b hb, mul_zero]
    · rw [zero_mul]
  | r + 2 =>
    rw [show nat3F k i (r + 2) = 0 from rfl, Matrix.zero_mulVec]
    exact Submodule.zero_mem _

/-- On the vector representation of `SL₃` the divided powers `E_i^(r)` with `r ≥ 2` vanish. -/
theorem sl3VectorRep_finite_E (i : Fin 2) (v : Fin 3 → k) :
    {r : ℕ | sl3VectorRep k q (E sl3.latticeDatum k q i r) v ≠ 0}.Finite :=
  (Set.finite_le_nat 1).subset fun r hr => by
    by_contra h
    apply hr
    rw [sl3VectorRep_apply, sl3VectorMatrixRep_E,
      nat3E_of_two_le k i (Nat.succ_le_of_lt (not_le.mp h)), Matrix.zero_mulVec]

/-- On the vector representation of `SL₃` the divided powers `F_i^(r)` with `r ≥ 2` vanish. -/
theorem sl3VectorRep_finite_F (i : Fin 2) (v : Fin 3 → k) :
    {r : ℕ | sl3VectorRep k q (F sl3.latticeDatum k q i r) v ≠ 0}.Finite :=
  (Set.finite_le_nat 1).subset fun r hr => by
    by_contra h
    apply hr
    rw [sl3VectorRep_apply, sl3VectorMatrixRep_F,
      nat3F_of_two_le k i (Nat.succ_le_of_lt (not_le.mp h)), Matrix.zero_mulVec]

end Action

end ReductiveDatum

namespace LusztigRep

open ReductiveDatum WeightData

variable (k : Type u) [CommRing k] (q : kˣ)

/-- The vector representation of `SL₃` in `Rep_q(G)`: the free module `k³` with basis
`e_0, e_1, e_2` of the degrees `ϖ_1`, `ϖ_2 - ϖ_1`, `-ϖ_2` (`Sl3Vector.weightCoord`), where
`E_0 e_1 = e_0`, `E_1 e_2 = e_1`, `F_0 e_0 = e_1`, `F_1 e_1 = e_2` and the divided powers
`E_i^(n)`, `F_i^(n)` with `n ≥ 2` vanish. -/
noncomputable abbrev sl3Vector : LusztigRep sl3 k q where
  V := Fin 3 → k
  ρ := sl3VectorRep k q
  weight := coordDegree k Sl3Vector.weightCoord
  iSupIndep_weight := iSupIndep_coordDegree k _
  iSup_weight := iSup_coordDegree k _
  K_apply := sl3VectorRep_K_apply k q
  kBinomial_apply := sl3VectorRep_kBinomial_apply k q
  E_mem := sl3VectorRep_E_mem k q
  F_mem := sl3VectorRep_F_mem k q
  finite_E := sl3VectorRep_finite_E k q
  finite_F := sl3VectorRep_finite_F k q

/-- The divided powers `E_i^(n)` of the vector representation of `SL₃` are the matrices
`nat3E`. -/
theorem sl3Vector_rho_E (i : Fin 2) (n : ℕ) :
    (sl3Vector k q).ρ (RestrictedUq.E sl3.latticeDatum k q i n) =
      (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
        (nat3E k i n) :=
  congrArg (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
    (sl3VectorMatrixRep_E k q i n)

/-- The divided powers `F_i^(n)` of the vector representation of `SL₃` are the matrices
`nat3F`. -/
theorem sl3Vector_rho_F (i : Fin 2) (n : ℕ) :
    (sl3Vector k q).ρ (RestrictedUq.F sl3.latticeDatum k q i n) =
      (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
        (nat3F k i n) :=
  congrArg (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
    (sl3VectorMatrixRep_F k q i n)

/-- The basis vector `e_a` of the vector representation of `SL₃` has the degree `ε_a`. -/
theorem sl3Vector_single_mem (a : Fin 3) (c : k) :
    (Pi.single a c : Fin 3 → k) ∈ (sl3Vector k q).weight (Sl3Vector.weightCoord a) :=
  single_mem_coordDegree k _ a c

/-- The projection of the vector representation of `SL₃` onto its graded piece of degree `x`
is the coordinate projection `nat3W`. -/
theorem sl3Vector_proj (x : Fin 2 → ℤ) :
    (sl3Vector k q).proj x =
      (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
        (nat3W k x) := by
  refine (Pi.basisFun k (Fin 3)).ext fun a => ?_
  rw [Pi.basisFun_apply, Matrix.toLinAlgEquiv'_apply, Sl3Vector.nat3W_eq_diagonal,
    Matrix.mulVec_single_one]
  by_cases h : Sl3Vector.weightCoord a = x
  · rw [← h, (sl3Vector k q).proj_of_mem (sl3Vector_single_mem k q a 1)]
    funext b
    rw [Matrix.col_apply, Matrix.diagonal_apply, Pi.single_apply]
    by_cases hab : b = a
    · rw [hab, if_pos rfl, if_pos rfl, if_pos rfl]
    · rw [if_neg hab, if_neg hab]
  · rw [(sl3Vector k q).proj_of_mem_of_ne (sl3Vector_single_mem k q a 1) h]
    funext b
    rw [Matrix.col_apply, Matrix.diagonal_apply, Pi.zero_apply]
    by_cases hab : b = a
    · rw [hab, if_pos rfl, if_neg h]
    · rw [if_neg hab]

end LusztigRep

end QuantumGroup
