/-
The vector module of the restricted quantum group of type `A₂`.
-/
import Canon.Lemmas.QuantumGroup.RestrictedMatrixRep
import Canon.Lemmas.QuantumGroup.Sl3VectorModule
import Canon.Lemmas.QuantumGroup.WeightData
import Canon.Lemmas.QuantumGroup.KBinomial
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.QuantumGroup.RestrictedWeight
import Canon.Lemmas.QuantumGroup.NaturalModule
import Canon.Lemmas.Tilting.RankOneWeights
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.DiagonalBinomial

/-!
# The vector module of the restricted quantum group of type `A₂`

The vector representation of the generic quantum group of type `A₂` (`Sl3Vector.rep` at the
generic parameter) sends the divided powers `E_i^(m)`, `F_i^(m)` and the `K_μ` to matrices over
`ℤ[X, X⁻¹]`, so it specialises to a representation of the restricted quantum group at every unit
`ζ` of every commutative ring `B`:

* `Sl3Vector.restrictedRep B ζ`: the matrix representation, with the values
  `restrictedRep_E`, `restrictedRep_F` (the matrices `WeightData.nat3E`, `WeightData.nat3F`),
  `restrictedRep_K` (the diagonal matrix `Sl3Vector.torus ζ μ`) and `restrictedRep_kBinomial`;
* `Sl3Vector.restrictedAction B ζ`: the action on the column vectors of length three;
* `Sl3Vector.mem_weightSpace_iff`, `Sl3Vector.isCompl_weightSpace`: the weight spaces are the
  coordinate lines, for the weights `Sl3Vector.weightCoord`, each complementary to the sum of the
  others through the coordinate projections `WeightData.nat3W`, with no condition on `ζ`;
* `Sl3Vector.restrictedAction_E_one_single`, `Sl3Vector.restrictedAction_F_one_single`,
  `Sl3Vector.restrictedAction_K_single`: the generators on the basis vectors.
-/

namespace QuantumGroup

namespace Sl3Vector

open Matrix WeightData

/-- The vector representation of the generic quantum group of type `A₂`. -/
noncomputable abbrev genericRep :
    Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 2)) →ₐ[RatFunc ℚ]
      Matrix (Fin 3) (Fin 3) (RatFunc ℚ) :=
  rep (genericParameter ℚ) genericParameter_sub_inv_ne_zero

section Data

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

/-- Ring homomorphisms carry the divided powers `E_i^(m)` of the natural module of quantum `sl₃`
over one ring to those over the other. -/
theorem map_nat3E (i : Fin 2) (m : ℕ) : (nat3E R i m).map f = nat3E S i m := by
  match m with
  | 0 => exact Matrix.map_one f (map_zero f) (map_one f)
  | 1 =>
    show (Matrix.single i.castSucc i.succ (1 : R)).map f = Matrix.single i.castSucc i.succ 1
    rw [Matrix.map_single, map_one]
  | m + 2 => exact Matrix.map_zero f (map_zero f)

/-- Ring homomorphisms carry the divided powers `F_i^(m)` of the natural module of quantum `sl₃`
over one ring to those over the other. -/
theorem map_nat3F (i : Fin 2) (m : ℕ) : (nat3F R i m).map f = nat3F S i m := by
  match m with
  | 0 => exact Matrix.map_one f (map_zero f) (map_one f)
  | 1 =>
    show (Matrix.single i.succ i.castSucc (1 : R)).map f = Matrix.single i.succ i.castSucc 1
    rw [Matrix.map_single, map_one]
  | m + 2 => exact Matrix.map_zero f (map_zero f)

end Data

section Powers

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The divided powers of the matrix of `E_i` in the vector representation are the matrices
`nat3E`. -/
theorem dividedPower_E (i : Fin 2) (m : ℕ) :
    dividedPowerB v (E i : Matrix (Fin 3) (Fin 3) R) m = nat3E R i m := by
  match m with
  | 0 => rw [dividedPower_zero]; rfl
  | 1 =>
    rw [dividedPower_one]
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [E, nat3E, Matrix.single]
  | m + 2 =>
    rw [dividedPowerB, pow_add, pow_two, E_mul_E_self, mul_zero, smul_zero]
    rfl

/-- The divided powers of the matrix of `F_i` in the vector representation are the matrices
`nat3F`. -/
theorem dividedPower_F (i : Fin 2) (m : ℕ) :
    dividedPowerB v (F i : Matrix (Fin 3) (Fin 3) R) m = nat3F R i m := by
  match m with
  | 0 => rw [dividedPower_zero]; rfl
  | 1 =>
    rw [dividedPower_one]
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [F, nat3F, Matrix.single]
  | m + 2 =>
    rw [dividedPowerB, pow_add, pow_two, F_mul_F_self, mul_zero, smul_zero]
    rfl

end Powers

section Torus

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The exponents of `K_μ` on the basis vectors `x₀, x₁, x₂` of the vector module of quantum
`sl₃`: the pairings of `μ` with their weights `(1, 0)`, `(-1, 1)`, `(0, -1)`. -/
def torusExp (μ : Fin 2 →₀ ℤ) : Fin 3 → ℤ :=
  ![μ 0, μ 1 - μ 0, -μ 1]

/-- The exponent of `K_i` on `x_j` is the `i`-th coordinate of the weight of `x_j`. -/
theorem torusExp_single (i : Fin 2) (j : Fin 3) :
    torusExp (Finsupp.single i 1) j = weightCoord j i := by
  fin_cases i <;> fin_cases j <;> simp [torusExp, weightCoord]

/-- The exponents of `K_{-μ}` are the opposites of those of `K_μ`. -/
theorem torusExp_neg (μ : Fin 2 →₀ ℤ) (j : Fin 3) : torusExp (-μ) j = -torusExp μ j := by
  fin_cases j <;> simp [torusExp]
  ring

/-- The matrix of `K_μ` in the vector representation of quantum `sl₃`:
`diag (v ^ μ₀, v ^ (μ₁ - μ₀), v ^ (-μ₁))`. -/
def torus (μ : Fin 2 →₀ ℤ) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal fun j => ((v ^ torusExp μ j : Rˣ) : R)

/-- The matrix of `K_0` is the identity. -/
theorem torus_zero : torus v 0 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [torus, torusExp]

/-- The matrix of `K_{μ + ν}` is the product of those of `K_μ` and `K_ν`. -/
theorem torus_add (μ ν : Fin 2 →₀ ℤ) : torus v (μ + ν) = torus v μ * torus v ν := by
  rw [torus, torus, torus, Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  rw [← Units.val_mul, ← zpow_add]
  congr 2
  fin_cases j <;> simp [torusExp] <;> ring

/-- The matrix of `K_{α_i}` is the matrix `Sl3Vector.K v i`. -/
theorem torus_single (i : Fin 2) : torus v (Finsupp.single i 1) = K v i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [torus, torusExp, K]

/-- Ring homomorphisms carry the matrix of `K_μ` at `v` to the matrix of `K_μ` at the image of
`v`. -/
theorem map_torus {S : Type*} [CommRing S] (f : R →+* S) (μ : Fin 2 →₀ ℤ) :
    (torus v μ).map f = torus (Units.map (f : R →* S) v) μ := by
  rw [torus, torus, Matrix.diagonal_map (map_zero f)]
  congr 1
  funext j
  rw [← map_zpow]
  rfl

end Torus

section Generic

variable {k : Type*} [Field k] (q : kˣ) (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0)

/-- The vector representation sends `K_μ` to the diagonal matrix `Sl3Vector.torus q μ`. -/
theorem rep_K_eq_torus (μ : Fin 2 →₀ ℤ) :
    rep q hq (Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA 2)) μ) = torus q μ := by
  have hμ : μ ∈ AddSubgroup.closure (Set.range fun i : Fin 2 => Finsupp.single i (1 : ℤ)) := by
    rw [addSubgroup_closure_range_single_one]
    trivial
  induction hμ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [rep_K, torus_single]
  | zero => rw [Uq.K_zero, map_one, torus_zero]
  | add x y _ _ hx hy => rw [← Uq.K_mul_K, map_mul, hx, hy, torus_add]
  | neg x _ hx =>
    have h1 : rep q hq (Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA 2)) (-x)) *
        torus q x = 1 := by
      rw [← hx, ← map_mul, Uq.K_neg_mul_K, map_one]
    have h2 : torus q x * torus q (-x) = 1 := by
      rw [← torus_add, add_neg_cancel, torus_zero]
    calc rep q hq (Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA 2)) (-x))
        = rep q hq (Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA 2)) (-x)) *
            (torus q x * torus q (-x)) := by rw [h2, mul_one]
      _ = torus q (-x) := by rw [← mul_assoc, h1, one_mul]

/-- The vector representation sends the binomial element `[K_i; c choose t]` to the diagonal
matrix of the Gaussian binomial coefficients `[⟨weight of x_j, α_i^∨⟩ + c choose t]`, when `q`
is not a root of unity. -/
theorem rep_kBinom (hv : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : Fin 2) (c : ℤ) (t : ℕ) :
    rep q hq (kBinom (q ^ (CartanDatum.typeA 2).d i)
        (Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA 2))
          ((RootDatum.rootLattice (CartanDatum.typeA 2)).root i))
        (Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA 2))
          (-(RootDatum.rootLattice (CartanDatum.typeA 2)).root i)) c t) =
      Matrix.diagonal fun j => qBinomialInt (q ^ (CartanDatum.typeA 2).d i) (weightCoord j i + c) t := by
  have hd : q ^ (CartanDatum.typeA 2).d i = q := pow_one q
  have hr : (RootDatum.rootLattice (CartanDatum.typeA 2)).root i = Finsupp.single i 1 := rfl
  rw [map_kBinom, rep_K_eq_torus, rep_K_eq_torus, hd, hr, torus, torus]
  simp only [torusExp_neg, torusExp_single]
  exact kBinom_diagonal hv (fun j => weightCoord j i) c t

end Generic

section Restricted

/-- The generic vector representation sends the divided power `E_i^(m)` to the matrix `nat3E`
over `ℤ[X, X⁻¹]`. -/
theorem genericRep_dividedPower_E (i : Fin 2) (m : ℕ) :
    genericRep (dividedPowerB (genericParameter ℚ ^ (CartanDatum.typeA 2).d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 2)) i)
        m) =
      (nat3E (laurentSubalgebra ℤ ℚ) i m).map
        (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [map_dividedPower, rep_E, dividedPower_E, map_nat3E]

/-- The generic vector representation sends the divided power `F_i^(m)` to the matrix `nat3F`
over `ℤ[X, X⁻¹]`. -/
theorem genericRep_dividedPower_F (i : Fin 2) (m : ℕ) :
    genericRep (dividedPowerB (genericParameter ℚ ^ (CartanDatum.typeA 2).d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 2)) i)
        m) =
      (nat3F (laurentSubalgebra ℤ ℚ) i m).map
        (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [map_dividedPower, rep_F, dividedPower_F, map_nat3F]

/-- The generic vector representation sends `K_μ` to a diagonal matrix over `ℤ[X, X⁻¹]`. -/
theorem genericRep_K (μ : Fin 2 →₀ ℤ) :
    genericRep (Uq.K (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice (CartanDatum.typeA 2)) μ) =
      (torus (laurentUnit ℤ ℚ) μ).map (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [rep_K_eq_torus, map_torus, map_laurentUnit]

/-- The generic vector representation sends the binomial element `[K_i; c choose t]` to a
diagonal matrix over `ℤ[X, X⁻¹]`. -/
theorem genericRep_kBinom (i : Fin 2) (c : ℤ) (t : ℕ) :
    genericRep (kBinom (genericParameter ℚ ^ (CartanDatum.typeA 2).d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 2))
          ((RootDatum.rootLattice (CartanDatum.typeA 2)).root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 2))
          (-(RootDatum.rootLattice (CartanDatum.typeA 2)).root i)) c t) =
      (Matrix.diagonal fun j => qBinomialInt (laurentUnit ℤ ℚ ^ (CartanDatum.typeA 2).d i)
        (weightCoord j i + c) t).map (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [rep_kBinom _ _ (fun n hn => genericParameter_pow_ne_one ℚ hn),
    Matrix.diagonal_map (map_zero _)]
  congr 1
  funext j
  rw [map_qBinomialInt, map_pow, map_laurentUnit]

variable (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The vector representation of the restricted quantum group of type `A₂` at a unit `ζ` of a
commutative ring `B`, in matrices of size three over `B`: the specialisation of the vector
representation of the generic quantum group. -/
noncomputable def restrictedRep :
    RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ →ₐ[B]
      Matrix (Fin 3) (Fin 3) B :=
  RestrictedUq.matrixRep _ genericRep
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericRep_K μ).symm⟩) B ζ

/-- The vector representation sends the divided power `E_i^(m)` to the matrix `nat3E`. -/
theorem restrictedRep_E (i : Fin 2) (m : ℕ) :
    restrictedRep B ζ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ i m) =
      nat3E B i m := by
  have h := RestrictedUq.matrixRep_one_tmul _ genericRep
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericRep_K μ).symm⟩) B ζ
    ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, m, rfl⟩))⟩ (nat3E (laurentSubalgebra ℤ ℚ) i m)
    (genericRep_dividedPower_E i m)
  rw [map_nat3E] at h
  exact h

/-- The vector representation sends the divided power `F_i^(m)` to the matrix `nat3F`. -/
theorem restrictedRep_F (i : Fin 2) (m : ℕ) :
    restrictedRep B ζ (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ i m) =
      nat3F B i m := by
  have h := RestrictedUq.matrixRep_one_tmul _ genericRep
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericRep_K μ).symm⟩) B ζ
    ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, m, rfl⟩))⟩ (nat3F (laurentSubalgebra ℤ ℚ) i m)
    (genericRep_dividedPower_F i m)
  rw [map_nat3F] at h
  exact h

/-- The vector representation sends `K_μ` to the diagonal matrix
`diag (ζ ^ μ₀, ζ ^ (μ₁ - μ₀), ζ ^ (-μ₁))`. -/
theorem restrictedRep_K (μ : Fin 2 →₀ ℤ) :
    restrictedRep B ζ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ μ) =
      torus ζ μ := by
  have h := RestrictedUq.matrixRep_one_tmul _ genericRep
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericRep_K μ).symm⟩) B ζ
    ⟨_, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩ (torus (laurentUnit ℤ ℚ) μ) (genericRep_K μ)
  rw [map_torus, map_specialization_laurentUnit B ζ] at h
  exact h

/-- The vector representation sends the binomial element `[K_i; c choose t]` to the diagonal
matrix of the Gaussian binomial coefficients `[⟨weight of x_j, α_i^∨⟩ + c choose t]` at
`ζ`. -/
theorem restrictedRep_kBinomial (i : Fin 2) (c : ℤ) (t : ℕ) :
    restrictedRep B ζ
        (RestrictedUq.kBinomial (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ i c t) =
      Matrix.diagonal fun j => qBinomialInt (ζ ^ (CartanDatum.typeA 2).d i) (weightCoord j i + c) t := by
  have h := RestrictedUq.matrixRep_one_tmul _ genericRep
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericRep_K μ).symm⟩) B ζ
    ⟨_, Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ)
      (RootDatum.rootLattice (CartanDatum.typeA 2)) ℤ i
      (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl ((CartanDatum.typeA 2).d_pos i).ne') c
      t⟩ _ (genericRep_kBinom i c t)
  rw [Matrix.diagonal_map (map_zero _)] at h
  refine h.trans ?_
  congr 1
  funext j
  rw [map_qBinomialInt, map_pow, map_specialization_laurentUnit B ζ]

end Restricted

section Module

variable (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The vector module of the restricted quantum group of type `A₂` at a unit `ζ` of a
commutative ring `B`: the action on the column vectors of length three. -/
noncomputable def restrictedAction :
    RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ →ₐ[B]
      Module.End B (Fin 3 → B) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B)).toAlgHom.comp
    (restrictedRep B ζ)

/-- The action of the vector module is the multiplication of columns by the matrices of the
vector representation. -/
theorem restrictedAction_apply
    (u : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ) :
    restrictedAction B ζ u = Matrix.toLin' (restrictedRep B ζ u) :=
  rfl

/-- The weight projection `nat3W` is the diagonal matrix that keeps the coordinates of the given
weight. -/
theorem nat3W_eq_diagonal (y : Fin 2 → ℤ) :
    nat3W B y = Matrix.diagonal fun j => if weightCoord j = y then 1 else 0 := by
  unfold nat3W
  split_ifs with h1 h2 h3
  · subst h1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [weightCoord, Matrix.single, Matrix.diagonal]
  · subst h2
    ext a b
    fin_cases a <;> fin_cases b <;> simp [weightCoord, Matrix.single, Matrix.diagonal]
  · subst h3
    ext a b
    fin_cases a <;> fin_cases b <;> simp [weightCoord, Matrix.single, Matrix.diagonal]
  · ext a b
    have hw : ∀ j, weightCoord j ≠ y := by
      intro j hj
      fin_cases j
      · exact h1 hj.symm
      · exact h2 hj.symm
      · exact h3 hj.symm
    simp [Matrix.diagonal, hw]

/-- A vector of the vector module has weight `x` exactly when its coordinates at the basis
vectors of the other weights vanish. -/
theorem mem_weightSpace_iff (x : Fin 2 → ℤ) (v : Fin 3 → B) :
    v ∈ RestrictedUq.weightSpace (restrictedAction B ζ) x ↔ ∀ j, weightCoord j ≠ x → v j = 0 := by
  constructor
  · intro hv j hj
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hj
    obtain ⟨hK, hb⟩ := hv i
    have hr : (RootDatum.rootLattice (CartanDatum.typeA 2)).root i = Finsupp.single i 1 := rfl
    refine eq_zero_of_zpow_mul_eq_of_qBinomialInt_mul_eq (ζ ^ (CartanDatum.typeA 2).d i) hi (v j)
      ?_ fun t => ?_
    · have h := congrFun hK j
      rw [restrictedAction_apply, restrictedRep_K, hr, Matrix.toLin'_apply, torus,
        Matrix.mulVec_diagonal, torusExp_single] at h
      rw [Pi.smul_apply, smul_eq_mul] at h
      rw [← h]
      congr 3
      exact pow_one ζ
    · have h := congrFun (hb t) j
      rw [restrictedAction_apply, restrictedRep_kBinomial, Matrix.toLin'_apply,
        Matrix.mulVec_diagonal, add_zero] at h
      exact h
  · intro hv i
    have hr : (RootDatum.rootLattice (CartanDatum.typeA 2)).root i = Finsupp.single i 1 := rfl
    refine ⟨?_, fun t => ?_⟩
    · funext j
      rw [restrictedAction_apply, restrictedRep_K, hr, Matrix.toLin'_apply, torus,
        Matrix.mulVec_diagonal, torusExp_single, Pi.smul_apply, smul_eq_mul]
      by_cases hj : weightCoord j = x
      · rw [← hj]
        congr 3
        exact (pow_one ζ).symm
      · rw [hv j hj, mul_zero, mul_zero]
    · funext j
      rw [restrictedAction_apply, restrictedRep_kBinomial, Matrix.toLin'_apply,
        Matrix.mulVec_diagonal, add_zero, Pi.smul_apply, smul_eq_mul]
      by_cases hj : weightCoord j = x
      · rw [← hj]
      · rw [hv j hj, mul_zero, mul_zero]

/-- The coordinate projection `nat3W` maps into the weight space. -/
theorem toLin'_nat3W_mem_weightSpace (y : Fin 2 → ℤ) (w : Fin 3 → B) :
    Matrix.toLin' (nat3W B y) w ∈ RestrictedUq.weightSpace (restrictedAction B ζ) y := by
  rw [mem_weightSpace_iff]
  intro j hj
  rw [Matrix.toLin'_apply, nat3W_eq_diagonal, Matrix.mulVec_diagonal, if_neg hj, zero_mul]

/-- The coordinate projection `nat3W` fixes the weight space. -/
theorem toLin'_nat3W_of_mem_weightSpace (y : Fin 2 → ℤ) (w : Fin 3 → B)
    (hw : w ∈ RestrictedUq.weightSpace (restrictedAction B ζ) y) :
    Matrix.toLin' (nat3W B y) w = w := by
  rw [mem_weightSpace_iff] at hw
  funext j
  rw [Matrix.toLin'_apply, nat3W_eq_diagonal, Matrix.mulVec_diagonal]
  split_ifs with hj
  · rw [one_mul]
  · rw [hw j hj, mul_zero]

/-- The coordinate projections `nat3W` of different weights are orthogonal. -/
theorem toLin'_nat3W_toLin'_nat3W_of_ne (y z : Fin 2 → ℤ) (h : z ≠ y) (w : Fin 3 → B) :
    Matrix.toLin' (nat3W B y) (Matrix.toLin' (nat3W B z) w) = 0 := by
  funext j
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, nat3W_eq_diagonal, nat3W_eq_diagonal,
    Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, Pi.zero_apply]
  split_ifs with h1 h2
  · exact absurd (h2.symm.trans h1) h
  · rw [zero_mul, mul_zero]
  · rw [zero_mul]
  · rw [zero_mul]

/-- The coordinate projections `nat3W` of the three weights add up to the identity. -/
theorem sum_toLin'_nat3W (w : Fin 3 → B) :
    ∑ z ∈ nat3Weights, Matrix.toLin' (nat3W B z) w = w := by
  have h : ∑ z ∈ nat3Weights, nat3W B z = 1 := by
    rw [nat3Weights, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      one_eq_single_three, add_assoc]
    simp [nat3W]
  rw [← LinearMap.sum_apply, ← map_sum, h, Matrix.toLin'_one, LinearMap.id_apply]

/-- Every weight space of the vector module is complementary to the span of the others. -/
theorem isCompl_weightSpace (y : Fin 2 → ℤ) :
    IsCompl (RestrictedUq.weightSpace (restrictedAction B ζ) y)
      (⨆ z : {z : Fin 2 → ℤ // z ≠ y}, RestrictedUq.weightSpace (restrictedAction B ζ) z) :=
  isCompl_iSup_of_projections
    (fun y => RestrictedUq.weightSpace (restrictedAction B ζ) y)
    (fun y => Matrix.toLin' (nat3W B y)) nat3Weights (toLin'_nat3W_mem_weightSpace B ζ)
    (toLin'_nat3W_of_mem_weightSpace B ζ) (toLin'_nat3W_toLin'_nat3W_of_ne B) (sum_toLin'_nat3W B)
    y

/-- `E_i` sends the basis vector `e_{i+1}` of the vector module of quantum `sl₃` to `e_i`, and
kills the other basis vectors. -/
theorem restrictedAction_E_one_single (i : Fin 2) (a : Fin 3) :
    restrictedAction B ζ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ i 1)
        (Pi.single a 1) =
      if a = i.succ then Pi.single i.castSucc 1 else 0 := by
  rw [restrictedAction_apply, restrictedRep_E, Matrix.toLin'_apply,
    show nat3E B i 1 = Matrix.single i.castSucc i.succ 1 from rfl, Matrix.single_mulVec_eq,
    Pi.single_apply, one_mul]
  by_cases h : a = i.succ
  · rw [if_pos h, if_pos h.symm, one_smul]
  · rw [if_neg h, if_neg (Ne.symm h), zero_smul]

/-- `F_i` sends the basis vector `e_i` of the vector module of quantum `sl₃` to `e_{i+1}`, and
kills the other basis vectors. -/
theorem restrictedAction_F_one_single (i : Fin 2) (a : Fin 3) :
    restrictedAction B ζ (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ i 1)
        (Pi.single a 1) =
      if a = i.castSucc then Pi.single i.succ 1 else 0 := by
  rw [restrictedAction_apply, restrictedRep_F, Matrix.toLin'_apply,
    show nat3F B i 1 = Matrix.single i.succ i.castSucc 1 from rfl, Matrix.single_mulVec_eq,
    Pi.single_apply, one_mul]
  by_cases h : a = i.castSucc
  · rw [if_pos h, if_pos h.symm, one_smul]
  · rw [if_neg h, if_neg (Ne.symm h), zero_smul]

/-- `K_μ` multiplies the basis vectors `e_0`, `e_1`, `e_2` of the vector module of quantum `sl₃`
by `ζ ^ μ₀`, `ζ ^ (μ₁ - μ₀)`, `ζ ^ (-μ₁)`. -/
theorem restrictedAction_K_single (μ : Fin 2 →₀ ℤ) (a : Fin 3) :
    restrictedAction B ζ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ μ)
        (Pi.single a 1) =
      ((ζ ^ torusExp μ a : Bˣ) : B) • Pi.single a 1 := by
  rw [restrictedAction_apply, restrictedRep_K, Matrix.toLin'_apply, torus,
    Matrix.diagonal_mulVec_single, mul_one]
  funext j
  rw [Pi.smul_apply, Pi.single_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- `K_{α_i}` multiplies the basis vector `e_a` of the vector module of quantum `sl₃` by
`ζ ^ ⟨ε_a, α_i^∨⟩`. -/
theorem restrictedAction_K_root_single (i : Fin 2) (a : Fin 3) :
    restrictedAction B ζ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ
        ((RootDatum.rootLattice (CartanDatum.typeA 2)).root i)) (Pi.single a 1) =
      ((ζ ^ weightCoord a i : Bˣ) : B) • Pi.single a 1 := by
  rw [show (RootDatum.rootLattice (CartanDatum.typeA 2)).root i = Finsupp.single i 1 from rfl,
    restrictedAction_K_single, torusExp_single]

/-- `K_{α_i}⁻¹` multiplies the basis vector `e_a` of the vector module of quantum `sl₃` by
`ζ ^ (-⟨ε_a, α_i^∨⟩)`. -/
theorem restrictedAction_K_neg_root_single (i : Fin 2) (a : Fin 3) :
    restrictedAction B ζ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ
        (-(RootDatum.rootLattice (CartanDatum.typeA 2)).root i)) (Pi.single a 1) =
      ((ζ ^ (-weightCoord a i) : Bˣ) : B) • Pi.single a 1 := by
  rw [show (RootDatum.rootLattice (CartanDatum.typeA 2)).root i = Finsupp.single i 1 from rfl,
    restrictedAction_K_single, torusExp_neg, torusExp_single]

/-- The basis vector `e_a` of the vector module of quantum `sl₃` has the weight
`Sl3Vector.weightCoord a`. -/
theorem single_mem_weightSpace (a : Fin 3) :
    (Pi.single a 1 : Fin 3 → B) ∈
      RestrictedUq.weightSpace (restrictedAction B ζ) (weightCoord a) := by
  rw [mem_weightSpace_iff]
  intro j hj
  rw [Pi.single_apply, if_neg]
  rintro rfl
  exact hj rfl

/-- The divided powers `E_i^(t)`, `t ≥ 2`, vanish on the vector module of quantum `sl₃`. -/
theorem restrictedAction_E_of_two_le (i : Fin 2) {t : ℕ} (ht : 2 ≤ t) :
    restrictedAction B ζ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ i t) = 0 := by
  rw [restrictedAction_apply, restrictedRep_E, nat3E_of_two_le B i ht, map_zero]

end Module

end Sl3Vector

end QuantumGroup
