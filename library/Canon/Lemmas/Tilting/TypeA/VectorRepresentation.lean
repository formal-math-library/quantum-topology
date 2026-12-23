/-
The vector representation of the restricted quantum group of type A.
-/
import Canon.Lemmas.QuantumGroup.DiagonalBinomial
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.RestrictedMatrixRep
import Canon.Lemmas.QuantumGroup.TypeAVector.Basic
import Canon.Lemmas.RootSystem.TypeASchur

/-!
# The vector representation of the restricted quantum group of type `A_n`

The defining representation of the generic quantum group of the root lattice of type `A_n`
sends the divided powers, the `K_μ` and the binomial elements to matrices over `ℤ[X, X⁻¹]`, so
it specialises to every unit `ζ` of every commutative ring.

* `QuantumGroup.TypeAVector.restrictedRep B ζ`: the specialised matrix representation.
* `QuantumGroup.TypeAVector.restrictedAction B ζ`: the action on column vectors, with the
  values `restrictedAction_E_single`, `restrictedAction_F_single`,
  `restrictedAction_E_eq_zero`, and `single_mem_weightSpace`: the vector `e_a` has the weight
  `ε_a`.
-/

noncomputable section

namespace QuantumGroup

namespace TypeAVector

open Matrix CartanDatum

variable (n : ℕ)

/-- The exponents of `K μ` on the basis of the vector representation, for `μ` in the root
lattice: `K_i` acts on `e_a` with the exponent `(ε_a, α_i)`. -/
def rootExp (a : Fin (n + 1)) : (Fin n →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun i => zmultiplesHom ℤ (typeAWeight n (Pi.single a 1) i)

/-- The exponent at a simple root is the coordinate of the weight `ε_a`. -/
theorem rootExp_single (a : Fin (n + 1)) (i : Fin n) :
    rootExp n a (Finsupp.single i 1) = typeAWeight n (Pi.single a 1) i := by
  simp [rootExp]

/-- `rootExp` gives the weights of the vector representation on the root lattice. -/
theorem isWeightExp_rootExp :
    IsWeightExp (RootDatum.rootLattice (CartanDatum.typeA n)) 1 (rootExp n) := by
  refine ⟨fun i μ => ?_, fun a i => ?_⟩
  · rw [one_mul]
    refine DFunLike.congr_fun (f := rootExp n i.castSucc - rootExp n i.succ)
      (g := (RootDatum.rootLattice (CartanDatum.typeA n)).pairing i) ?_ μ
    refine Finsupp.addHom_ext fun j x => ?_
    rw [LatticeDatum.rootLattice_pairing, CartanDatum.weight_single]
    simp [rootExp, CartanDatum.simpleRoot, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A,
      Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega
  · rw [one_mul]
    refine (rootExp_single n a i).trans ?_
    simp [Pi.single_apply, eq_comm]

/-- The vector representation of the generic quantum group of the root lattice. -/
def genericRep : Uq (RatFunc ℚ) (genericParameter ℚ)
    (RootDatum.rootLattice (CartanDatum.typeA n)) →ₐ[RatFunc ℚ]
      Matrix (Fin (n + 1)) (Fin (n + 1)) (RatFunc ℚ) :=
  rep (genericParameter ℚ) (genericParameter ℚ) (zpow_one _).symm
    Sl3Vector.genericParameter_sub_inv_ne_zero (isWeightExp_rootExp n)

variable {n}

/-- The divided powers of a matrix unit off the diagonal. -/
def unitPower (R : Type*) [CommRing R] (a b : Fin (n + 1)) :
    ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) R
  | 0 => 1
  | 1 => Matrix.single a b 1
  | _ + 2 => 0

/-- Ring homomorphisms carry the divided powers of a matrix unit to the same matrices. -/
theorem map_unitPower {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b : Fin (n + 1))
    (m : ℕ) : (unitPower R a b m).map f = unitPower S a b m :=
  match m with
  | 0 => Matrix.map_one f (map_zero f) (map_one f)
  | 1 => by
    show (Matrix.single a b (1 : R)).map f = Matrix.single a b 1
    rw [Matrix.map_single, map_one]
  | _ + 2 => Matrix.map_zero f (map_zero f)

/-- The divided powers of a matrix unit off the diagonal are `unitPower`. -/
theorem dividedPower_single {R : Type*} [CommRing R] (v : Rˣ) {a b : Fin (n + 1)} (h : b ≠ a)
    (m : ℕ) : dividedPowerB v (Matrix.single a b (1 : R)) m = unitPower R a b m :=
  match m with
  | 0 => dividedPower_zero v _
  | 1 => dividedPower_one v _
  | _ + 2 => by
    rw [dividedPowerB, pow_add, pow_two, Matrix.single_mul_single_of_ne _ _ _ _ h, mul_zero,
      smul_zero]
    rfl

/-- The diagonal matrix of the powers of `v` with exponents `rootExp`. -/
def rootTorus {R : Type*} [CommRing R] (v : Rˣ) (μ : Fin n →₀ ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.diagonal fun a => ((v ^ rootExp n a μ : Rˣ) : R)

/-- Ring homomorphisms carry `rootTorus` at `v` to the one at the image of `v`. -/
theorem map_rootTorus {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v : Rˣ)
    (μ : Fin n →₀ ℤ) : (rootTorus v μ).map f = rootTorus (Units.map (f : R →* S) v) μ := by
  rw [rootTorus, rootTorus, Matrix.diagonal_map (map_zero f)]
  congr 1
  funext j
  rw [← map_zpow]
  rfl

/-- The generic representation on `K μ`. -/
theorem genericRep_K (μ : Fin n →₀ ℤ) :
    genericRep n (Uq.K (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice (CartanDatum.typeA n)) μ) =
      (rootTorus (laurentUnit ℤ ℚ) μ).map (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [map_rootTorus, map_laurentUnit]
  rw [genericRep, rep, Uq.lift_K]
  rfl

/-- The generic representation on the divided powers of `E i`. -/
theorem genericRep_dividedPower_E (i : Fin n) (m : ℕ) :
    genericRep n (dividedPowerB (genericParameter ℚ ^ (CartanDatum.typeA n).d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA n)) i)
        m) =
      (unitPower (laurentSubalgebra ℤ ℚ) i.castSucc i.succ m).map
        (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [map_dividedPower, map_unitPower, ← dividedPower_single _ Fin.castSucc_lt_succ.ne']
  congr 1
  rw [genericRep, rep, Uq.lift_E]
  rfl

/-- The generic representation on the divided powers of `F i`. -/
theorem genericRep_dividedPower_F (i : Fin n) (m : ℕ) :
    genericRep n (dividedPowerB (genericParameter ℚ ^ (CartanDatum.typeA n).d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA n)) i)
        m) =
      (unitPower (laurentSubalgebra ℤ ℚ) i.succ i.castSucc m).map
        (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [map_dividedPower, map_unitPower, ← dividedPower_single _ Fin.castSucc_lt_succ.ne]
  congr 1
  rw [genericRep, rep, Uq.lift_F]
  rfl

/-- The generic representation on the binomial elements. -/
theorem genericRep_kBinom (i : Fin n) (c : ℤ) (t : ℕ) :
    genericRep n (kBinom (genericParameter ℚ ^ (CartanDatum.typeA n).d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA n))
          ((RootDatum.rootLattice (CartanDatum.typeA n)).root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA n))
          (-(RootDatum.rootLattice (CartanDatum.typeA n)).root i)) c t) =
      (Matrix.diagonal fun a => qBinomialInt (laurentUnit ℤ ℚ ^ (CartanDatum.typeA n).d i)
        (typeAWeight n (Pi.single a 1) i + c) t).map
          (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  have hd : genericParameter ℚ ^ (CartanDatum.typeA n).d i = genericParameter ℚ := pow_one _
  have hr : (RootDatum.rootLattice (CartanDatum.typeA n)).root i = Finsupp.single i 1 := rfl
  rw [map_kBinom, genericRep_K, genericRep_K, map_rootTorus, map_rootTorus, map_laurentUnit, hd,
    hr, rootTorus, rootTorus, Matrix.diagonal_map (map_zero _)]
  simp only [map_neg, rootExp_single]
  rw [Sl3Vector.kBinom_diagonal (fun m hm => genericParameter_pow_ne_one ℚ hm)]
  congr 1
  funext a
  rw [map_qBinomialInt, map_pow, map_laurentUnit]
  exact congrArg (qBinomialInt · _ _) hd.symm

variable (n) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The vector representation of the restricted quantum group of type `A_n` at `ζ`. -/
def restrictedRep : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) B ζ →ₐ[B]
    Matrix (Fin (n + 1)) (Fin (n + 1)) B :=
  RestrictedUq.matrixRep _ (genericRep n)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericRep_K μ).symm⟩) B ζ

/-- The action on column vectors of the vector representation. -/
def restrictedAction : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) B ζ →ₐ[B]
    Module.End B (Fin (n + 1) → B) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin (n + 1)) (Fin (n + 1)) B ≃ₐ[B]
      Module.End B (Fin (n + 1) → B)).toAlgHom.comp (restrictedRep n B ζ)

variable {n}

/-- The value of the representation on the divided power `E_i^(m)`. -/
theorem restrictedRep_E (i : Fin n) (m : ℕ) :
    restrictedRep n B ζ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA n)) B ζ i m) =
      unitPower B i.castSucc i.succ m := by
  have h := RestrictedUq.matrixRep_one_tmul _ (genericRep n)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericRep_K μ).symm⟩) B ζ
    ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, m, rfl⟩))⟩ _ (genericRep_dividedPower_E i m)
  rw [map_unitPower] at h
  exact h

/-- The value of the representation on the divided power `F_i^(m)`. -/
theorem restrictedRep_F (i : Fin n) (m : ℕ) :
    restrictedRep n B ζ (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA n)) B ζ i m) =
      unitPower B i.succ i.castSucc m := by
  have h := RestrictedUq.matrixRep_one_tmul _ (genericRep n)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericRep_K μ).symm⟩) B ζ
    ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, m, rfl⟩))⟩ _ (genericRep_dividedPower_F i m)
  rw [map_unitPower] at h
  exact h

/-- The value of the representation on `K μ`. -/
theorem restrictedRep_K (μ : Fin n →₀ ℤ) :
    restrictedRep n B ζ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA n)) B ζ μ) =
      rootTorus ζ μ := by
  have h := RestrictedUq.matrixRep_one_tmul _ (genericRep n)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericRep_K μ).symm⟩) B ζ
    ⟨_, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩ _ (genericRep_K μ)
  rw [map_rootTorus, map_specialization_laurentUnit B ζ] at h
  exact h

/-- The value of the representation on the binomial elements. -/
theorem restrictedRep_kBinomial (i : Fin n) (c : ℤ) (t : ℕ) :
    restrictedRep n B ζ
        (RestrictedUq.kBinomial (RootDatum.rootLattice (CartanDatum.typeA n)) B ζ i c t) =
      Matrix.diagonal fun a => qBinomialInt (ζ ^ (CartanDatum.typeA n).d i)
        (typeAWeight n (Pi.single a 1) i + c) t := by
  have h := RestrictedUq.matrixRep_one_tmul _ (genericRep n)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericRep_K μ).symm⟩) B ζ
    ⟨_, Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ)
      (RootDatum.rootLattice (CartanDatum.typeA n)) ℤ i
      (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl ((CartanDatum.typeA n).d_pos i).ne') c
      t⟩ _ (genericRep_kBinom i c t)
  rw [Matrix.diagonal_map (map_zero _)] at h
  refine h.trans ?_
  congr 1
  funext a
  rw [map_qBinomialInt, map_pow, map_specialization_laurentUnit B ζ]

/-- `E i` sends `e_(i+1)` to `e_i` and kills the other basis vectors. -/
theorem restrictedAction_E_single (i : Fin n) (a : Fin (n + 1)) :
    restrictedAction n B ζ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA n)) B ζ i 1)
        (Pi.single a 1) = if a = i.succ then Pi.single i.castSucc 1 else 0 := by
  change Matrix.toLinAlgEquiv' (restrictedRep n B ζ _) (Pi.single a 1) = _
  rw [restrictedRep_E, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one]
  funext b
  simp [unitPower, Matrix.single_apply, Pi.single_apply, ite_apply]
  split_ifs <;> simp_all

/-- `F i` sends `e_i` to `e_(i+1)` and kills the other basis vectors. -/
theorem restrictedAction_F_single (i : Fin n) (a : Fin (n + 1)) :
    restrictedAction n B ζ (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA n)) B ζ i 1)
        (Pi.single a 1) = if a = i.castSucc then Pi.single i.succ 1 else 0 := by
  change Matrix.toLinAlgEquiv' (restrictedRep n B ζ _) (Pi.single a 1) = _
  rw [restrictedRep_F, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one]
  funext b
  simp [unitPower, Matrix.single_apply, Pi.single_apply, ite_apply]
  split_ifs <;> simp_all

/-- The divided powers `E_i^(m)`, `m ≥ 2`, act as zero. -/
theorem restrictedAction_E_eq_zero (i : Fin n) (m : ℕ) :
    restrictedAction n B ζ
      (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA n)) B ζ i (m + 2)) = 0 := by
  change Matrix.toLinAlgEquiv' (restrictedRep n B ζ _) = _
  rw [restrictedRep_E, show unitPower B i.castSucc i.succ (m + 2) = 0 from rfl, map_zero]

/-- The basis vector `e_a` has the weight `ε_a`. -/
theorem single_mem_weightSpace (a : Fin (n + 1)) :
    Pi.single a 1 ∈ RestrictedUq.weightSpace (restrictedAction n B ζ)
      (typeAWeight n (Pi.single a 1)) := by
  intro i
  refine ⟨?_, fun t => ?_⟩
  · change Matrix.toLinAlgEquiv' (restrictedRep n B ζ _) (Pi.single a 1) = _
    rw [restrictedRep_K, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one]
    funext b
    rcases eq_or_ne b a with rfl | hb
    · simp only [rootTorus, Matrix.col_apply, Matrix.diagonal_apply_eq, Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one]
      rw [show (RootDatum.rootLattice (CartanDatum.typeA n)).root i = Finsupp.single i 1 from rfl,
        rootExp_single, show (CartanDatum.typeA n).d i = 1 from rfl, pow_one]
    · simp [rootTorus, Matrix.col_apply, hb]
  · change Matrix.toLinAlgEquiv' (restrictedRep n B ζ _) (Pi.single a 1) = _
    rw [restrictedRep_kBinomial, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one]
    funext b
    rcases eq_or_ne b a with rfl | hb
    · simp [Matrix.col_apply]
    · simp [Matrix.col_apply, hb]

end TypeAVector

end QuantumGroup
