/-
The quantum exterior powers as modules of the restricted quantum group.
-/
import Canon.Lemmas.QuantumGroup.DiagonalBinomial
import Canon.Lemmas.QuantumGroup.ExteriorBraiding
import Canon.Lemmas.QuantumGroup.ExteriorPowerPivot
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.RestrictedMatrixRep

/-!
# The quantum exterior powers at every parameter

The matrices of the generators on the quantum exterior powers of the natural module of `U_q(sl_n)`
have entries in `ℤ[X, X⁻¹]`, so the exterior powers specialise to every unit `ζ` of a field.

* `QuantumGroup.exteriorPower.restrictedRep n k ζ`: the specialised representation.
* `QuantumGroup.exteriorPower.isRestricted_restrictedRep`: the values at the generators.
-/

noncomputable section

namespace QuantumGroup.exteriorPower

open Matrix Module

variable {n : ℕ} (k : ℕ)

/-- The divided powers of the matrix that replaces the letter `y` by the letter `x`. -/
def movePower (R : Type*) [CommRing R] (x y : Fin n) : ℕ → Matrix (Subsets n k) (Subsets n k) R
  | 0 => 1
  | 1 => Matrix.of fun T S => if (y ∈ S.1 ∧ x ∉ S.1) ∧ T.1 = insert x (S.1.erase y) then 1 else 0
  | _ + 2 => 0

/-- Ring homomorphisms carry the divided powers of a replacement to the same matrices. -/
theorem map_movePower {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : Fin n) (m : ℕ) :
    (movePower k R x y m).map f = movePower k S x y m :=
  match m with
  | 0 => Matrix.map_one f (map_zero f) (map_one f)
  | 1 => by
    ext T S
    simp [movePower, apply_ite f]
  | _ + 2 => Matrix.map_zero f (map_zero f)

/-- The matrix of a replacement. -/
theorem toMatrix_move {K : Type*} [Field K] (x y : Fin n) :
    LinearMap.toMatrixAlgEquiv Finsupp.basisSingleOne (move (K := K) k x y) =
      movePower k K x y 1 := by
  ext T S
  rw [LinearMap.toMatrixAlgEquiv_apply]
  simp only [Finsupp.coe_basisSingleOne, move_single, one_smul, movePower, Matrix.of_apply]
  by_cases h : y ∈ S.1 ∧ x ∉ S.1
  · obtain ⟨U, hU, e⟩ := moved_of (K := K) k h
    rw [e]
    simp [Finsupp.single_apply, h, ← hU, Subtype.ext_iff, eq_comm]
  · simp [moved_of_not (K := K) k h, h]

/-- The divided powers of the matrix of a replacement. -/
theorem dividedPower_move {K : Type*} [Field K] (v : Kˣ) (x y : Fin n) (m : ℕ) :
    dividedPowerB v (movePower k K x y 1) m = movePower k K x y m :=
  match m with
  | 0 => dividedPower_zero v _
  | 1 => dividedPower_one v _
  | _ + 2 => by
    rw [← toMatrix_move, dividedPowerB, pow_add, pow_two, ← map_mul, move_mul_self, map_zero,
      mul_zero, smul_zero]
    rfl

/-- The diagonal matrix of the powers of `v` with which `K_μ` acts. -/
def torusMatrix {R : Type*} [CommRing R] (v : Rˣ) (μ : Fin (n - 1) →₀ ℤ) :
    Matrix (Subsets n k) (Subsets n k) R :=
  Matrix.diagonal fun S => ((v ^ μ.sum fun i m => m * torusExponent i S.1 : Rˣ) : R)

/-- Ring homomorphisms carry `torusMatrix` at `v` to the one at the image of `v`. -/
theorem map_torusMatrix {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v : Rˣ)
    (μ : Fin (n - 1) →₀ ℤ) :
    (torusMatrix k v μ).map f = torusMatrix k (Units.map (f : R →* S) v) μ := by
  rw [torusMatrix, torusMatrix, Matrix.diagonal_map (map_zero f)]
  congr 1
  funext j
  rw [← map_zpow]
  rfl

variable (n)

/-- The quantum exterior power of the generic quantum group, as a matrix representation. -/
def genericRep :
    Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (glCartan n)) →ₐ[RatFunc ℚ]
      Matrix (Subsets n k) (Subsets n k) (RatFunc ℚ) :=
  (LinearMap.toMatrixAlgEquiv Finsupp.basisSingleOne : _ ≃ₐ[RatFunc ℚ] _).toAlgHom.comp
    (rep n k (genericParameter ℚ) fun _ hm => genericParameter_pow_ne_one ℚ hm)

variable {n}

/-- The generic representation on the divided powers of `E i`. -/
theorem genericRep_dividedPower_E (i : Fin (n - 1)) (m : ℕ) :
    genericRep n k (dividedPowerB (genericParameter ℚ ^ (glCartan n).d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (glCartan n)) i) m) =
      (movePower k (laurentSubalgebra ℤ ℚ) (lower i) (upper i) m).map
        (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  have e : rep n k (genericParameter ℚ) (fun _ hm => genericParameter_pow_ne_one ℚ hm)
      (Uq.E (RatFunc ℚ) (genericParameter ℚ) _ i) = move k (lower i) (upper i) := by
    rw [rep]
    apply Uq.liftRootLattice_E
  rw [map_dividedPower, map_movePower, ← dividedPower_move, ← toMatrix_move, ← e]
  rfl

/-- The generic representation on the divided powers of `F i`. -/
theorem genericRep_dividedPower_F (i : Fin (n - 1)) (m : ℕ) :
    genericRep n k (dividedPowerB (genericParameter ℚ ^ (glCartan n).d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (glCartan n)) i) m) =
      (movePower k (laurentSubalgebra ℤ ℚ) (upper i) (lower i) m).map
        (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  have e : rep n k (genericParameter ℚ) (fun _ hm => genericParameter_pow_ne_one ℚ hm)
      (Uq.F (RatFunc ℚ) (genericParameter ℚ) _ i) = move k (upper i) (lower i) := by
    rw [rep]
    apply Uq.liftRootLattice_F
  rw [map_dividedPower, map_movePower, ← dividedPower_move, ← toMatrix_move, ← e]
  rfl

/-- The generic representation on `K μ`. -/
theorem genericRep_K (μ : Fin (n - 1) →₀ ℤ) :
    genericRep n k (Uq.K (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice (glCartan n)) μ) =
      (torusMatrix k (laurentUnit ℤ ℚ) μ).map (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  have : Fact (∀ m : ℕ, m ≠ 0 → genericParameter ℚ ^ m ≠ 1) :=
    ⟨fun _ hm => genericParameter_pow_ne_one ℚ hm⟩
  rw [map_torusMatrix, map_laurentUnit]
  ext T S
  refine (LinearMap.toMatrixAlgEquiv_apply _ _ _ _).trans ?_
  refine (congrArg (fun z : Subsets n k →₀ RatFunc ℚ => z T)
    (rep_K_single_apply k (genericParameter ℚ) μ S)).trans ?_
  rw [torusMatrix, Matrix.diagonal_apply, Finsupp.single_apply]
  rcases eq_or_ne T S with rfl | h
  · rw [if_pos rfl]
  · rw [if_neg h, if_neg h.symm]

/-- The generic representation on the binomial elements. -/
theorem genericRep_kBinom (i : Fin (n - 1)) (c : ℤ) (t : ℕ) :
    genericRep n k (kBinom (genericParameter ℚ ^ (glCartan n).d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (glCartan n))
          ((RootDatum.rootLattice (glCartan n)).root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (glCartan n))
          (-(RootDatum.rootLattice (glCartan n)).root i)) c t) =
      (Matrix.diagonal fun S : Subsets n k => qBinomialInt (laurentUnit ℤ ℚ ^ (glCartan n).d i)
        (torusExponent i S.1 + c) t).map (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  have hd : genericParameter ℚ ^ (glCartan n).d i = genericParameter ℚ := pow_one _
  have hr : (RootDatum.rootLattice (glCartan n)).root i = Finsupp.single i 1 := rfl
  have hs (S : Subsets n k) (m : ℤ) : (Finsupp.single i m).sum
      (fun i m => m * torusExponent i S.1) = m * torusExponent i S.1 :=
    Finsupp.sum_single_index (zero_mul _)
  rw [map_kBinom, genericRep_K, genericRep_K, map_torusMatrix, map_torusMatrix, map_laurentUnit, hd,
    hr, torusMatrix, torusMatrix, Matrix.diagonal_map (map_zero _)]
  simp only [← Finsupp.single_neg, hs, one_mul, neg_one_mul]
  rw [Sl3Vector.kBinom_diagonal (fun m hm => genericParameter_pow_ne_one ℚ hm)]
  congr 1
  funext a
  rw [map_qBinomialInt, map_pow, map_laurentUnit]
  exact congrArg (qBinomialInt · _ _) hd.symm

section Restricted

variable (n) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The quantum exterior power at a unit `ζ` of a commutative ring, as a matrix representation of
the restricted quantum group. -/
def restrictedMatrixRep : RestrictedUq (RootDatum.rootLattice (glCartan n)) B ζ →ₐ[B]
    Matrix (Subsets n k) (Subsets n k) B :=
  RestrictedUq.matrixRep _ (genericRep n k)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_E k i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_F k i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericRep_K k μ).symm⟩) B ζ

variable {n}

/-- The value of the representation on the divided power `E_i^(m)`. -/
theorem restrictedMatrixRep_E (i : Fin (n - 1)) (m : ℕ) :
    restrictedMatrixRep n k B ζ (RestrictedUq.E (RootDatum.rootLattice (glCartan n)) B ζ i m) =
      movePower k B (lower i) (upper i) m := by
  have h := RestrictedUq.matrixRep_one_tmul _ (genericRep n k)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_E k i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_F k i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericRep_K k μ).symm⟩) B ζ
    ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, m, rfl⟩))⟩ _ (genericRep_dividedPower_E k i m)
  rw [map_movePower] at h
  exact h

/-- The value of the representation on the divided power `F_i^(m)`. -/
theorem restrictedMatrixRep_F (i : Fin (n - 1)) (m : ℕ) :
    restrictedMatrixRep n k B ζ (RestrictedUq.F (RootDatum.rootLattice (glCartan n)) B ζ i m) =
      movePower k B (upper i) (lower i) m := by
  have h := RestrictedUq.matrixRep_one_tmul _ (genericRep n k)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_E k i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_F k i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericRep_K k μ).symm⟩) B ζ
    ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, m, rfl⟩))⟩ _ (genericRep_dividedPower_F k i m)
  rw [map_movePower] at h
  exact h

/-- The value of the representation on `K μ`. -/
theorem restrictedMatrixRep_K (μ : Fin (n - 1) →₀ ℤ) :
    restrictedMatrixRep n k B ζ (RestrictedUq.K (RootDatum.rootLattice (glCartan n)) B ζ μ) =
      torusMatrix k ζ μ := by
  have h := RestrictedUq.matrixRep_one_tmul _ (genericRep n k)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_E k i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_F k i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericRep_K k μ).symm⟩) B ζ
    ⟨_, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩ _ (genericRep_K k μ)
  rw [map_torusMatrix, map_specialization_laurentUnit B ζ] at h
  exact h

/-- The value of the representation on the binomial elements. -/
theorem restrictedMatrixRep_kBinomial (i : Fin (n - 1)) (c : ℤ) (t : ℕ) :
    restrictedMatrixRep n k B ζ
        (RestrictedUq.kBinomial (RootDatum.rootLattice (glCartan n)) B ζ i c t) =
      Matrix.diagonal fun S : Subsets n k => qBinomialInt (ζ ^ (glCartan n).d i)
        (torusExponent i S.1 + c) t := by
  have h := RestrictedUq.matrixRep_one_tmul _ (genericRep n k)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_E k i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericRep_dividedPower_F k i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericRep_K k μ).symm⟩) B ζ
    ⟨_, Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ)
      (RootDatum.rootLattice (glCartan n)) ℤ i
      (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl ((glCartan n).d_pos i).ne') c
      t⟩ _ (genericRep_kBinom k i c t)
  rw [Matrix.diagonal_map (map_zero _)] at h
  refine h.trans ?_
  congr 1
  funext a
  rw [map_qBinomialInt, map_pow, map_specialization_laurentUnit B ζ]

end Restricted

variable (n) {K : Type} [Field K] (ζ : Kˣ)

/-- **The quantum exterior power at a unit `ζ`**, as a representation of the restricted quantum
group. -/
def restrictedRep : RestrictedUq (RootDatum.rootLattice (glCartan n)) K ζ →ₐ[K]
    Module.End K (Subsets n k →₀ K) :=
  (LinearMap.toMatrixAlgEquiv Finsupp.basisSingleOne).symm.toAlgHom.comp
    (restrictedMatrixRep n k K ζ)

variable {n}

/-- A diagonal matrix on a basis vector. -/
theorem toMatrixAlgEquiv_symm_diagonal (d : Subsets n k → K) (S : Subsets n k) :
    (LinearMap.toMatrixAlgEquiv Finsupp.basisSingleOne).symm (Matrix.diagonal d)
      (Finsupp.single S 1) = d S • Finsupp.single S (1 : K) := by
  refine (Matrix.toLinAlgEquiv_self Finsupp.basisSingleOne (Matrix.diagonal d) S).trans ?_
  rw [Finset.sum_eq_single S (fun T _ h => by rw [Matrix.diagonal_apply_ne _ h, zero_smul])
    fun h => absurd (Finset.mem_univ S) h, Matrix.diagonal_apply_eq]
  rfl

/-- The values of the quantum exterior power at the generators. -/
theorem isRestricted_restrictedRep : IsRestricted k (restrictedRep n k ζ) where
  E_one i := by
    refine ((LinearMap.toMatrixAlgEquiv Finsupp.basisSingleOne).symm_apply_eq).2 ?_
    rw [toMatrix_move]
    exact restrictedMatrixRep_E k K ζ i 1
  F_one i := by
    refine ((LinearMap.toMatrixAlgEquiv Finsupp.basisSingleOne).symm_apply_eq).2 ?_
    rw [toMatrix_move]
    exact restrictedMatrixRep_F k K ζ i 1
  single_mem_weightSpace S i := by
    refine ⟨?_, fun t => ?_⟩
    · refine (congrArg (fun M => (LinearMap.toMatrixAlgEquiv Finsupp.basisSingleOne).symm M
        (Finsupp.single S (1 : K))) (restrictedMatrixRep_K k K ζ _)).trans ?_
      refine (toMatrixAlgEquiv_symm_diagonal k _ S).trans ?_
      rw [show (RootDatum.rootLattice (glCartan n)).root i = Finsupp.single i 1 from rfl,
        Finsupp.sum_single_index (zero_mul _), one_mul, show (glCartan n).d i = 1 from rfl, pow_one]
    · refine (congrArg (fun M => (LinearMap.toMatrixAlgEquiv Finsupp.basisSingleOne).symm M
        (Finsupp.single S (1 : K))) (restrictedMatrixRep_kBinomial k K ζ i 0 t)).trans ?_
      refine (toMatrixAlgEquiv_symm_diagonal k _ S).trans ?_
      rw [add_zero]

end QuantumGroup.exteriorPower
