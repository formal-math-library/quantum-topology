/-
The vector representation of the restricted quantum group of type C.
-/
import Canon.Lemmas.FurtherTheory.ClassicalRMatrix.Weights
import Canon.Lemmas.Hopf.FRT.ClassicalVectorRepBCD
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.Sl3VectorRestricted

/-!
# The vector representation of the restricted quantum group of type `C_n`

The vector representation of the generic quantum group of type `C_n` sends the divided powers, the
`K_μ` and the binomial elements to matrices over `ℤ[X, X⁻¹]`, so it specialises to every unit `ζ`
of every commutative ring.

* `QuantumGroup.TypeCVector.exists_restrictedRep`: the specialised matrix representation.
-/

noncomputable section

namespace QuantumGroup

namespace TypeCVector

open Matrix CartanDatum ClassicalSeries FurtherTheory.ClassicalRMatrix

section Square

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The divided powers of a matrix of square zero. -/
def squareZeroPower {R : Type*} [CommRing R] (M : Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => 1
  | 1 => M
  | _ + 2 => 0

omit [Fintype ι] in
/-- Ring homomorphisms respect `squareZeroPower`. -/
theorem map_squareZeroPower {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix ι ι R) (m : ℕ) : (squareZeroPower M m).map f = squareZeroPower (M.map f) m :=
  match m with
  | 0 => Matrix.map_one f (map_zero f) (map_one f)
  | 1 => rfl
  | _ + 2 => Matrix.map_zero f (map_zero f)

/-- The divided powers of a matrix of square zero. -/
theorem dividedPowerB_eq_squareZeroPower {R : Type*} [CommRing R] (v : Rˣ) {M : Matrix ι ι R}
    (h : M * M = 0) (m : ℕ) : dividedPowerB v M m = squareZeroPower M m :=
  match m with
  | 0 => dividedPower_zero v _
  | 1 => dividedPower_one v _
  | _ + 2 => by
    rw [dividedPowerB, pow_add, pow_two, h, mul_zero, smul_zero]
    rfl

end Square

variable {n : ℕ}

/-- The integral matrix of `E i`. -/
def raise (i : Fin (C.rank n)) : Matrix (Fin (C.dim n)) (Fin (C.dim n)) ℤ :=
  Matrix.of fun x y => (if (x : ℕ) = i + 1 ∧ (y : ℕ) = i then 1 else 0) -
    if (i : ℕ) + 1 < n ∧ (x : ℕ) + i + 1 = 2 * n ∧ (y : ℕ) + i + 2 = 2 * n then 1 else 0

/-- The matrix of `E i` has integral entries. -/
theorem vectorE_eq {k : Type*} [Field k] (t : kˣ) (i : Fin (C.rank n)) :
    C.vectorE n t i = (raise i).map (Int.castRingHom k) := by
  have hi : (i : ℕ) < n := i.isLt
  have hN : C.dim n = 2 * n := rfl
  ext x y
  have hx : (x : ℕ) < 2 * n := x.isLt
  have hy : (y : ℕ) < 2 * n := y.isLt
  by_cases h : (i : ℕ) + 1 < n
  · have h1 : ((x : ℕ) = C.dim n - 1 - i ∧ (y : ℕ) = C.dim n - 2 - i) ↔
        ((x : ℕ) + i + 1 = 2 * n ∧ (y : ℕ) + i + 2 = 2 * n) := by omega
    have hE : C.vectorE n t i =
        unitAt _ (i + 1) i - unitAt _ (C.dim n - 1 - i) (C.dim n - 2 - i) := by
      simp [vectorE, h]
    rw [hE]
    simp only [raise, Matrix.map_apply, Matrix.of_apply, unitAt, Matrix.sub_apply, h1, h, true_and]
    split_ifs <;> simp
  · have h1 : ((x : ℕ) = n ∧ (y : ℕ) = n - 1) ↔ ((x : ℕ) = i + 1 ∧ (y : ℕ) = i) := by omega
    have hE : C.vectorE n t i = unitAt _ n (n - 1) := by simp [vectorE, h]
    rw [hE]
    simp only [raise, Matrix.map_apply, Matrix.of_apply, unitAt, h1, h, false_and, if_false,
      sub_zero]
    split_ifs <;> simp

/-- The matrix of `F i` has integral entries. -/
theorem vectorF_eq {k : Type*} [Field k] (t : kˣ) (i : Fin (C.rank n)) :
    C.vectorF n t i = (raise i)ᵀ.map (Int.castRingHom k) := by
  rw [vectorF, if_neg (by simp), vectorE_eq]
  rfl

/-- The matrix of `E i` has square zero. -/
theorem raise_mul_raise (i : Fin (C.rank n)) : raise i * raise i = 0 := by
  ext x y
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  simp only [raise, Matrix.of_apply]
  split_ifs <;> omega

/-- Integral matrices over the Laurent polynomials. -/
theorem map_map_intCast (M : Matrix (Fin (C.dim n)) (Fin (C.dim n)) ℤ) {R S : Type*} [CommRing R]
    [CommRing S] (f : R →+* S) :
    (M.map (Int.castRingHom R)).map f = M.map (Int.castRingHom S) := by
  ext x y
  simp

/-- **The vector representation at a unit.** -/
theorem exists_restrictedRep (hn : 1 ≤ n) (B : Type*) [CommRing B] (ζ : Bˣ) :
    ∃ ρ : RestrictedUq (RootDatum.rootLattice (C.cartanDatum n)) B ζ →ₐ[B]
        Matrix (Fin (C.dim n)) (Fin (C.dim n)) B,
      (∀ i m, ρ (RestrictedUq.E (RootDatum.rootLattice (C.cartanDatum n)) B ζ i m) =
        squareZeroPower ((raise i).map (Int.castRingHom B)) m) ∧
      (∀ i m, ρ (RestrictedUq.F (RootDatum.rootLattice (C.cartanDatum n)) B ζ i m) =
        squareZeroPower ((raise i)ᵀ.map (Int.castRingHom B)) m) ∧
      (∀ μ, ρ (RestrictedUq.K (RootDatum.rootLattice (C.cartanDatum n)) B ζ μ) =
        diagonal fun a => ((ζ ^ ∑ i, μ i * C.rootWeightPairing n i a : Bˣ) : B)) ∧
      ∀ i c t, ρ (RestrictedUq.kBinomial (RootDatum.rootLattice (C.cartanDatum n)) B ζ i c t) =
        diagonal fun a => qBinomialInt (ζ ^ (C.cartanDatum n).d i) (coordinate C n a i + c) t := by
  have ht : ∀ m : ℕ, m ≠ 0 → genericParameter ℚ ^ m ≠ 1 := fun m hm =>
    genericParameter_pow_ne_one ℚ hm
  obtain ⟨π, hπ, -⟩ := exists_isVectorRepresentation (S := C) (n := n) (t := genericParameter ℚ)
    (by decide) hn (ht 4 (by norm_num))
  let A := laurentSubalgebra ℤ ℚ
  have hE : ∀ i m, π (dividedPowerB (genericParameter ℚ ^ (C.cartanDatum n).d i)
      (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (C.cartanDatum n)) i) m) =
        (squareZeroPower ((raise i).map (Int.castRingHom A)) m).map (algebraMap A (RatFunc ℚ)) := by
    intro i m
    rw [map_dividedPower, (hπ i).2.1, vectorE_eq, map_squareZeroPower, map_map_intCast]
    refine dividedPowerB_eq_squareZeroPower _ ?_ m
    rw [← Matrix.map_mul, raise_mul_raise]
    exact Matrix.map_zero _ (map_zero _)
  have hF : ∀ i m, π (dividedPowerB (genericParameter ℚ ^ (C.cartanDatum n).d i)
      (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (C.cartanDatum n)) i) m) =
        (squareZeroPower ((raise i)ᵀ.map (Int.castRingHom A)) m).map
          (algebraMap A (RatFunc ℚ)) := by
    intro i m
    rw [map_dividedPower, (hπ i).2.2, vectorF_eq, map_squareZeroPower, map_map_intCast]
    refine dividedPowerB_eq_squareZeroPower _ ?_ m
    rw [← Matrix.map_mul, ← Matrix.transpose_mul, raise_mul_raise, Matrix.transpose_zero]
    exact Matrix.map_zero _ (map_zero _)
  have hK : ∀ μ, π (Uq.K (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice (C.cartanDatum n)) μ) =
        (diagonal fun a => ((laurentUnit ℤ ℚ ^ ∑ i, μ i * C.rootWeightPairing n i a : Aˣ) : A)).map
          (algebraMap A (RatFunc ℚ)) := by
    intro μ
    rw [hπ.map_K, Matrix.diagonal_map (map_zero _)]
    congr 1
    funext a
    rw [← map_laurentUnit ℤ ℚ, ← map_zpow]
    rfl
  have hsum : ∀ (i : Fin (C.rank n)) a, ∑ j, (Finsupp.single i (1 : ℤ)) j *
      C.rootWeightPairing n j a = (C.cartanDatum n).d i * coordinate C n a i := fun i a => by
    rw [d_mul_coordinate hn]
    simp [Finsupp.single_apply, ite_mul]
  have hB : ∀ i c t, π (kBinom (genericParameter ℚ ^ (C.cartanDatum n).d i)
      (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (C.cartanDatum n))
        ((RootDatum.rootLattice (C.cartanDatum n)).root i))
      (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (C.cartanDatum n))
        (-(RootDatum.rootLattice (C.cartanDatum n)).root i)) c t) =
        (diagonal fun a => qBinomialInt (laurentUnit ℤ ℚ ^ (C.cartanDatum n).d i)
          (coordinate C n a i + c) t).map (algebraMap A (RatFunc ℚ)) := by
    intro i c t
    have hr : (RootDatum.rootLattice (C.cartanDatum n)).root i = Finsupp.single i 1 := rfl
    have e1 : ∀ a, genericParameter ℚ ^ ∑ j, (Finsupp.single i (1 : ℤ)) j *
        C.rootWeightPairing n j a =
          (genericParameter ℚ ^ (C.cartanDatum n).d i) ^ coordinate C n a i := fun a => by
      rw [hsum, zpow_mul, zpow_natCast]
    have e2 : ∀ a, genericParameter ℚ ^ ∑ j, (-Finsupp.single i (1 : ℤ)) j *
        C.rootWeightPairing n j a =
          (genericParameter ℚ ^ (C.cartanDatum n).d i) ^ (-coordinate C n a i) := fun a => by
      rw [zpow_neg, ← e1, ← zpow_neg, ← Finset.sum_neg_distrib]
      simp
    rw [map_kBinom, hr, hπ.map_K, hπ.map_K]
    simp only [e1, e2]
    rw [Sl3Vector.kBinom_diagonal (fun m hm => by
      rw [← pow_mul]
      exact ht _ (mul_ne_zero ((C.cartanDatum n).d_pos i).ne' hm)),
      Matrix.diagonal_map (map_zero _)]
    congr 1
    funext a
    rw [map_qBinomialInt, map_pow, map_laurentUnit]
  have iE : ∀ i m, π (dividedPowerB (genericParameter ℚ ^ (C.cartanDatum n).d i)
      (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (C.cartanDatum n)) i) m) ∈
        integralMatrices A (RatFunc ℚ) (Fin (C.dim n)) := fun i m =>
    mem_integralMatrices.mpr ⟨_, (hE i m).symm⟩
  have iF : ∀ i m, π (dividedPowerB (genericParameter ℚ ^ (C.cartanDatum n).d i)
      (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (C.cartanDatum n)) i) m) ∈
        integralMatrices A (RatFunc ℚ) (Fin (C.dim n)) := fun i m =>
    mem_integralMatrices.mpr ⟨_, (hF i m).symm⟩
  have iK : ∀ μ, π (Uq.K (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice (C.cartanDatum n)) μ) ∈
        integralMatrices A (RatFunc ℚ) (Fin (C.dim n)) := fun μ =>
    mem_integralMatrices.mpr ⟨_, (hK μ).symm⟩
  refine ⟨RestrictedUq.matrixRep _ π iE iF iK B ζ, fun i m => ?_, fun i m => ?_, fun μ => ?_,
    fun i c t => ?_⟩
  · have h := RestrictedUq.matrixRep_one_tmul _ π iE iF iK B ζ
      ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, m, rfl⟩))⟩ _ (hE i m)
    rw [map_squareZeroPower, map_map_intCast] at h
    exact h
  · have h := RestrictedUq.matrixRep_one_tmul _ π iE iF iK B ζ
      ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, m, rfl⟩))⟩ _ (hF i m)
    rw [map_squareZeroPower, map_map_intCast] at h
    exact h
  · have h := RestrictedUq.matrixRep_one_tmul _ π iE iF iK B ζ
      ⟨_, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩ _ (hK μ)
    rw [Matrix.diagonal_map (map_zero _)] at h
    refine h.trans ?_
    congr 1
    funext a
    let := specializationAlgebra B ζ
    have e := congrArg Units.val (map_zpow
      (Units.map (algebraMap (laurentSubalgebra ℤ ℚ) B : _ →* B)) (laurentUnit ℤ ℚ)
      (∑ i, μ i * C.rootWeightPairing n i a))
    rw [map_specialization_laurentUnit B ζ] at e
    exact e
  · have h := RestrictedUq.matrixRep_one_tmul _ π iE iF iK B ζ
      ⟨_, Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ)
        (RootDatum.rootLattice (C.cartanDatum n)) ℤ i
        (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl ((C.cartanDatum n).d_pos i).ne') c
        t⟩ _ (hB i c t)
    rw [Matrix.diagonal_map (map_zero _)] at h
    refine h.trans ?_
    congr 1
    funext a
    rw [map_qBinomialInt, map_pow, map_specialization_laurentUnit B ζ]

end TypeCVector

end QuantumGroup
