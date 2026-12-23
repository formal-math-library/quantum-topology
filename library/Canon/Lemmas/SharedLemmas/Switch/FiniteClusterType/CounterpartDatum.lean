import Canon.Cluster.CartanCounterpart
import Canon.Lemmas.SharedLemmas.Switch.FiniteClusterType.SeedConfluence
import Canon.Lemmas.Cluster.FiniteType.Basic
import Canon.Lemmas.Cluster.FiniteType.CartanBridge

/-!
# The Cartan datum of a skew-symmetrizable matrix

The Cartan counterpart of a skew-symmetrizable matrix is the matrix of a Cartan datum, of finite
type exactly when the counterpart is. In finite type only finitely many seeds are reached.

## Main declarations

* `SharedLemmas.ClusterType.counterpartDatum`: the Cartan datum.
* `SharedLemmas.ClusterType.isFiniteTypeCartan_of_dominant`: a dominant matrix has a counterpart of
  finite type.
* `SharedLemmas.ClusterType.finite_setOf_reachable`: finitely many seeds in finite type.
-/

open Cluster Cluster.FiniteType QuantumGroup ClusterAlgebra Matrix

namespace SharedLemmas.ClusterType

variable {ι : Type*} [DecidableEq ι] {d : ι → ℤ} {B : Matrix ι ι ℤ}

/-- The entries of a Cartan counterpart off the diagonal. -/
theorem cartanCounterpart_of_ne (B : Matrix ι ι ℤ) {i j : ι} (h : i ≠ j) :
    B.cartanCounterpart i j = -|B i j| := by
  simp [Matrix.cartanCounterpart, h]

/-- The Cartan datum of a skew-symmetrizable matrix. -/
def counterpartDatum (hB : Symmetrizes d B) : CartanDatum ι where
  cartan := B.cartanCounterpart
  d i := (d i).toNat
  cartan_diag i := by simp [Matrix.cartanCounterpart]
  cartan_nonpos i j hij := by simp [cartanCounterpart_of_ne B hij]
  d_pos i := Int.lt_toNat.2 (hB.1 i)
  symm i j := by
    rw [Int.toNat_of_nonneg (hB.1 i).le, Int.toNat_of_nonneg (hB.1 j).le]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · have h := congrArg abs (hB.2 i j)
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos (hB.1 i), abs_of_pos (hB.1 j)] at h
      rw [cartanCounterpart_of_ne B hij, cartanCounterpart_of_ne B hij.symm]
      linarith

/-- The symmetrizers of the Cartan datum. -/
theorem counterpartDatum_d (hB : Symmetrizes d B) (i : ι) : ((counterpartDatum hB).d i : ℤ) = d i :=
  Int.toNat_of_nonneg (hB.1 i).le

variable [Fintype ι]

/-- The Cartan datum has finite type as soon as its symmetrized matrix is positive definite. -/
theorem isFiniteType_of_posDef (C : CartanDatum ι)
    (h : ((diagonal (fun i => (C.d i : ℤ)) * C.cartan).map (Int.cast : ℤ → ℝ)).PosDef) :
    C.IsFiniteType := fun β hβ => by
  refine (sum_mul_pos_of_posDef h hβ).trans_eq ?_
  rw [CartanDatum.rootNorm_eq_dotProduct]
  simp only [dotProduct, mulVec, of_apply, CartanDatum.pairing, diagonal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A Cartan datum whose matrix has positive principal minors has finite type. -/
theorem isFiniteType_of_isFiniteTypeCartan {C : CartanDatum ι} (h : C.cartan.IsFiniteTypeCartan) :
    C.IsFiniteType :=
  isFiniteType_of_posDef C (posDef_diagonal_mul_of_minors_pos
    (fun i => by exact_mod_cast C.d_pos i) C.symm h.2)

/-- The symmetrized Cartan counterpart of a dominant matrix is positive definite. -/
theorem posDef_of_dominant (hB : Symmetrizes d B) (h : DominantOn B Finset.univ) :
    ((diagonal (fun i => ((counterpartDatum hB).d i : ℤ)) * (counterpartDatum hB).cartan).map
      (Int.cast : ℤ → ℝ)).PosDef := by
  obtain ⟨z, hz, hlt⟩ := h
  refine posDef_diagonal_mul_of_dominant (counterpartDatum hB).cartan_nonpos
    (fun i => by exact_mod_cast (counterpartDatum hB).d_pos i) (counterpartDatum hB).symm hz
    fun i => ?_
  have key : ∀ j, (B.cartanCounterpart i j : ℝ) * z j =
      (if i = j then 2 * z j else 0) - |(B i j : ℝ)| * z j := by
    intro j
    rcases eq_or_ne i j with rfl | hij
    · simp [Matrix.cartanCounterpart, hB.diag]
    · simp [cartanCounterpart_of_ne B hij, hij, Int.cast_abs]
  have hlt' := hlt i (Finset.mem_univ i)
  change 0 < ∑ j, (B.cartanCounterpart i j : ℝ) * z j
  simp_rw [key, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  linarith

/-- A matrix that is dominant on all its indices has a Cartan counterpart of finite type. -/
theorem isFiniteTypeCartan_of_dominant (hB : Symmetrizes d B) (h : DominantOn B Finset.univ) :
    B.cartanCounterpart.IsFiniteTypeCartan :=
  ⟨⟨(counterpartDatum hB).cartan_diag, (counterpartDatum hB).cartan_nonpos,
    (counterpartDatum hB).cartan_eq_zero_iff⟩,
    minors_pos_of_posDef (fun i => by exact_mod_cast (counterpartDatum hB).d_pos i)
      (posDef_of_dominant hB h)⟩

/-- A matrix whose Cartan counterpart has finite type has an ordering of its indices along which
all its arrows increase. -/
theorem exists_rank (hB : Symmetrizes d B) (h : B.cartanCounterpart.IsFiniteTypeCartan) :
    ∃ r : ι → ℕ, Function.Injective r ∧ ∀ i j, 0 < B i j → r i < r j := by
  have hA : CartanMatrix.IsFiniteType B.cartanCounterpart :=
    cartanMatrixIsFiniteType_of_minors_pos h.1.diag h.1.nonpos
      (fun i j => (h.1.eq_zero_iff i j).1) h.2
  obtain ⟨r, hr, hle⟩ := exists_rank_of_isFiniteType hA
    (fun i j hij => cartanCounterpart_of_ne B hij) (fun i j => (hB.nonneg_iff i j).1)
    (fun i j hij => (hB.nonneg_iff j i).2 hij)
  refine ⟨r, hr, fun i j hij => ?_⟩
  rcases lt_trichotomy (r i) (r j) with hlt | heq | hgt
  · exact hlt
  · rw [hr heq, hB.diag] at hij
    exact absurd hij (lt_irrefl _)
  · exact absurd (hle j i hgt).2 (not_le.2 hij)

/-- Only finitely many seeds are reached from a seed whose exchange matrix has a Cartan
counterpart of finite type. -/
theorem finite_setOf_reachable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] (S : SemifieldSeed P F ι)
    (h : S.B.cartanCounterpart.IsFiniteTypeCartan) : {T | S.Reachable T}.Finite := by
  obtain ⟨d, hd, hskew⟩ := S.skewSymmetrizable
  have hB : Symmetrizes d S.B := ⟨hd, hskew⟩
  obtain ⟨r, hr, hpos⟩ := exists_rank hB h
  refine finite_reachable (C := counterpartDatum hB) (isFiniteType_of_isFiniteTypeCartan h) hr S _
    (frame_single hr ?_ (fun i j hij => cartanCounterpart_of_ne S.B hij) fun i j hij =>
      hpos j i ((hB.pos_iff j i).2 hij))
  intro i j
  rw [counterpartDatum_d, counterpartDatum_d]
  exact hskew i j

end SharedLemmas.ClusterType
