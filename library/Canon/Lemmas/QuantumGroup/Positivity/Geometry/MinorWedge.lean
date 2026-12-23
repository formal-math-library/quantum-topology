/-
The exterior product of a vector of minors and a vector.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.OrthogonalPart

/-!
# Adding a vector to a vector of minors

The minors of `k` vectors with one vector added are bilinear in the vector of their minors and
the added vector.  The added vectors of the span give zero, and on the vectors orthogonal to the
span the Hermitian product is multiplied by `k + 1` times the square of the norm of the minors.

* `HodgeRiemann.minorWedge`: the bilinear product.
* `HodgeRiemann.minorWedge_tupleMinor`: on minors it adds the vector.
* `HodgeRiemann.hermitianPair_minorWedge`: the products of orthogonal vectors.
-/

open Finset
open scoped ComplexConjugate ContDiff

noncomputable section

namespace HodgeRiemann

variable {X : Type} {k : ℕ}

/-- The product of a function on tuples and a vector, antisymmetrised in the last position. -/
def minorWedge : ((Fin k → X) → ℂ) →ₗ[ℂ] (X → ℂ) →ₗ[ℂ] (Fin (k + 1) → X) → ℂ :=
  LinearMap.mk₂ ℂ (fun p v f => ∑ i : Fin (k + 1), (-1) ^ (k + i : ℕ) * v (f i) *
      p (f ∘ i.succAbove))
    (fun p p' v => by funext f; simp [mul_add, sum_add_distrib])
    (fun r p v => by funext f; simp [mul_sum, mul_left_comm, mul_assoc])
    (fun p v v' => by funext f; simp [mul_add, add_mul, sum_add_distrib])
    (fun r p v => by funext f; simp [mul_sum, mul_left_comm, mul_assoc])

theorem minorWedge_apply (p : (Fin k → X) → ℂ) (v : X → ℂ) (f : Fin (k + 1) → X) :
    minorWedge p v f =
      ∑ i : Fin (k + 1), (-1) ^ (k + i : ℕ) * v (f i) * p (f ∘ i.succAbove) :=
  rfl

theorem minorWedge_tupleMinor (A : Fin k → X → ℂ) (v : X → ℂ) :
    minorWedge (tupleMinor A) v = tupleMinor (Fin.snoc A v) := by
  funext f
  rw [minorWedge_apply, tupleMinor, Matrix.det_succ_row _ (Fin.last k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.of_apply, Fin.snoc_last, Fin.val_last, Fin.succAbove_last, tupleMinor]
  congr 2
  ext a b
  simp

/-- The vectors of the span give zero. -/
theorem minorWedge_eq_zero (A : Fin k → X → ℂ) {v : X → ℂ}
    (hv : v ∈ Submodule.span ℂ (Set.range A)) : minorWedge (tupleMinor A) v = 0 := by
  refine (LinearMap.mem_ker.1 (?_ : v ∈ LinearMap.ker (minorWedge (tupleMinor A))))
  refine Submodule.span_le.2 ?_ hv
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, minorWedge_tupleMinor]
  funext f
  exact Matrix.det_zero_of_row_eq (Fin.castSucc_lt_last j).ne
    (funext fun l => by simp)

theorem contDiff_minorWedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype X]
    {n : WithTop ℕ∞} {p : E → (Fin k → X) → ℂ} {v : E → X → ℂ} (hp : ContDiff ℂ n p)
    (hv : ContDiff ℂ n v) : ContDiff ℂ n fun z => minorWedge (p z) (v z) := by
  simp only [contDiff_pi, minorWedge_apply]
  exact fun f => ContDiff.sum fun i _ => (contDiff_const.mul (contDiff_pi.1 hv (f i))).mul
    (contDiff_pi.1 hp (f ∘ i.succAbove))

variable [Fintype X] [DecidableEq X]

/-- The Hermitian product of two added vectors orthogonal to the family. -/
theorem hermitianPair_minorWedge (A : Fin k → X → ℂ) {v w : X → ℂ}
    (hw : ∀ i, hermitianPair (A i) w = 0) :
    hermitianPair (minorWedge (tupleMinor A) v) (minorWedge (tupleMinor A) w) =
      (k + 1) * sumNormSq (tupleMinor A) * hermitianPair v w := by
  rw [minorWedge_tupleMinor, minorWedge_tupleMinor]
  set M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := Matrix.of fun i j =>
    ∑ x, conj ((Fin.snoc A v : Fin (k + 1) → X → ℂ) i x) *
      (Fin.snoc A w : Fin (k + 1) → X → ℂ) j x with hM
  have hdet : M.det = (gramMatrix A).det * hermitianPair v w := by
    rw [Matrix.det_succ_column _ (Fin.last k), Finset.sum_eq_single (Fin.last k)]
    · rw [Fin.succAbove_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
        show M (Fin.last k) (Fin.last k) = hermitianPair v w by simp [hM, hermitianPair],
        show M.submatrix Fin.castSucc Fin.castSucc = gramMatrix A by
          ext i j; simp [hM, gramMatrix, hermitianPair], mul_comm]
    · intro i _ hi
      obtain ⟨l, rfl⟩ := (Fin.eq_castSucc_or_eq_last i).resolve_right hi
      have h0 := hw l
      rw [hermitianPair] at h0
      rw [show M l.castSucc (Fin.last k) = 0 by simp [hM, h0], mul_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h1 : hermitianPair (tupleMinor (Fin.snoc A v : Fin (k + 1) → X → ℂ))
      (tupleMinor (Fin.snoc A w : Fin (k + 1) → X → ℂ)) = ((k + 1).factorial : ℂ) * M.det :=
    sum_conj_tupleMinor_mul _ _
  rw [h1, hdet, sumNormSq_tupleMinor, Nat.factorial_succ]
  push_cast
  ring

end HodgeRiemann
