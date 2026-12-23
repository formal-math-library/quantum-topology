/-
The tropical seeds along the four flips of the half Dehn twist.
-/
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistGeometry
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistPairs

/-!
# The tropical seeds along the half Dehn twist

The seeds `stage n j` after `j` of the four flips, from the unit vectors of the `Z_n`-quiver.
Each has as its matrix the quiver of the triangulation reached.

* `QuantumGroup.ClusterRealisation.stageOne`, …, `stageFour`: the seeds after the flips.
* `QuantumGroup.ClusterRealisation.seedAfter_halfTwistMutations`, `args_halfTwistMutations`:
  the run along the whole sequence in terms of the stages.
* `QuantumGroup.ClusterRealisation.form_stageFour`: the final matrix is the quiver of the
  twisted triangles.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster FlipSeed

variable (n : ℕ)

/-- The unit vectors: the seed of the `Z_n`-quiver. -/
def unitSeed : TwiceVertex n → (TwiceVertex n → ℤ) :=
  fun a => Pi.single a 1

/-- The tropical seed after the first flip. -/
def stageOne : TwiceVertex n → (TwiceVertex n → ℤ) :=
  GreenRun.seedAfter (-quiverForm (twiceMatrix n)) (unitSeed n)
    (Flip.mutations (firstPair n).1 (firstPair n).2)

/-- The tropical seed after the second flip. -/
def stageTwo : TwiceVertex n → (TwiceVertex n → ℤ) :=
  GreenRun.seedAfter (-quiverForm (twiceMatrix n)) (stageOne n)
    (Flip.mutations (secondPair n).1 (secondPair n).2)

/-- The tropical seed after the third flip. -/
def stageThree : TwiceVertex n → (TwiceVertex n → ℤ) :=
  GreenRun.seedAfter (-quiverForm (twiceMatrix n)) (stageTwo n)
    (Flip.mutations (thirdPair n).1 (thirdPair n).2)

/-- The tropical seed after the half twist. -/
def stageFour : TwiceVertex n → (TwiceVertex n → ℤ) :=
  GreenRun.seedAfter (-quiverForm (twiceMatrix n)) (stageThree n)
    (Flip.mutations (fourthPair n).1 (fourthPair n).2)

/-- The seed after the whole sequence of mutations is the last stage. -/
theorem seedAfter_halfTwistMutations :
    GreenRun.seedAfter (-quiverForm (twiceMatrix n)) (unitSeed n) (halfTwistMutations n) =
      stageFour n := by
  simp only [halfTwistMutations, GreenRun.seedAfter_append, stageOne, stageTwo, stageThree,
    stageFour]

/-- The arguments along the whole sequence are those of the four flips in turn. -/
theorem args_halfTwistMutations :
    GreenRun.args (-quiverForm (twiceMatrix n)) (unitSeed n) (halfTwistMutations n) =
      GreenRun.args (-quiverForm (twiceMatrix n)) (unitSeed n)
          (Flip.mutations (firstPair n).1 (firstPair n).2) ++
        GreenRun.args (-quiverForm (twiceMatrix n)) (stageOne n)
          (Flip.mutations (secondPair n).1 (secondPair n).2) ++
        GreenRun.args (-quiverForm (twiceMatrix n)) (stageTwo n)
          (Flip.mutations (thirdPair n).1 (thirdPair n).2) ++
        GreenRun.args (-quiverForm (twiceMatrix n)) (stageThree n)
          (Flip.mutations (fourthPair n).1 (fourthPair n).2) := by
  simp only [halfTwistMutations, GreenRun.args_append, GreenRun.seedAfter_append, stageOne,
    stageTwo, stageThree]

variable {n}

/-- The quiver form is antisymmetric on the twice punctured disc. -/
theorem quiverForm_twiceMatrix_skew (x y : TwiceVertex n → ℤ) :
    quiverForm (twiceMatrix n) x y = -quiverForm (twiceMatrix n) y x := by
  have h : ∀ (T : TriangleVertex (n + 1) → TwiceVertex n) a b,
      triangleQuiver T b a = -triangleQuiver T a b := fun T a b => by
    simp only [triangleQuiver, amalgamate, Matrix.of_apply, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    simp only [triangleMatrix_apply, neg_sub]
  simp only [quiverForm_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [twiceMatrix_eq_sum, Matrix.add_apply, h _ a b]
  ring

/-- The matrix of the unit seed. -/
theorem form_unitSeed (a b : TwiceVertex n) :
    quiverForm (twiceMatrix n) (unitSeed n a) (unitSeed n b) =
      amalgamate (firstPair n).1 (triangleMatrix (n + 1)) a b +
        amalgamate (firstPair n).2 (triangleMatrix (n + 1)) a b +
        (triangleQuiver (initialTriangle n 0) + triangleQuiver (initialTriangle n 3)) a b := by
  have e₁ : amalgamate (firstPair n).1 (triangleMatrix (n + 1)) =
      triangleQuiver (initialTriangle n 1) := by
    simp only [firstPair, triangleQuiver, amalgamate_fromBCA]
  have e₂ : amalgamate (firstPair n).2 (triangleMatrix (n + 1)) =
      triangleQuiver (initialTriangle n 2) := by
    simp only [firstPair, triangleQuiver, amalgamate_fromBCA]
  rw [e₁, e₂, quiverForm_apply]
  simp only [unitSeed, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, twiceMatrix_eq_sum, Matrix.add_apply]
  abel

/-- The matrix after the first flip. -/
theorem form_stageOne (hn : 1 ≤ n) (a b : TwiceVertex n) :
    quiverForm (twiceMatrix n) (stageOne n a) (stageOne n b) =
      amalgamate (secondPair n).1 (triangleMatrix (n + 1)) a b +
        amalgamate (secondPair n).2 (triangleMatrix (n + 1)) a b +
        (triangleQuiver (initialTriangle n 3) +
          triangleQuiver (Flip.lower (firstPair n).1 (firstPair n).2)) a b := by
  have e : amalgamate (secondPair n).1 (triangleMatrix (n + 1)) =
      triangleQuiver (initialTriangle n 0) := by
    simp only [secondPair, triangleQuiver, amalgamate_fromCAB]
  refine ((flip_mutations _ quiverForm_twiceMatrix_skew (two_le_succ hn) (unitSeed n)
    (isFlipPair_firstPair hn) (isRest_firstPair hn) form_unitSeed).2.2.2 a b).trans ?_
  simp only [e, Matrix.add_apply]
  simp only [triangleQuiver, secondPair]
  abel

/-- The matrix after the second flip. -/
theorem form_stageTwo (hn : 1 ≤ n) (a b : TwiceVertex n) :
    quiverForm (twiceMatrix n) (stageTwo n a) (stageTwo n b) =
      amalgamate (thirdPair n).1 (triangleMatrix (n + 1)) a b +
        amalgamate (thirdPair n).2 (triangleMatrix (n + 1)) a b +
        (triangleQuiver (Flip.upper (secondPair n).1 (secondPair n).2) +
          triangleQuiver (Flip.lower (secondPair n).1 (secondPair n).2)) a b := by
  have e : amalgamate (thirdPair n).1 (triangleMatrix (n + 1)) =
      triangleQuiver (initialTriangle n 3) := by
    simp only [thirdPair, triangleQuiver, amalgamate_fromCAB]
  refine ((flip_mutations _ quiverForm_twiceMatrix_skew (two_le_succ hn) (stageOne n)
    (isFlipPair_secondPair hn) (isRest_secondPair hn) (form_stageOne hn)).2.2.2 a b).trans ?_
  simp only [e, Matrix.add_apply]
  simp only [triangleQuiver, thirdPair]
  abel

/-- The matrix after the third flip. -/
theorem form_stageThree (hn : 1 ≤ n) (a b : TwiceVertex n) :
    quiverForm (twiceMatrix n) (stageThree n a) (stageThree n b) =
      amalgamate (fourthPair n).1 (triangleMatrix (n + 1)) a b +
        amalgamate (fourthPair n).2 (triangleMatrix (n + 1)) a b +
        (triangleQuiver (Flip.upper (secondPair n).1 (secondPair n).2) +
          triangleQuiver (Flip.upper (thirdPair n).1 (thirdPair n).2)) a b := by
  refine ((flip_mutations _ quiverForm_twiceMatrix_skew (two_le_succ hn) (stageTwo n)
    (isFlipPair_thirdPair hn) (isRest_thirdPair hn) (form_stageTwo hn)).2.2.2 a b).trans ?_
  simp only [Matrix.add_apply]
  simp only [triangleQuiver, fourthPair]
  abel

/-- The final matrix is the quiver of the twisted triangles. -/
theorem form_stageFour (hn : 1 ≤ n) (a b : TwiceVertex n) :
    quiverForm (twiceMatrix n) (stageFour n a) (stageFour n b) =
      (triangleQuiver (twistedTriangle n 0) + triangleQuiver (twistedTriangle n 1) +
        triangleQuiver (twistedTriangle n 2) + triangleQuiver (twistedTriangle n 3)) a b := by
  have e : triangleQuiver (twistedTriangle n 0) =
        amalgamate (Flip.upper (secondPair n).1 (secondPair n).2) (triangleMatrix (n + 1)) ∧
      triangleQuiver (twistedTriangle n 1) =
        amalgamate (Flip.upper (fourthPair n).1 (fourthPair n).2) (triangleMatrix (n + 1)) ∧
      triangleQuiver (twistedTriangle n 2) =
        amalgamate (Flip.lower (fourthPair n).1 (fourthPair n).2) (triangleMatrix (n + 1)) ∧
      triangleQuiver (twistedTriangle n 3) =
        amalgamate (Flip.upper (thirdPair n).1 (thirdPair n).2) (triangleMatrix (n + 1)) := by
    simp only [triangleQuiver, twistedTriangle, Matrix.cons_val, amalgamate_fromBCA,
      amalgamate_fromCAB, and_self]
  refine ((flip_mutations _ quiverForm_twiceMatrix_skew (two_le_succ hn) (stageThree n)
    (isFlipPair_fourthPair hn) (isRest_fourthPair hn) (form_stageThree hn)).2.2.2 a b).trans ?_
  simp only [Matrix.add_apply, e.1, e.2.1, e.2.2.1, e.2.2.2]
  simp only [triangleQuiver]
  abel

end QuantumGroup.ClusterRealisation
