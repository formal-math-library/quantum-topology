import Canon.Khovanov.GradedComplex
import Canon.Lemmas.Khovanov.RankTwoComplexBaseChange
import Canon.Lemmas.Khovanov.RankTwoSignIso

/-!
# The graded rank two complex without parameters

At `h = t = 0` the algebra `R[X]/(X² - hX - t)` is that of Khovanov, and the two graded complexes
of a diagram are the same up to the sign of the degree: `KhovanovB.rankTwoGradedComplex` counts `X`
in degree `1` and `KhovanovB.gradedComplex` in degree `-1`.

## Main results

* `SharedLemmasB.exists_equiv_gradedComplex`: the isomorphism, for every sign assignment.
-/

open KhovanovB Diagram

namespace SharedLemmasB

universe u w

variable {R : Type u} [CommRing R] {τ : Type w} [SetLike τ R] [AddSubgroupClass τ R]

/-- At `h = t = 0`, with any sign assignment, the graded rank two complex of a diagram is
isomorphic to Khovanov's graded complex by maps that reverse the degree.  The second complex is
taken over the ring with the reversed grading, which is the same ring if it lies in degree `0`. -/
theorem exists_equiv_gradedComplex (𝒜 𝒜' : ℤ → τ) [GradedRing 𝒜] [GradedRing 𝒜']
    (h𝒜 : ∀ n, 𝒜' n = 𝒜 (-n)) {D : PD} (o : D.Orientation) {σ : D.State → D.Crossing → ℤ}
    (hσ : IsSignAssignment D σ) :
    let C := rankTwoGradedComplex (0 : R) 0 𝒜 (zero_mem _) (zero_mem _) D o σ hσ
    let K := gradedComplex 𝒜' D o
    ∃ e : ∀ i, C.X i ≃ₗ[R] K.X i,
      (∀ i v, e (i + 1) ((C.d i (i + 1)).1 v) = (K.d i (i + 1)).1 (e i v)) ∧
        ∀ i n v, v ∈ (C.X i).deg n ↔ e i v ∈ (K.X i).deg (-n) := by
  intro C K
  have hσ' : IsSignAssignment D edgeSign := ⟨fun _ _ => neg_one_pow_eq_or ℤ _,
    fun s _ _ hne hc hc' => CubeCommutes.edgeSign_antisymm s hne hc hc'⟩
  obtain ⟨η, hη, hη'⟩ := RankTwo.exists_rankTwoIncidence_conjugation (0 : R) 0 hσ hσ'
  refine ⟨fun i => RankTwo.signTwist η hη fun x => x.height = i +
    (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card,
    fun i v => ?_, fun i n v => ?_⟩
  · simp only [C, K, rankTwoGradedComplex, gradedComplex, gradedComplex.shifted,
      CochainComplex.of_d]
    refine (RankTwo.vecMul_signTwist (hη := hη) hη' _ _ v).symm.trans ?_
    refine congrArg (Matrix.vecMul _) (Matrix.ext fun x y => ?_)
    exact RankTwo.rankTwoIncidence_zero_zero hσ' x.1 y.1
  · have key : ∀ x : EnhancedState D, 𝒜' (-n - (x.qDegree -
        (2 * (Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = -1).card -
          (Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = 1).card))) =
        𝒜 (n - rankTwoDegree D o x) := fun x => by
      rw [h𝒜, rankTwoDegree]
      congr 1
      ring
    show (∀ x, v x ∈ 𝒜 _) ↔ ∀ x, (η x.1 : R) * v x ∈ 𝒜' _
    refine forall_congr' fun x => ?_
    rw [key]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa using! SetLike.mul_mem_graded (SetLike.intCast_mem_graded 𝒜 (η x.1)) h
    · have h1 := SetLike.mul_mem_graded (SetLike.intCast_mem_graded 𝒜 (η x.1)) h
      rw [zero_add] at h1
      exact RankTwo.intCast_mul_intCast_mul (hη x.1) (v x) ▸ h1

end SharedLemmasB
