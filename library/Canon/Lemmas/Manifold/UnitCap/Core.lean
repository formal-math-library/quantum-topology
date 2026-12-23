/-
The cap product of an integral chain with a constant cochain of degree zero.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularHomology.PointClass

/-!
# Cochains separate chains

* `AlgebraicTopology.eq_of_forall_singularChainEval_eq`: two real singular chains on which all real
  cochains take the same values are equal.
* `AlgebraicTopology.singularCohomologyB.kronecker_mk_cycleClass`: the Kronecker pairing of the
  class of a cocycle `φ` with the class of a cycle `x` of the singular chain complex is the value of
  `φ` on `x`.
-/

universe u v w

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- Two real singular chains on which all real cochains take the same values are equal. -/
theorem eq_of_forall_singularChainEval_eq {c c' : (singularChainComplexB ℝ X).X n}
    (h : ∀ φ : singularCochain X ℝ n,
      singularChainEval ℝ n φ c = singularChainEval ℝ n φ c') : c = c' := by
  classical
  apply (singularChainLinearEquivFinsupp ℝ X n).injective
  ext σ
  have h1 := h (Pi.single σ 1)
  have key : ∀ x : (singularChainComplexB ℝ X).X n,
      singularChainEval ℝ n (Pi.single σ (1 : ℝ)) x = singularChainLinearEquivFinsupp ℝ X n x σ := by
    intro x
    have h2 : singularChainEval ℝ n (Pi.single σ (1 : ℝ)) x =
        Finsupp.llift ℝ ℝ ℝ ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (Pi.single σ (1 : ℝ))
          (singularChainLinearEquivFinsupp ℝ X n x) := by
      simp [singularChainEval]
    rw [h2]
    simp only [Finsupp.llift_apply, Finsupp.lift_apply, Finsupp.sum, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff, ne_eq, ite_not]
    split_ifs with h0
    · exact h0.symm
    · rfl
  rwa [key, key] at h1

variable (R : Type w) [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- The Kronecker pairing of the class of a cocycle `φ` with the class of a cycle `x` of the
singular chain complex is the value of `φ` on `x`. -/
theorem singularCohomologyB.kronecker_mk_cycleClass (φ : singularCocyclesB R X A n)
    (x : (singularChainComplexB R X).X n) (hx : IsCycle R (singularChainComplexB R X) n x) :
    singularCohomologyB.kronecker R X A n (Submodule.Quotient.mk φ)
        (cycleClass R (singularChainComplexB R X) n x) =
      singularChainEval R n (φ : singularCochain X A n) x := by
  rw [cycleClass_of_isCycle R n x hx]
  refine (singularCohomologyB.kronecker_mk_homologyπ R φ _).trans ?_
  rw [iCycles_moduleCatCyclesIso_inv]

end AlgebraicTopology
