import Canon.Other.Proofs.FiniteType.Wheeling.DiagrammaticOperator
import Canon.Other.Proofs.FiniteType.Wheeling.ModifiedBernoulli
import Canon.Other.Proofs.FiniteType.Wheeling.Wheel
import Mathlib.Algebra.Module.LinearMap.End

/-!
# The wheeling map

The exponential of the diagrammatic operators of the wheels, weighted by the modified Bernoulli
numbers.

## Main definitions

* `Canon.FiniteType.wheelingMap`: the map `∂_Ω`.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram

namespace JacobiModule

variable {R : Type*} [CommRing R] {X : Skeleton} {C : Type*} {P : JacobiDiagram X C → Prop}
  {M : Type*} [AddCommGroup M] [Module R M]

/-- The linear map that is `F l` on the diagrams with `l` legs. It exists because the relations
between diagrams do not mix numbers of legs. -/
def legwise (F : ℕ → JacobiModule R P →ₗ[R] M) : JacobiModule R P →ₗ[R] M :=
  lift (fun D ↦ F D.1.numLegs (mk D.1 D.2)) fun r hr ↦ by
    obtain ⟨l, hl⟩ := numLegs_eq_of_mem_jacobiRelations hr
    have h0 : Finsupp.linearCombination R (fun D : {D // P D} ↦
        (mk D.1 D.2 : JacobiModule R P)) r = 0 := by
      rw [← ofCombination_eq_zero (R := R) (P := P) hr]
      conv_rhs => rw [← Finsupp.sum_single r, map_finsuppSum]
      rw [Finsupp.linearCombination_apply]
      refine Finsupp.sum_congr fun D _ ↦ ?_
      rw [mk, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [← map_zero (F l), ← h0, Finsupp.apply_linearCombination, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun D hD ↦ ?_
    have h := hl D.1 (by
      rw [Finsupp.mapDomain_apply Subtype.val_injective]
      exact Finsupp.mem_support_iff.1 hD)
    simp [h]

@[simp]
theorem legwise_mk (F : ℕ → JacobiModule R P →ₗ[R] M) (D : JacobiDiagram X C) (h : P D) :
    legwise F (mk D h) = F D.numLegs (mk D h) :=
  lift_mk _ _ D h

end JacobiModule

variable (R : Type*) [CommRing R] [Algebra ℚ R] {C : Type*} [DecidableEq C]

/-- The numbers of spokes, and the powers, that can act on a diagram with `l` legs. -/
def legRange (l : ℕ) : Finset ℕ :=
  Finset.range (l + 1)

/-- The operator `∑ b_n ∂_{w_n}` on the legs of colour `y`; on a diagram with `l` legs only the
wheels with at most `l` legs contribute. -/
def wheelsLogOperator (y : C) : OpenJacobiSpace R C →ₗ[R] OpenJacobiSpace R C :=
  JacobiModule.legwise fun l ↦ ∑ n ∈ legRange l,
    algebraMap ℚ R (modifiedBernoulli n) • diagrammaticOperator R (wheel n) y

/-- The wheeling map on the legs of colour `y`: the exponential of the operator `∑ b_n ∂_{w_n}`,
where `b_n` are the modified Bernoulli numbers and `w_n` is the wheel with `n` spokes. Each
`∂_{w_n}` with `b_n ≠ 0` removes at least two legs, so on a diagram with `l` legs the powers above the `l`-th
vanish and the series is cut there. For one colour this is `∂_Ω` on `B`.


-/
def wheelingMap (y : C) : OpenJacobiSpace R C →ₗ[R] OpenJacobiSpace R C :=
  JacobiModule.legwise fun l ↦ ∑ j ∈ legRange l,
    algebraMap ℚ R (1 / (Nat.factorial j : ℚ)) • wheelsLogOperator R y ^ j

end Canon.FiniteType
