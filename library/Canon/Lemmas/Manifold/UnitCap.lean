/-
The cap product of an integral chain with a constant cochain of degree zero.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularCohomology.Zero
import Canon.Lemmas.SingularHomology.PointClass
import Canon.Lemmas.Manifold.UnitCap.Core

/-!
# The cap product with a cochain of degree zero

On a path-connected space a real singular cocycle of degree zero is constant, and the cap product
of an integral chain `μ` with a constant cochain `b` is `b` times the real chain of `μ`.

## Main results

* `AlgebraicTopology.cochainCup_zero_right_apply`: the cup product with a cochain of degree
  zero.
* `AlgebraicTopology.singularChainEval_smul_singularChainToReal`: a real cochain `φ` takes on
  `b` times the real chain of `μ` the value of `φ ∪ β` on `μ`, for the constant cochain `β = b`.
* `AlgebraicTopology.singularCocycles_zero_apply_eq`: a cocycle of degree zero of a
  path-connected space takes the same value on all singular simplices.
* `AlgebraicTopology.singularCohomologyB.kronecker_mk_pointClass`: the Kronecker pairing of the
  class of a cocycle with the class of a point.
-/

universe u v w

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

/-- The front face of dimension `p` of the `p`-simplex is the whole simplex. -/
theorem frontFace_self (p : ℕ) : frontFace p (p + 0) = 𝟙 ⦋p⦌ := by
  ext i
  simp [frontFace]
  exact Nat.le_of_lt_succ i.2

/-- The cup product of a real `p`-cochain `φ` with a real cochain `β` of degree zero: its value
on a `p`-simplex `σ` is the value of `φ` on `σ` times the value of `β` on the last vertex of
`σ`. -/
theorem cochainCup_zero_right_apply {S : SSet.{u}} (p : ℕ) (φ : S _⦋p⦌ → ℝ) (β : S _⦋0⦌ → ℝ)
    (σ : S _⦋p + 0⦌) :
    cochainCup (LinearMap.mul ℝ ℝ) p 0 φ β σ = φ σ * β (S.map (backFace 0 (p + 0)).op σ) := by
  change φ (S.map (frontFace p (p + 0)).op σ) * β (S.map (backFace 0 (p + 0)).op σ) = _
  rw [frontFace_self]
  simp

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- The value on an integral chain `μ` of the cup product of a real cochain `φ` with a constant
cochain `β = b` of degree zero is `b` times the value of `φ` on `μ`. -/
theorem linearCombination_cochainCup_const (φ : singularCochain X ℝ n)
    (β : singularCochain X ℝ 0) (b : ℝ) (hβ : ∀ τ, β τ = b) (μ : singularChain X (n + 0)) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) n 0 φ β) μ =
      b * Finsupp.linearCombination ℤ φ μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, mul_add]
  | single σ m =>
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      cochainCup_zero_right_apply, hβ]
    simp only [zsmul_eq_mul]
    ring

/-- A real cochain `φ` takes on `b` times the real chain of an integral chain `μ` the value of
the cup product `φ ∪ β` on `μ`, where `β` is the constant cochain `b` of degree zero: `b` times
the real chain of `μ` is the cap product of `β` with `μ`. -/
theorem singularChainEval_smul_singularChainToReal (φ : singularCochain X ℝ n)
    (β : singularCochain X ℝ 0) (b : ℝ) (hβ : ∀ τ, β τ = b) (μ : singularChain X (n + 0)) :
    singularChainEval ℝ n φ (b • singularChainToReal X n μ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) n 0 φ β) μ := by
  rw [map_smul, singularChainEval_singularChainToReal, linearCombination_cochainCup_const φ β b hβ,
    smul_eq_mul]

/-- On a path-connected space a real singular cocycle of degree zero takes the same value on
all singular simplices of dimension zero. -/
theorem singularCocycles_zero_apply_eq [PathConnectedSpace X] (β : singularCocyclesB ℝ X ℝ 0)
    (τ τ' : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) :
    (β : singularCochain X ℝ 0) τ = (β : singularCochain X ℝ 0) τ' := by
  obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt τ
  obtain ⟨y, rfl⟩ := SingularSimplex.exists_vertexAt τ'
  exact mem_singularCocycles_zero_iff.1 β.2 x y (PathConnectedSpace.joined x y)

variable (R : Type w) [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- The Kronecker pairing of the class of a cocycle `φ` of degree zero with the class of a
point `x` is the value of `φ` at `x`. -/
theorem singularCohomologyB.kronecker_mk_pointClass (φ : singularCocyclesB R X A 0) (x : X) :
    singularCohomologyB.kronecker R X A 0 (Submodule.Quotient.mk φ) (pointClass R x) =
      (φ : singularCochain X A 0) (SingularSimplex.vertexAt x) := by
  unfold pointClass
  rw [singularCohomologyB.kronecker_mk_cycleClass R φ _ (isCycle_zero R _),
    singularChainComplexB.ofSimplex_eq_singularSimplexChain, singularChainEval_singularSimplexChain]
  rfl

end AlgebraicTopology
