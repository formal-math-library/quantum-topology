/-
The Poincaré dual of the class of a point of a closed connected oriented manifold.
-/
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.UnitCap

/-!
# The dual of the class of a point

On a closed connected oriented manifold, the cap product of a real cocycle of degree zero with
the fundamental class is a multiple of the fundamental class, and a class of degree zero is a
multiple of the class of a point.  Hence a class of degree zero and a class of the top degree
that are dual to each other are `a [pt]` and `a⁻¹ [M]` for a non-zero real number `a`.

The cap product is spelled out with chains: a real cycle `c` is the cap product of a cocycle
`β` with an integral cycle `μ` when every real cochain `φ` takes on `c` the value of `φ ∪ β`
on `μ`.

## Main results

* `Manifold.IsFundamentalCycle.cycleClass_singularChainToReal_eq`: the fundamental cycles of a
  closed oriented manifold have the same real homology class.
* `AlgebraicTopology.exists_cycles_eval_eq_cup_of_const`: the cap product of a constant cocycle
  `b` with a cycle `μ` exists, and its class is `b [μ]`.
* `AlgebraicTopology.homologyπ_eq_smul_cycleClass_of_eval_eq_cup`: the class of a cap product of
  a constant cocycle `b` with a cycle `μ` is `b [μ]`.
* `AlgebraicTopology.constCocycle`: the constant real cocycle of degree zero.
* `Manifold.exists_smul_of_dual_zero`: on a closed connected oriented manifold, a class `x` of
  degree zero and the cap product `y` of a cocycle `β` with a fundamental cycle are
  `x = a [pt]` and `y = b [M]`, where `a b` is the value of `β` on `x`.
-/

universe u

open CategoryTheory Simplicial Opposite Module

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- The constant real cochain of degree zero with the value `b`, as a cocycle. -/
def constCocycle (X : Type u) [TopologicalSpace X] (b : ℝ) : singularCocyclesB ℝ X ℝ 0 :=
  ⟨fun _ => b, mem_singularCocycles_zero_iff.2 fun _ _ _ => rfl⟩

/-- The values of the constant cocycle. -/
theorem constCocycle_apply (b : ℝ) (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) :
    (constCocycle X b : singularCochain X ℝ 0) τ = b :=
  rfl

/-- The cap product of the constant cochain `b` of degree zero with an integral cycle `μ`
exists, and its homology class is `b` times the real class of `μ`: there is a real cycle of
this class on which every real cochain `φ` takes the value of `φ ∪ β` on `μ`. -/
theorem exists_cycles_eval_eq_cup_of_const {μ : singularChain X (n + 0)}
    (hμ : IsCycle ℝ (singularChainComplexB ℝ X) n (singularChainToReal X n μ))
    (β : singularCochain X ℝ 0) (b : ℝ) (hβ : ∀ τ, β τ = b) :
    ∃ c : (singularChainComplexB ℝ X).cycles n,
      ((singularChainComplexB ℝ X).homologyπ n).hom c =
          b • cycleClass ℝ (singularChainComplexB ℝ X) n (singularChainToReal X n μ) ∧
        ∀ φ : singularCochain X ℝ n,
          singularChainEval ℝ n φ (((singularChainComplexB ℝ X).iCycles n).hom c) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) n 0 φ β) μ := by
  have hc : IsCycle ℝ (singularChainComplexB ℝ X) n (b • singularChainToReal X n μ) :=
    hμ.smul ℝ n b
  refine ⟨((singularChainComplexB ℝ X).sc n).moduleCatCyclesIso.inv.hom ⟨_, hc⟩, ?_, fun φ => ?_⟩
  · rw [← cycleClass_of_isCycle ℝ n _ hc, cycleClass_smul ℝ n b _ hμ]
  · rw [iCycles_moduleCatCyclesIso_inv]
    exact singularChainEval_smul_singularChainToReal φ β b hβ μ

/-- The homology class of a cap product of the constant cochain `b` of degree zero with an
integral cycle `μ` is `b` times the real class of `μ`. -/
theorem homologyπ_eq_smul_cycleClass_of_eval_eq_cup {μ : singularChain X (n + 0)}
    (hμ : IsCycle ℝ (singularChainComplexB ℝ X) n (singularChainToReal X n μ))
    (β : singularCochain X ℝ 0) (b : ℝ) (hβ : ∀ τ, β τ = b)
    (c : (singularChainComplexB ℝ X).cycles n)
    (hc : ∀ φ : singularCochain X ℝ n,
      singularChainEval ℝ n φ (((singularChainComplexB ℝ X).iCycles n).hom c) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) n 0 φ β) μ) :
    ((singularChainComplexB ℝ X).homologyπ n).hom c =
      b • cycleClass ℝ (singularChainComplexB ℝ X) n (singularChainToReal X n μ) := by
  have h1 : ((singularChainComplexB ℝ X).iCycles n).hom c = b • singularChainToReal X n μ :=
    eq_of_forall_singularChainEval_eq fun φ => by
      rw [hc, singularChainEval_smul_singularChainToReal φ β b hβ μ]
  have hcyc : IsCycle ℝ (singularChainComplexB ℝ X) n (b • singularChainToReal X n μ) :=
    hμ.smul ℝ n b
  rw [← cycleClass_smul ℝ n b _ hμ, cycleClass_of_isCycle ℝ n _ hcyc]
  congr 1
  apply (ModuleCat.mono_iff_injective ((singularChainComplexB ℝ X).iCycles n)).1 inferInstance
  rw [iCycles_moduleCatCyclesIso_inv, h1]

end AlgebraicTopology

namespace Manifold

open AlgebraicTopology
open scoped Manifold Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The fundamental cycles of a closed oriented manifold have the same real homology class,
the real fundamental class of the manifold. -/
theorem IsFundamentalCycle.cycleClass_singularChainToReal_eq [T2Space M] [CompactSpace M]
    [FiniteDimensional ℝ E] [BoundarylessManifold I M] {o : Orientation I M} {d : ℕ}
    {z z' : singularChain M (d + 1)} (hz : IsFundamentalCycle o z)
    (hz' : IsFundamentalCycle o z') :
    cycleClass ℝ (singularChainComplexB ℝ M) (d + 1) (singularChainToReal M (d + 1) z) =
      cycleClass ℝ (singularChainComplexB ℝ M) (d + 1) (singularChainToReal M (d + 1) z') := by
  rw [cycleClass_eq_cycleClass_iff ℝ (d + 1) _ _ hz.isCycle_singularChainToReal
    hz'.isCycle_singularChainToReal]
  obtain ⟨w, hw⟩ := hz'.exists_boundary_eq_sub hz
  refine ⟨singularChainToReal M (d + 1 + 1) w, ?_⟩
  rw [singularChainToReal_boundary, hw, map_sub]

/-- On a closed connected oriented manifold of dimension `d + 1` with a fundamental cycle `μ₀`
and a point `x₀`: if `y` is the cap product of the class of a real cocycle `β` of degree zero
with the class of a fundamental cycle `μ`, and the class of `β` takes the value `s` on a
homology class `x` of degree zero, then `x = a [x₀]` and `y = b [μ₀]` for real numbers `a`
and `b` with `a b = s`.  The cap product is spelled out with chains. -/
theorem exists_smul_of_dual_zero [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] [PathConnectedSpace M] {o : Orientation I M} {d : ℕ}
    {μ₀ : singularChain M (d + 1)} (hμ₀ : IsFundamentalCycle o μ₀) (x₀ : M) {s : ℝ}
    {x : (singularChainComplexB ℝ M).homology 0}
    {y : (singularChainComplexB ℝ M).homology (d + 1)}
    {μ : singularChain M (d + 1 + 0)} {β : singularCocyclesB ℝ M ℝ 0}
    (hμ : IsFundamentalCycle o μ)
    (hcap : ∃ c : (singularChainComplexB ℝ M).cycles (d + 1),
      ((singularChainComplexB ℝ M).homologyπ (d + 1)).hom c = y ∧
        ∀ φ : singularCochain M ℝ (d + 1),
          singularChainEval ℝ (d + 1) φ (((singularChainComplexB ℝ M).iCycles (d + 1)).hom c) =
            Finsupp.linearCombination ℤ
              (cochainCup (LinearMap.mul ℝ ℝ) (d + 1) 0 φ (β : singularCochain M ℝ 0)) μ)
    (hkron : singularCohomologyB.kronecker ℝ M ℝ 0 (Submodule.Quotient.mk β) x = s) :
    ∃ a b : ℝ, a * b = s ∧ x = a • pointClass ℝ x₀ ∧
      y = b • cycleClass ℝ (singularChainComplexB ℝ M) (d + 1)
        (singularChainToReal M (d + 1) μ₀) := by
  obtain ⟨c, hcy, hc⟩ := hcap
  have hβ : ∀ τ, (β : singularCochain M ℝ 0) τ =
      (β : singularCochain M ℝ 0) (SingularSimplex.vertexAt x₀) := fun τ =>
    singularCocycles_zero_apply_eq β τ _
  have hy := homologyπ_eq_smul_cycleClass_of_eval_eq_cup (μ := μ)
    hμ.isCycle_singularChainToReal (β : singularCochain M ℝ 0) _ hβ c hc
  rw [hcy, hμ.cycleClass_singularChainToReal_eq hμ₀] at hy
  have hx : x = (pointClassBasisOfPathConnected ℝ (Fin 1) x₀).repr x 0 • pointClass ℝ x₀ := by
    conv_lhs => rw [← (pointClassBasisOfPathConnected ℝ (Fin 1) x₀).sum_repr x]
    rw [Fin.sum_univ_one, pointClassBasisOfPathConnected_apply]
  refine ⟨_, _, ?_, hx, hy⟩
  have h2 := congrArg (singularCohomologyB.kronecker ℝ M ℝ 0 (Submodule.Quotient.mk β)) hx
  have h3 := (singularCohomologyB.kronecker ℝ M ℝ 0 (Submodule.Quotient.mk β)).map_smul
    ((pointClassBasisOfPathConnected ℝ (Fin 1) x₀).repr x 0) (pointClass ℝ x₀)
  have h4 := singularCohomologyB.kronecker_mk_pointClass ℝ β x₀
  rw [← hkron]
  exact ((h2.trans h3).trans (congrArg _ h4)).symm

end Manifold
