/-
Commuting semisimple pairs of a classical group near pairs whose second member has finite order.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.FrameDecomposition
import Canon.Lemmas.StatementNotions.CommutingPairs.FiniteOrderDensity
import Canon.Lemmas.StatementNotions.CommutingPairs.Frame
import Canon.Lemmas.StatementNotions.CommutingPairs.FundamentalWeights
import Canon.Lemmas.StatementNotions.CommutingPairs.RegularStabiliser
import Canon.Lemmas.StatementNotions.SurfaceRelations.ReductiveGroup

/-!
# Points of finite order in a classical group

Let a connected reductive group and a root of unity `q` satisfy the standing assumption. The
conjugates of the points of the torus whose order is finite and prime to the order of `q` are dense
enough for commuting pairs of semisimple points
(`StatementNotions.CommutingPairs.exists_torus_forall_exists_conj`).
-/

open AffineGroup QuantumGroup ChainFactorization ShortProofs.GoodLocus
open QuantumGroup.ReductiveDatum.envelopingAlgebra
open HopfAlgebra hiding Points

namespace StatementNotions.CommutingPairs

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The points of finite order prime to the order of `q` of the torus of the weights are dense
enough for commuting pairs. -/
theorem exists_torus_forall_exists_conj (hGq : SatisfiesRootOfUnityAssumption G q) :
    ∃ φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ,
      (∀ M (hM : isGroupRep G M) (ψ : Module.Dual ℂ M.V) (x : Λ), ∀ v ∈ weightSpace G ℂ M.ρ x,
        φ₀ (coeffAt hM ψ v) = AddMonoidAlgebra.single x (ψ v)) ∧
      ∀ s t : Points ℂ (ClassicalFunctions G) ℂ, Commute s t →
        Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) s.hom) →
        Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) t.hom) →
        ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
          (φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ X), IsFixedTorus s t φ →
        ∃ τ₁, ∀ τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ,
          (∃ m, 0 < m ∧ m.Coprime (orderOf q) ∧ τ ^ m = 1) →
          t * torusPoints φ τ₁ * torusPoints φ τ ∈ {y | ∃ g τ₀,
            (∃ m, 0 < m ∧ m.Coprime (orderOf q) ∧ τ₀ ^ m = 1) ∧
              y = g * torusPoints φ₀ τ₀ * g⁻¹} := by
  classical
  obtain ⟨φ₀, hφ₀, ⟨T⟩⟩ := exists_triangularFrame G
  obtain ⟨N, hN, hNq, hG⟩ := exists_coroot_eq_mul hGq
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  obtain ⟨F⟩ := T.nonempty_rootDecomposition
  have hH : IsReductive ℂ (ClassicalFunctions G) :=
    SatakeCategory.isReductive_of_isActSemisimple
      (SurfaceRelations.isActSemisimple_of_hasStableComplements
        (hasStableComplements_classicalFunctions G))
  exact ⟨φ₀, hφ₀, fun s t hst _ ht X _ _ _ φ hφ => exists_forall_exists_conj F hH hN hNq
    (fun w hw y hy hreg => pow_eq_one_of_regular hG hw hy hreg) hst ht hφ⟩

end StatementNotions.CommutingPairs
