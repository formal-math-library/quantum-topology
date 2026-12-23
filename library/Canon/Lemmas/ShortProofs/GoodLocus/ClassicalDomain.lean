/-
The coordinate ring of a connected reductive group is a domain.
-/
import Canon.ChainFactorization.ClassicalFunctions
import Canon.Lemmas.ShortProofs.GoodLocus.DualDomain

/-!
# `O(G)` is a domain

`O(G)` lies in the dual of the enveloping algebra, which is a domain.

## Main results

* `ShortProofs.GoodLocus.isDomain_classicalFunctions`.
-/

noncomputable section

open WithConv QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.ReductiveDatum.envelopingAlgebra

namespace ShortProofs.GoodLocus

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- **`O(G)` is a domain.** -/
theorem isDomain_classicalFunctions : IsDomain (ChainFactorization.ClassicalFunctions G) := by
  let L := LinearMap.range (ιLinear G ℂ)
  have : NoZeroDivisors (WithConv (G.envelopingAlgebra ℂ →ₗ[ℂ] ℂ)) := by
    refine noZeroDivisors_withConv (L := L) ?_ ?_ (adjoin_range_ιLinear G ℂ)
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      exact ⟨⁅x, y⁆, ι_lie G ℂ x y⟩
    · rintro _ ⟨x, rfl⟩
      exact comul_ι G ℂ x
  let P := ChainFactorization.isGroupRep G
  have : Nontrivial (WithConv (G.envelopingAlgebra ℂ →ₗ[ℂ] ℂ)) := ⟨⟨1, 0, fun h => by
    have h1 := LinearMap.congr_fun (congrArg ofConv h) 1
    simp at h1⟩⟩
  have : IsDomain (WithConv (G.envelopingAlgebra ℂ →ₗ[ℂ] ℂ)) := NoZeroDivisors.to_isDomain _
  exact inferInstanceAs (IsDomain (Hopf.FDRep.coeffSubalgebra P))

end ShortProofs.GoodLocus

end
