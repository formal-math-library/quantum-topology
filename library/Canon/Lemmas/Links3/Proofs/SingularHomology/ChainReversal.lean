import Canon.Lemmas.AlgebraicTopology.CapReversal
import Canon.Lemmas.SingularHomology.ChainModule
import Canon.Published3.SingularHomology.ChainReversal

/-!
# The reversal of singular chains

The proofs reverse the vertices of singular chains given as combinations of singular simplices, the
official chain map is one of the singular chain complex.  Under the identification of the two kinds
of chains they agree.

## Main result

* `chainReversal_eq`: the two reversals of a chain.
-/

open AlgebraicTopology SingularSimplex Simplicial

namespace Published3.Links.ChainReversal

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The two reversals of a singular simplex agree. -/
theorem pull_rev {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    pull n (rev n) σ = SingularHomology.reverseSimplex σ := by
  have h : clamp n n (rev n) = Fin.rev := by
    funext i
    apply Fin.ext
    rw [clamp_val, Fin.val_rev, rev]
    omega
  rw [pull, h]
  rfl

/-- **The reversals of singular chains** agree. -/
theorem chainReversal_eq {n : ℕ} (c : (singularChainComplexB ℤ X).X n) :
    singularChainLinearEquivFinsupp ℤ X n (((SingularHomology.chainReversal ℤ X).f n).hom c) =
      reversalChain n (singularChainLinearEquivFinsupp ℤ X n c) := by
  refine LinearMap.congr_fun (singularChain_linearMap_ext ℤ
    (f := (singularChainLinearEquivFinsupp ℤ X n).toLinearMap.comp
      ((SingularHomology.chainReversal ℤ X).f n).hom)
    (g := (reversalChain n).comp (singularChainLinearEquivFinsupp ℤ X n).toLinearMap)
    fun σ => ?_) c
  have h : ((SingularHomology.chainReversal ℤ X).f n).hom (singularSimplexChain ℤ σ) =
      revSign n • singularSimplexChain ℤ (SingularHomology.reverseSimplex σ) := by
    have := congrArg (fun f => f.hom (ULift.up 1 : ULift.{u} ℤ))
      (SingularHomology.ι_reversalHom ℤ σ)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul,
      LinearMap.smul_apply] at this
    exact this
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h, map_zsmul,
    singularChainLinearEquivFinsupp_singularSimplexChain, reversalChain,
    Finsupp.linearCombination_single, reversal, pull_rev, one_smul]

end Published3.Links.ChainReversal
