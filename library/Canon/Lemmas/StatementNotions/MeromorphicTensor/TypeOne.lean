/-
The values of the functor of Gautam and Toledano Laredo are modules of type 1.
-/
import Canon.Lemmas.QuantumGroup.GTL.Functor
import Canon.Lemmas.QuantumGroup.GTL.LoopModule
import Canon.Lemmas.QuantumGroup.GTL.ModuleWeights
import Canon.Lemmas.QuantumGroup.GTL.Tensor.NonCongruent

/-!
# Loop modules of the functor have type `1`

## Main results

* `StatementNotions.MeromorphicTensor.isTypeOne_of_isGTLAction`
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat

namespace StatementNotions.MeromorphicTensor

open QuantumGroup QuantumGroup.GTL QuantumGroup.Yangian

universe u v

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ} {c : Bool → I → ℂ}

/-- **The loop module that the functor gives to a module of the Yangian has type `1`.** -/
theorem isTypeOne_of_isGTLAction {V : ModuleCat.{v} (Yangian C ħ)}
    {G : ModuleCat.{v} (QuantumAffine C q)} {g : V ≃ₗ[ℂ] G} (hg : IsGTLAction (q := q) C ħ c g) :
    QuantumAffine.IsTypeOne C q G := by
  have := hg.nonCongruent.1
  have hħ0 := ne_zero_of_irrational hg.irrational
  refine ⟨hg.cHalf_smul, eq_top_iff.2 fun w _ => ?_⟩
  obtain ⟨v, rfl⟩ := g.surjective w
  have hle : (⨆ μ : I → ℤ, Yangian.weightSpace C ħ V fun i => (μ i : ℂ)) ≤
      (⨆ μ : I → ℤ, QuantumAffine.weightSpace C q G μ).comap g.toLinearMap :=
    iSup_le fun μ v hv => Submodule.mem_comap.2 <|
      le_iSup (fun μ : I → ℤ => QuantumAffine.weightSpace C q G μ) μ fun i => by
        have h := eq_gtlHom (isNonCongruent_xiPoles hħ0 hg.nonCongruent) hg.q_eq hg.irrational
          hg.const (hasBoundIn_xiPoles hħ0 V) G g hg (QuantumAffine.k C q 1 i) v
        rw [gtlHom_k_apply _ _ _ _ _ hv, LinearEquiv.symm_apply_eq, map_smul] at h
        exact h
  exact hle (iSup_weightSpace_eq_top C ħ (V := V) ▸ Submodule.mem_top)

end StatementNotions.MeromorphicTensor

end
