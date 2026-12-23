/-
The normalised integral of a connected reductive group.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Integral
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalDomain
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalReducible
import Canon.Lemmas.ShortProofs.GoodLocus.RegularRepresentation

/-!
# Connected reductive groups are linearly reductive

The finite-dimensional stable subspaces of `O(G)` are representations of `G`, so they are
completely reducible, and `O(G)` has a normalised integral.

## Main results

* `ShortProofs.GoodLocus.hasStableComplements_classicalFunctions`.
* `ShortProofs.GoodLocus.exists_isNormalizedIntegral_classicalFunctions`.
-/

noncomputable section

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.ReductiveDatum.envelopingAlgebra
  ChainFactorization

namespace ShortProofs.GoodLocus

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- The representation of `U(𝔤)` on an invariant subspace of functions. -/
def subTranslate (W : Submodule ℂ (ClassicalFunctions G))
    (hW : ∀ a, ∀ f ∈ W, translate G a f ∈ W) : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ W :=
  AlgHom.ofLinearMap
    { toFun := fun a => (translate G a).restrict (hW a)
      map_add' := fun a b => LinearMap.ext fun v => Subtype.ext <| by simp
      map_smul' := fun c a => LinearMap.ext fun v => Subtype.ext <| by simp }
    (LinearMap.ext fun v => Subtype.ext <| by simp)
    fun a b => LinearMap.ext fun v => Subtype.ext <| by simp

/-- The regular comodule of `O(G)` is completely reducible. -/
theorem hasStableComplements_classicalFunctions :
    RightComodule.HasStableComplements ℂ (ClassicalFunctions G) := by
  intro W N hfin hW hN hNW
  rw [isStable_iff_forall_translate] at hW hN
  let ρ := subTranslate G W hW
  have htop : ⨆ x : Λ, weightSpace G ℂ ρ x = ⊤ := by
    refine eq_top_iff.2 fun w _ => ?_
    have h : W ≤ (⨆ x, weightSpace G ℂ ρ x).map W.subtype :=
      (le_iSup_inf_weightSpace (translate G) (iSup_weightSpace_translate G) W
        fun μ => hW _).trans (iSup_le fun x z hz => ⟨⟨z, hz.1⟩, Submodule.mem_iSup_of_mem x
          (mem_weightSpace.2 fun μ => Subtype.ext (mem_weightSpace.1 hz.2 μ)), rfl⟩)
    obtain ⟨z, hz, hzw⟩ := h w.2
    rwa [← Subtype.ext (a1 := z) (a2 := w) hzw]
  obtain ⟨M, hM, hc⟩ := exists_isCompl_stable ρ htop (W := N.comap W.subtype)
    fun a w hw => hN a w hw
  refine ⟨M.map W.subtype, (isStable_iff_forall_translate G _).2 ?_, ?_, ?_⟩
  · rintro a _ ⟨w, hw, rfl⟩
    exact ⟨ρ a w, hM a w hw, rfl⟩
  · rw [eq_bot_iff]
    rintro _ ⟨hn, w, hw, rfl⟩
    rw [Submodule.mem_bot, Submodule.disjoint_def.1 hc.disjoint w hn hw, map_zero]
  · rw [← Submodule.map_comap_eq_of_le (f := W.subtype) (p := N)
      (by rwa [Submodule.range_subtype]), ← Submodule.map_sup, hc.sup_eq_top, Submodule.map_top,
      Submodule.range_subtype]

/-- **`O(G)` has a normalised integral.** -/
theorem exists_isNormalizedIntegral_classicalFunctions :
    ∃ μ : ClassicalFunctions G →ₗ[ℂ] ℂ, RightComodule.IsNormalizedIntegral μ := by
  have := isDomain_classicalFunctions G
  exact RightComodule.exists_isNormalizedIntegral (hasStableComplements_classicalFunctions G)

end ShortProofs.GoodLocus

end
