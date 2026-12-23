import Canon.Lemmas.MainEquivalence.Groups.IsogenyKernel
import Canon.Lemmas.SatakeTheory.Unique.SimpleScalars
import Canon.Lemmas.Comodule.GradingTwist

/-!
# Weights of representations that the kernel of an isogeny sees

Let `φ : G₁ ⟶ G₂` be an isogeny of reductive groups with map `f` of characters of the tori.  A
character `μ` of the torus of `G₁` that does not come from the torus of `G₂` is a weight of an
irreducible representation of `G₁`, and none of its weights come from the torus of `G₂`.

## Main results

* `MainEquivalence.IsIsogeny.exists_simple_weightSpace`
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra

namespace MainEquivalence.IsIsogeny

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {X₁ X₂ : Type u} [AddCommGroup X₁]
  [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]
  {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {φ : H₂ →ₐc[k] H₁} {f : X₂ →+ X₁}
  [ConnectedSpace (PrimeSpectrum H₁)]

/-- A character that does not come from the second torus is a weight of an irreducible
representation without weights from the second torus. -/
theorem exists_simple_weightSpace (h₁ : IsReductive k H₁) (h : IsIsogeny P₁ P₂ φ f) {μ : X₁}
    (hμ : μ ∉ f.range) : ∃ (V : FDComod k H₁) (_ : Simple V) (x : V), x ≠ 0 ∧
      x ∈ FDComod.weightSpace P₁.torus V μ ∧ ∀ α, FDComod.weightSpace P₁.torus V (f α) = ⊥ := by
  have : Algebra.Smooth k H₁ := h₁.1
  have : TensorCat.IsSemisimple (FDComod k H₁) :=
    ⟨fun N => (h₁.isActSemisimple N).isSemisimpleObject⟩
  obtain ⟨M, hM⟩ := FDComod.exists_weightSpace_ne_bot P₁.torus_surjective μ
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
  obtain ⟨n, S, i, p, hS, hip⟩ := SatakeTheory.exists_simple_sum M
  obtain ⟨l, hl⟩ : ∃ l, FDComod.Hom.toLinearMap (p l) x ≠ 0 := by
    by_contra! h₀
    refine hx₀ ((LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap hip) x).symm.trans ?_)
    rw [FDComod.toLinearMap_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun l _ =>
      (congrArg (FDComod.Hom.toLinearMap (i l)) (h₀ l)).trans (map_zero _)
  have hl' := FDComod.map_mem_weightSpace P₁.torus (p l) hx
  refine ⟨S l, hS l, _, hl, hl', fun α => ?_⟩
  obtain h₀ | h₀ := h.iSup_weightSpace_eq h₁ (S l) (hS l)
  · exact le_bot_iff.1 (h₀ ▸ le_iSup (fun α => FDComod.weightSpace P₁.torus (S l) (f α)) α)
  · have hle : ⨆ α, FDComod.weightSpace P₁.torus (S l) (f α) ≤
        ⨆ ν, ⨆ (_ : ν ≠ μ), FDComod.weightSpace P₁.torus (S l) ν :=
      iSup_le fun α => le_iSup₂_of_le (f α) (fun h => hμ ⟨α, h⟩) le_rfl
    exact absurd (Submodule.disjoint_def.1 (FDComod.iSupIndep_weightSpace P₁.torus (S l) μ) _ hl'
      (hle (h₀.ge Submodule.mem_top))) hl

end MainEquivalence.IsIsogeny

end
