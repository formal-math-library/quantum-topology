import Canon.ClassicalLanglands.Representation.HighestWeight
import Canon.Lemmas.Comodule.ActComm
import Canon.Lemmas.Comodule.Simple
import Canon.Lemmas.Comodule.Tannaka.Corestriction
import Canon.Lemmas.MainEquivalence.Groups.IsogenyKernel

/-!
# Representations along an isogeny

The restriction of an irreducible representation along an isogeny of pinned connected reductive
groups is irreducible, and its highest weight is the image of that of the representation.

## Main results

* `MainEquivalence.simple_corestrict_of_injective`: the same for surjective maps of groups.
* `MainEquivalence.simple_corestrict_of_isIsogeny`
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra
open scoped TensorProduct

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {X₁ X₂ : Type u} [AddCommGroup X₁] [Module.Free ℤ X₁] [Module.Finite ℤ X₁]
  [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂] {φ : H₂ →ₐc[k] H₁} {f : X₂ →+ X₁}

/-- **Irreducible representations restrict to irreducible ones** along surjective maps of groups,
and highest weights go to highest weights if the map carries the Borel subgroup to the Borel
subgroup and the torus to the torus. -/
theorem simple_corestrict_of_injective {P₁ : BorelTorus k H₁ X₁} {P₂ : BorelTorus k H₂ X₂}
    (hφ : Function.Injective φ) (hB : ∀ a ∈ P₂.borel, φ a ∈ P₁.borel)
    (hT : ∀ a, P₁.torus (φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (P₂.torus a))
    {V : FDComod.{u, u} k H₂} (hV : Simple V) {μ : X₂} (hμ : P₂.IsHighestWeight V μ) :
    Simple ((FDComod.corestrict φ.toCoalgHom).obj V) ∧
      P₁.IsHighestWeight ((FDComod.corestrict φ.toCoalgHom).obj V) (f μ) := by
  obtain ⟨L, ⟨hL, hL'⟩, hw⟩ := hμ
  refine ⟨?_, L, ⟨hL, fun v hv => ?_⟩, fun v hv => ?_⟩
  · have : Nontrivial V :=
      Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero (FDComod.finrank_ne_zero_of_simple V))
    obtain ⟨s, hs⟩ := φ.toCoalgHom.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 hφ)
    refine FDComod.simple_of_forall_act_stable (FDComod.corestrictObj φ.toCoalgHom V) fun W hW =>
      FDComod.eq_bot_or_eq_top_of_simple V W fun ψ w hw => ?_
    have := hW (ψ ∘ₗ s) w hw
    rwa [FDComod.act_corestrictObj, LinearMap.comp_assoc, hs, LinearMap.comp_id] at this
  · obtain ⟨t, ht⟩ := hL' v hv
    let q : H₂ ⧸ P₂.borel →ₐ[k] H₁ ⧸ P₁.borel :=
      Ideal.quotientMapₐ P₁.borel (φ : H₂ →ₐ[k] H₁) hB
    refine ⟨q.toLinearMap.lTensor L t, Eq.trans ?_
      ((congrArg (q.toLinearMap.lTensor V) ht).trans ?_)⟩
    · exact DFunLike.congr_fun ((LinearMap.rTensor_comp_lTensor ..).trans
        (LinearMap.lTensor_comp_rTensor ..).symm) t
    · change q.toLinearMap.lTensor V (LinearMap.lTensor V _ (V.coact v)) =
        LinearMap.lTensor V _ (φ.toCoalgHom.toLinearMap.lTensor V (V.coact v))
      rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
      rfl
  · have h₁ := congrArg ((AddMonoidAlgebra.mapDomainBialgHom k f).toCoalgHom.toLinearMap.lTensor V)
      (FDComod.mem_weightSpace.1 (hw hv))
    refine FDComod.mem_weightSpace.2 (Eq.trans ?_ (h₁.trans ?_))
    · change LinearMap.lTensor V _ (φ.toCoalgHom.toLinearMap.lTensor V (V.coact v)) = _
      rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
      exact congrArg (LinearMap.lTensor V · (V.coact v)) (LinearMap.ext hT)
    · exact (LinearMap.lTensor_tmul ..).trans
        (congrArg _ (AddMonoidAlgebra.mapDomainBialgHom_single ..))

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
  {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂}

/-- **Irreducible representations restrict to irreducible ones along an isogeny**, and their highest
weights correspond. -/
theorem simple_corestrict_of_isIsogeny (h : IsIsogeny P₁ P₂ φ f) (h₂ : IsReductive k H₂)
    (h₁ : IsReductive k H₁) {V : FDComod.{u, u} k H₂} (hV : Simple V) {μ : X₂}
    (hμ : P₂.toBorelTorus.IsHighestWeight V μ) :
    Simple ((FDComod.corestrict φ.toCoalgHom).obj V) ∧ P₁.toBorelTorus.IsHighestWeight
      ((FDComod.corestrict φ.toCoalgHom).obj V) (f μ) :=
  simple_corestrict_of_injective (h.injective_hom h₁ h₂) (fun a => (h.mem_borel a).2) h.torus_apply
    hV hμ

end MainEquivalence

end
