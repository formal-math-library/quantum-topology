/-
The functors of identity sectors do not depend on the collapse of the gap.
-/
import Canon.Lemmas.Supplements.ConformalNets.GivenIdentities
import Canon.Lemmas.FurtherNotions.ConformalNets.UnitFunctors

/-!
# Functors of identity sectors along two collapses

Two collapses of the gap differ by a diffeomorphism supported inside the white part, whose
implementers can be chosen naturally in isomorphisms of nets. So a functor of identity sectors along
one collapse is one along any other, and all functors of identity sectors are naturally isomorphic.

## Main results

* `Supplements.ConformalNets.exists_isLeftUnitFunctor`,
  `Supplements.ConformalNets.exists_isRightUnitFunctor`: the collapse can be changed.
* `Supplements.ConformalNets.exists_iso_leftUnitFunctor`,
  `Supplements.ConformalNets.exists_iso_rightUnitFunctor`: the functors are unique up to natural
  isomorphisms over the identities of the defects.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets FurtherNotions.ConformalNets
open BiInterval (standard)

noncomputable section

namespace Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {O : FieldTheoryResults.ConformalNets.Operations} {Φ Ψ : ℝ → ℝ} {F G : DefectObj ⥤ SectorObj}

section Left

variable {u v : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
  (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}

/-- **A functor of left identity sectors along one collapse is one along any other.** -/
theorem exists_isLeftUnitFunctor (hF : IsLeftUnitFunctor O Φ u F) (hΨ : Sector.IsLeftCollapse Ψ) :
    ∃ v, IsLeftUnitFunctor O Ψ v F := by
  obtain ⟨K, hlo, hhi, a, v, hα, hv, hvu⟩ := exists_moved_left (isGapCollapse_of_isLeftCollapse hΨ)
    (isLeftTwist_standard (isLeftTwist_of_isLeftUnitFunctor hF))
  refine ⟨_, hΨ, (O.isLeftUnitFunctor hΨ hv).twist.1, fun {A A' B B' D D'} f => ?_⟩
  obtain ⟨k, κ, g, hX, hY, hk, hku, hkl, hκ, hg, hkv⟩ := hF.twist.2 f
  refine ⟨k, κ, g, hX, hY, hk, hku, hkl, hκ, hg, fun ξ => ?_⟩
  obtain ⟨-, -, -, W, hW, hgW⟩ := hg
  obtain ⟨z, rfl⟩ := (O.vacuumIso D).surjective ξ
  have hf := (f.iso.natural_white (I := standard) (BiInterval.WhiteEmb.incl hlo.le hhi) (a A)).trans
    (congrArg (D'.net.white _) (hα f.src))
  have h₁ := (congrArg (v D) ((O.vacuumIso D).symm_apply_apply z)).trans (hvu D z)
  have h₂ := (congrArg (fun y => v D' ((O.vacuumIso D').symm y)) (hgW z)).trans
    ((congrArg (v D') ((O.vacuumIso D').symm_apply_apply (W z))).trans (hvu D' (W z)))
  refine (congrArg k.toCLM h₁).trans ((hkv _).trans (Eq.trans ?_ h₂.symm))
  refine congrArg (u D') ((hgW _).trans (congrArg (O.vacuumIso D') ((hW.1 _ z).trans ?_)))
  exact congrArg (fun x => (O.standard D').rep x (W z)) hf

/-- **There is one functor of left identity sectors**, up to natural isomorphisms over the
identities of both defects: it depends neither on the collapse of the gap nor on the
identifications. -/
theorem exists_iso_leftUnitFunctor (hF : IsLeftUnitFunctor O Φ u F)
    (hG : IsLeftUnitFunctor O Ψ v G) :
    ∃ τ : F ≅ G, ∀ X, (∃ h, SectorObj.upperFunctor.map (τ.hom.app X) = eqToHom h) ∧
      ∃ h, SectorObj.lowerFunctor.map (τ.hom.app X) = eqToHom h :=
  (exists_isLeftUnitFunctor hF hG.isCollapse).elim fun _ h => exists_iso_of_isLeftUnitFunctor h hG

end Left

section Right

variable {u v : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
  (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}

/-- **A functor of right identity sectors along one collapse is one along any other.** -/
theorem exists_isRightUnitFunctor (hF : IsRightUnitFunctor O Φ u F)
    (hΨ : Sector.IsRightCollapse Ψ) : ∃ v, IsRightUnitFunctor O Ψ v F := by
  obtain ⟨_, hu⟩ := exists_isRightTwist hF
  obtain ⟨K, hlo, hhi, a, v, hα, hv, hvu⟩ :=
    exists_moved_right (isGapCollapse_of_isLeftCollapse hΨ) (isRightTwist_standard hu)
  obtain ⟨l, r, h, hlr, -⟩ := (O.isRightUnitFunctor hΨ hv).exists_twist
  refine ⟨_, l, r, h, hlr, fun {A A' B B' D D'} f => ?_⟩
  obtain ⟨-, -, -, -, hF⟩ := hF.exists_twist
  obtain ⟨k, κ, g, hX, hY, hk, hku, hkl, hκ, hg, hkv⟩ := hF f
  refine ⟨k, κ, g, hX, hY, hk, hku, hkl, hκ, hg, fun ξ => ?_⟩
  obtain ⟨-, -, -, W, hW, hgW⟩ := hg
  obtain ⟨z, rfl⟩ := (O.vacuumIso D).surjective ξ
  have hf := (f.iso.natural_black (I := standard) (BiInterval.BlackEmb.incl hlo hhi.le) (a B)).trans
    (congrArg (D'.net.black _) (hα f.tgt))
  have h₁ := (congrArg (v D) ((O.vacuumIso D).symm_apply_apply z)).trans (hvu D z)
  have h₂ := (congrArg (fun y => v D' ((O.vacuumIso D').symm y)) (hgW z)).trans
    ((congrArg (v D') ((O.vacuumIso D').symm_apply_apply (W z))).trans (hvu D' (W z)))
  refine (congrArg k.toCLM h₁).trans ((hkv _).trans (Eq.trans ?_ h₂.symm))
  refine congrArg (u D') ((hgW _).trans (congrArg (O.vacuumIso D') ((hW.1 _ z).trans ?_)))
  exact congrArg (fun x => (O.standard D').rep x (W z)) hf

/-- **There is one functor of right identity sectors**, up to natural isomorphisms over the
identities of both defects: it depends neither on the collapse of the gap nor on the
identifications. -/
theorem exists_iso_rightUnitFunctor (hF : IsRightUnitFunctor O Φ u F)
    (hG : IsRightUnitFunctor O Ψ v G) :
    ∃ τ : F ≅ G, ∀ X, (∃ h, SectorObj.upperFunctor.map (τ.hom.app X) = eqToHom h) ∧
      ∃ h, SectorObj.lowerFunctor.map (τ.hom.app X) = eqToHom h := by
  obtain ⟨-, -, ⟨hΨ, -⟩, -⟩ := hG.exists_twist
  exact (exists_isRightUnitFunctor hF hΨ).elim fun _ h => exists_iso_of_isRightUnitFunctor h hG

end Right

end Supplements.ConformalNets

end
