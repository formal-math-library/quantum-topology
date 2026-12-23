/-
Right quasi-identities and passes of any twists of the right identity sectors.
-/
import Canon.Lemmas.Supplements.ConformalNets.LeftMoves

/-!
# Right quasi-identities and passes

The mirror image of the left ones: the unit isomorphism of Connes fusion for the right gap unit,
moved above and below by the black elements that carry given twists of the right identity sectors to
the collapse of the gap units, is the right quasi-identity of the twists, and the pass of the moved
twists is the pass through it.

## Main definitions

* `Supplements.ConformalNets.RightMoves`: twists moved to the collapse of the gap units.
* `Supplements.ConformalNets.RightMoves.move`: the elements that move them.

## Main results

* `Supplements.ConformalNets.RightMoves.isRightQuasiIdentity`: the quasi-identities.
* `Supplements.ConformalNets.RightMoves.isPassAlong`: the passes.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet ConformalNet.BiInterval FieldTheoryResults.ConformalNets
open AdditionalLemmas.ConformalNets FurtherTheory.ConformalNets

noncomputable section

namespace Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The twists `u` of the vacuum sectors into the right identity sectors, moved by black elements to
twists through the collapse of the chosen gap units. -/
structure RightMoves (C : Choices) (u : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
    (C.op.vacuum D).sector.space ≃ₗᵢ[ℂ] (C.op.rightUnit D).sector.space) where
  /-- The interval of the elements. -/
  K : Interval
  /-- It lies in the upper black quarter. -/
  zero_lt_lo : 0 < K.lo
  /-- It lies in the upper black quarter. -/
  hi_lt_one : K.hi < 1
  /-- The elements. -/
  element : ∀ B : FiniteNet, (B.net.alg K).Elements
  /-- The moved twists. -/
  twist : ∀ {A B : FiniteNet} (D : Defect A B),
    (C.op.standard D).space ≃ₗᵢ[ℂ] (C.op.rightUnit D).sector.space
  /-- They go through the collapse of the gap units. -/
  isRightTwist : C.op.IsRightTwist C.rightConversion.isGapCollapse_collapse twist
  /-- They are the given ones after the elements. -/
  twist_eq : ∀ {A B : FiniteNet} (D : Defect A B) z, twist D z =
    u D (C.op.vacuumIso D ((C.op.standard D).rep
      (D.net.black (BlackEmb.incl zero_lt_lo hi_lt_one.le) (element B)) z))

namespace RightMoves

variable {C : Choices} {u : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
    (C.op.vacuum D).sector.space ≃ₗᵢ[ℂ] (C.op.rightUnit D).sector.space} (M : RightMoves C u)
  {A B : FiniteNet} {D E : Defect A B} {c : ℝ → ℝ} {hc : IsGapCollapse c}

/-- The element that moves the twist of a defect. -/
def move (D : Defect A B) : (D.net.alg standard).Elements :=
  D.net.black (BlackEmb.incl M.zero_lt_lo M.hi_lt_one.le) (M.element B)

/-- The moved twist is the given one after the element. -/
theorem twist_move (D : Defect A B) (z : (C.op.standard D).space) :
    M.twist D z = u D (C.op.vacuumIso D ((C.op.standard D).rep (M.move D) z)) :=
  M.twist_eq D z

/-- The element that moves a twist is unitary. -/
theorem move_mem_unitary (hu : IsRightTwist C.op hc (u D)) :
    M.move D ∈ unitary (D.net.alg standard).Elements :=
  let ⟨_, _, hγ, _⟩ := hu
  let ⟨_, _, hα, _⟩ := M.isRightTwist D
  (conversion_of_reading hα hγ (M.twist_move D)).1

/-- **The map of vacuum sectors along the collapse of the twists** undoes the quasi-identity of the
vacuum sector, moved by the element. -/
theorem exists_isClosingMap (hu : IsRightTwist C.op hc (u D))
    {R : (C.op.vacuum D).sector.space ≃ₗᵢ[ℂ]
      (C.op.vacuum (C.op.comp D (Defect.identity B))).sector.space}
    (hR : IsSecondUnit (X := (C.op.vacuum D).sector.firstBimodule)
      (Y := (C.op.vacuum (Defect.identity B)).sector.secondBimodule) (C.rightGapUnit B)
      (C.presentation D (Defect.identity B)).product (C.presentation D (Defect.identity B)).iso R) :
    ∃ k, IsClosingMap C.op (u D) k ∧
      ∀ z, k (R (C.op.vacuumIso D z)) = C.op.vacuumIso D ((C.op.standard D).rep (M.move D)
        (((C.op.standard D).right (star (M.move D))).unop z)) := by
  obtain ⟨γ, hγ, hγl, -⟩ := hu
  obtain ⟨α, hα, hαl, -⟩ := M.isRightTwist D
  obtain ⟨hx, hxα⟩ := conversion_of_reading hαl hγl (M.twist_move D)
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (C.op.standard (C.op.comp D (Defect.identity B)))
    (C.op.standard D) α hα.1
  obtain ⟨hU, hp⟩ := C.isPositive D (Defect.identity B)
  exact exists_isClosingMap_moved hγ.1 hγl hx hxα hW
    (quasi_vacuum_right C.rightConversion.isGapCollapse_collapse C.rightConversion.collapse_id
      (C.isGapUnitRight B) hU hp (C.gapUnit_cone B) hα hW hR)

/-- The elements of the nets that move the twists are unitary. -/
theorem element_mem_unitary
    (hu : ∀ {A B : FiniteNet} (D : Defect A B), IsRightTwist C.op hc (u D)) (B : FiniteNet) :
    M.element B ∈ unitary (B.net.alg M.K).Elements :=
  mem_unitary_of_map_mem ((Defect.identity B).net.black_oriented _) (B.net.map_injective _)
    (M.move_mem_unitary (hu (Defect.identity B)))

variable {Φ : ℝ → ℝ} (hΦ : Sector.IsRightCollapse Φ) (hu : ∀ {A B : FiniteNet} (D : Defect A B),
    IsRightTwist C.op (isGapCollapse_of_isLeftCollapse hΦ) (u D))

include hu

/-- **The moved quasi-identity is the right quasi-identity** for the collapse of the twists. -/
theorem isRightQuasiIdentity {H : DefectSector D E}
    {Ψ : (C.op.whiskerRight H (Defect.identity B)).sector.space ≃ₗᵢ[ℂ] H.sector.space}
    (hΨ : IsTranslatedQuasi (C.rightGapUnit B) (M.move D) (M.move E) H Ψ) :
    IsRightQuasiIdentity C.op Φ H Ψ := by
  obtain ⟨γ, hγ, hγl, -⟩ := hu D
  obtain ⟨δ, hδ, hδl, -⟩ := hu E
  obtain ⟨α, hα, hαl, -⟩ := M.isRightTwist D
  obtain ⟨β, hβ, hβl, -⟩ := M.isRightTwist E
  obtain ⟨-, hxα⟩ := conversion_of_reading hαl hγl (M.twist_move D)
  obtain ⟨hx', hxβ⟩ := conversion_of_reading hβl hδl (M.twist_move E)
  obtain ⟨h₁, h₂⟩ :=
    hΨ.intertwines C.rightConversion.collapse_id (C.isGapUnitRight B) hα hβ hxα hx' hxβ
  obtain ⟨Q, hQ, hΨQ⟩ := hΨ
  refine ⟨hΦ, ⟨γ, δ, isRightCollapseIso hΦ hγ, isRightCollapseIso hΦ hδ, h₁, h₂⟩, C.rightGapUnit B,
    M.K, BlackEmb.incl M.zero_lt_lo M.hi_lt_one.le, M.element B,
    ⟨isTurnedVacuum_of_turn (C.rightGapUnit_turn B), (C.isGapUnitRight B).1⟩,
    M.element_mem_unitary hu B, fun ξ w => ?_⟩
  refine (congrArg Ψ (hQ ξ w).symm).trans ((hΨQ _).trans ?_)
  exact congrArg (fun y => H.sector.upper _ isUpper_standard (M.move D)
    ((H.sector.toBimodule.right y).unop (ξ.1 w)))
      ((E.net.black_oriented _).map_star (M.element B)).symm

/-- **The pass of the moved twists is the pass** through the quasi-identity and the given twists. -/
theorem isPassAlong {H : DefectSector D E}
    {f : (⟨A, B, _, _, C.op.vertical (C.op.whiskerRight H (Defect.identity B)) (C.op.rightUnit E)⟩ :
      SectorObj) ≅ ⟨A, B, _, _, C.op.vertical (C.op.rightUnit D) H⟩}
    (hf : IsRightPassIso C.op H (C.rightGapUnit B) (C.presentation E (Defect.identity B))
      (M.twist D) (M.twist E) f) :
    ∃ q, IsRightQuasiIdentity C.op Φ H q ∧ IsPassAlong C.op (u D) (u E) q f := by
  obtain ⟨hf₁, hf₂, v, P, ⟨R, hR, hv⟩, ⟨Q, Υ₁, Υ₂, hQ, h₁, h₂, hP⟩, hf⟩ := hf
  obtain ⟨_, _, _, hγ⟩ := hu D
  obtain ⟨_, _, _, hα⟩ := M.isRightTwist D
  obtain ⟨_, _, _, hα'⟩ := M.isRightTwist E
  obtain ⟨Ψ, hΨ⟩ := exists_movedUnitary H Q (M.move_mem_unitary (hu D)) (M.move_mem_unitary (hu E))
  obtain ⟨k, hk, hkR⟩ := M.exists_isClosingMap (hu E) hR
  exact ⟨_, M.isRightQuasiIdentity hΦ hu ⟨Q, hQ, hΨ⟩,
    isPass_of_moved (M.twist_move D) (M.twist_move E) (fun _ => hγ _) hα hα' hv h₁ h₂ ⟨hf₁, hf₂⟩
      (fun η => (hf _).trans (hP η)) hΨ hk hkR⟩

end RightMoves

end Supplements.ConformalNets

end
