/-
Left quasi-identities and passes of any twists of the left identity sectors.
-/
import Canon.Lemmas.AdditionalLemmas.ConformalNets.TurnedVacuum
import Canon.Lemmas.Supplements.ConformalNets.CollapseValues
import Canon.Lemmas.Supplements.ConformalNets.MovedTwists
import Canon.Lemmas.Supplements.ConformalNets.QuasiVacuum
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.IdentityCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.VacuumFusionExists
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.PassLeft

/-!
# Left quasi-identities and passes

The unit isomorphism of Connes fusion for the chosen gap units, moved above and below by the white
elements that carry given twists of the left identity sectors to the collapse of the gap units, is
the left quasi-identity of the twists, and the pass of the moved twists is the pass through it.

## Main definitions

* `Supplements.ConformalNets.LeftMoves`: twists moved to the collapse of the gap units.
* `Supplements.ConformalNets.LeftMoves.move`: the elements that move them.

## Main results

* `Supplements.ConformalNets.LeftMoves.isLeftQuasiIdentity`: the quasi-identities.
* `Supplements.ConformalNets.LeftMoves.isPassAlong`: the passes.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet ConformalNet.BiInterval FieldTheoryResults.ConformalNets
open AdditionalLemmas.ConformalNets FurtherTheory.ConformalNets

noncomputable section

namespace Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

section Fusion

variable (C : Choices) (Ω : VacuumFusion C.op) {A B C' : FiniteNet}

/-- The `1 ⊠ 1` isomorphism is a unitary, and the chosen presentation on products of vectors. -/
theorem exists_hom_unitary (D : Defect A B) (E : Defect B C') :
    ∃ W : (C.op.whiskerRight (C.op.vacuum D) E).sector.space ≃ₗᵢ[ℂ]
        (C.op.vacuum (C.op.comp D E)).sector.space,
      (∀ v, (Ω.hom D E).toCLM v = W v) ∧
        ∀ ξ η, W ((C.op.rightFusion (C.op.vacuum D) E).iso
          ((C.op.rightFusion (C.op.vacuum D) E).product.tmul ξ η)) =
            (C.presentation D E).iso ((C.presentation D E).product.tmul ξ η) := by
  obtain ⟨Ω', h⟩ := exists_vacuumFusion C
  obtain ⟨W, hv, hW⟩ := C.exists_unitary_expandRight D E
  let i := (C.op.rightFusion (C.op.vacuum D) E).iso
  refine ⟨i.symm.trans W, fun v => ?_, fun ξ η =>
    (congrArg W (i.symm_apply_apply _)).trans (hW ξ η)⟩
  obtain ⟨v, rfl⟩ := i.surjective v
  exact (congrArg (fun f => SectorHom.toCLM f (i v))
    (((Ω.isPositiveUnitary_iff D E _).1 (Ω'.isPositiveUnitary D E)).symm.trans (h D E))).trans
      ((hv v).trans (congrArg W (i.symm_apply_apply v)).symm)

/-- The `1 ⊠ 1` isomorphism is the chosen presentation on products of vectors. -/
theorem hom_tmul (D : Defect A B) (E : Defect B C') (ξ η) :
    (Ω.hom D E).toCLM ((C.op.rightFusion (C.op.vacuum D) E).iso
        ((C.op.rightFusion (C.op.vacuum D) E).product.tmul ξ η)) =
      (C.presentation D E).iso ((C.presentation D E).product.tmul ξ η) :=
  let ⟨_, hv, hW⟩ := exists_hom_unitary C Ω D E
  (hv _).trans (hW ξ η)

end Fusion

/-- The twists `u` of the vacuum sectors into the left identity sectors, moved by white elements to
twists through the collapse of the chosen gap units. -/
structure LeftMoves (C : Choices) (u : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
    (C.op.vacuum D).sector.space ≃ₗᵢ[ℂ] (C.op.leftUnit D).sector.space) where
  /-- The interval of the elements. -/
  K : Interval
  /-- It lies in the upper white quarter. -/
  neg_one_lt : -1 < K.lo
  /-- It lies in the upper white quarter. -/
  hi_lt_zero : K.hi < 0
  /-- The elements. -/
  element : ∀ A : FiniteNet, (A.net.alg K).Elements
  /-- The moved twists. -/
  twist : ∀ {A B : FiniteNet} (D : Defect A B),
    (C.op.standard D).space ≃ₗᵢ[ℂ] (C.op.leftUnit D).sector.space
  /-- They go through the collapse of the gap units. -/
  isLeftTwist : C.op.IsLeftTwist C.leftConversion.isGapCollapse_collapse twist
  /-- They are the given ones after the elements. -/
  twist_eq : ∀ {A B : FiniteNet} (D : Defect A B) z, twist D z =
    u D (C.op.vacuumIso D ((C.op.standard D).rep
      (D.net.white (WhiteEmb.incl neg_one_lt.le hi_lt_zero) (element A)) z))

namespace LeftMoves

variable {C : Choices} {u : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
    (C.op.vacuum D).sector.space ≃ₗᵢ[ℂ] (C.op.leftUnit D).sector.space} (M : LeftMoves C u)
  {A B : FiniteNet} {D E : Defect A B} {c : ℝ → ℝ} {hc : IsGapCollapse c}

/-- The element that moves the twist of a defect. -/
def move (D : Defect A B) : (D.net.alg standard).Elements :=
  D.net.white (WhiteEmb.incl M.neg_one_lt.le M.hi_lt_zero) (M.element A)

/-- The moved twist is the given one after the element. -/
theorem twist_move (D : Defect A B) (z : (C.op.standard D).space) :
    M.twist D z = u D (C.op.vacuumIso D ((C.op.standard D).rep (M.move D) z)) :=
  M.twist_eq D z

/-- The element that moves a twist is unitary. -/
theorem move_mem_unitary (hu : IsLeftTwist C.op hc (u D)) :
    M.move D ∈ unitary (D.net.alg standard).Elements :=
  let ⟨_, _, hγ, _⟩ := hu
  let ⟨_, _, hα, _⟩ := M.isLeftTwist D
  (conversion_of_reading hα hγ (M.twist_move D)).1

/-- **The map of vacuum sectors along the collapse of the twists** undoes the quasi-identity of the
vacuum sector, moved by the element. -/
theorem exists_isClosingMap (hu : IsLeftTwist C.op hc (u D))
    {R : (C.op.vacuum D).sector.space ≃ₗᵢ[ℂ]
      (C.op.vacuum (C.op.comp (Defect.identity A) D)).sector.space}
    (hR : IsFirstUnit (X := (C.op.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := (C.op.vacuum D).sector.secondBimodule) (C.leftGapUnit A)
      (C.presentation (Defect.identity A) D).product (C.presentation (Defect.identity A) D).iso R) :
    ∃ k, IsClosingMap C.op (u D) k ∧
      ∀ z, k (R (C.op.vacuumIso D z)) = C.op.vacuumIso D ((C.op.standard D).rep (M.move D)
        (((C.op.standard D).right (star (M.move D))).unop z)) := by
  obtain ⟨γ, hγ, hγl, -⟩ := hu
  obtain ⟨α, hα, hαl, -⟩ := M.isLeftTwist D
  obtain ⟨hx, hxα⟩ := conversion_of_reading hαl hγl (M.twist_move D)
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (C.op.standard (C.op.comp (Defect.identity A) D))
    (C.op.standard D) α hα.1
  exact exists_isClosingMap_moved hγ.1 hγl hx hxα hW
    (quasi_vacuum C.leftConversion.isGapCollapse_collapse C.leftConversion.collapse_id
      (C.isGapUnit A) (C.isPositive (Defect.identity A) D).2 hα hW hR)

variable (Ω : VacuumFusion C.op)

/-- **The moved quasi-identity at a vacuum sector**, on the vectors that the `1 ⊠ 1` isomorphism
carries to those of the quasi-identity of the chosen presentation. -/
theorem translatedQuasi_vacuum
    {Ψ : (C.op.whiskerLeft (Defect.identity A) (C.op.vacuum D)).sector.space ≃ₗᵢ[ℂ]
      (C.op.vacuum D).sector.space}
    (hΨ : IsTranslatedQuasiLeft (C.leftGapUnit A) (M.move D) (M.move D) (C.op.vacuum D) Ψ)
    {R : (C.op.vacuum D).sector.space ≃ₗᵢ[ℂ]
      (C.op.vacuum (C.op.comp (Defect.identity A) D)).sector.space}
    (hR : IsFirstUnit (X := (C.op.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := (C.op.vacuum D).sector.secondBimodule) (C.leftGapUnit A)
      (C.presentation (Defect.identity A) D).product (C.presentation (Defect.identity A) D).iso R)
    {ξ z} (h : (Ω.hom (Defect.identity A) D).toCLM ξ = R (C.op.vacuumIso D z)) :
    Ψ ξ = C.op.vacuumIso D ((C.op.standard D).rep (M.move D)
      (((C.op.standard D).right (star (M.move D))).unop z)) := by
  obtain ⟨hl, hr⟩ := C.op.isBimoduleUnitary_vacuumIso D
  obtain ⟨Q, hQ, hΨQ⟩ := hΨ
  obtain ⟨η, rfl⟩ := Q.surjective ξ
  obtain rfl : η = C.op.vacuumIso D z := R.injective (Eq.trans
    ((hR.apply (C.isGapUnit A).1 η).trans ((hom_tmul C Ω (Defect.identity A) D _ _).symm.trans
      (congrArg (SectorHom.toCLM (Ω.hom (Defect.identity A) D))
        (hQ.apply (C.isGapUnit A).1 η)).symm)) h)
  exact (hΨQ _).trans ((congrArg _ (hr _ _).symm).trans (hl _ _).symm)

/-- The elements of the nets that move the twists are unitary. -/
theorem element_mem_unitary
    (hu : ∀ {A B : FiniteNet} (D : Defect A B), IsLeftTwist C.op hc (u D)) (A : FiniteNet) :
    M.element A ∈ unitary (A.net.alg M.K).Elements :=
  mem_unitary_of_map_mem ((Defect.identity A).net.white_oriented _) (A.net.map_injective _)
    (M.move_mem_unitary (hu (Defect.identity A)))

variable {Φ : ℝ → ℝ} (hΦ : Sector.IsLeftCollapse Φ) (hu : ∀ {A B : FiniteNet} (D : Defect A B),
    IsLeftTwist C.op (isGapCollapse_of_isLeftCollapse hΦ) (u D))

include hu

/-- **The moved quasi-identity is the left quasi-identity** for the collapse of the twists. -/
theorem isLeftQuasiIdentity {H : DefectSector D E}
    {Ψ : (C.op.whiskerLeft (Defect.identity A) H).sector.space ≃ₗᵢ[ℂ] H.sector.space}
    (hΨ : IsTranslatedQuasiLeft (C.leftGapUnit A) (M.move D) (M.move E) H Ψ) :
    IsLeftQuasiIdentity C.op Φ H Ψ := by
  obtain ⟨γ, hγ, hγl, -⟩ := hu D
  obtain ⟨δ, hδ, hδl, -⟩ := hu E
  obtain ⟨α, hα, hαl, -⟩ := M.isLeftTwist D
  obtain ⟨β, hβ, hβl, -⟩ := M.isLeftTwist E
  obtain ⟨-, hxα⟩ := conversion_of_reading hαl hγl (M.twist_move D)
  obtain ⟨hx', hxβ⟩ := conversion_of_reading hβl hδl (M.twist_move E)
  obtain ⟨h₁, h₂⟩ := hΨ.intertwines C.leftConversion.collapse_id (C.isGapUnit A) hα hβ hxα hx' hxβ
  obtain ⟨Q, hQ, hΨQ⟩ := hΨ
  refine ⟨hΦ, ⟨γ, δ, isLeftCollapseIso hΦ hγ, isLeftCollapseIso hΦ hδ, h₁, h₂⟩, C.leftGapUnit A,
    M.K, WhiteEmb.incl M.neg_one_lt.le M.hi_lt_zero, M.element A,
    ⟨isTurnedVacuum_of_turn (C.leftGapUnit_turn A), (C.isGapUnit A).1⟩,
    M.element_mem_unitary hu A, fun ξ η hξ => ?_⟩
  have e := hQ ξ 1 η fun v => by rw [map_one]; exact (hξ v).symm
  rw [map_one] at e
  refine (congrArg Ψ e.symm).trans ((hΨQ η).trans ?_)
  exact congrArg (fun y => H.sector.upper _ isUpper_standard (M.move D)
    ((H.sector.toBimodule.right y).unop η)) ((E.net.white_oriented _).map_star (M.element A)).symm

/-- **The pass of the moved twists is the pass** through the quasi-identity and the given twists. -/
theorem isPassAlong {H : DefectSector D E}
    {f : (⟨A, B, _, _, C.op.vertical (C.op.whiskerLeft (Defect.identity A) H) (C.op.leftUnit E)⟩ :
      SectorObj) ≅ ⟨A, B, _, _, C.op.vertical (C.op.leftUnit D) H⟩}
    (hf : IsLeftPassIso C.op H (C.leftGapUnit A) (C.presentation (Defect.identity A) E) (M.twist D)
      (M.twist E) f) :
    ∃ q, IsLeftQuasiIdentity C.op Φ H q ∧ IsPassAlong C.op (u D) (u E) q f := by
  obtain ⟨hf₁, hf₂, v, P, ⟨R, hR, hv⟩, ⟨Q, Υ₁, Υ₂, hQ, h₁, h₂, hP⟩, hf⟩ := hf
  obtain ⟨_, _, _, hγ⟩ := hu D
  obtain ⟨_, _, _, hα⟩ := M.isLeftTwist D
  obtain ⟨_, _, _, hα'⟩ := M.isLeftTwist E
  obtain ⟨Ψ, hΨ⟩ := exists_movedUnitary H Q (M.move_mem_unitary (hu D)) (M.move_mem_unitary (hu E))
  obtain ⟨k, hk, hkR⟩ := M.exists_isClosingMap (hu E) hR
  exact ⟨_, M.isLeftQuasiIdentity hΦ hu ⟨Q, hQ, hΨ⟩,
    isPass_of_moved (M.twist_move D) (M.twist_move E) (fun _ => hγ _) hα hα' hv h₁ h₂ ⟨hf₁, hf₂⟩
      (fun η => (hf _).trans (hP η)) hΨ hk hkR⟩

end LeftMoves

end Supplements.ConformalNets

end
