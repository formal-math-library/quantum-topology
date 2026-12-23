/-
The swap of the chosen cells.
-/
import Canon.Lemmas.Supplements.ConformalNets.Expansions
import Canon.Lemmas.Supplements.ConformalNets.Passes
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.PassSwap

/-!
# The swap

The chosen swap makes the left pass at an upper left identity a composite of the flip, the swap and
the left identity expansion. Read on the fusion of two vacuum sectors of an identity defect this is
the equation that fixes the swap.

## Main results

* `Supplements.ConformalNets.isIdentitySwap_swapIso`: the chosen swap is the swap of the twists.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet ConformalNet.BiInterval FieldTheoryResults.ConformalNets
open FurtherTheory.ConformalNets

noncomputable section

namespace Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable (C : Choices) (A : FiniteNet)

/-- **The chosen swap is the swap** of the twists for the commutator of the gap shift. -/
theorem isIdentitySwap_swapIso :
    IsIdentitySwap C.op C.gap.left (fun _ _ D => C.leftVacuumTwist D)
      (fun _ _ D => C.rightVacuumTwist D) (C.op.leftTwisting C.isLeftTwist).functor
      (C.op.rightTwisting C.isRightTwist).functor A [gapPair C.gap] (C.swapIso A) := by
  obtain ⟨Ω, -⟩ := exists_vacuumFusion C
  let I₀ := Defect.identity A
  let F := C.op.comp I₀ I₀
  obtain ⟨hu, hl, hs⟩ := C.swapIso_spec A
  obtain ⟨-, -, hf⟩ := C.flipIso_spec I₀ I₀
  obtain ⟨-, -, hI⟩ := C.leftExpansionIso_spec I₀ I₀
  obtain ⟨-, -, P₁, -, hP₁, -, hIP, -⟩ := isIdentityExpansion_expansionIso C Ω I₀ I₀
  obtain ⟨-, -, v, -, ⟨R, hR, hv⟩, ⟨Q, -, -, hQ, -, -, -⟩, -⟩ :=
    C.leftPassIso_spec (C.op.leftUnit I₀)
  -- the inverse swap beside the vacuum sector
  obtain ⟨S, -, hS⟩ := exists_horizontalIso (C.op.rightFusion (C.op.rightUnit I₀) I₀)
    (C.op.rightFusion (C.op.leftUnit I₀) I₀) (C.swapIso A).symm (Iso.refl _)
    (map_inv_boundary (C.swapIso A) hu hl) ⟨rfl, rfl⟩
  have hS : IsFusedMap (C.op.rightFusion (C.op.rightUnit I₀) I₀)
    (C.op.rightFusion (C.op.leftUnit I₀) I₀) (C.swapIso A).inv.toCLM (ContinuousLinearMap.id ℂ _)
      S.hom.toCLM := hS
  have ha : CommutesFirst (C.op.vacuum I₀).sector (C.op.rightUnit I₀).sector
      ((C.swapIso A).hom.toCLM ∘L C.leftVacuumTwist I₀) := fun n => ContinuousLinearMap.ext fun y =>
    (congrArg (C.swapIso A).hom.toCLM
      ((C.isLeftTwist_leftVacuumTwist I₀).comp_right n y)).trans (DFunLike.congr_fun
        (SectorHom.commutesFirst (C.swapIso A).hom (congrArg DefectHom.tgt hu :) n) _)
  obtain ⟨P, hP⟩ := exists_isPairMap (C.op.rightFusion (C.op.vacuum I₀) I₀)
    (C.op.rightFusion (C.op.rightUnit I₀) I₀) ha (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  have hSP : ∀ y, S.hom.toCLM (P y) = P₁ y := DFunLike.congr_fun
    (IsPairMap.eq_comp hS.isPairMap ha hP hS.first_linear hP₁.isPairMap
      (ContinuousLinearMap.ext fun y =>
        DFunLike.congr_fun (congrArg SectorHom.toCLM (C.swapIso A).hom_inv_id) _) rfl)
  let K : (C.op.whiskerLeft I₀ (C.op.leftUnit I₀)).sector.space →L[ℂ]
      (C.op.leftUnit F).sector.space :=
    (C.leftExpansionIso I₀ I₀).hom.toCLM ∘L S.hom.toCLM ∘L (C.flipIso I₀ I₀).inv.toCLM
  have hK : ∀ y, K ((C.flipIso I₀ I₀).hom.toCLM y) =
      (C.leftExpansionIso I₀ I₀).hom.toCLM (S.hom.toCLM y) := fun y =>
    congrArg (fun y => (C.leftExpansionIso I₀ I₀).hom.toCLM (S.hom.toCLM y))
      (DFunLike.congr_fun (congrArg SectorHom.toCLM (C.flipIso I₀ I₀).hom_inv_id) y)
  have hKi : Function.Injective K :=
    (Function.LeftInverse.injective
      (Operations.toCLM_hom_inv (C.leftExpansionIso I₀ I₀).symm)).comp
        ((Function.LeftInverse.injective (Operations.toCLM_hom_inv S.symm)).comp
          (Function.LeftInverse.injective (Operations.toCLM_hom_inv (C.flipIso I₀ I₀))))
  have hKQ : ∀ z, K (Q (v z)) = C.leftPassTwist F z :=
    C.flip_swap_expansion I₀ hs hf ⟨_, hS⟩ hI hK ⟨R, hR, hv⟩ hQ
  -- the two quasi-identities
  let M := leftMoves C
  have hF := C.isLeftTwist_leftVacuumTwist F
  have hI₀ := C.isLeftTwist_leftVacuumTwist I₀
  obtain ⟨α, hα, hαl, hαr⟩ := C.isLeftPassTwist I₀
  have hx : M.move F ∈ unitary _ := M.move_mem_unitary hF
  have hx' : M.move I₀ ∈ unitary _ := M.move_mem_unitary hI₀
  obtain ⟨Ψ, hΨ⟩ := exists_movedUnitary (C.op.leftUnit I₀) Q hx hx'
  obtain ⟨Ψ₀, hΨ₀⟩ := exists_translatedQuasiLeft (C.isGapUnit A).1 hx' hx' (C.op.vacuum I₀)
  refine ⟨⟨hu, hl⟩, _, _, _, P, isIdentityFlip_flipIso C I₀ I₀,
    M.isLeftQuasiIdentity C.gap.isLeftCollapse C.isLeftTwist_leftVacuumTwist ⟨Q, hQ, hΨ⟩,
    M.isLeftQuasiIdentity C.gap.isLeftCollapse C.isLeftTwist_leftVacuumTwist hΨ₀,
    isFusedMap_of_isPairMap ha (fun _ => rfl) hP, fun y => ?_⟩
  obtain ⟨z, hz⟩ : ∃ z, C.op.vacuumIso F ((C.op.standard F).rep (M.move F) z) =
      (Ω.hom I₀ I₀).toCLM y :=
    ⟨(C.op.standard F).rep (star (M.move F)) ((C.op.vacuumIso F).symm _), by
      rw [← (C.op.standard F).rep_mul_apply, Unitary.mul_star_self_of_mem hx, map_one]
      exact (C.op.vacuumIso F).apply_symm_apply _⟩
  obtain ⟨k, hk⟩ := ((C.op.vacuumIso I₀).trans R).surjective (C.op.vacuumIso F z)
  have e₁ : (C.flipIso I₀ I₀).hom.toCLM (P y) = Q (v z) :=
    hKi ((hK _).trans ((congrArg (C.leftExpansionIso I₀ I₀).hom.toCLM (hSP y)).trans
      ((DFunLike.congr_fun hIP y).trans ((congrArg (C.leftVacuumTwist F) hz.symm).trans
        ((M.twist_move F z).symm.trans (hKQ z).symm)))))
  have e₂ : (Ω.hom I₀ I₀).toCLM y =
      R (C.op.vacuumIso I₀ ((C.op.standard I₀).rep (α (M.move F)) k)) := by
    refine hz.symm.trans (((C.op.isBimoduleUnitary_vacuumIso F).1 _ _).trans
      ((congrArg _ hk.symm).trans (Eq.trans ?_
        (congrArg R ((C.op.isBimoduleUnitary_vacuumIso I₀).1 _ k)).symm)))
    exact ((quasiIdentity_intertwines C.leftConversion.isGapCollapse_collapse
      C.leftConversion.isGapCollapse_collapse C.leftConversion.collapse_id
      C.leftConversion.collapse_id (C.isGapUnit A) (H := (C.op.vacuum I₀).sector)
      (C := C.presentation I₀ I₀) hR hα hα).1 _ _).symm
  show Ψ ((C.flipIso I₀ I₀).hom.toCLM (P y)) = C.leftVacuumTwist I₀ (Ψ₀ y)
  refine (congrArg Ψ e₁).trans ((hΨ _).trans (Eq.trans ?_ (congrArg (C.leftVacuumTwist I₀)
    (M.translatedQuasi_vacuum Ω hΨ₀ hR e₂)).symm))
  refine (congrArg (fun w => (C.op.leftUnit I₀).sector.upper _ isUpper_standard (M.move F)
    (((C.op.leftUnit I₀).sector.toBimodule.right (star (M.move I₀))).unop w))
      (hv z k hk.symm)).trans ?_
  refine (congrArg ((C.op.leftUnit I₀).sector.upper _ isUpper_standard (M.move F))
    (hαr _ k).symm).trans ((hαl _ _).symm.trans ((M.twist_move I₀ _).trans ?_))
  exact congrArg (fun w => C.leftVacuumTwist I₀ (C.op.vacuumIso I₀
    ((C.op.standard I₀).rep (M.move I₀) w))) ((C.op.standard I₀).rep_right_comm _ _ k)

end Supplements.ConformalNets

end
