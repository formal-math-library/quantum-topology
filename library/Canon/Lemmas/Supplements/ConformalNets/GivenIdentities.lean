/-
Quasi-identities, passes and identity expansions of given identity sectors.
-/
import Canon.Lemmas.Supplements.ConformalNets.Conversions
import Canon.Lemmas.Supplements.ConformalNets.Expansions
import Canon.Lemmas.Supplements.ConformalNets.RightMoves
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.ChoicesExist

/-!
# Cells of given identity sectors

Whatever collapse and identifications give the functors of identity sectors, there are
quasi-identities, passes and identity expansions made of them.

## Main results

* `Supplements.ConformalNets.isLeftTwist_of_isLeftUnitFunctor`,
  `Supplements.ConformalNets.exists_isRightTwist`: the identifications are twists.
* `Supplements.ConformalNets.exists_isIdentityPass`: the passes, with the quasi-identities.
* `Supplements.ConformalNets.exists_isIdentityExpansion`: the identity expansions.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet ConformalNet.BiInterval FieldTheoryResults.ConformalNets

noncomputable section

namespace Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

section Twists

variable {O : FieldTheoryResults.ConformalNets.Operations} {Φ : ℝ → ℝ}
  {u : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
    (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
  {v : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
    (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
  {F : DefectObj ⥤ SectorObj}

/-- **The identifications of a functor of left identity sectors are twists.** -/
theorem isLeftTwist_of_isLeftUnitFunctor (h : IsLeftUnitFunctor O Φ u F) {A B : FiniteNet}
    (D : Defect A B) : IsLeftTwist O (isGapCollapse_of_isLeftCollapse h.isCollapse) (u D) := by
  let φ := O.fusion (Defect.identity A) D
  obtain ⟨α, hα⟩ := exists_isCollapseHom A.isConformal D.isDefect (exists_isVacuum D) φ
    (isGapCollapse_of_isLeftCollapse h.isCollapse)
  obtain ⟨h₁, h₂, h₃⟩ := h.twist.1 D
  refine ⟨α, hα, fun z => DFunLike.congr_fun (Sector.comp_eq_of_generated
    (f₁ := (φ.left standard).toStarAlgHom.toAlgHom.toLinearMap)
    (f₂ := (φ.right standard).toStarAlgHom.toAlgHom.toLinearMap)
    (π := ((O.vacuum D).sector.upper _ isUpper_standard).comp α.toStarAlgHom)
    (π' := (O.leftUnit D).sector.upper _ isUpper_standard)
    (isNormalMap_comp (φ := fun x => α.toStarAlgHom x) α.isNormal
      ((O.vacuum D).sector.upper_normal _ _)) ((O.leftUnit D).sector.upper_normal _ _)
    (fun y => map_star (φ.left standard).toStarAlgHom y)
    (fun y => map_star (φ.right standard).toStarAlgHom y) (φ.generate standard)
    (u D : (O.vacuum D).sector.space →L[ℂ] (O.leftUnit D).sector.space)
    (fun x => ContinuousLinearMap.ext fun ξ => ?_)
    (fun x => ContinuousLinearMap.ext fun ξ => ?_) z),
    h₃ isLower_standard_reverse le_rfl le_rfl⟩
  · exact (congrArg (fun z => u D ((O.vacuum D).sector.upper _ isUpper_standard z ξ))
      (hα.2.1 x)).trans
        (h₁ isUpper_standard isUpper_standard _ (leftCollapse_white h.isCollapse) x ξ)
  · exact (congrArg (fun z => u D ((O.vacuum D).sector.upper _ isUpper_standard z ξ))
      (hα.2.2 x)).trans
        (h₂ isUpper_standard isUpper_standard _ (leftCollapse_part h.isCollapse) x ξ)

/-- Twists of the vacuum sectors are twists of the standard forms. -/
theorem isLeftTwist_standard {c : ℝ → ℝ} {hc : IsGapCollapse c}
    (hu : ∀ {A B : FiniteNet} (D : Defect A B), IsLeftTwist O hc (u D)) :
    O.IsLeftTwist hc fun D => (O.vacuumIso D).trans (u D) := fun {A B} D => by
  obtain ⟨α, hα, hl, hr⟩ := hu D
  obtain ⟨hl', hr'⟩ := O.isBimoduleUnitary_vacuumIso D
  exact ⟨α, hα, fun z w => (congrArg (u D) (hl' _ w)).trans (hl z _),
    fun y w => (congrArg (u D) (hr' y w)).trans (hr _ _)⟩

/-- Twists of the vacuum sectors are twists of the standard forms. -/
theorem isRightTwist_standard {c : ℝ → ℝ} {hc : IsGapCollapse c}
    (hv : ∀ {A B : FiniteNet} (D : Defect A B), IsRightTwist O hc (v D)) :
    O.IsRightTwist hc fun D => (O.vacuumIso D).trans (v D) := fun {A B} D => by
  obtain ⟨α, hα, hl, hr⟩ := hv D
  obtain ⟨hl', hr'⟩ := O.isBimoduleUnitary_vacuumIso D
  exact ⟨α, hα, fun z w => (congrArg (v D) (hl' _ w)).trans (hl z _),
    fun y w => (congrArg (v D) (hr' y w)).trans (hr _ _)⟩

/-- **The identifications of a functor of right identity sectors are twists.** -/
theorem exists_isRightTwist (h : IsRightUnitFunctor O Φ v F) :
    ∃ hΦ : Sector.IsRightCollapse Φ, ∀ {A B : FiniteNet} (D : Defect A B),
      IsRightTwist O (isGapCollapse_of_isLeftCollapse hΦ) (v D) := by
  obtain ⟨l, r, ⟨hΦ, hl, hr⟩, hv, -⟩ := h.exists_twist
  refine ⟨hΦ, fun {A B} D => ?_⟩
  let φ := O.fusion D (Defect.identity B)
  obtain ⟨α, hα⟩ := exists_isMirroredCollapseHom B.isConformal D.isDefect (exists_isVacuum D) φ
    (isGapCollapse_of_isLeftCollapse hΦ)
  obtain ⟨h₁, h₂, h₃⟩ := hv D
  refine ⟨α, hα, fun z => DFunLike.congr_fun (Sector.comp_eq_of_generated
    (f₁ := (φ.left standard).toStarAlgHom.toAlgHom.toLinearMap)
    (f₂ := (φ.right standard).toStarAlgHom.toAlgHom.toLinearMap)
    (π := ((O.vacuum D).sector.upper _ isUpper_standard).comp α.toStarAlgHom)
    (π' := (O.rightUnit D).sector.upper _ isUpper_standard)
    (isNormalMap_comp (φ := fun x => α.toStarAlgHom x) α.isNormal
      ((O.vacuum D).sector.upper_normal _ _)) ((O.rightUnit D).sector.upper_normal _ _)
    (fun y => map_star (φ.left standard).toStarAlgHom y)
    (fun y => map_star (φ.right standard).toStarAlgHom y) (φ.generate standard)
    (v D : (O.vacuum D).sector.space →L[ℂ] (O.rightUnit D).sector.space)
    (fun x => ContinuousLinearMap.ext fun ξ => ?_)
    (fun x => ContinuousLinearMap.ext fun ξ => ?_) z),
    h₃⟩
  · refine Eq.trans (congrArg (fun z => v D ((O.vacuum D).sector.upper _ isUpper_standard z ξ))
      ((hα.2.1 x).trans (congrArg (fun e => D.net.map e x) ?_))) (h₁ x ξ)
    exact BiInterval.Emb.ext (funext fun t =>
      Subtype.ext ((rightCollapse_part hΦ t).trans (hl t).symm))
  · refine Eq.trans (congrArg (fun z => v D ((O.vacuum D).sector.upper _ isUpper_standard z ξ))
      ((hα.2.2 x).trans (congrArg (fun e => D.net.black e x) ?_))) (h₂ x ξ)
    exact BiInterval.BlackEmb.ext (funext fun t =>
      Subtype.ext ((rightCollapse_black hΦ t).trans (hr t).symm))

end Twists

section Moves

variable {C : Choices} {c : ℝ → ℝ} {hc : IsGapCollapse c}

/-- Left twists through any collapse can be moved to the collapse of the chosen gap units. -/
theorem nonempty_leftMoves {u : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
      (C.op.vacuum D).sector.space ≃ₗᵢ[ℂ] (C.op.leftUnit D).sector.space}
    (hu : ∀ {A B : FiniteNet} (D : Defect A B), IsLeftTwist C.op hc (u D)) :
    Nonempty (LeftMoves C u) := by
  obtain ⟨K, hlo, hhi, a, s, -, hs, h⟩ :=
    exists_moved_left C.leftConversion.isGapCollapse_collapse (isLeftTwist_standard hu)
  exact ⟨⟨K, hlo, hhi, a, s, hs, h⟩⟩

/-- Right twists through any collapse can be moved to the collapse of the chosen gap units. -/
theorem nonempty_rightMoves {v : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
      (C.op.vacuum D).sector.space ≃ₗᵢ[ℂ] (C.op.rightUnit D).sector.space}
    (hv : ∀ {A B : FiniteNet} (D : Defect A B), IsRightTwist C.op hc (v D)) :
    Nonempty (RightMoves C v) := by
  obtain ⟨K, hlo, hhi, a, s, -, hs, h⟩ :=
    exists_moved_right C.rightConversion.isGapCollapse_collapse (isRightTwist_standard hv)
  exact ⟨⟨K, hlo, hhi, a, s, hs, h⟩⟩

end Moves

variable {O : FieldTheoryResults.ConformalNets.Operations} {Φ : ℝ → ℝ}
  {u : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
    (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
  {v : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
    (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
  {F G : DefectObj ⥤ SectorObj}

/-- **Given identity sectors have passes**, through quasi-identities on both sides. -/
theorem exists_isIdentityPass (hF : IsLeftUnitFunctor O Φ u F)
    (hG : IsRightUnitFunctor O (fun s => -Φ (-s)) v G) {A B : FiniteNet} {D E : Defect A B}
    (H : DefectSector D E) : ∃ f g, IsIdentityPass O Φ u v F G H f g := by
  obtain ⟨C, rfl, -, -⟩ := exists_choices O
  obtain ⟨M⟩ := nonempty_leftMoves (isLeftTwist_of_isLeftUnitFunctor hF)
  obtain ⟨hΦ, hv⟩ := exists_isRightTwist hG
  obtain ⟨N⟩ := nonempty_rightMoves hv
  obtain ⟨f, hf⟩ := exists_isLeftPassIso C.leftConversion.isGapCollapse_collapse
    C.leftConversion.collapse_id C.leftConversion.collapse_id (C.isGapUnit A) M.isLeftTwist H
    (C.presentation (Defect.identity A) E)
  obtain ⟨g, hg⟩ := exists_isRightPassIso C.rightConversion.isGapCollapse_collapse
    C.rightConversion.collapse_id C.rightConversion.collapse_id (C.isGapUnitRight B) N.isRightTwist
    H (C.presentation E (Defect.identity B))
  exact ⟨f, g, ⟨hF, hG⟩, M.isPassAlong hF.isCollapse (isLeftTwist_of_isLeftUnitFunctor hF) hf,
    N.isPassAlong hΦ hv hg⟩

/-- **Given identity sectors have identity expansions.** -/
theorem exists_isIdentityExpansion (hF : IsLeftUnitFunctor O Φ u F)
    (hG : IsRightUnitFunctor O (fun s => -Φ (-s)) v G) (Ω : VacuumFusion O) {A B N : FiniteNet}
    (D : Defect A B) (E : Defect B N) : ∃ f g, IsIdentityExpansion O Ω Φ u v F G D E f g := by
  obtain ⟨C, rfl, -, -⟩ := exists_choices O
  have hu := @isLeftTwist_of_isLeftUnitFunctor _ _ _ _ hF
  obtain ⟨_, hv⟩ := exists_isRightTwist hG
  obtain ⟨f, hf⟩ := exists_leftIdentityExpansion (C.presentation D E) (hu D)
    (hu (C.op.comp D E))
  obtain ⟨g, hg⟩ := exists_rightIdentityExpansion (C.presentation D E) (hv E)
    (hv (C.op.comp D E))
  exact ⟨f, g, isIdentityExpansion_of_values C Ω ⟨hF, hG⟩ (hu D) (hv E) hf hg⟩

end Supplements.ConformalNets

end
