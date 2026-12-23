import Canon.Lemmas.Port.Knot.Reidemeister.StepMoves
import Canon.Lemmas.Port.Knot.Reidemeister.GeneralPosition
import Canon.Lemmas.Port.Knot.Reidemeister.Isotopy
import Canon.Lemmas.Port.Knot.Reidemeister.Reparam
import Canon.Lemmas.Port.Knot.Reidemeister.TangencyEvent
import Canon.Lemmas.Port.Knot.Reidemeister.TripleEvent
import Canon.Lemmas.Port.Knot.DiagramIso
import Canon.Lemmas.Port.Knot.LinkIsotopy
import Canon.Lemmas.Port.Knot.ProjectionBasic
import Canon.Lemmas.Port.Knot.ProjectionComponents

/-!
# The Reidemeister theorem

Diagrams of isotopic links are joined by Reidemeister moves.
-/

noncomputable section

open Set

namespace Port

/-- Diagrams of isotopic links are Reidemeister equivalent. -/
theorem LinkDiagram.Represents.reidemeisterEquiv
    {D D' : LinkDiagram} {L L' : Link} (hD : D.Represents L) (hD' : D'.Represents L')
    (h : L.IsIsotopic L') : D.ReidemeisterEquiv D' := by
  obtain ⟨M, hM, hD⟩ := hD
  obtain ⟨M', hM', hD'⟩ := hD'
  obtain ⟨e, ψ, g, H⟩ := (hM.symm.trans h).trans hM'
  set F := CurveFamily.ofIsotopy M ψ
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have H₀ : ∀ i t, (F.link h₀).curve (Equiv.refl _ i) (CircleReparam.id.toFun t) =
      M.curve i t := fun i t =>
    (CurveFamily.link_ofIsotopy_curve M ψ h₀ i t).trans (ψ.map_zero _)
  have H₁ : ∀ j t, (F.link h₁).curve (e.symm j) (((g (e.symm j)).symm).toFun t) = M'.curve j t :=
    fun j t => by
      refine (CurveFamily.link_ofIsotopy_curve M ψ h₁ _ _).trans ?_
      rw [H, e.apply_symm_apply]
      exact congrArg _ ((g (e.symm j)).toFun_symm t)
  have hgen₀ := hD.1.of_reparam (h := fun _ => .id) H₀
  have hgen₁ := hD'.1.of_reparam H₁
  obtain ⟨G, hG, hG₀, hG₁⟩ := F.exists_isInGeneralPosition hgen₀ hgen₁
  obtain ⟨B, hB⟩ := hgen₀.exists_isProjectionOf
  obtain ⟨B', hB'⟩ := hgen₁.exists_isProjectionOf
  have key : B.ReidemeisterEquiv B' := by
    obtain ⟨X, rfl, hX⟩ := MarkedCode.exists_isProjectionOf
      (hG₀ ▸ hB : B.IsProjectionOf (G.link _)) fun _ => ()
    obtain ⟨Y, rfl, hY⟩ := MarkedCode.exists_isProjectionOf
      (hG₁ ▸ hB' : B'.IsProjectionOf (G.link _)) fun _ => ()
    refine (CurveFamily.moveEquiv_of_isJoinedAt (free := ()) (G.isMarking_const ())
      (fun τ hτ => ?_) hX hY).toDiagram fun _ h => h.isPlanar
    have hμ := G.isMarking_const ()
    have hf : ∀ t : ℝ, ∀ᶠ _u : ℝ in nhds t, () = () := fun _ =>
      Filter.Eventually.of_forall fun _ => rfl
    rcases hG τ hτ with hgen | ⟨hτ', ⟨x, hx⟩ | ⟨a, b, hab⟩ | ⟨a, b, c, habc⟩⟩
    exacts [CurveFamily.isJoinedAt_of_isGeneric hμ hτ hgen,
      hx.isJoinedAt hτ' hμ (hf _), hab.isJoinedAt hτ' hμ (hf _) (hf _),
      habc.isJoinedAt hτ' hμ rfl rfl]
  exact .trans _ _ _ (.rel _ _ (Or.inl (hD.isIso_of_reparam (h := fun _ => .id) H₀ hB))) <|
    .trans _ _ _ key <| .symm _ _ (.rel _ _ (Or.inl (hD'.isIso_of_reparam H₁ hB')))

end Port
