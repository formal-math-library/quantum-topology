import Canon.Other.Proofs.Lemmas.Knot.CodeValue.StepValue
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.GeneralPosition
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Isotopy

/-!
# Values of coloured codes of isotopic links

Codes of isotopic links, coloured component by component, have values that are plainly isotopic.

## Main result

* `Canon.LinkDiagram.IsColouredProjection.plainIsotopic`
-/

noncomputable section

open Set

namespace Canon.LinkDiagram

open CodeValue SlicedTangle

variable {D D' : LinkDiagram} {κ : Type} [D.Colouring κ] [D'.Colouring κ] {L L' : Link}

/-- Codes of two projections of isotopic links whose components, matched by the isotopy, have the
same colours have values that are plainly isotopic. -/
theorem IsColouredProjection.plainIsotopic {f : Fin L.numComponents → κ}
    {f' : Fin L'.numComponents → κ} (hD : D.IsColouredProjection L f)
    (hD' : D'.IsColouredProjection L' f') (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (ψ : AmbientIsotopy) (g : Fin L.numComponents → CircleReparam)
    (H : ∀ i t, ψ.toFun 1 (L.curve i t) = L'.curve (e i) ((g i).toFun t))
    (hf : ∀ i, f' (e i) = f i) {w w' : Word κ} (hw : D.HasValue w) (hw' : D'.HasValue w') :
    PlainIsotopic [] [] w w' := by
  set F := CurveFamily.ofIsotopy L ψ
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have H₀ : ∀ i t, (F.link h₀).curve (Equiv.refl _ i) (CircleReparam.id.toFun t) =
      L.curve i t := fun i t =>
    (CurveFamily.link_ofIsotopy_curve L ψ h₀ i t).trans (ψ.map_zero _)
  have H₁ : ∀ j t, (F.link h₁).curve (e.symm j) (((g (e.symm j)).symm).toFun t) = L'.curve j t :=
    fun j t => by
      refine (CurveFamily.link_ofIsotopy_curve L ψ h₁ _ _).trans ?_
      rw [H, e.apply_symm_apply]
      exact congrArg _ ((g (e.symm j)).toFun_symm t)
  have hgen₀ := hD.1.1.of_reparam (h := fun _ => .id) H₀
  have hgen₁ := hD'.1.1.of_reparam H₁
  obtain ⟨G, hG, hG₀, hG₁⟩ := F.exists_isInGeneralPosition hgen₀ hgen₁
  obtain ⟨B, hB⟩ := hgen₀.exists_isProjectionOf
  obtain ⟨B', hB'⟩ := hgen₁.exists_isProjectionOf
  obtain ⟨_, hB⟩ := hB.exists_colouring (L := F.link h₀) f
  obtain ⟨_, hB'⟩ := hB'.exists_colouring (L := F.link h₁) f
  obtain ⟨v, hv⟩ := exists_hasValue (κ := κ) hB.1.isPlanar
  obtain ⟨v', hv'⟩ := exists_hasValue (κ := κ) hB'.1.isPlanar
  have key : PlainIsotopic [] [] v v' := by
    have hn : G.numComponents = F.numComponents :=
      (congrArg Link.numComponents hG₀ :)
    obtain ⟨k, hk, hk'⟩ : ∃ k : Fin G.numComponents → κ,
        B.IsColouredProjection (G.link h₀) k ∧ B'.IsColouredProjection (G.link h₁) k := by
      refine ⟨f ∘ Fin.cast hn, ?_, ?_⟩
      · have : ∀ (M : Link) (hM : M = F.link h₀), B.IsColouredProjection M
            (fun i => f (Fin.cast ((congrArg Link.numComponents hM).trans rfl) i)) := by
          rintro _ rfl; exact hB
        exact this _ hG₀
      · have : ∀ (M : Link) (hM : M = F.link h₁), B'.IsColouredProjection M
            (fun i => f (Fin.cast ((congrArg Link.numComponents hM).trans rfl) i)) := by
          rintro _ rfl; exact hB'
        exact this _ hG₁
    have hμ := G.isMarking_const ()
    have hev : ∀ t : ℝ, ∀ᶠ _u : ℝ in nhds t, () = () := fun _ =>
      Filter.Eventually.of_forall fun _ => rfl
    refine CurveFamily.plainIsotopic_of_eqvGen (CurveFamily.eqvGen_of_isJoinedAt
      (μ := fun _ => ()) (free := ()) (fun τ hτ => ?_) hk.1.1 hk'.1.1) hk hk' hv hv'
    rcases hG τ hτ with hgen | ⟨hτ', ⟨x, hx⟩ | ⟨a, b, hab⟩ | ⟨a, b, c, habc⟩⟩
    exacts [CurveFamily.isJoinedAt_of_isGeneric hμ hτ hgen,
      hx.isJoinedAt hτ' hμ (hev _), hab.isJoinedAt hτ' hμ (hev _) (hev _),
      habc.isJoinedAt hτ' hμ rfl rfl]
  refine (hw.unique hD.1.isPlanar
    (hD.hasValue_of_reparam (f := f) (h := fun _ => .id) H₀ (fun _ => rfl) hB hv)).trans
      (key.trans (hw'.unique hD'.1.isPlanar
        (hD'.hasValue_of_reparam (f := f') H₁ (fun j => ?_) hB' hv')).symm)
  exact (hf _).symm.trans (congrArg f' (e.apply_symm_apply j))

end Canon.LinkDiagram
