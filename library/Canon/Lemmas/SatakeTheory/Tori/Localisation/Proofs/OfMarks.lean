import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.CouniversalValues
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionEquivalence
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Structure

/-!
# Full faithfulness of an embedding in sections of colours

Let the modules of a family embed fully faithfully in sections over further labels, after pullback
to a larger category, and let each of them have a universal arrow from the values of sections of
colours that is couniversal for all further labels.  Then the embedding of the family in the
sections of colours is fully faithful.

## Main results

* `SatakeTheory.ColourEmbedding.isFullyFaithful_fibreMap_map_of_universal`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory.ColourEmbedding

open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R} (Y : ColourEmbedding q r col) {s : (nerve PlainOperator.{w}) _⦋0⦌}
  {L : SSet.{w}} {l : L ⟶ nerve LabelledOperator.{w}} {t : newColours r ⟶ L}
  {g : L ⟶ relabelled q} (hg : g ≫ pullback.snd _ _ = l) {A U V : SSet.{w}} [Quasicategory U]
  {j : A ⟶ fibre q s} {p : A ⟶ U}
  {Θ : U ⟶ fibre (SectionFamily.proj (nerveMap LabelledOperator.proj)
    (pullback.snd q (nerveMap LabelledOperator.relabel))) s}
  {Ξ : V ⟶ fibre (SectionFamily.proj (nerveMap LabelledOperator.proj) l) s} {e : V ⟶ U}

/-- The embedding is the pullback of modules to further labels, followed by the right adjoint. -/
theorem fibreMap_map_eq : fibreMap Y.map Y.map_proj s =
    fibreMap (SectionFamily.lift Y.restrict Y.restrict_comp) (SectionFamily.lift_proj _ _) s ≫
      fibreMap (SectionFamily.map Y.adjoint Y.isOver.2.1) (SectionFamily.map_proj _ _) s := by
  rw [← InfinityCat.fibreMap_comp]
  congr 1
  exact SectionFamily.hom_ext rfl fun z y h₁ h₂ => (Y.eval_map z y h₁ h₁.symm).trans
    ((SectionFamily.eval_map_app Y.adjoint Y.isOver.2.1 _ y h₂ h₂).trans
      (congrArg (Y.adjoint.app _) (SectionFamily.eval_lift Y.restrict _ z y h₂ h₂.symm))).symm

/-- **Full faithfulness** of the embedding in sections of colours, from universal arrows to the
modules over a larger category. -/
theorem isFullyFaithful_fibreMap_map_of_universal (hq : IsCoCartesianFibration q)
    (hr : IsCoCartesianFibration r) (hl : IsCoCartesianFibration l)
    (ht : IsEquivalenceOver (pullback.snd _ _) l t) (hF : t ≫ g = Y.orbit) (hj : IsEquivalence j)
    (hΘ : InfinityCat.IsFullyFaithful Θ)
    (hjΘ : AreNaturallyEquivalent
      (j ≫ fibreMap (SectionFamily.lift Y.restrict Y.restrict_comp) (SectionFamily.lift_proj _ _) s)
      (p ≫ Θ))
    (hΞ : Ξ ≫ fibreMap (SectionFamily.map g hg) (SectionFamily.map_proj _ _) s = e ≫ Θ)
    (h : ∀ a : A _⦋0⦌, ∃ (v : V _⦋0⦌) (θ : Edge (e.app _ v) (p.app _ a)), IsUniversalArrow p θ ∧
      ∀ x : (fibre (nerveMap LabelledOperator.proj) s : SSet.{w}) _⦋0⦌,
        ∃ f : Edge ((InfinityCat.fibreMap g hg _).app _
            ((SectionFamily.fibreValue x).app _ (Ξ.app _ v)))
              ((SectionFamily.fibreValue x).app _ (Θ.app _ (p.app _ a))),
          f.edge = ((θ.map Θ).map (SectionFamily.fibreValue x)).edge ∧
            ∀ z, Function.Bijective fun k : HomotopyCategory.mk
                (V := (truncation 2).obj (fibre l _ : SSet.{w})) z ⟶ HomotopyCategory.mk _ =>
              (mapHomotopyCategory ((truncation 2).map (InfinityCat.fibreMap g hg _))).map k ≫
                HomotopyCategory.homMk f.toTruncated) :
    InfinityCat.IsFullyFaithful (fibreMap Y.map Y.map_proj s) := by
  have hm : IsCoCartesianFibration (pullback.snd r (nerveMap LabelledOperator.colours.{w})) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  have hn : IsCoCartesianFibration (pullback.snd q (nerveMap LabelledOperator.relabel.{w})) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hq
  have := hm.1
  have := hl.1
  have := hn.1
  have := SectionFamily.innerFibration_proj (π := LabelledOperator.proj) hm.1
  obtain ⟨_, _, j', hj₁, hj₂⟩ := hj
  have key : InfinityCat.IsFullyFaithful ((p ≫ Θ) ≫
      fibreMap (SectionFamily.map Y.adjoint Y.isOver.2.1) (SectionFamily.map_proj _ _) s) := by
    refine SectionFamily.isFullyFaithful_comp_map_of_fibre Y.isOver ht.1 hg hm hn.1 hl.1 hF
      (fun x => (ht.isEquivalence_fibreMap x).isFullyFaithful_mapSpace) hΘ fun a => ?_
    obtain ⟨v, θ, hθ, hx⟩ := h a
    obtain ⟨V₀, i, ⟨I⟩⟩ := (SectionFamily.isEquivalence_fibreMap_map (π := LabelledOperator.proj) s
      hm hl ht).exists_invertible_edge (Ξ.app _ v)
    let I' := I.ofEq (hom' := i) rfl
    exact ⟨V₀, _, I'.inv, _, θ, CoreKan.isInvertibleEdge_of_invStruct I'.invStructInv, hθ,
      congrArg (fun f => f.app _ v) hΞ, hx⟩
  have := quasicategory_fibre (SectionFamily.proj (nerveMap LabelledOperator.proj)
    (pullback.snd r (nerveMap LabelledOperator.colours))) s
  have h₁ := hjΘ.comp_right
    (fibreMap (SectionFamily.map Y.adjoint Y.isOver.2.1) (SectionFamily.map_proj _ _) s)
  rw [Category.assoc, ← Y.fibreMap_map_eq] at h₁
  have h₂ := hj₂.comp_right (fibreMap Y.map Y.map_proj s)
  rw [Category.assoc, Category.id_comp] at h₂
  have hj' : IsEquivalence j' := ⟨inferInstance, inferInstance, j, hj₂.symm, hj₁.symm⟩
  exact (isFullyFaithful_comp_of_quasicategory hj'.isFullyFaithful_mapSpace
    (key.of_areNaturallyEquivalent h₁.symm)).of_areNaturallyEquivalent h₂

end SatakeTheory.ColourEmbedding

end
