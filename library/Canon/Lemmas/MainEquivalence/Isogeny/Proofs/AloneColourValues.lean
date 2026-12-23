import Canon.Lemmas.MainEquivalence.Isogeny.OrbitValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RightAdjointSquare
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RestrictedOrbits

/-!
# Sections of colours of two families, with new labels alone

The section of an object over the module without labels consists of the universal colours, for all
sets of new labels, with an arrow from their value to the pullback of the object to these labels.  A
map of families with a right adjoint keeps values of colours.  So the sections of the objects that
come from the right adjoint come from those of the other family, by the right adjoint on colours.

See more: Lurie, *Higher algebra*, Sections 4.2.1 and 7.3.2.

## Main results

* `SatakeTheory.CoarseFunctor.exists_aloneColours`: the universal colours of an orbit embedding, for
  new labels alone.
* `SatakeTheory.CoarseFunctor.equivalent_toAloneColours`: the sections of colours of two families.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
  LanglandsTheory LanglandsStatement

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- A map of families that keeps coCartesian edges keeps them after pullback. -/
theorem isCoCartesianEdge_pulledMap {E₁ E₂ B T : SSet.{w}} {q₁ : E₁ ⟶ B} {q₂ : E₂ ⟶ B}
    (hq₁ : IsCoCartesianFibration q₁) {g : E₁ ⟶ E₂} (hg : g ≫ q₂ = q₁)
    (hgc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (g.app _ e)) {t : T ⟶ B}
    {e : (pullback q₁ t) _⦋1⦌} (he : IsCoCartesianEdge (pullback.snd q₁ t) e) :
    IsCoCartesianEdge (pullback.snd q₂ t) ((pulledMap g hg t).app _ e) := by
  refine .of_isPullback (IsPullback.of_hasPullback q₂ t) ?_
  have h := hgc _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hq₁
    (IsPullback.of_hasPullback q₁ t) e).2 he)
  have e' : pulledMap g hg t ≫ pullback.fst q₂ t = pullback.fst q₁ t ≫ g :=
    pullback.lift_fst _ _ _
  exact (congrArg (fun f => IsCoCartesianEdge q₂ (f.app _ e)) e').mpr h

section Labels

variable {E R N : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}}
  {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R}
  {y : (fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌}

/-- **The universal colours of an orbit embedding** for new labels alone. -/
theorem exists_aloneColours (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
    (Y : OrbitEmbedding q r col y) :
    ∃ U : UniversalColours q r col
        (NewLabels.over (PlainOperator.moduleObject 0) ⋙ LabelledOperator.colours)
        (Functor.whiskerLeft (NewLabels.over _) LabelledOperator.act)
        (Functor.whiskerLeft (NewLabels.over _ ⋙ LabelledOperator.colours)
          PlainOperator.forgetColours) y,
      (∀ e, IsCoCartesianEdge (pullback.snd _ _) e →
        IsCoCartesianEdge (pullback.snd _ _) (U.orbit.app _ e)) ∧
      ∀ {i : N ⟶ fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0))}
        {ρ : nerve AloneLabels.{w} ⊗ N ⟶ aloneModules q}, IsRestrictedTo q i ρ →
          AreNaturallyEquivalentOver (pullback.snd _ _)
            (_ ◁ (i ≫ fibreMap Y.map Y.map_proj _) ≫ toAloneColours r) (ρ ≫ U.adjoint) := by
  have := hq.1
  let u := NewLabels.over (PlainOperator.moduleObject.{w} 0)
  have := (hr.of_isPullback
    (IsPullback.of_hasPullback r (nerveMap (u ⋙ LabelledOperator.colours)))).1
  have := (hq.of_isPullback
    (IsPullback.of_hasPullback q (nerveMap (u ⋙ LabelledOperator.relabel)))).1
  have hqR := quasicategory_of_innerFibration
    (pullback.snd r (nerveMap (u ⋙ LabelledOperator.colours)))
  have hqE := quasicategory_of_innerFibration
    (pullback.snd q (nerveMap (u ⋙ LabelledOperator.relabel)))
  obtain ⟨tR, hR, sR⟩ := exists_isPullback_newColours r u
  obtain ⟨tE, hE, sE⟩ : ∃ t : aloneModules q ⟶ relabelled q,
      t ≫ pullback.fst _ _ = pullback.fst _ _ ∧
        IsPullback t (pullback.snd _ _) (pullback.snd _ _) (nerveMap u) := by
    have h : IsPullback (pullback.fst q (nerveMap (u ⋙ LabelledOperator.relabel)))
      (pullback.snd _ _) q (nerveMap u ≫ nerveMap LabelledOperator.relabel) :=
      IsPullback.of_hasPullback _ _
    exact ⟨_, IsPullback.lift_fst _ _ _ _, .of_right' h (.of_hasPullback _ _)⟩
  obtain ⟨F, G, adj, hadj, hF, hG, -⟩ :=
    Y.isOver.exists_of_isPullback (C' := ⟨_, hqR⟩) (D' := ⟨_, hqE⟩) sR sE
  refine ⟨{
    beside := pullback.fst _ _ ≫ Y.beside
    beside_colours := ?_
    module := pullback.fst _ _ ≫ Y.module
    isTransportOf_module := ?_
    module_equivalent := ?_
    orbit := F.hom
    isTransportOf_orbit := ?_
    adjoint := G.hom
    quasicategory_colours := hqR
    quasicategory_modules := hqE
    adjunction := adj
    isOver := hadj }, fun e he => ?_, fun {i ρ} hρ => ?_⟩
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left
      (pullback.fst r (nerveMap (u ⋙ LabelledOperator.colours))) Y.beside_colours
    rwa [Category.comp_id, ← Category.assoc] at h
  · have h := Y.isTransportOf_module.comp_left
      (pullback.fst r (nerveMap (u ⋙ LabelledOperator.colours)))
    rw [pullback.condition, ← Category.assoc] at h
    exact h.whiskerLeft
  · have h := Y.module_equivalent.comp_left
      (pullback.fst r (nerveMap (u ⋙ LabelledOperator.colours)))
    rwa [comp_const] at h
  · have h := Y.isTransportOf_orbit.comp_left tR
    have hF' : tR ≫ Y.orbit ≫ pullback.fst _ _ = F.hom ≫ pullback.fst _ _ := by
      rw [← hE, reassoc_of% hF]
      rfl
    rw [sR.w, reassoc_of% hR, hF'] at h
    exact h.whiskerLeft
  · refine .of_isPullback sE ?_
    have h := Y.isCoCartesianEdge_orbit ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
      (.of_isPullback (IsPullback.of_hasPullback _ _) hr) sR e).2 he)
    exact (congrArg (fun f => IsCoCartesianEdge (pullback.snd _ _) (f.app _ e)) hF).mpr h
  · have hi : (i ≫ (fibre q _).ι) ≫ q =
        SSet.const (nerveEquiv.symm (PlainOperator.moduleObject 0)) :=
      (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))
    obtain ⟨ρ', hρ₁, hρ₂⟩ : ∃ ρ', ρ' ≫ tE = withLabels hi ≫ Y.restrict ∧
        ρ' ≫ pullback.snd _ _ = fst _ _ :=
      ⟨_, sE.lift_fst _ _ (by rw [Category.assoc, Y.restrict_comp, withLabels_snd]),
        sE.lift_snd _ _ _⟩
    have hK : G.hom ≫ pullback.snd _ _ = pullback.snd _ _ := hadj.2.1
    have ht := Y.isTransportOf_restrict.comp_left (withLabels hi)
    rw [withLabels_fst, withLabels_snd, ← reassoc_of% hρ₁, hE] at ht
    have e : _ ◁ (i ≫ fibreMap Y.map Y.map_proj _) ≫ toAloneColours r = ρ' ≫ G.hom := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, toAloneColours, pullback.lift_fst,
          Y.whiskerLeft_colourSectionValues hi, ← reassoc_of% hρ₁, Category.assoc, ← hR,
          reassoc_of% hG] <;> rfl
      · rw [Category.assoc, toAloneColours, pullback.lift_snd, whiskerLeft_fst, Category.assoc, hK,
          hρ₂]
    rw [e]
    exact CatTransfer.areNaturallyEquivalentOver_comp_right G.hom hK
      (areNaturallyEquivalentOver_of_isPullback (IsPullback.of_hasPullback _ _) hq
        (hρ₂.trans hρ.1.symm)
          (ht.whiskerLeft.equivalent hq hρ.2 (CatTransfer.areNaturallyEquivalentOver_rfl _)))

end Labels

section Joint

variable {E₁ R₁ E₂ R₂ N : SSet.{w}} {q₁ : E₁ ⟶ nerve PlainOperator.{w}}
  {r₁ : R₁ ⟶ nerve FactorisationOperad.{w}} {col₁ : E₁ ⟶ R₁} {q₂ : E₂ ⟶ nerve PlainOperator.{w}}
  {r₂ : R₂ ⟶ nerve FactorisationOperad.{w}} {col₂ : E₂ ⟶ R₂}
  {y₁ : (fibre q₁ (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌}
  {y₂ : (fibre q₂ (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌}

/-- **Sections of colours of two families** with new labels alone.  A map `g` of families and a map
`φ` of their colours have right adjoints `G` and `P` over the new labels.  If the modules `i₁` come
from the modules `i₂` by `G`, then their sections of colours come from those of `i₂` by `P`. -/
theorem equivalent_toAloneColours (Y₁ : OrbitEmbedding q₁ r₁ col₁ y₁)
    (Y₂ : OrbitEmbedding q₂ r₂ col₂ y₂) (hq₁ : IsCoCartesianFibration q₁)
    (hr₁ : IsCoCartesianFibration r₁) (hq₂ : IsCoCartesianFibration q₂)
    (hr₂ : IsCoCartesianFibration r₂) (hcol : col₂ ≫ r₂ = q₂ ≫ nerveMap PlainOperator.colours)
    (hcc : ∀ e, IsCoCartesianEdge q₂ e → IsCoCartesianEdge r₂ (col₂.app _ e))
    (hid : ∀ Q : FactorisationOperad.{w}, ∃ T : (fibre q₂ (nerveEquiv.symm
        (PlainOperator.besideModule.obj Q)) : SSet.{w}) ⟶
      fibre q₂ (nerveEquiv.symm (PlainOperator.moduleObject 0)),
      IsAssociatedFunctor q₂ (nerve.edgeMk (PlainOperator.forgetColours.app Q)) T ∧
        IsEquivalence (lift (colourMap hcol _) T)) {g : E₁ ⟶ E₂} (hg : g ≫ q₂ = q₁)
    (hgc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (g.app _ e)) {φ : R₁ ⟶ R₂}
    (hφ : φ ≫ r₂ = r₁) (h : AreNaturallyEquivalentOver r₂ (g ≫ col₂) (col₁ ≫ φ))
    (hy : g.app _ y₁.1 = y₂.1)
    -- right adjoints over the new labels
    {hR₁ : Quasicategory (aloneColours r₁)} {hR₂ : Quasicategory (aloneColours r₂)}
    {P : (⟨_, hR₂⟩ : SSet.QCat.{w}) ⟶ ⟨_, hR₁⟩}
    {adjP : InfinityCat.Adjunction (ObjectProperty.homMk (pulledMap φ hφ _)) P}
    (hP : adjP.IsOver (pullback.snd _ _) (pullback.snd _ _))
    {hE₁ : Quasicategory (aloneModules q₁)} {hE₂ : Quasicategory (aloneModules q₂)}
    {G : (⟨_, hE₂⟩ : SSet.QCat.{w}) ⟶ ⟨_, hE₁⟩}
    {adjG : InfinityCat.Adjunction (ObjectProperty.homMk (pulledMap g hg _)) G}
    (hG : adjG.IsOver (pullback.snd _ _) (pullback.snd _ _))
    -- modules without labels
    {i₁ : N ⟶ fibre q₁ (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    {i₂ : N ⟶ fibre q₂ (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    {ρ₁ : nerve AloneLabels.{w} ⊗ N ⟶ aloneModules q₁} (h₁ : IsRestrictedTo q₁ i₁ ρ₁)
    {ρ₂ : nerve AloneLabels.{w} ⊗ N ⟶ aloneModules q₂} (h₂ : IsRestrictedTo q₂ i₂ ρ₂)
    (hρ : AreNaturallyEquivalentOver (pullback.snd _ _) ρ₁ (ρ₂ ≫ G.hom)) :
    AreNaturallyEquivalentOver (pullback.snd _ _)
      (_ ◁ (i₁ ≫ fibreMap Y₁.map Y₁.map_proj _) ≫ toAloneColours r₁)
      (_ ◁ (i₂ ≫ fibreMap Y₂.map Y₂.map_proj _) ≫ toAloneColours r₂ ≫ P.hom) := by
  obtain ⟨U₁, hU₁, hv₁⟩ := exists_aloneColours (N := N) hq₁ hr₁ Y₁
  obtain ⟨U₂, -, hv₂⟩ := exists_aloneColours (N := N) hq₂ hr₂ Y₂
  have hR₁' := hr₁.of_isPullback (IsPullback.of_hasPullback r₁ (nerveMap
    (NewLabels.over (PlainOperator.moduleObject.{w} 0) ⋙ LabelledOperator.colours)))
  have hR₂' := hr₂.of_isPullback (IsPullback.of_hasPullback r₂ (nerveMap
    (NewLabels.over (PlainOperator.moduleObject.{w} 0) ⋙ LabelledOperator.colours)))
  have hE₁' := hq₁.of_isPullback (IsPullback.of_hasPullback q₁ (nerveMap
    (NewLabels.over (PlainOperator.moduleObject.{w} 0) ⋙ LabelledOperator.relabel)))
  have hE₂' := hq₂.of_isPullback (IsPullback.of_hasPullback q₂ (nerveMap
    (NewLabels.over (PlainOperator.moduleObject.{w} 0) ⋙ LabelledOperator.relabel)))
  have := hR₁'.1
  have := hR₂'.1
  have := hE₁'.1
  have ho := U₁.equivalent_orbit U₂ hq₂ hr₂ hcol hcc (fun _ => hid _) hg hgc hφ h hy
  have key := equivalent_comp_rightAdjoint hR₁' hE₂' U₁.isOver hG hP U₂.isOver
    (fun e he => isCoCartesianEdge_pulledMap hq₁ hg hgc (hU₁ e he)) ho
  have hK₁ : U₁.adjoint ≫ pullback.snd _ _ = pullback.snd _ _ := U₁.isOver.2.1
  have hP₁ : P.hom ≫ pullback.snd _ _ = pullback.snd _ _ := hP.2.1
  refine CatTransfer.areNaturallyEquivalentOver_trans hR₁' (hv₁ h₁)
    (CatTransfer.areNaturallyEquivalentOver_trans hR₁'
      (CatTransfer.areNaturallyEquivalentOver_comp_right U₁.adjoint hK₁ hρ)
      (CatTransfer.areNaturallyEquivalentOver_trans hR₁'
        (CatTransfer.areNaturallyEquivalentOver_comp_left ρ₂ key)
        (CatTransfer.areNaturallyEquivalentOver_comp_right P.hom hP₁
          (CatTransfer.areNaturallyEquivalentOver_symm hR₂' (hv₂ h₂)))))

end Joint

end SatakeTheory.CoarseFunctor

end
