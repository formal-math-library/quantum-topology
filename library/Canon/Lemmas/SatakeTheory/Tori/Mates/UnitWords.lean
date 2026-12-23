import Canon.Lemmas.InfinityCat.NerveToHomotopy
import Canon.Lemmas.SatakeTheory.Tori.Mates.IdempotentWords
import Canon.Lemmas.SatakeTheory.Tori.Mates.KeptColours

/-!
# Words of a section of colours

A section of a family of colours, all of whose edges are coCartesian, gives a colour that acts on
modules at all their labels.  This word is its own square, in an associative way.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main definitions and results

* `SatakeTheory.LabelledOperator.absorb_comp`: convolution with a first colour respects composition.
* `SatakeTheory.sectionColours`: a section of colours beside modules with new labels.
* `SatakeTheory.exists_act_sectionColours_iso`: the word is its own square.
-/

universe w v u

open CategoryTheory Functor SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  Limits InfinityCat LanglandsStatement LanglandsTheory SegalAction
open InfinityCat.SegalFibration (mapHo)
open LanglandsStatement.HeckeActionOperad (compAct compAct_of_none compAct_of_index isSome_compAct)

noncomputable section

namespace SatakeTheory

namespace LabelledOperator

variable {P Q R : FactorisationOperad.{w}} {l m n : ℕ}

/-- Convolving with a first colour respects composition. -/
theorem absorb_comp (f : labelled P l ⟶ labelled Q m) (g : labelled Q m ⟶ labelled R n) :
    absorb (f ≫ g) = absorb f ≫ absorb g := by
  have h := withModuleMap_comp (operation f) (operation g) (label_eq f ▸ Hom.surjective f)
    (label_eq g ▸ Hom.surjective g) (label_eq (f ≫ g) ▸ Hom.surjective (f ≫ g))
  refine Hom.ext (X := labelled (withModule P l) l) (Y := labelled (withModule R n) n)
    (HeckeActionOperad.Hom.ext_of h (funext fun i => Fin.elim0 i) (fun a => ?_) rfl fun a a' => ?_)
      rfl
  · change none = compAct (operation (absorb f)) (operation (absorb g)) a
    rcases h : (operation (absorb f)).points.index a with _ | b
    · rw [compAct_of_none _ _ h]
      rfl
    · rw [compAct_of_index _ _ h]
      rfl
  · refine ⟨fun h => h.elim, fun h => ?_⟩
    rcases (isSome_compAct _ _ a).1 h.1.1 with h' | ⟨b, -, h'⟩ <;> exact nomatch h'

/-- Convolving with a first colour and then forgetting all colours. -/
theorem absorb_comp_toModuleAlone_of_label (f : labelled P n ⟶ labelled Q n)
    (hf : Hom.label f = id) : absorb f ≫ toModuleAlone (labelled (withModule Q n) n) =
      toModuleAlone (labelled (withModule P n) n) := by
  refine (absorb_comp_toModuleAlone f).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
  exact Hom.ext (X := labelled ⟨FinPtd.of 0, Fin.elim0⟩ n) (Y := labelled _ n)
    (LanglandsTheory.hom_moduleObject_ext rfl (fun a => Fin.elim0 a) hf fun a => Fin.elim0 a) hf

end LabelledOperator

open LabelledOperator

variable {R : SSet.{w}} {r : R ⟶ nerve FactorisationOperad.{w}} (hr : IsCoCartesianFibration r)
  {σ : nerve FactorisationOperad.{w} ⟶ R} (hσ : σ ≫ r = 𝟙 _)
  (hσ' : ∀ e, IsCoCartesianEdge r (σ.app _ e))

/-- A section of the colours gives one of those beside a module with new labels. -/
def relabelledSection : nerve LabelledOperator.{w} ⟶ relabelledColours r :=
  pullback.lift (nerveMap (relabel ⋙ PlainOperator.colours) ≫ σ) (𝟙 _)
    (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])

/-- The colours of a section beside modules with new labels, in the homotopy category. -/
def sectionColours :
    LabelledOperator.{w} ⥤ ((truncation 2).obj (relabelledColours r)).HomotopyCategory :=
  nerveToHo ⋙ mapHo (relabelledSection hσ)

include hr hσ' in
/-- Operations carry the colours of the section to each other. -/
theorem isStronglyCocartesian_sectionColours {X Y : LabelledOperator.{w}} (f : X ⟶ Y) :
    (indexFunctor
      (pullback.snd r (nerveMap (relabel ⋙ PlainOperator.colours)))).IsStronglyCocartesian f
        ((sectionColours hσ).map f) := by
  have hp : IsCoCartesianFibration
      (pullback.snd r (nerveMap (relabel.{w} ⋙ PlainOperator.colours))) :=
    .of_isPullback (.of_hasPullback _ _) hr
  have := hp.1
  have := quasicategory_of_innerFibration
    (pullback.snd r (nerveMap (relabel.{w} ⋙ PlainOperator.colours)))
  exact IsCoCartesianEdge.isStronglyCocartesian_homMk
    (e := (nerve.edgeMk f).map (relabelledSection hσ)) (.of_isPullback (.of_hasPullback _ _)
      ((congrArg (fun g : nerve LabelledOperator.{w} ⟶ R =>
        IsCoCartesianEdge r (g.app _ (nerve.edgeMk f).edge)) (pullback.lift_fst _ _ _)).mpr
          (hσ' _))) f (congrArg (fun g : nerve LabelledOperator.{w} ⟶ nerve LabelledOperator.{w} =>
            g.app _ (nerve.edgeMk f).edge) (pullback.lift_snd _ _ _))

/-- **The word of a section is its own square**, in an associative way. -/
theorem exists_act_sectionColours_iso {𝒳 : Type u} [Category.{v} 𝒳]
    {r' : 𝒳 ⥤ ((truncation 2).obj (relabelledColours r)).HomotopyCategory} {n : ℕ}
    (hten : IsTensored (indexFunctor (pullback.snd r (nerveMap (relabel ⋙ PlainOperator.colours))))
      r' (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n) (ForgetsColours n))
    (ht : ForgetsColours n (toModuleAlone
      (labelled (withModule.{w} ⟨FinPtd.of 0, Fin.elim0⟩ n) n))) :
    ∃ μ : act hten (sectionWord (fun f => isStronglyCocartesian_sectionColours hr hσ hσ' f)
          (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht) ⋙
        act hten (sectionWord (fun f => isStronglyCocartesian_sectionColours hr hσ hσ' f)
          (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht) ≅
        act hten (sectionWord (fun f => isStronglyCocartesian_sectionColours hr hσ hσ' f)
          (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht),
      ∀ x, (act hten _).map (μ.hom.app x) = μ.hom.app ((act hten _).obj x) := by
  let a := actOn.{w} ⟨FinPtd.of 0, Fin.elim0⟩ n
  let t := toModuleAlone (labelled (withModule.{w} ⟨FinPtd.of 0, Fin.elim0⟩ n) n)
  have h₁ := absorb_comp_toModuleAlone_of_label t rfl
  have h₂ := absorb_comp_toModuleAlone_of_label a rfl
  have h₃ := absorb_comp_toModuleAlone_of_label (absorb t) rfl
  refine exists_act_comp_act_iso hten _ (l := actOn _ n) (m := absorb a) (k := absorb t)
    (L := actOn _ n) (R := absorb (absorb t)) (H := absorb (absorb a)) (H' := absorb (actOn _ n)) ht
    ⟨_, congrArg (Sigma.mk _) h₁⟩ ⟨_, congrArg (Sigma.mk _) ((congrArg (_ ≫ ·) h₁).trans h₃)⟩
    (absorb_comp_actOn a) (absorb_comp_actOn t).symm (h₂.trans h₁.symm)
    (absorb_comp_actOn (absorb t)).symm (absorb_comp_actOn (absorb a)).symm ?_
    (absorb_comp_actOn (actOn _ n)).symm ?_ ?_
  · exact (absorb_comp _ _).symm.trans ((congrArg absorb (h₁.trans h₂.symm)).trans
      (absorb_comp _ _))
  · exact (absorb_comp _ _).symm.trans ((congrArg absorb (absorb_comp_actOn t)).trans
      (absorb_comp _ _))
  · exact (absorb_comp _ _).symm.trans ((congrArg absorb (absorb_comp_actOn a)).trans
      (absorb_comp _ _))

end SatakeTheory
