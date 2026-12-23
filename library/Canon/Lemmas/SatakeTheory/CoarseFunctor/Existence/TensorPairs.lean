import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.ColourActions
import Canon.Lemmas.SatakeTheory.Tori.Orbit.LabelOperations

/-!
# Pairs of colours with a fixed one

The tensor product with a fixed colour `C` is the convolution of pairs of a colour with `C`.  As
colours for a module with labels beside which one more colour stands, these pairs are the given
colours when the colour beside the module is forgotten, and this colour is `C`.

See more: Lurie, *Higher algebra*, Section 2.2.4.

## Main results

* `SatakeTheory.IsTensorWithColour.isTransportOf_forgetBeside`: the fixed colour is forgotten.
* `SatakeTheory.IsTensorWithColour.equivalent_kept`: the fixed colour is kept.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

namespace NewLabels

open LanglandsStatement.HeckeActionOperad

/-- A map that keeps the first of two colours with its labels is `keepFirst`, also if its target is
only equal to this colour. -/
lemma keepFirst_heq {n m : ℕ} {c : Fin 1 → FactorisationColour.{w}}
    (hc : c = fun _ => FactorisationColour.whole n true)
    (F : (pairObject.{w} n m).points ⟶ (⟨FinPtd.of 1, c⟩ : FactorisationOperad.{w}))
    (h₀ : F.index (0 : Fin 2) = some (0 : Fin 1)) (h₁ : F.index (1 : Fin 2) = none)
    (hl : ∀ i, (F.label (0 : Fin 2) (0 : Fin 1) h₀ i).val = i.val) : HEq (keepFirst.{w} n m) F := by
  subst hc
  refine heq_of_eq (show keepFirst n m = F from factorisation_hom_ext
    (funext fun (a : Fin 2) => ?_) (fun (a : Fin 2) (b : Fin 1) h h' i => ?_)
      fun _ _ _ _ _ _ h => h.elim)
  · match a with
    | 0 => exact h₀.symm
    | 1 => exact h₁.symm
  · obtain rfl := Subsingleton.elim (0 : Fin 1) b
    match a with
    | 0 => exact Fin.ext (hl i).symm
    | 1 => exact nomatch h

end NewLabels

namespace IsTensorWithColour

open NewLabels

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}}
  {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R} {Q : NewLabels.{w} 0}
  {C : (fibre r (nerveEquiv.symm (colour.obj Q)) : SSet.{w}) _⦋0⦌}
  {v : pullback r (nerveMap colour) ⟶ newColours r} {T : pullback r (nerveMap colour) ⟶
    pullback r (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour))}
  (h : IsTensorWithColour r C v T) (hr : IsCoCartesianFibration r)

include h

/-- **Without the fixed colour** the pairs are the given colours. -/
theorem isTransportOf_forgetBeside {k : pullback r (nerveMap colour) ⟶ newColours r}
    (hk : k ≫ pullback.fst _ _ = pullback.fst _ _)
    (hk' : k ≫ pullback.snd _ _ = pullback.snd _ _ ≫ nerveMap alone) :
    IsTransportOf (pullback.snd r (nerveMap LabelledOperator.colours)) (forgetBeside Q)
      (pullback.snd r (nerveMap colour)) v k := by
  refine .of_isPullback (IsPullback.of_hasPullback r (nerveMap LabelledOperator.colours)) ?_
    (h.pair_snd.trans (Category.assoc _ _ _)) hk'
  obtain ⟨H, hH, h₀, h₁, hc⟩ := h.keepLabels
  refine ⟨H, hH.trans ?_, h₀, h₁.trans hk.symm, hc⟩
  rw [withFixed, comp_whiskerRight, Category.assoc, nerveMap_whiskerRight_nerveHomotopy]
  refine congrArg (_ ▷ _ ≫ ·) (nerveHomotopy_congr rfl over_comp_colours.symm fun J => ?_)
  exact keepFirst_heq (cons_whole J.card _) (LabelledOperator.colours.map ((forgetBeside Q).app J))
    rfl rfl fun _ => rfl

include hr

/-- **The kept colours** of the pairs are the fixed colour. -/
theorem equivalent_kept (Y : ColourEmbedding q r col) :
    AreNaturallyEquivalentOver r (v ≫ Y.kept) (SSet.const C.1) := by
  have := hr.1
  have h₁ := Y.isTransportOf_kept.comp_left v
  rw [h.pair_snd] at h₁
  obtain ⟨H, hH, h₂⟩ := h₁.whiskerLeft
  refine IsTransportOf.equivalent hr ⟨H, hH.trans (congrArg (_ ▷ _ ≫ ·) ?_), h₂⟩ h.keepFurther
    (CatTransfer.areNaturallyEquivalentOver_rfl _)
  exact nerveHomotopy_congr rfl rfl fun Z => heq_of_eq (colours_map_act Z.1 Z.2)

end IsTensorWithColour

end SatakeTheory
