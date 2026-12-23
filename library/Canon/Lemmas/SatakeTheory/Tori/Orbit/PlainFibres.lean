import Canon.Lemmas.LanglandsTheory.Hecke.Unit.ColouredDetection
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Structure

/-!
# Fibres over operators without scalars

Where colours and transport along an operation identify a fibre of a family with a product, they do
so for a base change of the family, in particular for its part without scalars.

## Main results

* `SatakeTheory.exists_value_of_isPullback`
* `SatakeTheory.exists_value_of_identifiesFibre`
-/

universe u w

open CategoryTheory Limits Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsStatement LanglandsTheory Opposite

noncomputable section

namespace SatakeTheory

/-- Colours and a value that identify a fibre with a product do so after a base change. -/
theorem exists_value_of_isPullback {A A' R S S' T : SSet.{w}} {q : A ⟶ S} {r : R ⟶ T} {π : S ⟶ T}
    {c : A ⟶ R} {hc : c ≫ r = q ≫ π} {a : A' ⟶ A} {q' : A' ⟶ S'} {g : S' ⟶ S}
    (sq : IsPullback a q' q g) {π' : S' ⟶ T} (hπ : g ≫ π = π') (hc' : (a ≫ c) ≫ r = q' ≫ π')
    {s s' : S' _⦋0⦌} {v v' : S _⦋0⦌} (f : Edge s s') (f' : Edge v v') (hs : g.app _ s = v)
    (hs' : g.app _ s' = v') (hf : g.app _ f.edge = f'.edge)
    (h : ∃ F : (fibre q v : SSet.{w}) ⟶ fibre q v', IsAssociatedFunctor q f' F ∧
      InfinityCat.IsEquivalence (lift (colourMap hc v) F)) :
    ∃ F : (fibre q' s : SSet.{w}) ⟶ fibre q' s', IsAssociatedFunctor q' f F ∧
      InfinityCat.IsEquivalence (lift (colourMap hc' s) F) := by
  subst hs hs' hπ
  obtain rfl : f' = f.map g := Edge.ext hf.symm
  obtain ⟨F, hF, he⟩ := h
  refine ⟨_, hF.of_isPullback sq f, ?_⟩
  have h₀ : colourMap hc' s = (fibreIsoOfIsPullback sq s).hom ≫ colourMap hc (g.app _ s) := by
    refine (cancel_mono (fibre r _).ι).1 ((colourMap_ι hc' s).trans ?_)
    refine ((Category.assoc _ _ _).trans ((_ ≫= colourMap_ι hc _).trans ?_)).symm
    exact (Category.assoc _ _ _).symm.trans
      ((fibreIsoOfIsPullback_hom_ι sq s =≫ c).trans (Category.assoc _ _ _))
  rw [h₀]
  have := he.iso_comp_iso (fibreIsoOfIsPullback sq s)
    (whiskerLeftIso _ (fibreIsoOfIsPullback sq s').symm)
  refine (congrArg InfinityCat.IsEquivalence ?_).mp this
  simp

variable {A R : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {r : R ⟶ nerve FactorisationOperad.{u + 1}} {c : A ⟶ R}
  {hc : c ≫ r = Q ≫ nerveMap HeckeActionOperad.algebraPart}

/-- The same for the part of a family without scalars. -/
theorem exists_value_of_identifiesFibre {X Y : PlainOperator.{u + 1}} (f : X ⟶ Y)
    (h : IdentifiesFibre hc (PlainOperator.toHecke.map f))
    (hc' : (pullback.fst Q (nerveMap PlainOperator.toHecke) ≫ c) ≫ r =
      pullback.snd Q (nerveMap PlainOperator.toHecke) ≫ nerveMap PlainOperator.colours) :
    ∃ F : (fibre (pullback.snd Q (nerveMap PlainOperator.toHecke)) (nerveEquiv.symm X) :
        SSet.{u + 1}) ⟶ fibre (pullback.snd Q (nerveMap PlainOperator.toHecke)) (nerveEquiv.symm Y),
      IsAssociatedFunctor (pullback.snd Q (nerveMap PlainOperator.toHecke)) (nerve.edgeMk f) F ∧
        InfinityCat.IsEquivalence (lift (colourMap hc' _) F) := by
  have hs : ∀ Z : PlainOperator.{u + 1}, (nerveMap PlainOperator.toHecke).app (op ⦋0⦌)
      (nerveEquiv.symm Z) = nerveEquiv.symm (PlainOperator.toHecke.obj Z) := fun Z =>
    ComposableArrows.ext₀ rfl
  exact exists_value_of_isPullback (IsPullback.of_hasPullback Q (nerveMap PlainOperator.toHecke))
    (π := nerveMap HeckeActionOperad.algebraPart) (hc := hc) rfl hc' (nerve.edgeMk f)
    (nerve.edgeMk (PlainOperator.toHecke.map f)) (hs X) (hs Y)
    (nerveMap_app_mk₁ PlainOperator.toHecke f) h

end SatakeTheory

end
