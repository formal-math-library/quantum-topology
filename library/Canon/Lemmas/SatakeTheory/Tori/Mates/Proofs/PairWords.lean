import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.ColourPairs
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.NewColourDiagonals
import Canon.Lemmas.SatakeTheory.Tori.Mates.CarriedWords
import Canon.Lemmas.SatakeTheory.Tori.Mates.KeptColours
import Canon.Lemmas.SatakeTheory.Tori.Mates.RelabelledOperations
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap

/-!
# Words given by one colour beside a module

Let colours and modules with a given tuple of labels come with a family of pairs.  If the colour of
each such pair acts on its module with a value from a second family, then this second family is the
action of the words that the colours give on the modules, naturally in both.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main results

* `SatakeTheory.isPullback_moduleColours`: modules with new labels are modules.
* `SatakeTheory.nonempty_wordAction_iso_of_isPair`: the action of the words.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsStatement SSet SegalAction
open LanglandsTheory.RanTuples (wholeObj)
open LanglandsStatement.HeckeActionOperad (algebraPart moduleObject)
open InfinityCat.SegalFibration (mapHo fibreHoAt)

noncomputable section

namespace SatakeTheory

open LabelledOperator

variable {A R : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {r : R ⟶ nerve FactorisationOperad.{u + 1}} {colours : A ⟶ R}
  {hcol : colours ≫ r = Q ≫ nerveMap algebraPart} {n : ℕ}

/-- Modules with new labels, with their colours, are modules. -/
theorem isPullback_moduleColours (hcol' : (pullback.fst Q (nerveMap PlainOperator.toHecke) ≫
    colours) ≫ r = plainProj Q ≫ nerveMap PlainOperator.colours) :
    IsPullback (pullback.fst (plainProj Q) (nerveMap relabel) ≫ pullback.fst _ _)
      (moduleColours hcol' ≫ pullback.snd _ _) Q (nerveMap (relabel ⋙ PlainOperator.toHecke)) :=
  (moduleColours_comp hcol').symm ▸
    (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)

/-- **Words given by one colour beside a module** act by the values of the colour on the module. -/
theorem nonempty_wordAction_iso_of_isPair (hQ : IsCoCartesianFibration Q)
    (hr : IsCoCartesianFibration r)
    (hid : LanglandsTheory.IdentifiesFibre hcol (ModuleFibre.forgetColours (wholeObj n) (n + 1)))
    {hcol' : (pullback.fst Q (nerveMap PlainOperator.toHecke) ≫ colours) ≫ r =
      plainProj Q ≫ nerveMap PlainOperator.colours}
    (hten : IsTensored (indexFunctor (pullback.snd r
        (nerveMap (relabel ⋙ PlainOperator.colours)))) (mapHo (moduleColours hcol'))
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n) (ForgetsColours n))
    (ht : ForgetsColours n (toModuleAlone
      (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n) n)))
    {C B : SSet.{u + 1}} [Quasicategory C] [Quasicategory B]
    {v : C ⟶ fibre r (nerveEquiv.symm (wholeObj.{u} n))}
    {v' : C ⟶ fibre (pullback.snd r (nerveMap (relabel ⋙ PlainOperator.colours)))
      (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))}
    (hv : v' ≫ (fibre _ _).ι ≫ pullback.fst _ _ = v ≫ (fibre _ _).ι)
    {N : B ⟶ fibre Q (nerveEquiv.symm (moduleObject (n + 1)))}
    {N' : B ⟶ fibre (moduleColours hcol' ≫ pullback.snd _ _)
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n))}
    (hN : N' ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = N ≫ (fibre _ _).ι)
    {a : C ⊗ B ⟶ fibre Q (nerveEquiv.symm (moduleObject (n + 1)))}
    {a' : C ⊗ B ⟶ fibre (moduleColours hcol' ≫ pullback.snd _ _)
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n))}
    (ha : a' ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = a ≫ (fibre _ _).ι)
    (hact : ∀ g, IsPair hcol (ModuleFibre.forgetColours (wholeObj n) (n + 1)) (fst _ _ ≫ v)
      (snd _ _ ≫ N) g → Carries Q (ModuleFibre.colourAction n id) g a) :
    Nonempty (hoPair _ _ ⋙ mapHo a' ⋙ fibreHoAt _ _ _ ≅
      wordAction (o := labelled ⟨FinPtd.of 0, Fin.elim0⟩ n) hten
        ((mapHo v' ⋙ fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht)
        (mapHo N' ⋙ fibreHoAt _ _ _)) := by
  let p := pullback.snd r (nerveMap (relabel ⋙ PlainOperator.colours))
  have hO : withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n = wholeObj.{u} n :=
    congrArg (FactorisationOperad.mk (FinPtd.of 1)) (funext fun i => by fin_cases i; rfl)
  obtain ⟨g, hg⟩ := SatakeTheory.exists_isPair hcol hQ hr.1 hid (fst _ _ ≫ v) (snd _ _ ≫ N)
  have sM := isPullback_moduleColours hcol'
  have hO' : (relabel ⋙ PlainOperator.toHecke).obj (labelled (withModule.{u + 1}
      ⟨FinPtd.of 0, Fin.elim0⟩ n) n) = ModuleFibre.withModule (wholeObj.{u} n) (n + 1) :=
    congrArg (ModuleFibre.withModule · (n + 1)) hO
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sM
    (s := nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))
    (v := nerveEquiv.symm (ModuleFibre.withModule (wholeObj.{u} n) (n + 1)))
    (ComposableArrows.ext₀ hO')
  obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback r
    (nerveMap (relabel ⋙ PlainOperator.colours)))
    (s := nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))
    (v := nerveEquiv.symm (wholeObj.{u} n)) (ComposableArrows.ext₀ hO)
  have hrp : IsCoCartesianFibration (moduleColours hcol' ≫ p) := .of_isPullback sM hQ
  have hp : IsCoCartesianFibration p := .of_isPullback (.of_hasPullback _ _) hr
  have hge : (g ≫ e.inv) ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      g ≫ (fibre _ _).ι := by
    rw [Category.assoc, ← he, e.inv_hom_id_assoc]
  have hx : ((g ≫ e.inv) ≫ InfinityCat.fibreMap (moduleColours hcol') rfl _) ≫ c.hom =
      g ≫ coloursAt hcol _ := by
    refine (cancel_mono (fibre _ _).ι).1 ?_
    have hγ : moduleColours hcol' ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ pullback.fst _ _ ≫ colours := pullback.lift_fst _ _ _
    have h := congrArg (· ≫ colours) hge
    simp only [Category.assoc] at h ⊢
    rw [hc, coloursAt_ι, ← h, ← hγ]
    exact congrArg (g ≫ e.inv ≫ ·) (Straightening.fibreMap_ι_assoc _ rfl _ _)
  have hx' : v' ≫ c.hom = v := by
    refine (cancel_mono (fibre _ _).ι).1 ?_
    rw [Category.assoc, hc]
    exact hv
  have hi : AreNaturallyEquivalent ((g ≫ e.inv) ≫ InfinityCat.fibreMap (moduleColours hcol') rfl _)
      (fst _ _ ≫ v') := by
    have h := hg.1.comp_right c.inv
    rw [← hx, ← hx'] at h
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  exact nonempty_wordAction_iso hp.1 hrp.1 hten ht hi
    (.of_isPullback_of_heq sM hQ hO' rfl (map_toModuleAlone_heq n) hge
      (congrArg (snd _ _ ≫ ·) hN) hg.2)
    (.of_isPullback_of_heq sM hQ hO' rfl (map_actOn_heq n) hge ha (hact g hg))

end SatakeTheory

end
