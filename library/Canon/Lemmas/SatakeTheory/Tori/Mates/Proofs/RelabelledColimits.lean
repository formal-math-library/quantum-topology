import Canon.Lemmas.InfinityCat.RelativeTensor.Restriction
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.ColourPairs
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.NewColourDiagonals
import Canon.Lemmas.SatakeTheory.Tori.Mates.KeptColours
import Canon.Lemmas.SatakeTheory.Tori.Mates.RelabelledOperations
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap

/-!
# Colimits and the action of a colour on modules with new labels

A family of Hecke colours beside modules with new labels is given by a sheaf and a module.  If the
colours of a family over the operators of Hecke actions act by a functor that preserves colimits in
the sheaf and in the module, then so do they on the modules with new labels.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.isPair_iff_relabelled`: pairs in the family and with new labels.
* `SatakeTheory.preservesColimitsInEachVariable_relabelled`: colimits in the sheaf and the module.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet LanglandsSpectral
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (algebraPart moduleObject)

noncomputable section

namespace SatakeTheory

open LabelledOperator

/-- What is carried in a pullback is carried in the family. -/
theorem Carries.map_of_isPullback_of_heq {C D : Type u} [Category.{0} C] [Category.{0} D]
    {F : C ⥤ D} {A B K : SSet.{u}} {a : A ⟶ B} {p : A ⟶ nerve C} {q : B ⟶ nerve D}
    (sq : IsPullback a p q (nerveMap F)) (hq : IsCoCartesianFibration q) {x y : C} {f : x ⟶ y}
    {x' y' : D} {g : x' ⟶ y'} (hx : F.obj x = x') (hy : F.obj y = y') (hg : HEq (F.map f) g)
    {v : K ⟶ (fibre p (nerveEquiv.symm x) : SSet.{u})} {v' : K ⟶ fibre q (nerveEquiv.symm x')}
    (hv : v ≫ (fibre _ _).ι ≫ a = v' ≫ (fibre _ _).ι)
    {w : K ⟶ (fibre p (nerveEquiv.symm y) : SSet.{u})} {w' : K ⟶ fibre q (nerveEquiv.symm y')}
    (hw : w ≫ (fibre _ _).ι ≫ a = w' ≫ (fibre _ _).ι) (h : Carries p f v w) :
    Carries q g v' w' := by
  subst hx hy
  obtain rfl := eq_of_heq hg
  obtain ⟨θ, hθ⟩ := exists_fibre_iso_of_isPullback sq (s := nerveEquiv.symm x)
    (v := nerveEquiv.symm (F.obj x)) (ComposableArrows.ext₀ rfl)
  obtain ⟨η, hη⟩ := exists_fibre_iso_of_isPullback sq (s := nerveEquiv.symm y)
    (v := nerveEquiv.symm (F.obj y)) (ComposableArrows.ext₀ rfl)
  obtain rfl : v ≫ θ.hom = v' := (cancel_mono (fibre _ _).ι).1 (by rw [Category.assoc, hθ, hv])
  obtain rfl : w ≫ η.hom = w' := (cancel_mono (fibre _ _).ι).1 (by rw [Category.assoc, hη, hw])
  exact h.comp_nerveMap sq.w (fun _ => hq.isCoCartesianEdge_app_of_isPullback sq) hθ hη

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {A : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}} (hQ : IsCoCartesianFibration Q)
  {colours : A ⟶ representationFamily X W}
  {hcol : colours ≫ representationFamily.proj X W = Q ≫ nerveMap algebraPart} {n : ℕ}
  {hcol' : (pullback.fst Q (nerveMap PlainOperator.toHecke) ≫ colours) ≫
    representationFamily.proj X W = plainProj Q ≫ nerveMap PlainOperator.colours}
  {P : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X W)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
        (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))}
  (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W n ≫ (fibre _ _).ι)

/-- Modules with new labels as modules. -/
theorem isPullback_relabelled (Q : A ⟶ nerve HeckeActionOperad.{u + 1}) :
    IsPullback (pullback.fst (plainProj Q) (nerveMap relabel) ≫ pullback.fst _ _)
      (pullback.snd _ _) Q (nerveMap (relabel ⋙ PlainOperator.toHecke)) :=
  (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)

include hQ hP

/-- **Pairs of a sheaf and a module with new labels** are those of the family. -/
theorem isPair_iff_relabelled {K : SSet.{u + 1}}
    {V : K ⟶ (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1})}
    {N : K ⟶ (fibre (pullback.snd (plainProj Q) (nerveMap relabel))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n)) : SSet.{u + 1})}
    {N' : K ⟶ (fibre Q (nerveEquiv.symm (moduleObject (n + 1))) : SSet.{u + 1})}
    (hN : N ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = N' ≫ (fibre _ _).ι)
    {a : K ⟶ (fibre (pullback.snd (plainProj Q) (nerveMap relabel)) (nerveEquiv.symm
      (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n)) : SSet.{u + 1})}
    {g : K ⟶ (fibre Q (nerveEquiv.symm (ModuleFibre.withModule (wholeObj.{u} n) (n + 1))) :
      SSet.{u + 1})}
    (hg : a ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = g ≫ (fibre _ _).ι) :
    IsPair hcol (ModuleFibre.forgetColours (wholeObj n) (n + 1)) (V ≫ fromSpreadSheaves X W n) N'
        g ↔ AreNaturallyEquivalent (a ≫ fibreMap (moduleColours hcol') (moduleColours_comp hcol') _)
        (V ≫ P) ∧ Carries (pullback.snd (plainProj Q) (nerveMap relabel))
          (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n).toModuleAlone a N := by
  have hO : withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n = wholeObj.{u} n :=
    colours_moduleObject (Fin.elim0 : Fin 0 → _)
  have hO' : (relabel ⋙ PlainOperator.toHecke).obj (labelled (withModule.{u + 1}
      ⟨FinPtd.of 0, Fin.elim0⟩ n) n) = ModuleFibre.withModule (wholeObj.{u} n) (n + 1) :=
    congrArg (ModuleFibre.withModule · (n + 1)) hO
  have sM := isPullback_relabelled Q
  have hf := map_toModuleAlone_heq n
  refine and_congr ?_ ⟨fun h => .of_isPullback_of_heq sM hQ hO' rfl hf hg hN h,
    fun h => h.map_of_isPullback_of_heq sM hQ hO' rfl hf hg hN⟩
  obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback
    (representationFamily.proj X W) (nerveMap (relabel ⋙ PlainOperator.colours)))
    (s := nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))
    (v := nerveEquiv.symm (wholeObj.{u} n)) (ComposableArrows.ext₀ hO)
  have hx : (a ≫ fibreMap (moduleColours hcol') (moduleColours_comp hcol') _) ≫ c.hom =
      g ≫ coloursAt hcol _ := by
    refine (cancel_mono (fibre _ _).ι).1 ?_
    have hγ : moduleColours hcol' ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ pullback.fst _ _ ≫ colours := pullback.lift_fst _ _ _
    have h := congrArg (· ≫ colours) hg
    simp only [Category.assoc] at h ⊢
    rw [hc, coloursAt_ι, ← h, ← hγ]
    exact congrArg (a ≫ ·) (Straightening.fibreMap_ι_assoc _ (moduleColours_comp hcol') _ _)
  have hx' : P ≫ c.hom = fromSpreadSheaves X W n := by
    refine (cancel_mono (fibre _ _).ι).1 ?_
    rw [Category.assoc, hc]
    exact hP
  rw [← hx, ← hx', ← Category.assoc]
  refine ⟨fun h => ?_, fun h => h.comp_right c.hom⟩
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h.comp_right c.inv

/-- **The action of a colour on modules with new labels preserves colimits** in the sheaf and in the
module if it does in the family. -/
theorem preservesColimitsInEachVariable_relabelled {K : SSet.{u + 1}}
    {D : K ⟶ fibre Q (nerveEquiv.symm (moduleObject (n + 1)))}
    (h : ∀ {g b}, IsPair hcol (ModuleFibre.forgetColours (wholeObj n) (n + 1))
      (fst _ _ ≫ fromSpreadSheaves X W n) (snd _ _ ≫ D) g →
        Carries Q (ModuleFibre.colourAction n id) g b → PreservesColimitsInEachVariable.{u} b)
    {M : K ⟶ fibre (pullback.snd (plainProj Q) (nerveMap relabel))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n))}
    (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = D ≫ (fibre _ _).ι)
    {a : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⊗ K ⟶
      fibre (pullback.snd (plainProj Q) (nerveMap relabel))
        (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))}
    (h₁ : AreNaturallyEquivalent
      (a ≫ fibreMap (moduleColours hcol') (moduleColours_comp hcol') _) (fst _ _ ≫ P))
    (h₂ : Carries (pullback.snd (plainProj Q) (nerveMap relabel))
      (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n).toModuleAlone a (snd _ _ ≫ M))
    {b} (hb : Carries (pullback.snd (plainProj Q) (nerveMap relabel))
      (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) a b) : PreservesColimitsInEachVariable.{u} b := by
  have sM := isPullback_relabelled Q
  have hO' : (relabel ⋙ PlainOperator.toHecke).obj (labelled (withModule.{u + 1}
      ⟨FinPtd.of 0, Fin.elim0⟩ n) n) = ModuleFibre.withModule (wholeObj.{u} n) (n + 1) :=
    congrArg (ModuleFibre.withModule · (n + 1)) (colours_moduleObject (Fin.elim0 : Fin 0 → _))
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sM
    (s := nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))
    (v := nerveEquiv.symm (ModuleFibre.withModule (wholeObj.{u} n) (n + 1)))
    (ComposableArrows.ext₀ hO')
  obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback sM
    (s := nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n))
    (v := nerveEquiv.symm (moduleObject (n + 1))) (ComposableArrows.ext₀ rfl)
  have hg : a ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      (a ≫ e.hom) ≫ (fibre _ _).ι := (Category.assoc _ _ _).trans (congrArg (a ≫ ·) he) |>.symm
  have hb' : b ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      (b ≫ c.hom) ≫ (fibre _ _).ι := (Category.assoc _ _ _).trans (congrArg (b ≫ ·) hc) |>.symm
  have hN := congrArg (snd (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) _ ≫ ·) hM
  simp only [← Category.assoc (snd _ _)] at hN
  have hM' := IsCoCartesianFibration.of_isPullback sM hQ
  have := hM'.1
  have : Quasicategory (fibre (pullback.snd (plainProj Q) (nerveMap relabel))
    (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n)) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have := hQ.1
  have : Quasicategory (fibre Q (nerveEquiv.symm (moduleObject (n + 1))) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have key := (h ((isPair_iff_relabelled hQ hP hN hg).2 ⟨h₁, h₂⟩) (hb.map_of_isPullback_of_heq sM hQ
    hO' rfl (map_actOn_heq n) hg hb')).comp (isEquivalence_of_isIso c.inv).preservesSmallColimits
  rwa [Category.assoc, c.hom_inv_id, Category.comp_id] at key

end SatakeTheory

end
