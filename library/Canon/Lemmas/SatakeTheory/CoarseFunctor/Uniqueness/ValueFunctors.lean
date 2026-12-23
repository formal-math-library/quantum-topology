import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.EdgeTransformation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TwoVariables
import Canon.Lemmas.SatakeTheory.Tori.Mates.CarriedWords
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleOrbits

/-!
# Known values of colours on modules

In a family over the operators colours act on modules without labels.  On homotopy categories their
values are a functor of pairs.  If the values of some colours on some modules are given by a map of
two variables, then this map gives the functor on these colours and modules.

## Main results

* `SatakeTheory.CoarseFunctor.hoPair_comp_tensorHom`: pairs of maps on homotopy categories.
* `SatakeTheory.CoarseFunctor.nonempty_hoValues_iso`: known values.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Pairs of maps on homotopy categories. -/
theorem hoPair_comp_tensorHom {A B C D : SSet.{w}} (f : A ⟶ C) (g : B ⟶ D) :
    hoPair A B ⋙ mapHo (f ⊗ₘ g) = (mapHo f).prod (mapHo g) ⋙ hoPair C D := by
  have h : f ⊗ₘ g = lift (fst _ _ ≫ f) (snd _ _ ≫ g) := by ext <;> simp
  have h₁ : hoPair A B ⋙ mapHo (fst _ _ ≫ f) = CategoryTheory.Prod.fst _ _ ⋙ mapHo f := by
    rw [mapHo_comp, ← Functor.assoc, hoPair_comp_fst]
  have h₂ : hoPair A B ⋙ mapHo (snd _ _ ≫ g) = CategoryTheory.Prod.snd _ _ ⋙ mapHo g := by
    rw [mapHo_comp, ← Functor.assoc, hoPair_comp_snd]
  rw [h]
  refine (congrArg (hoPair A B ⋙ ·) (mapHomotopyCategory_lift _ _)).trans ?_
  exact congrArg₂ (fun F G => Functor.prod' F G ⋙ hoPair C D) h₁ h₂

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R} {S : LabelledOperator.{w}}
  {P : newColours r ⊗ (fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) ⟶
    relabelled q}

/-- **Known values**: if `b` followed by `M` gives the values of the colours `C` on the modules `i`,
then it gives the functor of values on these colours and modules. -/
theorem nonempty_hoValues_iso (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
    (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
    (hid : ∀ P : FactorisationOperad.{w}, ∃ F : (fibre q (nerveEquiv.symm
        (PlainOperator.besideModule.obj P)) : SSet.{w}) ⟶
        fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)),
      IsAssociatedFunctor q (nerve.edgeMk (PlainOperator.forgetColours.app P)) F ∧
        IsEquivalence (CartesianMonoidalCategory.lift (colourMap hcol _) F))
    (h : ActsWithValues q r col (fst _ _) (snd _ _ ≫ (fibre q _).ι) P)
    {K A N : SSet.{w}} [Quasicategory K] [Quasicategory A]
    {C : K ⟶ fibre (pullback.snd r (nerveMap LabelledOperator.colours)) (nerveEquiv.symm S)}
    {i : A ⟶ fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0))} {b : K ⊗ A ⟶ N}
    {M : N ⟶ fibre (pullback.snd q (nerveMap LabelledOperator.relabel)) (nerveEquiv.symm S)}
    (hb : ActsWithValues q r col (fst _ _ ≫ C ≫ (fibre _ _).ι) (snd _ _ ≫ i ≫ (fibre _ _).ι)
      (b ≫ M ≫ (fibre _ _).ι)) :
    Nonempty (hoPair _ _ ⋙ mapHo b ⋙ mapHo M ≅ (𝟭 _).prod (mapHo i) ⋙ (mapHo C).prod (𝟭 _) ⋙
      hoValues P h.comp_eq (nerveEquiv.symm S)) := by
  have := hq.1
  have := (hq.of_isPullback (IsPullback.of_hasPullback q (nerveMap LabelledOperator.relabel))).1
  have h' := h.comp_left (C ≫ (fibre _ _).ι ⊗ₘ i)
  rw [tensorHom_fst, tensorHom_snd_assoc] at h'
  have hP : ((C ⊗ₘ i) ≫ fibreTransformation P h.comp_eq (nerveEquiv.symm S)) ≫ (fibre _ _).ι =
      (C ≫ (fibre _ _).ι ⊗ₘ i) ≫ P :=
    (Category.assoc _ _ _).trans ((congrArg ((C ⊗ₘ i) ≫ ·) (fibreTransformation_ι P _ _)).trans
      (tensorHom_comp_whiskerRight_assoc _ _ _ _))
  have e : AreNaturallyEquivalent (b ≫ M) ((C ⊗ₘ i) ≫ fibreTransformation P h.comp_eq _) :=
    areNaturallyEquivalent_of_fibre ((congrArg₂ (AreNaturallyEquivalentOver _)
      (Category.assoc _ _ _) hP).mpr (hb.equivalent hq hr hcol hcc hid h'
        (CatTransfer.areNaturallyEquivalentOver_rfl _)))
  have := quasicategory_tensorObj K A
  have := quasicategory_fibre (pullback.snd q (nerveMap LabelledOperator.relabel))
    (nerveEquiv.symm S)
  obtain ⟨j⟩ := e.nonempty_iso_hoFunctor
  have h₁ : mapHo (b ≫ M) = mapHo b ⋙ mapHo M := mapHo_comp _ _
  have h₂ : hoPair K A ⋙ mapHo ((C ⊗ₘ i) ≫ fibreTransformation P h.comp_eq (nerveEquiv.symm S)) =
      (𝟭 _).prod (mapHo i) ⋙ (mapHo C).prod (𝟭 _) ⋙ hoValues P h.comp_eq _ := by
    rw [mapHo_comp, ← Functor.assoc, hoPair_comp_tensorHom]
    rfl
  exact ⟨eqToIso (congrArg (hoPair K A ⋙ ·) h₁.symm) ≪≫ Functor.isoWhiskerLeft (hoPair K A) j ≪≫
    eqToIso h₂⟩

end SatakeTheory.CoarseFunctor

end
