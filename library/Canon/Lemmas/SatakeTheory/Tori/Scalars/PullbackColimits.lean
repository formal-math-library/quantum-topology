import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations
import Canon.Lemmas.InfinityCat.PrRLimits.RightMapPullback
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits

/-!
# Colimits in the fibres of a family with changed colours

Let colours of a family be given by a map to another family, and change them by a base change of
this family.  Then colimits in the fibres are those of the objects and of their colours.

See more: Lurie, *Higher topos theory*, Lemma 5.4.5.5.

## Main results

* `SatakeTheory.preservesSmallColimits_fibreMap_colours`: the projections preserve small colimits.
* `SatakeTheory.preservesSmallColimits_of_colours`: so do maps to the family whose projections do.
* `SatakeTheory.preservesSmallColimits_of_baseChange`: maps to a base change of a family.
-/

universe v u

open CategoryTheory Limits SSet Simplicial InfinityCat

namespace SatakeTheory

/-- **A map to a base change of a family preserves small colimits** in a fibre if it does as one to
the family. -/
theorem preservesSmallColimits_of_baseChange {A A' S S' B V : SSet.{u}} {p : A ⟶ S} {p' : A' ⟶ S'}
    {a : A' ⟶ A} {l : S' ⟶ S} (sq : IsPullback a p' p l) [InnerFibration p] {q : B ⟶ V}
    [InnerFibration q] {i : V ⟶ S'} {z : B ⟶ A'} {t : V _⦋0⦌} (hz : z ≫ p' = q ≫ i)
    (hz' : (z ≫ a) ≫ p = q ≫ i ≫ l)
    (h : SSet.PreservesSmallColimits.{v} (fibreMapOver (i ≫ l) (z ≫ a) hz' t)) :
    SSet.PreservesSmallColimits.{v} (fibreMapOver i z hz t) := by
  have := quasicategory_fibre q t
  have := quasicategory_fibre p (l.app _ (i.app _ t))
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq (s := i.app _ t) rfl
  refine preservesSmallColimits_of_comp_iso e (Eq.mpr (congrArg _
    ((cancel_mono (fibre p (l.app _ (i.app _ t))).ι).1 ?_)) h)
  exact (Category.assoc _ _ _).trans ((_ ≫= he).trans ((Category.assoc _ _ _).symm.trans
    ((Subcomplex.lift_ι _ _ =≫ a).trans
      ((Category.assoc _ _ _).trans (Subcomplex.lift_ι _ _).symm))))

/-- Equal maps preserve the same colimits in a fibre. -/
theorem preservesSmallColimits_congr {A B T V : SSet.{u}} {p : A ⟶ T} {q : B ⟶ V} {i i' : V ⟶ T}
    {z z' : B ⟶ A} {hz : z ≫ p = q ≫ i} {t : V _⦋0⦌} (h : z' = z) (hi : i' = i)
    (hz' : z' ≫ p = q ≫ i') (hc : SSet.PreservesSmallColimits.{v} (fibreMapOver i z hz t)) :
    SSet.PreservesSmallColimits.{v} (fibreMapOver i' z' hz' t) := by
  subst h hi
  exact hc

/-- **Equivalent maps over the base preserve the same colimits** in a fibre. -/
theorem preservesSmallColimits_of_equivalent {A B T V : SSet.{u}} {p : A ⟶ T} [InnerFibration p]
    {q : B ⟶ V} {i : V ⟶ T} {z z' : B ⟶ A} {hz : z ≫ p = q ≫ i} (hz' : z' ≫ p = q ≫ i) {t : V _⦋0⦌}
    (h : AreNaturallyEquivalentOver p z z')
    (hc : SSet.PreservesSmallColimits.{v} (fibreMapOver i z hz t)) :
    SSet.PreservesSmallColimits.{v} (fibreMapOver i z' hz' t) := by
  have := quasicategory_fibre p (i.app _ t)
  obtain ⟨H, h₀, h₁, hq, hi⟩ := (CatTransfer.areNaturallyEquivalentOver_comp_left (fibre q t).ι
    h).exists_invertibleTransformation
  refine (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    (areNaturallyEquivalent_fibre H (h₀.trans (Subcomplex.lift_ι _ _).symm)
      (h₁.trans (Subcomplex.lift_ι _ _).symm) ?_ hi)).1 hc
  rw [hq, Category.assoc, hz, reassoc_of% fibre_ι_comp, SSet.const_comp, comp_const]

variable {A R G F T W : SSet.{u}} {qA : A ⟶ T} {qG : G ⟶ W} {j : W ⟶ T} {K : G ⟶ A}
  (w : K ≫ qA = qG ≫ j) {S : R ⟶ A} {qR : R ⟶ T} (hS : S ≫ qA = qR) {f : F ⟶ G} {g : F ⟶ R}
  (sq : IsPullback f g K S) {s : W _⦋0⦌} [InnerFibration qA] [InnerFibration qG] [InnerFibration qR]

omit [InnerFibration qG] in
/-- Colours are an isofibration in a fibre if they are with the base. -/
theorem isIsofibration_fibreMapOver (h : InfinityCat.IsIsofibration
    (InfinityCat.fibreMap (pullback.lift K qG w) (pullback.lift_snd _ _ _) s)) :
    InfinityCat.IsIsofibration (fibreMapOver j K w s) := by
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback qA j) (s := s) rfl
  refine h.of_isPullback (IsPullback.of_horiz_isIso (fst := 𝟙 _) (g := e.inv) ⟨?_⟩)
  rw [Category.id_comp, Iso.eq_comp_inv]
  exact (cancel_mono (fibre qA (j.app _ s)).ι).1 ((Category.assoc _ _ _).trans ((_ ≫= he).trans
    ((Category.assoc _ _ _).symm.trans ((Subcomplex.lift_ι _ _ =≫ _).trans
      ((Category.assoc _ _ _).trans ((_ ≫= pullback.lift_fst _ _ _).trans
        (Subcomplex.lift_ι _ _).symm))))))

include sq hS

/-- **The projections to the objects and to the colours preserve small colimits.** -/
theorem preservesSmallColimits_fibreMap_colours (hg : g ≫ qR = (f ≫ qG) ≫ j)
    (hK : InfinityCat.IsIsofibration (fibreMapOver j K w s))
    (hG : SSet.IsCocomplete.{v} (fibre qG s : SSet.{u}))
    (hR : SSet.IsCocomplete.{v} (fibre qR (j.app _ s) : SSet.{u}))
    (hKc : SSet.PreservesSmallColimits.{v} (fibreMapOver j K w s))
    (hSc : SSet.PreservesSmallColimits.{v} (InfinityCat.fibreMap S hS (j.app _ s))) :
    SSet.PreservesSmallColimits.{v} (fibreMapOver j g hg s) ∧
      SSet.PreservesSmallColimits.{v} (InfinityCat.fibreMap (p := f ≫ qG) f rfl s) := by
  subst hS
  have := quasicategory_fibre qA (j.app _ s)
  have := quasicategory_fibre qG s
  have := quasicategory_fibre (S ≫ qA) (j.app _ s)
  have sq' := isPullback_fibreMapOver sq.flip j hg w s
  have : Quasicategory (fibre (f ≫ qG) s : SSet.{u}) := (hK.of_isPullback sq'.flip).1
  have h (L : SSet.{u}) (hL : ∀ n, Small.{v} (L.obj n)) := preservesColimitsOfShape_of_isPullback hK
    sq' (hasColimitsOfShape_of_isCocomplete hR hL)
    (hasColimitsOfShape_of_isCocomplete hG hL) ((preservesSmallColimits_iff _).1 hSc L hL)
    ((preservesSmallColimits_iff _).1 hKc L hL)
  exact ⟨(preservesSmallColimits_iff _).2 fun L hL => (h L hL).1,
    (preservesSmallColimits_iff _).2 fun L hL => (h L hL).2⟩

/-- **A map to the family preserves small colimits in a fibre** if its objects and their colours
do. -/
theorem preservesSmallColimits_of_colours {B V : SSet.{u}} {qB : B ⟶ V} [InnerFibration qB]
    {i : V ⟶ W} {z : B ⟶ F} {t : V _⦋0⦌} (hz : z ≫ f ≫ qG = qB ≫ i) (hz₁ : (z ≫ f) ≫ qG = qB ≫ i)
    (hz₂ : (z ≫ g) ≫ qR = qB ≫ i ≫ j) (hg : g ≫ qR = (f ≫ qG) ≫ j)
    (hK : InfinityCat.IsIsofibration (fibreMapOver j K w (i.app _ t)))
    (hKc : SSet.PreservesSmallColimits.{v} (fibreMapOver j K w (i.app _ t)))
    (h₁ : SSet.PreservesSmallColimits.{v} (fibreMapOver i (z ≫ f) hz₁ t))
    (h₂ : SSet.PreservesSmallColimits.{v} (fibreMapOver (i ≫ j) (z ≫ g) hz₂ t)) :
    SSet.PreservesSmallColimits.{v} (fibreMapOver (π' := f ≫ qG) i z hz t) := by
  subst hS
  have := quasicategory_fibre qA (j.app _ (i.app _ t))
  have := quasicategory_fibre qG (i.app _ t)
  have := quasicategory_fibre (S ≫ qA) (j.app _ (i.app _ t))
  have := hK.2.2.1
  have sq' := isPullback_fibreMapOver sq.flip j hg w (i.app _ t)
  have : Quasicategory (fibre (f ≫ qG) (i.app _ t) : SSet.{u}) := (hK.of_isPullback sq'.flip).1
  have := quasicategory_fibre qB t
  have e₁ : fibreMapOver (π' := f ≫ qG) i z hz t ≫
      InfinityCat.fibreMap (p := f ≫ qG) f rfl (i.app _ t) = fibreMapOver i (z ≫ f) hz₁ t :=
    (cancel_mono (fibre qG (i.app _ t)).ι).1 ((Category.assoc _ _ _).trans
      ((_ ≫= Subcomplex.lift_ι _ _).trans ((Category.assoc _ _ _).symm.trans
        ((Subcomplex.lift_ι _ _ =≫ f).trans
          ((Category.assoc _ _ _).trans (Subcomplex.lift_ι _ _).symm)))))
  have e₂ : fibreMapOver (π' := f ≫ qG) i z hz t ≫ fibreMapOver j g hg (i.app _ t) =
      fibreMapOver (i ≫ j) (z ≫ g) hz₂ t :=
    (cancel_mono (fibre (S ≫ qA) (j.app _ (i.app _ t))).ι).1 ((Category.assoc _ _ _).trans
      ((_ ≫= Subcomplex.lift_ι _ _).trans ((Category.assoc _ _ _).symm.trans
        ((Subcomplex.lift_ι _ _ =≫ g).trans
          ((Category.assoc _ _ _).trans (Subcomplex.lift_ι _ _).symm)))))
  exact (preservesSmallColimits_iff _).2 fun L hL => preservesColimitsOfShape_of_comp sq'
    (e₂ ▸ (preservesSmallColimits_iff _).1 h₂ L hL) (e₁ ▸ (preservesSmallColimits_iff _).1 h₁ L hL)
    ((preservesSmallColimits_iff _).1 hKc L hL)

end SatakeTheory
