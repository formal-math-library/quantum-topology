import Canon.Lemmas.MainEquivalence.Isogeny.AloneLabels
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.UniversalColours

/-!
# Maps of families keep the values of colours

Two families of objects with colours have universal colours over an object of each.  A map between
them that keeps colours and sends the first object to the second sends values of colours on the
first to values on the second.

## Main result

* `SatakeTheory.CoarseFunctor.UniversalColours.equivalent_orbit`.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsTheory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {O C D : Type w} [Category.{0} O] [Category.{0} C] [Category.{0} D] {A : O ⥤ C}
  {E₁ R₁ E₂ R₂ : SSet.{w}} {q₁ : E₁ ⟶ nerve O} {r₁ : R₁ ⟶ nerve C} {col₁ : E₁ ⟶ R₁}
  {q₂ : E₂ ⟶ nerve O} {r₂ : R₂ ⟶ nerve C} {col₂ : E₂ ⟶ R₂} {ν : D ⥤ C} {σ ω : D ⥤ O} {α : σ ⟶ ω}
  {c : O} {δ : σ ⟶ (Functor.const D).obj c}
  {y₁ : (fibre q₁ (nerveEquiv.symm c) : SSet.{w}) _⦋0⦌}
  {y₂ : (fibre q₂ (nerveEquiv.symm c) : SSet.{w}) _⦋0⦌}

/-- **Maps of families keep the values of colours.** -/
theorem UniversalColours.equivalent_orbit (U₁ : UniversalColours q₁ r₁ col₁ ν α δ y₁)
    (U₂ : UniversalColours q₂ r₂ col₂ ν α δ y₂) (hq₂ : IsCoCartesianFibration q₂)
    (hr₂ : IsCoCartesianFibration r₂) (hcol : col₂ ≫ r₂ = q₂ ≫ nerveMap A)
    (hcc : ∀ e, IsCoCartesianEdge q₂ e → IsCoCartesianEdge r₂ (col₂.app _ e))
    (hid : ∀ X : D, ∃ T : (fibre q₂ (nerveEquiv.symm (σ.obj X)) : SSet.{w}) ⟶
        fibre q₂ (nerveEquiv.symm c), IsAssociatedFunctor q₂ (nerve.edgeMk (δ.app X)) T ∧
      IsEquivalence (lift (colourMap hcol _) T)) {g : E₁ ⟶ E₂} (hg : g ≫ q₂ = q₁)
    (hgc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (g.app _ e)) {φ : R₁ ⟶ R₂}
    (hφ : φ ≫ r₂ = r₁) (h : AreNaturallyEquivalentOver r₂ (g ≫ col₂) (col₁ ≫ φ))
    (hy : g.app _ y₁.1 = y₂.1) :
    AreNaturallyEquivalentOver (pullback.snd q₂ (nerveMap ω)) (U₁.orbit ≫ pulledMap g hg _)
      (pulledMap φ hφ _ ≫ U₂.orbit) := by
  have := hq₂.1
  have := hr₂.1
  have := quasicategory_fibre q₂ (nerveEquiv.symm c)
  have hs : pulledMap φ hφ (nerveMap ν) ≫ pullback.snd r₂ (nerveMap ν) = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  have hf : pulledMap φ hφ (nerveMap ν) ≫ pullback.fst r₂ (nerveMap ν) = pullback.fst _ _ ≫ φ :=
    pullback.lift_fst _ _ _
  have hf' : pulledMap g hg (nerveMap ω) ≫ pullback.fst q₂ (nerveMap ω) = pullback.fst _ _ ≫ g :=
    pullback.lift_fst _ _ _
  have hs' : pulledMap g hg (nerveMap ω) ≫ pullback.snd q₂ (nerveMap ω) = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  -- the colours
  have h₁ : AreNaturallyEquivalentOver r₂ ((U₁.beside ≫ g) ≫ col₂)
      ((pulledMap φ hφ _ ≫ U₂.beside) ≫ col₂) := by
    have a := CatTransfer.areNaturallyEquivalentOver_comp_left U₁.beside h
    have b := CatTransfer.areNaturallyEquivalentOver_comp_right φ hφ U₁.beside_colours
    have c := CatTransfer.areNaturallyEquivalentOver_comp_left (pulledMap φ hφ _)
      (CatTransfer.areNaturallyEquivalentOver_symm hr₂ U₂.beside_colours)
    rw [hf] at c
    simp only [Category.assoc] at a b c ⊢
    exact CatTransfer.areNaturallyEquivalentOver_trans hr₂ a
      (CatTransfer.areNaturallyEquivalentOver_trans hr₂ b c)
  -- the object beside them
  have h₂ : AreNaturallyEquivalentOver q₂ ((U₁.module ≫ (fibre q₁ _).ι) ≫ g)
      (pulledMap φ hφ _ ≫ U₂.module ≫ (fibre q₂ _).ι) := by
    have hι : fibreMap g hg (nerveEquiv.symm c) ≫ (fibre q₂ _).ι = (fibre q₁ _).ι ≫ g :=
      Subcomplex.lift_ι _ _
    have hy' : (fibreMap g hg (nerveEquiv.symm c)).app _ y₁ = y₂ := Subtype.ext hy
    have a := U₁.module_equivalent.comp_right (fibreMap g hg (nerveEquiv.symm c))
    have b := U₂.module_equivalent.comp_left (pulledMap φ hφ _)
    rw [const_comp, hy'] at a
    rw [comp_const] at b
    have e := (a.trans b.symm).comp_fibre_ι
    rwa [Category.assoc, hι, Category.assoc, ← Category.assoc] at e
  have h₃ := areNaturallyEquivalentOver_of_isTransportOf hcol hq₂ hr₂ hcc hid
    (U₁.isTransportOf_module.comp_over hg hgc)
    (hs ▸ U₂.isTransportOf_module.comp_left (pulledMap φ hφ _)) h₁ h₂
  refine areNaturallyEquivalentOver_of_isPullback (IsPullback.of_hasPullback _ _) hq₂ ?_ ?_
  · rw [Category.assoc, Category.assoc, hs']
    exact U₁.isOver.1.trans (hs.symm.trans (congrArg (_ ≫ ·) U₂.isOver.1.symm))
  · rw [Category.assoc, Category.assoc, hf']
    exact (U₁.isTransportOf_orbit.comp_over hg hgc).equivalent hq₂
      (hs ▸ U₂.isTransportOf_orbit.comp_left (pulledMap φ hφ _)) h₃

end SatakeTheory.CoarseFunctor

end
