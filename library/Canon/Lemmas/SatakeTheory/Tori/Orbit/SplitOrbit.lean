import Canon.Lemmas.LanglandsTheory.Tori.ColourInverse
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitAdjoint
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitFibres

/-!
# The right adjoint of values of colours from one factor of the fibres

Let the fibres of a family and of its colours be products, by transport to objects without the
colours that are kept when colours act on the family.  Then the values of colours have a right
adjoint over the base as soon as they have one over those objects, and this right adjoint keeps the
colours.

See more: Lurie, *Higher algebra*, Proposition 7.3.2.6.

## Main results

* `SatakeTheory.exists_adjunction_of_colours`
* `SatakeTheory.exists_rightAdjoint_fibreMap_orbit`: the right adjoint of an orbit map on a fibre.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsTheory

namespace SatakeTheory

variable {O C D : Type u} [Category.{0} O] [Category.{0} C] [Category.{0} D] {A : O ⥤ C}
  {J : C ⥤ O} {E R R' E' : SSet.{u}} {q : E ⟶ nerve O} {r : R ⟶ nerve C} {col : E ⟶ R}
  {ν : D ⥤ C} {w : D ⥤ O} {aR : R' ⟶ R} {pR : R' ⟶ nerve D} {aE : E' ⟶ E} {pE : E' ⟶ nerve D}
  {θ : ν ⟶ w ⋙ A}

/-- **The right adjoint of values of colours**: it exists as soon as it does where no colours are
kept, when the fibres of both families are products. -/
theorem exists_adjunction_of_colours (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
    (hcol : col ≫ r = q ≫ nerveMap A) (sR : IsPullback aR pR r (nerveMap ν))
    (sE : IsPullback aE pE q (nerveMap w)) {P : R' ⟶ E'} (hP : P ≫ pE = pR)
    (hPc : ∀ e, IsCoCartesianEdge pR e → IsCoCartesianEdge pE (P.app _ e)) {κ : R' ⟶ R}
    (hκ : IsTransportOf r θ pR aR κ) (hPκ : AreNaturallyEquivalentOver r (P ≫ aE ≫ col) κ)
    {Y : D → D} (g : ∀ X, X ⟶ Y X)
    (hR : ∀ X, ∃ (T : (fibre r (nerveEquiv.symm (ν.obj X)) : SSet.{u}) ⟶
          fibre r (nerveEquiv.symm ((w ⋙ A).obj X)))
        (T' : (fibre r (nerveEquiv.symm (ν.obj X)) : SSet.{u}) ⟶
          fibre r (nerveEquiv.symm (ν.obj (Y X)))),
      IsAssociatedFunctor r (nerve.edgeMk (θ.app X)) T ∧
        IsAssociatedFunctor r (nerve.edgeMk (ν.map (g X))) T' ∧ IsEquivalence (lift T T'))
    (hE : ∀ X, ∃ F : (fibre q (nerveEquiv.symm (w.obj X)) : SSet.{u}) ⟶
          fibre q (nerveEquiv.symm (w.obj (Y X))),
      IsAssociatedFunctor q (nerve.edgeMk (w.map (g X))) F ∧
        IsEquivalence (lift (colourMap hcol _) F))
    (hadj : ∀ X, ∃ (h₁ : Quasicategory _) (h₂ : Quasicategory _)
      (G : (⟨_, h₂⟩ : SSet.QCat.{u}) ⟶ ⟨_, h₁⟩), Nonempty (InfinityCat.Adjunction
        (ObjectProperty.homMk (fibreMap P hP (nerveEquiv.symm (Y X)))) G))
    (hR' : Quasicategory R') (hE' : Quasicategory E') :
    ∃ (ρ : E' ⟶ R') (adj : InfinityCat.Adjunction (C := (⟨R', hR'⟩ : SSet.QCat.{u}))
        (D := ⟨E', hE'⟩) (ObjectProperty.homMk P) (ObjectProperty.homMk ρ)),
      adj.IsOver pR pE ∧ AreNaturallyEquivalentOver r (ρ ≫ κ) (aE ≫ col) := by
  have sC := IsPullback.of_hasPullback r (nerveMap (w ⋙ A))
  have hpR : IsCoCartesianFibration pR := .of_isPullback sR hr
  have hpE : IsCoCartesianFibration pE := .of_isPullback sE hq
  have hpC : IsCoCartesianFibration (pullback.snd r (nerveMap (w ⋙ A))) := .of_isPullback sC hr
  let κ' : R' ⟶ pullback r (nerveMap (w ⋙ A)) := pullback.lift κ pR hκ.comp_eq
  let γ : E' ⟶ pullback r (nerveMap (w ⋙ A)) := pullback.lift (aE ≫ col) pE (by
    rw [Category.assoc, hcol, sE.w_assoc]
    rfl)
  have hκγ : AreNaturallyEquivalentOver (pullback.snd _ _) (P ≫ γ) κ' :=
    areNaturallyEquivalentOver_of_isPullback sC hr
      (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hP])
      (by rwa [Category.assoc, pullback.lift_fst, pullback.lift_fst])
  obtain ⟨ρ, adj, hover, hρ⟩ := exists_adjunction_of_factors
    (M := ⟨R', hR'⟩) (N := ⟨E', hE'⟩) (ObjectProperty.homMk P) hP hpR hpE hpC
    hPc (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) hκγ (fun s => by
      obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective s
      obtain ⟨a, ha⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hpR
        (nerve.edgeMk (g X))
      obtain ⟨b, hb⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hpE
        (nerve.edgeMk (g X))
      obtain ⟨T₁, T₂, hT₁, hT₂, hT₁₂⟩ := hR X
      obtain ⟨F, hF, hcF⟩ := hE X
      exact ⟨_, nerve.edgeMk (g X), a, b, ha, hb,
        isEquivalence_lift_kept hr sR sC _ (by rw [pullback.lift_fst]; exact hκ) (g X) hT₁ hT₂
          hT₁₂ ha,
        isEquivalence_lift_colours_baseChange hq hr hcol sE sC _ (pullback.lift_fst _ _ _)
          (g X) hF hcF hb, hadj X⟩)
  have := hr.1
  have := hpC.1
  refine ⟨ρ.hom, adj, hover, ?_⟩
  have h₁ := areNaturallyEquivalentOver_comp_base (r := r)
    (pullback.fst r (nerveMap (w ⋙ A))) sC.w hρ
  simpa only [Category.assoc, κ', γ, pullback.lift_fst] using h₁

/-- **The right adjoint of an orbit map on a fibre** is that of a value on the object. -/
theorem exists_rightAdjoint_fibreMap_orbit (hq : IsCoCartesianFibration q) {S : R ⟶ E}
    (hS : S ≫ q = r ≫ nerveMap J) {h : ν ⋙ J ⟶ w} (sR : IsPullback aR pR r (nerveMap ν))
    (sE : IsPullback aE pE q (nerveMap w)) {P : R' ⟶ E'} (hP : P ≫ pE = pR)
    (hPt : IsTransportOf q h pR (aR ≫ S) (P ≫ aE)) (Y : D)
    (hadj : ∀ (a : (fibre r (nerveEquiv.symm (ν.obj Y)) : SSet.{u}) ⟶
          fibre q (nerveEquiv.symm ((ν ⋙ J).obj Y)))
        (F : (fibre q (nerveEquiv.symm ((ν ⋙ J).obj Y)) : SSet.{u}) ⟶
          fibre q (nerveEquiv.symm (w.obj Y))),
      a ≫ (fibre q _).ι = (fibre r _).ι ≫ S → IsAssociatedFunctor q (nerve.edgeMk (h.app Y)) F →
        ∃ (h₁ : Quasicategory _) (h₂ : Quasicategory _)
          (G : (⟨_, h₂⟩ : SSet.QCat.{u}) ⟶ ⟨_, h₁⟩),
          Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (a ≫ F)) G)) :
    ∃ (h₁ : Quasicategory _) (h₂ : Quasicategory _) (G : (⟨_, h₂⟩ : SSet.QCat.{u}) ⟶ ⟨_, h₁⟩),
      Nonempty (InfinityCat.Adjunction
        (ObjectProperty.homMk (fibreMap P hP (nerveEquiv.symm Y))) G) := by
  have hv {D O : Type u} [Category.{0} D] [Category.{0} O] (F : D ⥤ O) (X : D) :
      (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm X) = nerveEquiv.symm (F.obj X) :=
    ComposableArrows.ext₀ rfl
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sR (hv ν Y)
  obtain ⟨e', he'⟩ := exists_fibre_iso_of_isPullback sE (hv w Y)
  let a : (fibre r (nerveEquiv.symm (ν.obj Y)) : SSet.{u}) ⟶
      fibre q (nerveEquiv.symm ((ν ⋙ J).obj Y)) :=
    Subcomplex.lift ((fibre r _).ι ≫ S) (range_le_fibre q _ _ (by
      rw [Category.assoc, hS, ← Category.assoc]
      exact (congrArg (· ≫ nerveMap J) (fibre_ι_comp _ _)).trans
        ((const_comp _ _).trans (congrArg SSet.const (hv J _)))))
  have ha : a ≫ (fibre q _).ι = (fibre r _).ι ≫ S := Subcomplex.lift_ι _ _
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
    (nerve.edgeMk (h.app Y))
  obtain ⟨h₁, h₂, G, ⟨adj⟩⟩ := hadj a F ha hF
  have : Quasicategory (fibre r (nerveEquiv.symm (ν.obj Y)) : SSet.{u}) := h₁
  have : Quasicategory (fibre q (nerveEquiv.symm (w.obj Y)) : SSet.{u}) := h₂
  have hM := quasicategory_of_iso e.symm
  have hN := quasicategory_of_iso e'.symm
  have hsq := hPt.areNaturallyEquivalent_fibre hq Y hF (a := e.hom ≫ a)
    (b := fibreMap P hP _ ≫ e'.hom)
    (by rw [Category.assoc, ha, ← Category.assoc, he, Category.assoc])
    (by
      rw [Category.assoc, he', ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ aE) (Subcomplex.lift_ι _ _))
  exact ⟨hM, hN, exists_rightAdjoint_of_equivalence (C := ⟨_, hM⟩) (D := ⟨_, hN⟩)
    (C' := ⟨_, h₁⟩) (D' := ⟨_, h₂⟩) (ObjectProperty.homMk (fibreMap P hP _)) adj
    (ΦC := ObjectProperty.homMk e.hom) (ΦD := ObjectProperty.homMk e'.hom)
    (isEquivalence_of_isIso e.hom) (isEquivalence_of_isIso e'.hom)
    ((Category.assoc e.hom a F).symm ▸ hsq)⟩

end SatakeTheory
