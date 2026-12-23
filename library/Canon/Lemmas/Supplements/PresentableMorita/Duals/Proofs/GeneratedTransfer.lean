import Canon.Bridge.Proofs.InfinityCat.Rectification.ElementsLifts
import Canon.Bridge.Proofs.InfinityCat.Rectification.LiftsOverNerve
import Canon.Bridge.Proofs.InfinityCat.Rectification.SegalReindex
import Canon.Lemmas.FoundationalLemmas.CoCartesianUpToEquivalence.Transfer
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.TransportTensor
import Canon.Lemmas.Supplements.PresentableMorita.Duals.GeneratedLifts
import Canon.Lemmas.Links3.Proofs.FactorizationHomology.ChiralHomology

/-!
# Generated lifts over the rectified diagram

A symmetric monoidal infinity-category is equivalent, over the nerve of finite pointed sets, to the
relative nerve of its rectified diagram, and fibrations with generated lifts over the one restrict
to fibrations with generated lifts over the other.

## Main results

* `Supplements.exists_isEquivalence_relativeNerve`
* `Supplements.exists_hasGeneratedLifts_elements`
-/

universe u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.Rectification
open Published3.Links.UnderlyingTensors renaming gammaBase → nerveBase

noncomputable section

namespace Supplements

variable {X Y V W : SSet.{u}} {q : X ⟶ NFin.{u}} {f : X ⟶ V} {w : W ⟶ V}

/-- Lifts stay generated along an equivalence over the nerve of finite pointed sets. -/
theorem HasGeneratedLifts.comp {p : Y ⟶ NFin.{u}} {g : Y ⟶ X} (hg : InfinityCat.IsEquivalence g)
    (e : g ≫ q = p) (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (h : HasGeneratedLifts q f w) : HasGeneratedLifts p (g ≫ f) w := by
  subst e
  have := hq.1
  have := hp.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have key := FoundationalLemmas.isCoCartesianEdge_app_iff (p := q) hg
  exact
    { isCoCartesianFibration := h.isCoCartesianFibration
      isEquivalence_pi := fun hx _ e he hρ T hT =>
        h.isEquivalence_pi hx (fun i => (e i).map g) (fun i => (key _).2 (he i)) hρ T hT
      exists_of_isCoCartesianEdge := fun {e} he y hy =>
        h.exists_of_isCoCartesianEdge ((key e).2 he) (hy.trans
          (congrArg (f.app _) (δ_naturality_apply g 0 e)))
      exists_of_isColimitCocone := fun {K} k₀ c x hx y hy => by
        have hG := (hg.isEquivalenceOver hp hq rfl).isEquivalence_fibreMap (NFin.pt 1)
        exact h.exists_of_isColimitCocone k₀ ((hG.isColimitCocone_comp_iff hx.1).2 hx) hy }

/-- A coCartesian fibration over the nerve of a category is equivalent to the relative nerve of its
rectified diagram, by a map that gives back the values of slice sections. -/
theorem exists_isEquivalence_relativeNerve {I : Type u} [Category.{0} I]
    {p : X ⟶ nerve I} (hp : IsCoCartesianFibration p)
    [Quasicategory (Canon.relativeNerve (straighten p))] :
    ∃ g : Canon.relativeNerve (straighten p) ⟶ X,
      g ≫ p = relativeNerveBase (straighten p) ∧ InfinityCat.IsEquivalence g ∧
        AreNaturallyEquivalent (elementsToRelativeNerve p ≫ g) (elementsToTotal p) := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  have he := rlp_elementsToTotal hp
  have : Quasicategory (elements p) := quasicategory_of_rlp he
  have hv := hasVerticalLifts_elementsToRelativeNerve hp
  obtain ⟨x, hx⟩ := hv.exists_lift (𝟙 _)
  have hr := (isEquivalence_iff_isCategoricalEquivalence _).2 hv.isCategoricalEquivalence
  have hi := (isEquivalence_of_isIso (𝟙 (Canon.relativeNerve (straighten p)))
    ).of_areNaturallyEquivalent hx.areNaturallyEquivalent.symm
  have hx' := hr.of_comp_right hi
  refine ⟨x ≫ elementsToTotal p, ?_, hx'.comp ((isEquivalence_iff_isCategoricalEquivalence _).2
    (isCategoricalEquivalence_of_rlp he)), ?_⟩
  · obtain ⟨-, H, -, h₁, hH, -⟩ := hx
    have hb := ι₁ ≫= hH
    rw [reassoc_of% h₁, ι₁_fst_assoc, Category.assoc] at hb
    rw [Category.assoc, elementsToTotal_comp]
    exact hb.symm
  · have h : AreNaturallyEquivalent (elementsToRelativeNerve p ≫ x) (𝟙 _) := by
      refine InfinityCat.IsEquivalence.cancel_left hx' ?_
      have := hx.areNaturallyEquivalent.comp_right x
      rwa [Category.id_comp, Category.assoc, ← Category.comp_id x, Category.assoc] at this
    have := h.comp_right (elementsToTotal p)
    rwa [Category.assoc, Category.id_comp] at this

/-- Lifts generated over a symmetric monoidal infinity-category are so over the relative nerve of
its rectified diagram, along a map that gives back the values of slice sections. -/
theorem exists_hasGeneratedLifts_elements (hq : InfinityCat.IsSymmetricMonoidal q)
    (h : HasGeneratedLifts q f w) :
    ∃ g : Canon.relativeNerve (Rectification.symmetricMonoidal hq).diagram ⟶ X,
      HasGeneratedLifts (nerveBase _) (g ≫ f) w ∧
        AreNaturallyEquivalent
          (elementsToRelativeNerve q ≫ (segalReindexIso (straighten q)).inv ≫ g)
          (elementsToTotal q) := by
  have hc := hq.isCoCartesianFibration
  have := quasicategory_relativeNerve_finPtd (straighten q) (quasicategory_straightenObj hc)
  obtain ⟨g, hg, he, hgt⟩ := exists_isEquivalence_relativeNerve hc
  let i := segalReindexIso (straighten q)
  have hi : (i.hom ≫ g) ≫ q = nerveBase (Rectification.symmetricMonoidal hq).diagram :=
    (Category.assoc _ _ _).trans (congrArg (i.hom ≫ ·) hg)
  have he' : InfinityCat.IsEquivalence (i.hom ≫ g) := he.iso_comp_iso i (Iso.refl _)
  refine ⟨i.hom ≫ g, h.comp he' hi
    (Published3.Links.ChiralHomology.isCoCartesianFibration_gammaBase
      (Rectification.symmetricMonoidal hq).isQuasicategory) hc, ?_⟩
  exact (congrArg (fun r => AreNaturallyEquivalent (elementsToRelativeNerve q ≫ r) _)
    (i.inv_hom_id_assoc g)).mpr hgt

end Supplements

end
