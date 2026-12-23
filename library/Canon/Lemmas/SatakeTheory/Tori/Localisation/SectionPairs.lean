import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionEquivalence
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionsOverFibre
import Canon.Lemmas.SatakeTheory.Tori.Orbit.LabelledPairs

/-!
# Sections over the fibre category of an object, up to equivalence

Equivalent families of sections over the fibre category of an object give equivalent maps to the
family of sections over it.  Maps to the family of sections that are given by values at all pairs
are given there by the values at the pairs over the object.

## Main definitions and results

* `SatakeTheory.SectionFamily.areNaturallyEquivalent_overFiber`
* `SatakeTheory.SectionFamily.fiberPairs`: the pairs over an object.
* `SatakeTheory.SectionFamily.comp_fibreMap_lift`: maps that are given by values at pairs.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Functor
  InfinityCat

noncomputable section

namespace SatakeTheory.SectionFamily

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {E E' K : SSet.{u}} {p : E ⟶ nerve D}
  {π : D ⥤ O} {o : O} {H H' : nerve (π.Fiber o) ⊗ K ⟶ E}
  (hH : H ≫ p = fst _ _ ≫ nerveMap Fiber.fiberInclusion)

/-- **Equivalent families of sections over the fibre category** are equivalent over the object. -/
theorem areNaturallyEquivalent_overFiber [π.IsFibered] (hp : IsCoCartesianFibration p)
    (hH' : H' ≫ p = fst _ _ ≫ nerveMap Fiber.fiberInclusion)
    (h : AreNaturallyEquivalentOver p H H') :
    AreNaturallyEquivalent (overFiber H hH) (overFiber H' hH') := by
  have e := (areNaturallyEquivalent_fibreMap_map hH hH' (nerveEquiv.symm o) hp h).comp_left
    (overFiber (𝟙 _) (Category.id_comp _))
  rwa [overFiber_map _ _ hH (Category.id_comp H) hH,
    overFiber_map _ _ hH' (Category.id_comp H') hH'] at e

variable {q : E' ⟶ nerve O} (c : K ⟶ fibre q (nerveEquiv.symm o))

/-- Objects over an object of the base lie under those of its fibre category. -/
theorem comp_fibre_eq_fiberInclusion : (snd (nerve (π.Fiber o)) K ≫ c ≫ (fibre q _).ι) ≫ q =
    (fst _ _ ≫ nerveMap Fiber.fiberInclusion) ≫ nerveMap π :=
  ((congrArg (fun f => snd _ _ ≫ c ≫ f) (fibre_ι_comp q _)).trans
    ((congrArg (snd _ _ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _))).trans
      ((congrArg (fst _ _ ≫ ·) nerveMap_fiberInclusion_comp).trans (SSet.comp_const _ _)).symm

/-- Objects over an object of the base, with those of its fibre category. -/
def fiberPairs : nerve (π.Fiber o) ⊗ K ⟶ matchedPairs q (nerveMap π) :=
  matchedPair (snd _ _ ≫ c ≫ (fibre q _).ι) (fst _ _ ≫ nerveMap Fiber.fiberInclusion)
    (comp_fibre_eq_fiberInclusion c)

/-- **Maps to the family of sections that are given by values at pairs**, over one object. -/
theorem comp_fibreMap_lift {f : (matchedPairs q (nerveMap π) : SSet.{u}) ⟶ E}
    (hf : f ≫ p = (matchedPairs q (nerveMap π)).ι ≫ snd _ _) (h : fiberPairs c ≫ f = H) :
    c ≫ fibreMap (lift f hf) (lift_proj f hf) _ = overFiber H hH := by
  subst h
  refine (cancel_mono (fibre _ _).ι).1 (hom_ext ?_ fun z y h₁ h₂ => ?_)
  · exact congrArg (c ≫ ·) (fibre_ι_comp q _)
  · exact (eval_lift f hf _ y h₁ h₁.symm).trans (eval_overFiber _ hH z y h₂).symm

end SatakeTheory.SectionFamily

end
