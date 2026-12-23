import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.NegatedColimits

/-!
# The value of a family of half-twisted sheaves at its one colour

Half-twisted sheaves over the tuple with one colour of Hecke kind alone are crystals on the chains
over its identity that are negated by the change of the sign of the root.  So families of them that
preserve small colimits have values at the colour that do.

## Main results

* `SatakeTheory.LocalHecke.exists_colourValue`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card} (hY : ∀ s, r = s)

include hL hY in
/-- **Families over one Hecke colour that preserve small colimits have such values at it.** -/
theorem exists_colourValue (hr : (Y.colour r).isHecke = true) {K : SSet.{u + 1}}
    {c : K ⟶ (fibre (automorphicFamily.proj k H X) (ComposableArrows.mk₀ Y) : SSet.{u + 1})}
    (hc : SSet.PreservesSmallColimits.{u} c) :
    ∃ C : K ⟶ sectionsInto (halfTwistedObjects k H X) (ComposableArrows.mk₀ Y),
      AreNaturallyEquivalent (C ≫ toFullFibre _ _) c ∧
        SSet.PreservesSmallColimits.{u} ((C ≫ (sectionsInto _ _).ι) ≫ colourValue k H X r) := by
  let Φ := BasedFunctor.id (localFibre hL (colourIdentity Y r)).toBasedCategory
  have hΦ : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Φ R)).IsEquivalence := fun R _ =>
    inferInstanceAs (𝟭 ((localFibre hL (colourIdentity Y r)).p.Fiber R)).IsEquivalence
  let γ := colourCentre hL hr
  have hγ := colourCentre_mul_self hL hr
  obtain ⟨A, hA, hA'⟩ : ∃ A : (Prestack.negatedSheaves _ (automorphismLoops γ.1.app) :
      SSet.{u + 1}) ⟶ sectionsInto (halfTwistedObjects k H X) (ComposableArrows.mk₀ Y),
      A ≫ (sectionsInto _ _).ι = (Prestack.negatedSheaves _ _).ι ≫ aloneSections hL hY Φ ∧
        A ≫ toFullFibre _ _ = colourToFibre hL hY hΦ hr γ hγ fun _ => rfl :=
    ⟨InfinityCat.fullMap (aloneSections hL hY Φ) fun N =>
      (isHalfTwisted_aloneSections_iff hL hY hΦ hr γ hγ (fun _ => rfl) N).2,
        Subcomplex.lift_ι _ _, rfl⟩
  obtain ⟨hN, hF, G, hG, hG'⟩ := isEquivalence_colourToFibre hL hY hΦ hr γ hγ fun _ => rfl
  have hGe : IsEquivalence G := ⟨hF, hN, _, hG'.symm, hG.symm⟩
  refine ⟨(c ≫ G) ≫ A, ?_, ?_⟩
  · refine (congrArg₂ AreNaturallyEquivalent ?_ (Category.comp_id c)).mp (hG'.comp_left c)
    exact (Category.assoc _ _ _).symm.trans ((congrArg ((c ≫ G) ≫ ·) hA'.symm).trans
      (Category.assoc _ _ _).symm)
  · have := quasicategory_moduleBase k
    have hC := isEquivalence_colourSections hL hΦ (r := r)
    have := hC.1
    have := hC.2.1
    have e : (((c ≫ G) ≫ A) ≫ (sectionsInto _ _).ι) ≫ colourValue k H X r =
        (c ≫ G) ≫ (Prestack.negatedSheaves _ _).ι ≫ colourSections hL Φ := by
      refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hA))).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (aloneSections_colourValue hL hY Φ))))
    exact (congrArg (SSet.PreservesSmallColimits.{u} ·) e).mpr
      (PresentableObj.preservesSmallColimits_comp
        (PresentableObj.preservesSmallColimits_comp hc hGe.preservesSmallColimits)
        (PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_negatedSheaves_ι γ hγ)
          hC.preservesSmallColimits))

end SatakeTheory.LocalHecke

end
