import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.RestrictionClass
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.LocalColour
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.RootedArrow

/-!
# The sheaf of a colour on chains with points of the Grassmannian

Let one Hecke colour act and let the discs of a family of chains on the curve be those of points of
the Grassmannian, naturally in the chain.  Then the sheaf of the colour on the chains is that of the
Grassmannian at these points.

## Main results

* `SatakeTheory.CoarseFunctor.pullbackClass_chainSheaf`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass)
open SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)

/-- **The points of the Grassmannian at a point of the curve as chains on discs.** -/
abbrev fibreChains (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    (grassmannianGerbeAt (H := H) x).toBasedCategory ⥤ᵇ (discFibre hL).toBasedCategory :=
  (grassmannianGerbeAt.inclusion x).comp (rootsOverColour (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) 0)

/-- The crystal of a colour on the Grassmannian is its sheaf on discs, pulled back. -/
theorem sheafClass_fibreRestriction (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    sheafClass (fibreRestriction ⟨_, v₀, hv₀⟩ rfl x) =
      pullbackClass (deRhamMap (fibreChains hL x)) (sheafClass (discSheaf hL hv₀)) := by
  have h := sheafClass_grassmannianRestriction (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) 0 (leftFibrations_localPoints hL) hv₀
      (leaves_singlePart _)
  have h' : HeckeAction.fibreSheaf (hlift := exists_isHomLift_of_leftFibrations hL)
      (hfac := existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
      (leftFibrations_localPoints hL) hv₀ (colourPart.{u} 0) (leaves_singlePart _) =
        discSheaf hL hv₀ :=
    HeckeAction.sheaf_ext ((Hecke.sectionMap_pulledSheaf hv₀ _ _ _ _).trans
      (sectionMap_discSheaf hL hv₀).symm)
  have h'' := h.trans (congrArg (fun M => pullbackClass (deRhamMap (rootsOverColour
    (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) 0))
      (sheafClass M)) h')
  exact (Prestack.pullbackClass_sheafClass (deRhamMap (grassmannianGerbeAt.inclusion x))
    _).symm.trans ((congrArg (pullbackClass _) h'').trans (pullbackClass_deRhamMap_comp _ _ _).symm)

/-- **The sheaf of a colour on chains whose discs are those of points of the Grassmannian.** -/
theorem pullbackClass_chainSheaf {Z : ClassicalPrestack k}
    {x : testScheme (CommAlgCat.of k k) ⟶ X}
    {A : Z.toBasedCategory ⥤ᵇ (actionFibre L e).toBasedCategory}
    {Φ : Z.toBasedCategory ⥤ᵇ (grassmannianGerbeAt (H := H) x).toBasedCategory}
    (β : (A.comp (chainColour hG e)).comp (discChain hL hG s) ⟶ Φ.comp (fibreChains hL x)) :
    pullbackClass (deRhamMap A) (sheafClass (chainSheaf hG hv₀)) =
      pullbackClass (deRhamMap Φ) (sheafClass (fibreRestriction ⟨_, v₀, hv₀⟩ rfl x)) := by
  rw [sheafClass_chainSheaf, colourSheaf_eq_pullback hL hG s hv₀,
    ← Prestack.pullbackClass_sheafClass, ← pullbackClass_deRhamMap_comp,
    ← pullbackClass_deRhamMap_comp, sheafClass_fibreRestriction hL,
    ← pullbackClass_deRhamMap_comp, pullbackClass_eq_of_natTrans β]

end SatakeTheory.CoarseFunctor

end
