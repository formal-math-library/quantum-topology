import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointComparisons
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.CanonicalSlice
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ColourClass
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourLabels
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.CrystalsIn

/-!
# The sheaf of a colour as a product

If the sheaf of a colour on discs is the product of a crystal at the point of the curve and a
crystal on the chains, then so is its sheaf on the chains by which it acts.

## Main results

* `SatakeTheory.HeckeSlices.nonempty_colourCrystal_iso`: the sheaf on all chains.
* `SatakeTheory.HeckeSlices.nonempty_atPoint_colourCrystal_iso`: at a chain with a given last bundle.
-/

noncomputable section

universe u

open ClassicalLanglands hiding schemePrestack
open CategoryTheory AlgebraicGeometry Limits SSet InfinityCat LanglandsStatement LanglandsTheory
  DerivedGeometry SatakeTheory.Tori MonoidalCategory SatakeTheory.Transforms
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory.LocalHecke (localFibre stepPoint)
open LanglandsTheory.CrystalPoint (schemePrestack)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass)

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
  {C : HoCrystals (schemePrestack X)} (hC : sheafClass (discSheaf hL hv₀) =
    pullbackClass (deRhamMap (stepPoint hL)) (sheafClass C.as.as) * sheafClass J.as.as)

include hC in
/-- **The sheaf of a colour on the chains by which it acts** is a product if the one on discs is. -/
theorem nonempty_colourCrystal_iso :
    Nonempty (colourCrystal hG hv₀ ≅ (Crystals.pull (((chainColour hG
        (id : Fin (0 + 1) → Fin (0 + 1))).comp (discChain hL hG _)).comp (stepPoint hL))).obj
          ((Crystals.ofStable _).obj C) ⊗
      (Crystals.pull ((chainColour hG (id : Fin (0 + 1) → Fin (0 + 1))).comp
        (discChain hL hG _))).obj ((Crystals.ofStable _).obj J)) := by
  let D := (chainColour hG (id : Fin (0 + 1) → Fin (0 + 1))).comp (discChain hL hG _)
  have h : toSkeleton (colourCrystal hG hv₀) =
      pullbackClass (deRhamMap D) (sheafClass (discSheaf hL hv₀)) := by
    refine (sheafClass_chainSheaf hG _ hv₀).trans ?_
    rw [colourSheaf_eq_pullback hL hG, ← Prestack.pullbackClass_sheafClass,
      ← pullbackClass_deRhamMap_comp]
  have h' {Y Z : ClassicalPrestack k} (f : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
      (A : HoCrystals Z) : toSkeleton ((Crystals.pull f).obj ((Crystals.ofStable Z).obj A)) =
        pullbackClass (deRhamMap f) (sheafClass A.as.as) :=
    Tori.toSkeleton_colourPullback (deRhamMap f) _
  refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (h.trans ?_)
  refine Eq.trans ?_ (Skeleton.toSkeleton_tensorObj _ _).symm
  refine Eq.trans ?_ (congrArg₂ (· * ·) (h' (D.comp (stepPoint hL)) C) (h' D J)).symm
  exact (congrArg (pullbackClass (deRhamMap D)) hC).trans
    ((map_mul (pullbackClass (deRhamMap D)) _ _).trans
      (congrArg (· * _) (pullbackClass_deRhamMap_comp _ _ _).symm))

variable [IsAlgClosed k] {e : (squareRootGerbe L).obj}
  {x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e)) ⟶ X} (z : (chainsTo e x).obj)

/-- Crystals on the curve at the point of a colour. -/
theorem nonempty_atPoint_stepPoint_iso :
    Nonempty (atPoint ((chainsDisc hG hL e x).comp (stepPoint hL)) z ≅
      Crystals.pull (schemeMap (testHom (Hecke.paramHom ((chainsToSlice e x).obj z)) ≫ x))) := by
  refine nonempty_atPoint_iso_schemeMap _ ?_
  obtain ⟨h, hy⟩ := exists_map_crossDisc hG z.1
  have h₁ : (crossDisc hG z.1).chain.map ≫ eqToHom (((chainsDisc hG hL e x).comp
      (stepPoint hL)).w_obj z) = 𝟙 ((chainsTo e x).p.obj z) := by
    rw [hy]
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  refine (congrArg (testHom _ ≫ ·) (points_colourDisc hG z _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((PuncturedDiscData.testHom_comp _ _).symm.trans (congrArg testHom h₁))).trans ?_)
  exact (congrArg (· ≫ _) ((algSpec (.of k)).map_id _)).trans (Category.id_comp _)

include hC in
/-- **The sheaf of a colour at a chain** with a given last bundle. -/
theorem nonempty_atPoint_colourCrystal_iso :
    Nonempty ((atPoint (chainsToι e x) z).obj (colourCrystal hG hv₀) ≅
      (Crystals.pull (schemeMap (testHom (Hecke.paramHom ((chainsToSlice e x).obj z)) ≫ x))).obj
        ((Crystals.ofStable _).obj C) ⊗
          (atPoint (chainsDisc hG hL e x) z).obj ((Crystals.ofStable _).obj J)) := by
  obtain ⟨i⟩ := nonempty_colourCrystal_iso hG hv₀ hL hC
  obtain ⟨i₁⟩ := nonempty_atPoint_stepPoint_iso hG hL z
  have h {B : ClassicalPrestack k} (r : (actionFibre L (id : Fin (0 + 1) →
      Fin (0 + 1))).toBasedCategory ⥤ᵇ B.toBasedCategory) (M : Crystals B) :
      (atPoint (chainsToι e x) z).obj ((Crystals.pull r).obj M) =
        (atPoint ((chainsToι e x).comp r) z).obj M :=
    congrArg (fun R => R.obj M) (Crystals.pull_comp ((pointPrestack z).comp (chainsToι e x)) r).symm
  exact ⟨(atPoint (chainsToι e x) z).mapIso i ≪≫
    (Functor.Monoidal.μIso (atPoint (chainsToι e x) z) _ _).symm ≪≫
      ((eqToIso (h _ _) ≪≫ i₁.app _) ⊗ᵢ eqToIso (h _ _))⟩

end SatakeTheory.HeckeSlices

end
