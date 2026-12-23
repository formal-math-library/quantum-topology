import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverEnds
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.CoverInvariants

/-!
# Values of Hecke colours with the permutations of the labels

A Hecke colour acts at tuples of points of the curve, and its value at a crystal on bundles is a
crystal on bundles with tuples of points. The permutations of the points may act on the value. Over
a family of bundles with an ordered set of points the value is the image of the crystal under a
kernel on pairs of bundles that agree off the points. The permutations act on the kernel, too, and
trivially where they fix the points.

## Main definition

* `SatakeTheory.MainEquivalence.IsActedValue`: values with permutations.
-/

noncomputable section

universe u

open CategoryTheory Limits CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral InfinityCat
open LanglandsTheory DerivedGeometry SSet SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd deRhamMap)

namespace SatakeTheory.MainEquivalence

/-- Maps of the cover over the base are seen at the second bundle. -/
theorem deRhamMap_moveFirst_coverSecond {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {H : Type u} [CommRing H] [HopfAlgebra k H] (L : StackLine (bunStack X (hopfGroup k H)))
    {S R : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
    {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X}
    {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    {a : (affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory} (h : a.comp φ = φ) :
    deRhamMap (moveFirst (pairsToBase (p := p) (v := v) L) h) ≫ deRhamMap (coverSecond L φ) =
      deRhamMap (coverSecond L φ) ≫ deRhamMap (moveFirst (rootBase L S) h) :=
  deRhamMap_moveFirst_pairOfEq _ h

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n : ℕ}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)
  (F : sheafColours (squareRootGerbe L).deRham)
  {v : Equiv.Perm (ULift.{u} (Fin (n + 1))) →
    (((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin (n + 1))))).deRham ⟶
      ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin (n + 1))))).deRham)}
  {hv : ∀ σ τ, v σ ≫ v τ = v (σ * τ)} (N : ActedSheaf hv)

/-- The sheaf `N` on bundles with tuples of points, with permutations, is **the value of the Hecke
colour `v₀` at `F`**: over a cover with labelled points it is the universal image of `F` under the
sheaf of the colour on pairs of bundles that agree off these points. The permutations of the labels
act on this sheaf, and trivially where they fix the points. -/
def IsActedValue : Prop :=
  ∀ {S R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
    {p : U ⟶ (algSpec (.of k)).obj (op S)} {w : U ⟶ X} [Mono (lift w p)]
    {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
    (hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op))
    {z : ULift.{u} (Fin (n + 1)) → ((algSpec (.of k)).obj (op R) ⟶ X)}
    (d : graphsComplement z ≅ U') (hd : d.hom ≫ lift (q ≫ w) p' = graphsComplementι _)
    {b : Equiv.Perm (ULift.{u} (Fin (n + 1))) →
      ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
    (hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)) (hφ : ∀ σ, (b σ).comp φ = φ)
    (_ : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j)),
    ∃ (G : (fiberProduct φ (rootBase L S)).deRham ⟶
        ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin (n + 1))))).deRham)
      (_ : G ≫ Tori.bundlePart X (squareRootGerbe L) _ =
        deRhamMap (fiberProductSnd φ (rootBase L S)) ≫ deRhamMap (rootOver L))
      (_ : G ≫ Tori.tuplePart (squareRootGerbe L) _ =
        deRhamMap (fiberProductFst φ (rootBase L S)) ≫ pointsToScheme (𝟙 _) ≫
          _root_.MainEquivalence.tupleMap z)
      (hvG : ∀ σ, deRhamMap (moveFirst (rootBase L S) (hφ σ)) ≫ G = G ≫ v σ)
      (K : ActedSheaf (deRhamMap_moveFirst_comp hb hφ (pairsToBase (p := p) (v := w) L)))
      (_ : ∀ {K₀ : Type u} [Field K₀] [IsAlgClosed K₀] [Algebra k K₀]
        (x : (affineBase (.of k K₀)).toBasedCategory ⥤ᵇ
          (fiberProduct φ (pairsToBase (p := p) (v := w) L)).toBasedCategory) (σ),
        x.comp (moveFirst (pairsToBase L) (hφ σ)) = x →
          ∃ h, (colourPullback (deRhamMap x)).map (K.move σ).hom = eqToHom h)
      (_ : K.obj ≅ (colourPullback (deRhamMap ((coverLabels L (z := fun j => z ⟨j⟩) hq d.hom
        hd).chains (isStep_colourAction.{u} id)))).obj
          ((toSheafColours _).obj (hoObj (labelsChainSheaf hG id hv₀))))
      (η : ((ActedSheaf.ofBase (fun σ => deRhamMap_moveFirst_snd (pairsToBase L) (hφ σ))
          ((colourPullback (deRhamMap (fiberProductFst _ _))).obj
            ((colourPullback (deRhamMap (rootOver L))).obj F))).tensor K).obj ⟶
        (colourPullback (deRhamMap (coverSecond L φ))).obj
          (N.pullback (deRhamMap_moveFirst_comp hb hφ (rootBase L S)) G hvG).obj),
      (colourPullback (deRhamMap (coverSecond L φ))).IsUniversalArrowTo η ∧
      ∀ σ, (((ActedSheaf.ofBase (fun σ => deRhamMap_moveFirst_snd (pairsToBase L) (hφ σ))
          ((colourPullback (deRhamMap (fiberProductFst _ _))).obj
            ((colourPullback (deRhamMap (rootOver L))).obj F))).tensor K).move σ).hom ≫
          (colourPullback (deRhamMap (moveFirst (pairsToBase L) (hφ σ)))).map η =
        η ≫ (((N.pullback (deRhamMap_moveFirst_comp hb hφ (rootBase L S)) G hvG).pullback
          (deRhamMap_moveFirst_comp hb hφ (pairsToBase L)) (deRhamMap (coverSecond L φ))
            fun σ => deRhamMap_moveFirst_coverSecond L (hφ σ)).move σ).hom

end SatakeTheory.MainEquivalence

end
