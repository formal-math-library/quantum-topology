import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ActionEdge
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.LocalColour
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ShiftedChains
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.TrivialRoots

/-!
# The action of a colour on modifications that shift the degrees

Let a Hecke colour with one label act on a half-twisted crystal on bundles of a torus with a tuple
of points, and let its sheaf vanish at the modifications that do not shift the degrees by `l`.  Then
on the modifications that do, the result at the last bundle is the crystal at the first bundle times
the sheaf of the colour.  If the line of the twist is trivialised, this holds for the untwisted
crystals, and the factor comes from the disc.

## Main results

* `SatakeTheory.Tori.pullbackClass_lastTuple_of_shift`: modifications with roots.
* `SatakeTheory.Tori.pullbackClass_untwist_of_shift`: modifications without roots.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad LanglandsStatement.ModuleOperation
open DerivedGeometry.ClassicalPrestack (deRhamMap prodLift)
open DerivedGeometry.Prestack (sheafPullback pullbackClass sheafClass qcohHo)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.OneLabel

noncomputable section

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)

section Action

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hU : ∀ (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
    (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card),
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG)
        ((SubOperation.toOperation σ).map (pushHom c)))))
  {c₀ : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject 0).points) :
    SSet.{u + 1}) _⦋0⦌} (hc₀ : c₀.1.1 = ⟨_, v₀, hv₀⟩)
  {M N : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌}
  (h : IsAction χ hχ e (SSet.const c₀ : Δ[0] ⟶ _) (SSet.const M ≫ crystalsToFibre hG s)
    (SSet.const N ≫ crystalsToFibre hG s))
  {r : ℕ} (f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {l : Fin r → ℤ}
  (hV : ∀ (c : (actionFibre L e).obj) (d d' : Fin r → ℤ),
    Nontrivial ((actionFibre L e).p.obj c) →
    HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start _)).obj
      ((forgetCurveRoots L _).obj c)) →
    HasDegrees (coordinate f) d' ((cutFunctor (finish _)).obj ((forgetCurveRoots L _).obj c)) →
    d' ≠ d + l → VanishesAt (hoObj (chainSheaf hG hv₀ (e := e))) c)

include hH hL hA hU hc₀ h hV in
/-- **The action of a colour on the chains that shift the degrees**: the result at the last bundle
is the product of the sheaf of the colour with the crystal at the first bundle. -/
theorem pullbackClass_lastTuple_of_shift {V : ClassicalPrestack k}
    (F : V.toBasedCategory ⥤ᵇ (actionFibre L e).toBasedCategory)
    (hF : ∀ (v : V.obj) (d d' : Fin r → ℤ), Nontrivial (V.p.obj v) →
      HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start _)).obj
        ((forgetCurveRoots L _).obj (F.obj v))) →
      HasDegrees (coordinate f) d' ((cutFunctor (finish _)).obj
        ((forgetCurveRoots L _).obj (F.obj v))) → d' = d + l) :
    pullbackClass (deRhamMap (F.comp (lastTuple L e))) (sheafClass (tupleCrystal (k := k) N)) =
      pullbackClass (deRhamMap (F.comp (chainColour hG e))) (sheafClass (colourSheaf hG hv₀ s)) *
        pullbackClass (deRhamMap (F.comp (firstTuple L e)))
          (sheafClass (tupleCrystal (k := k) M)) := by
  obtain ⟨ha, hone⟩ := acting_colourAction.{u} e
  rw [pullbackClass_deRhamMap_comp F (chainColour hG e), ← sheafClass_chainSheaf]
  exact (hasProductArrow_of_isAction hG hv₀ hL hA hU hc₀ h).pullbackClass_of_shift hH ha hone f hV F
    hF

variable (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)

include hH hA hU hc₀ h hV in
/-- **The action of a colour on untwisted crystals**: on modifications that shift the degrees the
result at the last bundle is the crystal at the first bundle times a D-module that comes from the
disc. -/
theorem pullbackClass_untwist_of_shift {V : ClassicalPrestack k}
    (F : V.toBasedCategory ⥤ᵇ (curveFibre X (hopfGroup k H)
      (mapOperation (colourAction.{u + 1} 0 e))).toBasedCategory)
    (hF : ∀ (v : V.obj) (d d' : Fin r → ℤ), Nontrivial (V.p.obj v) →
      HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start _)).obj (F.obj v)) →
      HasDegrees (coordinate f) d' ((cutFunctor (finish _)).obj (F.obj v)) → d' = d + l) :
    pullbackClass (deRhamMap (F.comp (prodLift (cutFunctor (finish _)) (tupleFunctor _ _ _))))
        (tupleClass (k := k) t N) =
      pullbackClass (deRhamMap (F.comp (prodLift (cutFunctor (GlobalCut.start _))
        (tupleFunctor _ _ _)))) (tupleClass (k := k) t M) *
          pullbackClass (deRhamMap (F.comp ((trivialRoots t _).comp
            ((chainColour hG e).comp (discChain hL hG s))))) (sheafClass (discSheaf hL hv₀)) := by
  have key : ∀ (D : GlobalCut (mapOperation (colourAction.{u + 1} 0 e)))
      (c : Prestack.SheafClasses (rootedTuples L s).deRham),
      pullbackClass (deRhamMap ((F.comp (trivialRoots t _)).comp (cutTuple L D))) c =
        pullbackClass (deRhamMap (F.comp (prodLift (cutFunctor D) (tupleFunctor _ _ _))))
          (pullbackClass (deRhamMap (prodSection _ t)) c) := fun D c =>
    (pullbackClass_deRhamMap_comp (F.comp (trivialRoots t _)) (cutTuple L D) c).trans
      ((pullbackClass_deRhamMap_comp F (trivialRoots t _) _).trans ((congrArg _
        ((pullbackClass_deRhamMap_comp (trivialRoots t _) (cutTuple L D) c).symm.trans
          ((DFunLike.congr_fun (pullbackClass_eq_of_natTrans (trivialRootsCutTuple t D)) c).trans
            (pullbackClass_deRhamMap_comp _ _ c)))).trans
              (pullbackClass_deRhamMap_comp F _ _).symm))
  refine (key (finish _) _).symm.trans ((pullbackClass_lastTuple_of_shift hH hG hv₀ hL hA hU hc₀ h f
    hV (F.comp (trivialRoots t _)) hF).trans ((mul_comm _ _).trans
      (congrArg₂ (· * ·) (key (GlobalCut.start _) _) ?_)))
  rw [colourSheaf_eq_pullback hL hG, ← Prestack.pullbackClass_sheafClass]
  exact (pullbackClass_deRhamMap_comp _ (discChain hL hG s) _).symm

end Action

end SatakeTheory.Tori

end
