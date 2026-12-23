import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ShiftedValues
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ShiftedAction
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ShiftStack

/-!
# The action of a colour on transforms

Let a Hecke colour with one label vanish at the modifications of bundles of a torus that do not
shift the degrees by `l`, and act on those that do by a factor from the curve.  If the kernel of a
transform changes accordingly along these modifications, then the colour acts on the transforms of
sheaves with a tuple of points by a product.

## Main results

* `SatakeTheory.Tori.isAction_transform_of_shift`

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  LanglandsStatement.HeckeActionOperad LanglandsStatement.ModuleOperation
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsProj prodLift)
open DerivedGeometry.Prestack (sheafPullback pullbackClass sheafClass underlyingPullback
  SheafClasses QCoh prod)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.OneLabel

noncomputable section

namespace SatakeTheory.Tori

/-- Pairs of maps compose with maps. -/
theorem comp_prodLift {k : Type u} [CommRing k] {V V' A B : ClassicalPrestack k}
    (F : V.toBasedCategory ⥤ᵇ V'.toBasedCategory) (a : V'.toBasedCategory ⥤ᵇ A.toBasedCategory)
    (b : V'.toBasedCategory ⥤ᵇ B.toBasedCategory) :
    F.comp (prodLift a b) = prodLift (F.comp a) (F.comp b) :=
  rfl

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
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hU : ∀ (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
    (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card),
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG)
        ((SubOperation.toOperation σ).map (pushHom c)))))
  {c₀ : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject 0).points) :
    SSet.{u + 1}) _⦋0⦌} (hc₀ : c₀.1.1 = ⟨_, v₀, hv₀⟩)
  (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)
  {r : ℕ} (f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {l : Fin r → ℤ}
  (hV : ∀ (c : (actionFibre L e).obj) (d d' : Fin r → ℤ),
    Nontrivial ((actionFibre L e).p.obj c) →
    HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start _)).obj
      ((forgetCurveRoots L _).obj c)) →
    HasDegrees (coordinate f) d' ((cutFunctor (finish _)).obj ((forgetCurveRoots L _).obj c)) →
    d' ≠ d + l → VanishesAt (hoObj (chainSheaf hG hv₀ (e := e))) c)
  {V : ClassicalPrestack k} (F : V.toBasedCategory ⥤ᵇ (curveFibre X (hopfGroup k H)
      (mapOperation (colourAction.{u + 1} 0 e))).toBasedCategory)
  (hF : ∀ (v : V.obj) (d d' : Fin r → ℤ), Nontrivial (V.p.obj v) →
      HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start _)).obj (F.obj v)) →
      HasDegrees (coordinate f) d' ((cutFunctor (finish _)).obj (F.obj v)) → d' = d + l)
  (hb : InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback (F.comp (lastPair H X _))))
  {W : Prestack k} (hW : W.IsPerfectArtinStack)
  {κ : SheafClasses (prod W (bunStack X (hopfGroup k H)).deRham)}
  [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  {D : (QCoh (prod W (tuplesDeRham X (ULift.{u} (Fin s)))) : SSet.{u + 1}) ⟶
    (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})}
  (hD : IsTupleTransform (ULift.{u} (Fin s)) hq t κ D)
  {ν : SheafClasses (prod W (tuplesDeRham X (ULift.{u} (Fin s))))}
  {τ : SheafClasses (tuplesDeRham X (ULift.{u} (Fin s)))} (hτ : IsUnit τ)
  (hτ' : pullbackClass (deRhamMap (F.comp ((trivialRoots t _).comp
    ((chainColour hG e).comp (discChain hL hG s))))) (sheafClass (discSheaf hL hv₀)) =
      pullbackClass (deRhamMap (F.comp (ModuleFibre.tupleFunctor _ _ _)) ≫ stackTuples X _) τ)
  (hκ : pullbackClass (prod.map (𝟙 W) (deRhamMap (F.comp (cutFunctor (GlobalCut.start _))))) κ *
        pullbackClass (prod.snd W V.deRham ≫ deRhamMap (F.comp (ModuleFibre.tupleFunctor _ _ _)) ≫
          stackTuples X _) τ =
      pullbackClass (prod.map (𝟙 W) (deRhamMap (F.comp (cutFunctor (finish _))))) κ *
        pullbackClass (prod.map (𝟙 W) (deRhamMap (F.comp (ModuleFibre.tupleFunctor _ _ _)) ≫
          stackTuples X _)) ν)
  {M M' : (QCoh (prod W (tuplesDeRham X (ULift.{u} (Fin s)))) : SSet.{u + 1}) _⦋0⦌}
  (hM : sheafClass M' = sheafClass M * ν)

include hH hA hL hU hc₀ hV hF hb hW hD hτ hτ' hκ hM

/-- **The action of a colour on transforms.** Let the colour act by the factor `τ` on the chains
that shift the degrees, and let the class of the kernel at the first bundle times `τ` be that at
the last bundle times `ν`.  Then the colour acts on transforms as the product with `ν`. -/
theorem isAction_transform_of_shift :
    IsAction χ hχ e (SSet.const c₀ : Δ[0] ⟶ _) (SSet.const (D.app _ M) ≫ crystalsToFibre hG s)
      (SSet.const (D.app _ M') ≫ crystalsToFibre hG s) := by
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  obtain ⟨a, ha⟩ := exists_isAction hG hL hA e (SSet.const c₀ : Δ[0] ⟶ _)
    (SSet.const (D.app _ M) ≫ crystalsToFibre hG s)
  obtain ⟨-, -, R, h₁, h₂⟩ := isEquivalence_crystalsToFibre (χ := χ) (hχ := hχ) hG s
  let N := SSet.yonedaEquiv (a ≫ R)
  have hN : a ≫ R = SSet.const N :=
    (SSet.yonedaEquiv.symm_apply_apply (a ≫ R)).symm.trans (SSet.yonedaEquiv_symm_zero N)
  have h₃ : AreNaturallyEquivalent (SSet.const N ≫ crystalsToFibre hG s) a :=
    (congrArg₂ AreNaturallyEquivalent ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ crystalsToFibre hG s) hN)) (Category.comp_id a)).mp (h₂.comp_left a)
  have := hA.1
  have : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ) (moduleTuple.{u} s) :
    SSet.{u + 1}) := quasicategory_fibre _ _
  have h := ha.of_areNaturallyEquivalent hA hR.1 (areNaturallyEquivalent_refl _)
    (areNaturallyEquivalent_refl _) h₃.symm
  have key := pullbackClass_untwist_of_shift hH hG hv₀ hL hA hU hc₀ h f hV t F hF
  rw [hτ'] at key
  have hb' : InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback (prodLift
      (F.comp (cutFunctor (finish _))) (F.comp (ModuleFibre.tupleFunctor _ _ _)))) :=
    comp_prodLift F (cutFunctor (finish _)) (ModuleFibre.tupleFunctor _ _ _) ▸ hb
  have h₄ := hD.areNaturallyEquivalent_of_shift hW hb' hτ hκ hM (N := N) key
  exact h.of_areNaturallyEquivalent hA hR.1 (areNaturallyEquivalent_refl _)
    (areNaturallyEquivalent_refl _) (h₄.comp_right _)

end SatakeTheory.Tori

end
