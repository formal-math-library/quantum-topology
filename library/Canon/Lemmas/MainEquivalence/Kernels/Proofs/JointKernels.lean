import Canon.Lemmas.MainEquivalence.Kernels.Proofs.JointSquare
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PushedFibreProducts
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.JoinedArrows

/-!
# The class of a join on the chains by which its colours act in turn

Let the colours of a join act on the module in turn.  The crystal of the join, on the chains by
which it acts, is the homology of the tensor product of the crystals of the colours.

## Main results

* `SatakeTheory.MainEquivalence.IsPushedClass.of_pairLift`: homology and base change.
* `SatakeTheory.MainEquivalence.isPushedClass_joint`: the crystal of a join.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands SSet LanglandsStatement
  LanglandsTheory.Hecke SatakeTheory.Tori LanglandsStatement.HeckeActionOperad SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberInclusion_comp_eq)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable SheafClasses pullbackClass)
open SatakeTheory.LocalHecke (TwistedHo chainsIso colourIdentity crystalClass
  isUniversallyLeftAdjointable_toOutputIdentity localTransport toInputIdentity twistedIndex)

namespace SatakeTheory.MainEquivalence

/-- **Homology and base change** for a prestack that is a fibre product over reduced algebras. -/
theorem IsPushedClass.of_pairLift {k : Type u} [Field k] [CharZero k]
    {V P Q S : ClassicalPrestack k} {A : V.toBasedCategory ⥤ᵇ P.toBasedCategory}
    {B : V.toBasedCategory ⥤ᵇ Q.toBasedCategory} {p : P.toBasedCategory ⥤ᵇ S.toBasedCategory}
    {q : Q.toBasedCategory ⥤ᵇ S.toBasedCategory} {θ : A.comp p ⟶ B.comp q}
    (hθ : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (pairLift A B θ) R)).IsEquivalence)
    (hp : IsUniversallyLeftAdjointable (deRhamMap p)) {f : SheafClasses P.deRham}
    {e : SheafClasses S.deRham} (h : IsPushedClass (deRhamMap p) f e) :
    IsPushedClass (deRhamMap B) (pullbackClass (deRhamMap A) f) (pullbackClass (deRhamMap q) e) :=
  h.of_fiberProduct (pairLift A B θ) hp (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _ hθ)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (automorphicFamily.proj k H X)]
  {Y : FactorisationOperad.{u + 1}} {t s : ℕ} {f : Y ⟶ (heckeObject.{u + 1} t).points}
  {e : Fin (t + 1) → Fin s}
  (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some (0 : Fin 1))
  {ψ : (rootedCurveFibre L (jointAction f e)).toBasedCategory ⥤ᵇ (joinDisc hL f).toBasedCategory}
  (hψ : IsJointDisc hG hL f e ψ) {x y : TwistedHo k H X} {θ : x ⟶ y}
  (hθ : (twistedIndex k H X).IsStronglyCocartesian f θ) (hx : (twistedIndex k H X).obj x = Y)
  (hy : (twistedIndex k H X).obj y = (heckeObject t).points)

include hH hψ hθ in
/-- **The crystal of a join**, on the chains by which it acts, is the homology of the product of the
crystals of the colours on the chains by which they act in turn. -/
theorem isPushedClass_joint {a a' : Fin Y.index.card} (ha : a ≠ a') :
    IsPushedClass (deRhamMap (rootedCurveTransport L (toJoinAction f e)))
      (∏ a, pullbackClass (deRhamMap (ψ.comp (localTransport hL (toInputIdentity (h a)))))
        (pullbackClass (chainsIso hL (colourIdentity Y a)).hom (crystalClass hL hx a)))
      (pullbackClass (deRhamMap (actionDisc hG hL e))
        (pullbackClass (chainsIso hL (colourIdentity (heckeObject t).points (0 : Fin 1))).hom
          (crystalClass hL hy (0 : Fin 1)))) := by
  have : InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) :=
    (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  obtain ⟨K, J, η, hη, -, -, hK, hJ⟩ :=
    _root_.MainEquivalence.exists_isUniversalArrowTo_of_isStronglyCocartesian hL hH h hθ hx hy
  obtain ⟨θ, hθ⟩ := exists_joinPair hH hG hL f e (not_isKeptPosition_join h ha) hψ
  have h₁ := IsPushedClass.of_pairLift hθ
    (isUniversallyLeftAdjointable_toOutputIdentity hL hH f (0 : Fin 1))
    (isPushedClass_sheafClass_iff.2 ⟨η, hη⟩)
  refine (congrArg₂ (IsPushedClass _) ?_ (congrArg _ hJ)).mp h₁
  refine (congrArg _ hK).trans ((map_prod _ _ _).trans (Finset.prod_congr rfl fun a _ => ?_))
  exact (pullbackClass_deRhamMap_comp _ _ _).symm

end SatakeTheory.MainEquivalence

end
