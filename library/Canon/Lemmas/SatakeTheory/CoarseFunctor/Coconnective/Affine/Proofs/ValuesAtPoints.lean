import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ConstantTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.LastTuple
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.Pushes
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ActionEdge

/-!
# Values of colours at points

The value of a Hecke colour with one label on a half-twisted crystal on bundles, restricted to a
point of the curve, is a half-twisted crystal on bundles.  It is a functor of the crystal that
preserves small colimits.  On the Hecke stack at the point the product of the kernel of the colour
with the pullback of the crystal from the first bundle has an arrow universal to pullback of the
value from the last bundle.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.actionAtPoint`: the values at a point.
* `SatakeTheory.CoarseFunctor.preservesSmallColimits_actionAtPoint`
* `SatakeTheory.CoarseFunctor.exists_isUniversalArrowTo_actionAtPoint`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori MonoidalCategory
  CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsProj fiberProductFst fiberProductSnd)
open DerivedGeometry.Prestack (pullbackClass sheafClass sheafPullback underlyingPullback QCoh)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Restriction

variable {k : Type u} [Field k] [CharZero k] {W B : ClassicalPrestack k} (L : StackLine W)
  {X : Over (Spec (CommRingCat.of k))} {ι : Type u} (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X))

/-- Half-twisted crystals on a stack with points of the curve, restricted to constant points. -/
def atConstant :
    (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) ⟶ (halfTwisted L : SSet.{u + 1}) :=
  LocalHecke.negatedPullback (withConstant x (squareRootGerbe L))
    (γ := prodNegCentre (k := .of k) L _) (δ := gerbeCentre L) fun P =>
      ClassicalPrestack.FiberProductPoint.Hom.ext rfl
        (CategoryOfElements.ext _ _ _ ((gerbeCentre L).2 P))

/-- The restriction preserves small colimits. -/
theorem preservesSmallColimits_atConstant : SSet.PreservesSmallColimits.{u} (atConstant L x) :=
  preservesSmallColimits_negatedPullback (γ := prodNegCentre (k := .of k) L _)
    (δ := gerbeCentre L) _ (prodNegCentre_mul_self _ _) _

variable {z : W.baseCenter} {S T : W.toBasedCategory ⥤ᵇ (B.prod (pointsStack X ι)).toBasedCategory}
  {K : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌} {F : (QCoh B.deRham : SSet.{u + 1}) _⦋0⦌}
  {N : (QCoh (B.prod (pointsStack X ι)).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **Universal arrows of products at constant points.** -/
theorem exists_constant_of_hasProductArrow
    (hT : Prestack.IsUniversallyLeftAdjointable (deRhamMap T))
    (h : HasProductArrow z S T K ((underlyingPullback (deRhamMap
      (fiberProductFst B.toFinal (pointsStack X ι).toFinal))).app _ F) N) :
    ∃ (P : (QCoh (sliceTotal (T.comp (fiberProductSnd B.toFinal (pointsStack X ι).toFinal))
          (groundPoint x)).deRham : SSet.{u + 1}) _⦋0⦌)
      (η : hoObj P ⟶ (sheafPullback (deRhamMap ((elementsProj W _).comp (T.comp
        (fiberProductFst B.toFinal (pointsStack X ι).toFinal))))).obj
          (hoObj ((underlyingPullback (deRhamMap (withConstant x B))).app _ N))),
      (sheafPullback _).IsUniversalArrowTo η ∧
        sheafClass P = pullbackClass (deRhamMap (elementsProj W _)) (sheafClass K) *
          pullbackClass (deRhamMap ((elementsProj W _).comp (S.comp
            (fiberProductFst B.toFinal (pointsStack X ι).toFinal)))) (sheafClass F) := by
  obtain ⟨P, η, hη, -, hP⟩ := h
  obtain ⟨η', hη'⟩ := exists_isUniversalArrowTo_constant x hT hη
  refine ⟨(underlyingPullback (deRhamMap (elementsProj _ _))).app _ P, η', hη', ?_⟩
  rw [← Prestack.pullbackClass_sheafClass, hP, map_mul, ← Prestack.pullbackClass_sheafClass,
    pullbackClass_deRhamMap_comp, pullbackClass_deRhamMap_comp]

end Restriction

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0)))
  (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
  (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌)

/-- One colour with one label that acts. -/
abbrev pointOperation : ModuleOperation.{u + 1} :=
  mapOperation (colourAction.{u + 1} 0 (id : Fin (0 + 1) → Fin (0 + 1)))

/-- **The values of a colour at a point** of the curve. -/
def actionAtPoint : (halfTwisted L : SSet.{u + 1}) ⟶ (halfTwisted L : SSet.{u + 1}) :=
  (lift (SSet.const O) (𝟙 _) ≫ b) ≫ atConstant L x

variable {b} (hH : HopfAlgebra.IsReductive k H) (hb : IsColourValue hS hG b)

include hH hb

/-- They preserve small colimits. -/
theorem preservesSmallColimits_actionAtPoint :
    SSet.PreservesSmallColimits.{u} (actionAtPoint b x O) :=
  PresentableObj.preservesSmallColimits_comp ((hb.preservesColimitsInEachVariable hH).2 O)
    (preservesSmallColimits_atConstant L x)

variable {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)
  (h₀ : ((fibreMap S hS.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O)).1.1 = ⟨_, v₀, hv₀⟩)
  (F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌)

include h₀

/-- The universal arrow of a value of a colour. -/
theorem IsColourValue.hasProductArrow :
    HasProductArrow (startCentre L _) (firstTuple L (id : Fin (0 + 1) → Fin (0 + 1)))
      (lastTuple L (id : Fin (0 + 1) → Fin (0 + 1))) (chainSheaf hG hv₀)
      ((halfTwistedFst L (pointsStack X (Labels.{u} 0))).app _ F).1 (b.app _ (O, F)).1 := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  let c₀ := (fibreMap S hS.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O)
  have h : IsAction χ hχ (id : Fin (0 + 1) → Fin (0 + 1)) (SSet.const c₀ : Δ[0] ⟶ _)
      (SSet.const ((halfTwistedFst L _).app _ F) ≫ crystalsToFibre hG (0 + 1))
      (SSet.const (b.app _ (O, F)) ≫ crystalsToFibre hG (0 + 1)) := by
    have h := (hb.isAction O).precomp (SSet.const F : Δ[0] ⟶ _)
    have e₁ : (SSet.const F : Δ[0] ⟶ _) ≫ SSet.const O ≫ fromSpreadSheaves X BG 0 ≫
        fibreMap S hS.choose _ = SSet.const c₀ := by
      rw [← Category.assoc, SSet.comp_const]
      exact SSet.const_comp _ _
    have e₂ : (SSet.const F : Δ[0] ⟶ _) ≫ halfTwistedFst L (pointsStack X (Labels.{u} 0)) =
        SSet.const ((halfTwistedFst L _).app _ F) := SSet.const_comp _ _
    have e₃ : (SSet.const F : Δ[0] ⟶ _) ≫ lift (SSet.const O) (𝟙 _) ≫ b =
        SSet.const (b.app _ (O, F)) := (SSet.const_comp _ _).trans
      (congrArg (fun z => SSet.const (b.app _ (z, F))) (InfinityCat.const_app_zero O F))
    exact (congr (congrArg₂ (IsAction χ hχ _) e₁ ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ crystalsToFibre hG (0 + 1)) e₂))) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ crystalsToFibre hG (0 + 1)) e₃))).mp h
  exact hasProductArrow_of_isAction hG hv₀ hL hA
    (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG) h₀ h

/-- **The universal arrow of a value of a colour at a point.** -/
theorem exists_isUniversalArrowTo_actionAtPoint :
    ∃ (P : (QCoh (heckeAt L pointOperation.{u} x).deRham : SSet.{u + 1}) _⦋0⦌)
      (η : hoObj P ⟶ (sheafPullback (deRhamMap (lastBundle L pointOperation.{u} x))).obj
        (hoObj ((actionAtPoint b x O).app _ F).1)),
      (sheafPullback (deRhamMap (lastBundle L pointOperation.{u} x))).IsUniversalArrowTo η ∧
        sheafClass P = pullbackClass (deRhamMap (elementsProj _ _))
            (sheafClass (chainSheaf hG hv₀ (e := (id : Fin (0 + 1) → Fin (0 + 1))))) *
          pullbackClass (deRhamMap (firstBundle L pointOperation.{u} x)) (sheafClass F.1) := by
  have hT : Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (lastTuple L (id : Fin (0 + 1) → Fin (0 + 1)))) :=
    isUniversallyLeftAdjointable_endTuple hH
  have h := exists_constant_of_hasProductArrow (F := F.1)
    (S := firstTuple L (id : Fin (0 + 1) → Fin (0 + 1))) x hT (hb.hasProductArrow O hH hv₀ h₀ F)
  have e : ((actionAtPoint b x O).app _ F).1 =
      (underlyingPullback (deRhamMap (withConstant x (squareRootGerbe L)))).app _
        (b.app _ (O, F)).1 :=
    congrArg (fun z => ((atConstant L x).app _ (b.app _ (z, F))).1)
      (InfinityCat.const_app_zero O F)
  rw [e]
  exact h

end SatakeTheory.CoarseFunctor

end
