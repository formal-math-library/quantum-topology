import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ActionSlices

/-!
# Values of colours as direct images

A Hecke colour with one label sends a half-twisted crystal on bundles to the direct image, from the
chains by which it acts, of the tensor product of its crystal with the pullback of the given one.

## Main results

* `SatakeTheory.HeckeSlices.isPushed_value`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsTheory DerivedGeometry SatakeTheory.ModuleFibre SatakeTheory.Tori
  MonoidalCategory CartesianMonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.Transforms
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductFst)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)

noncomputable section

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌)
  (hH : HopfAlgebra.IsReductive k H) (hb : IsColourValue hS hG b)
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)
  (h₀ : ((fibreMap S hS.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O)).1.1 = ⟨_, v₀, hv₀⟩)

variable (hG) in
/-- The crystal of a colour on the chains by which it acts. -/
abbrev colourCrystal : Transforms.Crystals (actionFibre L (id : Fin (0 + 1) → Fin (0 + 1))) :=
  actionCrystal id hG hv₀

variable (L) in
/-- The first bundle of a chain, with its root. -/
abbrev firstRoot : (actionFibre L (id : Fin (0 + 1) → Fin (0 + 1))).toBasedCategory ⥤ᵇ
    (squareRootGerbe L).toBasedCategory :=
  (firstTuple L id).comp (fiberProductFst (squareRootGerbe L).toFinal
    (pointsStack X (Labels.{u} 0)).toFinal)

include hH hb h₀ in
/-- **The value of a colour is a direct image**, with the action of an algebra. -/
theorem isPushed_value {F : HoHalfTwisted L} {A : Type u} [CommRing A] [Algebra k A]
    (α : A →ₐ[k] End ((StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (squareRootGerbe L).deRham) (halfTwisted L).ι).obj F))
    (β : A →ₐ[k] End ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
      (isStableCategory_qcoh ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham)
      (halfTwistedProd L _).ι).obj ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_halfTwistedProd L _) (lift (SSet.const O) (𝟙 _) ≫ b)).obj F)))
    (h : ∀ a, ∃ f : F ⟶ F, (StableHomotopy.map _ _ (halfTwisted L).ι).map f = α a ∧
      (StableHomotopy.map (isStableCategory_halfTwistedProd L _) (isStableCategory_qcoh _)
        (halfTwistedProd L _).ι).map ((StableHomotopy.map (isStableCategory_halfTwisted L)
          (isStableCategory_halfTwistedProd L _) (lift (SSet.const O) (𝟙 _) ≫ b)).map f) = β a) :
    IsPushed (lastTuple L id) (tensorAction (colourCrystal hG hv₀)
        (mapAction (Crystals.pull (firstRoot L)) (mapAction (Crystals.ofStable _) α)))
      (mapAction (Crystals.ofStable _) β) := by
  have hA : IsAction χ hχ (id : Fin (0 + 1) → Fin (0 + 1))
      (SSet.const ((fibreMap S hS.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O)) :
        (halfTwisted L : SSet.{u + 1}) ⟶ _)
      (halfTwistedFst L _ ≫ crystalsToFibre hG (0 + 1))
      ((lift (SSet.const O) (𝟙 (halfTwisted L : SSet.{u + 1})) ≫ b) ≫
        crystalsToFibre hG (0 + 1)) := by
    have h := hb.isAction O
    rw [SSet.const_comp] at h
    exact h
  obtain ⟨P, η, η₀, η₁, ⟨x, pr, t, hP⟩, hη⟩ := exists_actionTransformation hG hv₀ hH h₀ hA
  have e₁ : (halfTwistedFst L (pointsStack X (Labels.{u} 0)) ≫ (halfTwistedProd L _).ι) ≫
      Prestack.underlyingPullback (deRhamMap (firstTuple L id)) =
        (halfTwisted L).ι ≫ Prestack.underlyingPullback (deRhamMap (firstRoot L)) := by
    rw [halfTwistedFst_ι, Category.assoc]
    refine congrArg ((halfTwisted L).ι ≫ ·) ((Prestack.underlyingPullback_comp _ _).symm.trans ?_)
    exact congrArg Prestack.underlyingPullback (deRhamMap_comp_eq _ _)
  rw [e₁] at hP
  exact Crystals.isPushed_of_isUniversalArrow (isStableCategory_halfTwisted L) hP
    (isStableCategory_halfTwistedProd L _) η₀ η₁ hη α β h

end SatakeTheory.HeckeSlices

end
