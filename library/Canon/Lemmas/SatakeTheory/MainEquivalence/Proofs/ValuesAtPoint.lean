import Canon.Lemmas.LanglandsSpectral.RK1.Component.Proofs.KernelRigidity
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ValuesAtPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.RepresentedMaps
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.SatakeColours

/-!
# The values of colours on crystals on bundles with points

The value of a Hecke colour with one label on a half-twisted crystal on bundles with a point of the
curve, restricted to a point, is the value of the colour at the point on the restriction.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.MainEquivalence.halfTwistedFst_comp_atConstant`: crystals on the bundles.
* `SatakeTheory.MainEquivalence.nonempty_iso_actionAtPoint`: the value at a point.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
  MonoidalCategory CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsProj fiberProductFst fiberProductSnd
  prodLift)
open DerivedGeometry.Prestack (pullbackClass sheafClass sheafPullback underlyingPullback QCoh
  SheafClasses)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Constant

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
  (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X)) {B W : ClassicalPrestack k}

/-- Crystals with a constant tuple of points come from the bundles. -/
theorem pullbackClass_constantSlice (c : SheafClasses (B.prod (pointsStack X ι)).deRham) :
    pullbackClass (deRhamMap (elementsProj (B.prod (pointsStack X ι))
        ((fiberProductSnd B.toFinal (pointsStack X ι).toFinal).toFunctor ⋙
          coyoneda.obj (op (groundPoint x))))) c =
      pullbackClass (deRhamMap (fromConstantSlice x B))
        (pullbackClass (deRhamMap (withConstant x B)) c) := by
  have e := DFunLike.congr_fun (pullbackClass_eq_of_natTrans (constantCounit x B))
    (pullbackClass (deRhamMap (elementsProj _ _)) c)
  rw [pullbackClass_deRhamMap_comp, ← pullbackClass_deRhamMap_comp (toConstantSlice x B)] at e
  exact (e.trans (RankOne.DerivedPoint.pullbackClass_id_apply _)).symm

/-- The same for the pullback along a map to bundles with points. -/
theorem pullbackClass_slice (S : W.toBasedCategory ⥤ᵇ (B.prod (pointsStack X ι)).toBasedCategory)
    (c : SheafClasses (B.prod (pointsStack X ι)).deRham) :
    pullbackClass (deRhamMap ((elementsProj W ((S.comp
        (fiberProductSnd B.toFinal (pointsStack X ι).toFinal)).toFunctor ⋙
          coyoneda.obj (op (groundPoint x)))).comp S)) c =
      pullbackClass (deRhamMap ((elementsProj W _).comp
        (S.comp (fiberProductFst B.toFinal (pointsStack X ι).toFinal))))
          (pullbackClass (deRhamMap (withConstant x B)) c) := by
  let π := fiberProductSnd B.toFinal (pointsStack X ι).toFinal
  have h := congrArg (fun f => pullbackClass f c) (deRhamMap_sliceChange_comp π S (groundPoint x))
  simp only [← Prestack.pullbackClass_pullbackClass] at h
  rw [pullbackClass_deRhamMap_comp]
  refine h.symm.trans ((congrArg _ (pullbackClass_constantSlice x c)).trans ?_)
  exact (pullbackClass_deRhamMap_comp (sliceChange π S (groundPoint x)) (fromConstantSlice x B)
    _).symm

variable {z : W.baseCenter} {a b : W.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {t : W.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory}
  {K : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
  {M N : (QCoh (B.prod (pointsStack X ι)).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **Universal arrows of products at constant points**, for crystals on bundles with points. -/
theorem exists_isUniversalArrowTo_product
    (hb : Prestack.IsUniversallyLeftAdjointable (deRhamMap (prodLift b t)))
    (h : HasProductArrow z (prodLift a t) (prodLift b t) K M N) :
    ∃ (P : (QCoh (sliceTotal t (groundPoint x)).deRham : SSet.{u + 1}) _⦋0⦌)
      (η : hoObj P ⟶ (sheafPullback (deRhamMap ((elementsProj W _).comp b))).obj
          (hoObj ((underlyingPullback (deRhamMap (withConstant x B))).app _ N))),
      (sheafPullback _).IsUniversalArrowTo η ∧
        sheafClass P = pullbackClass (deRhamMap (elementsProj W _)) (sheafClass K) *
          pullbackClass (deRhamMap ((elementsProj W _).comp a))
              (sheafClass ((underlyingPullback (deRhamMap (withConstant x B))).app _ M)) := by
  obtain ⟨P, η, hη, -, hP⟩ := h
  obtain ⟨η', hη'⟩ := exists_isUniversalArrowTo_constant x hb hη
  refine ⟨(underlyingPullback (deRhamMap (elementsProj _ _))).app _ P, η', hη', ?_⟩
  rw [← Prestack.pullbackClass_sheafClass, hP, map_mul, ← Prestack.pullbackClass_sheafClass]
  exact congrArg (_ * ·) ((pullbackClass_deRhamMap_comp _ _ _).symm.trans
    (pullbackClass_slice x (prodLift a t) (sheafClass M)))

end Constant

section Crystals

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {W : ClassicalPrestack k} (L : StackLine W)

/-- Half-twisted crystals that are isomorphic as crystals are so as half-twisted ones. -/
theorem nonempty_iso_halfTwisted {M N : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    (i : hoObj M.1 ≅ hoObj N.1) : Nonempty (hoObj M ≅ hoObj N) := by
  have := Prestack.quasicategory_qcoh (squareRootGerbe L).deRham
  let G := Truncated.mapHomotopyCategory ((truncation 2).map (halfTwisted L).ι)
  have : G.Full := ⟨fun {x y} m => (bijective_map_ι_fullSubcomplex x.as.as y.as.as).2 m⟩
  have : G.Faithful := ⟨fun {x y} => @(bijective_map_ι_fullSubcomplex x.as.as y.as.as).1⟩
  exact ⟨G.preimageIso i⟩

variable {ι : Type u} (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X))

/-- The crystal at a constant point is a pullback. -/
theorem atConstant_val (M : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) _⦋0⦌) :
    ((atConstant L x).app _ M).1 =
      (underlyingPullback (deRhamMap (withConstant x (squareRootGerbe L)))).app _ M.1 :=
  rfl

/-- Crystals pulled back from the bundles are themselves at a constant point. -/
theorem halfTwistedFst_comp_atConstant :
    halfTwistedFst L (pointsStack X ι) ≫ atConstant L x = 𝟙 _ := by
  refine (cancel_mono (halfTwisted L).ι).1 ?_
  have h : atConstant L x ≫ (halfTwisted L).ι = (halfTwistedProd L (pointsStack X ι)).ι ≫
      ClassicalPrestack.dmodPullback (withConstant x (squareRootGerbe L)) := negatedPullback_ι _ _
  rw [Category.assoc, h, reassoc_of% halfTwistedFst_ι, ← dmodPullback_comp_eq, Category.id_comp]
  exact (congrArg (_ ≫ ·) (dmodPullback_based_id _)).trans (Category.comp_id _)

end Crystals

section Value

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))

/-- The universal arrow of a value of a colour on a crystal on bundles with points, at a point. -/
theorem exists_isUniversalArrowTo_atConstant (hH : HopfAlgebra.IsReductive k H)
    {K : (QCoh (actionFibre L (id : Fin (0 + 1) → Fin (0 + 1))).deRham : SSet.{u + 1}) _⦋0⦌}
    {M N : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin 1))) : SSet.{u + 1}) _⦋0⦌}
    (h : HasProductArrow (startCentre L _) (firstTuple L (id : Fin (0 + 1) → Fin (0 + 1)))
      (lastTuple L (id : Fin (0 + 1) → Fin (0 + 1))) K M.1 N.1) :
    ∃ (P : (QCoh (heckeAt L pointOperation.{u} x).deRham : SSet.{u + 1}) _⦋0⦌)
      (η : hoObj P ⟶ (sheafPullback (deRhamMap (lastBundle L pointOperation.{u} x))).obj
        (hoObj ((atConstant L x).app _ N).1)),
      (sheafPullback (deRhamMap (lastBundle L pointOperation.{u} x))).IsUniversalArrowTo η ∧
        sheafClass P = pullbackClass (deRhamMap (elementsProj _ _)) (sheafClass K) *
          pullbackClass (deRhamMap (firstBundle L pointOperation.{u} x))
            (sheafClass ((atConstant L x).app _ M).1) := by
  have hT : Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (lastTuple L (id : Fin (0 + 1) → Fin (0 + 1)))) :=
    isUniversallyLeftAdjointable_endTuple hH
  have h₁ := exists_isUniversalArrowTo_product x hT h
  rw [atConstant_val, atConstant_val]
  exact h₁

variable {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}

/-- **The value of a colour on a crystal on bundles with points**, at a point: only the crystal at
the point matters. -/
theorem nonempty_iso_actionAtPoint (hH : HopfAlgebra.IsReductive k H) (hb : IsColourValue hS hG b)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    {M N : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin 1))) : SSet.{u + 1}) _⦋0⦌}
    (h : IsAction χ hχ id (SSet.const ((fibreMap S hS.choose _).app _
        ((fromSpreadSheaves X BG 0).app _ O)) : Δ[0] ⟶ _)
      (SSet.const M ≫ crystalsToFibre hG 1) (SSet.const N ≫ crystalsToFibre hG 1)) :
    Nonempty (hoObj ((atConstant L x).app _ N) ≅
      hoObj ((actionAtPoint b x O).app _ ((atConstant L x).app _ M))) := by
  obtain ⟨v, hv, h₀⟩ := exists_colourSection ((fibreMap S hS.choose _).app _
    ((fromSpreadSheaves X BG 0).app _ O))
  obtain ⟨P, η, hη, hP⟩ := exists_isUniversalArrowTo_atConstant x hH
    (hasProductArrow_of_isAction hG hv (leftFibrations_chains (X := X) hH).1
      (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)
      (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG) h₀ h)
  obtain ⟨P', η', hη', hP'⟩ :=
    exists_isUniversalArrowTo_actionAtPoint x O hH hb hv h₀ ((atConstant L x).app _ M)
  obtain ⟨i⟩ : Nonempty (hoObj P ≅ hoObj P') := Prestack.sheafClass_eq_iff.1 (hP.trans hP'.symm)
  obtain ⟨j⟩ := nonempty_iso_of_isUniversalArrowTo i hη hη'
  exact nonempty_iso_halfTwisted L j

end Value

end SatakeTheory.MainEquivalence

end
