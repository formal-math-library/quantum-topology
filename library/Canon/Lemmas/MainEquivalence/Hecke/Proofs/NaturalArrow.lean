import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary
import Canon.Lemmas.InfinityCat.Operators.TensorComm
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PushedAction
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.UnitArrows
import Canon.Lemmas.SatakeTheory.Existence.Pairs.MemberSums
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel

/-!
# Universal arrows of actions, naturally in the colour and the crystal

Hecke colours act on a family of half-twisted crystals, with another family as their values.  On the
chains of the action the product of the D-modules of the colours with the pullbacks from the first
bundle has an arrow universal to pullback from the last one, which is natural in the family.

## Main definitions and results

* `SatakeTheory.Tori.tupleColours`: half-twisted crystals as objects of a monoidal category.
* `SatakeTheory.MainEquivalence.exists_naturalArrow_of_sections`: the arrow.
* `SatakeTheory.MainEquivalence.exists_naturalArrow_of_isAction`: the arrow for one colour.
* `SatakeTheory.Tori.exists_naturalArrow_of_isAction`: the arrow for one colour with one label.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry InfinityCat
  ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsStatement.HeckeActionOperad InfinityCat.Operators
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open SatakeTheory.ModuleFibre SatakeTheory.Tori

noncomputable section

namespace SatakeTheory

/-- Tensor products with a constant family. -/
theorem nonempty_tensorRight_iso_const {D W : SSet.{u}} {A B E : Type*} [Category* A]
    [Category* B] [Category* E] [MonoidalCategory E] (F : hoFunctor.obj D ⥤ A) (G : A ⥤ B)
    (P : B ⥤ E) (U : hoFunctor.obj W ⥤ E) (y : W _⦋0⦌) :
    Nonempty (F ⋙ G ⋙ P ⋙ tensorRight (U.obj (hoObj y)) ≅
      (F ⋙ G ⋙ P) ⊗ ((hoFunctor.map (SSet.const y : D ⟶ W)).toFunctor ⋙ U)) := by
  have h : (hoFunctor.map (SSet.const y : D ⟶ W)).toFunctor = (Functor.const _).obj (hoObj y) :=
    mapHomotopyCategory_const y
  rw [h]
  exact ⟨NatIso.ofComponents (fun x => Iso.refl _) fun f => by simp⟩

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ}

variable (L s) in
/-- Half-twisted crystals on bundles with a tuple of points as objects of the monoidal category of
crystals. -/
abbrev Tori.tupleColours : hoFunctor.obj (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) :
    SSet.{u + 1}) ⥤ sheafColours (rootedTuples L s).deRham :=
  (hoFunctor.map (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s)))).ι).toFunctor ⋙
    toSheafColours _

namespace MainEquivalence

variable {n : ℕ} {e : Fin (n + 1) → Fin s}

/-- **The universal arrow of an action is natural** in the colour and in the crystal. -/
theorem exists_naturalArrow_of_sections
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (hU : ∀ (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
      (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card),
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
        (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG)
          ((SubOperation.toOperation σ).map (pushHom c)))))
    {D : SSet.{u + 1}} [Quasicategory D] {C : D ⟶ sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject n).points)}
    {M N : D ⟶ halfTwistedProd L (pointsStack X (ULift.{u} (Fin s)))}
    (h : IsAction χ hχ e (C ≫ toFullFibre _ _) (M ≫ crystalsToFibre hG s)
      (N ≫ crystalsToFibre hG s)) :
    ∃ η : ((hoFunctor.map M).toFunctor ⋙ tupleColours L s ⋙
          colourPullback (deRhamMap (labelsFirst L e))) ⊗
            ((hoFunctor.map (C ≫ chainSheaves hG e)).toFunctor ⋙ toSheafColours _) ⟶
        (hoFunctor.map N).toFunctor ⋙ tupleColours L s ⋙
          colourPullback (deRhamMap (labelsLast L e)),
      ∀ F, (colourPullback (deRhamMap (labelsLast L e))).IsUniversalArrowTo (η.app F) := by
  have hφ := isUniversallyLeftAdjointable_labelsLast hG
    (hU (labelsChain.{u} e) (ModuleOperation.modulePosition (moduleObject.{u + 1} s)))
  obtain ⟨hV, hX, hf, ⟨l, ⟨adj⟩⟩, -⟩ := hasLinearLeftAdjoint_pullback hφ
  obtain ⟨T, hT⟩ := FoundationalLemmas.exists_isTensorProduct
    (sheafTensor (labelsActionFibre L e).deRham)
  let F : D ⟶ (Prestack.QCoh (labelsActionFibre L e).deRham : SSet.{u + 1}) :=
    (M ≫ (halfTwistedProd L _).ι) ≫ Prestack.underlyingPullback (deRhamMap (labelsFirst L e))
  obtain ⟨x, r, t, ht⟩ := exists_isPointwiseTensorOf_pair hT (P := C ≫ chainSheaves hG e) (Q := F)
    (areNaturallyEquivalent_tensor_comm hT _ _)
  obtain ⟨w, hw⟩ := exists_isUniversalTransformation_push hf adj ht
  obtain ⟨N', hN', h'⟩ := exists_isAction_of_isUniversalTransformation hG hL hA C hw
  have hE := isEquivalence_crystalsToFibre (χ := χ) (hχ := hχ) hG s
  have := hE.1
  obtain ⟨i⟩ := (hE.cancel_right (h'.unique hG hL hA h)).nonempty_iso_hoFunctor
  obtain ⟨η, hη⟩ := exists_unitArrow hT adj.homotopyCategoryAdjunction F (C ≫ chainSheaves hG e)
  have e₁ : (hoFunctor.map M ≫ hoFunctor.map (halfTwistedProd L _).ι) ≫ hoFunctor.map
      (Prestack.underlyingPullback (deRhamMap (labelsFirst L e))) = hoFunctor.map F := by
    rw [← hoFunctor.map_comp, ← hoFunctor.map_comp]
  have e₂ : hoFunctor.map (lift F (C ≫ chainSheaves hG e) ≫ T) ≫ hoFunctor.map l.hom =
      hoFunctor.map N' ≫ hoFunctor.map (halfTwistedProd L _).ι := by
    rw [← hoFunctor.map_comp, ← hoFunctor.map_comp, hN']
  let I : toSheafColours _ ⋙ colourPullback (deRhamMap (labelsFirst L e)) ≅
      (hoFunctor.map (Prestack.underlyingPullback (deRhamMap (labelsFirst L e)))).toFunctor ⋙
        toSheafColours _ := underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)
  exact Functor.IsUniversalArrowTo.exists_natTrans (whiskerRightIso (Functor.isoWhiskerLeft
      (hoFunctor.map M ≫ hoFunctor.map (halfTwistedProd L _).ι).toFunctor I ≪≫
        Functor.isoWhiskerRight (eqToIso (congrArg Cat.Hom.toFunctor e₁)) (toSheafColours _)) _)
    (Functor.isoWhiskerRight (eqToIso (congrArg Cat.Hom.toFunctor e₂)) (toSheafColours _) ≪≫
      Functor.isoWhiskerRight i (tupleColours L s)) hη

/-- **The universal arrow of an action of one colour is natural in the crystal.** -/
theorem exists_naturalArrow_of_isAction
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (hU : ∀ (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
      (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card),
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
        (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG)
          ((SubOperation.toOperation σ).map (pushHom c)))))
    {c₀ : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject n).points) :
      SSet.{u + 1}) _⦋0⦌} (hc₀ : c₀.1.1 = ⟨_, v₀, hv₀⟩) {D : SSet.{u + 1}} [Quasicategory D]
    {M N : D ⟶ halfTwistedProd L (pointsStack X (ULift.{u} (Fin s)))}
    (h : IsAction χ hχ e (SSet.const c₀ : D ⟶ _) (M ≫ crystalsToFibre hG s)
      (N ≫ crystalsToFibre hG s)) :
    ∃ η : (hoFunctor.map M).toFunctor ⋙ tupleColours L s ⋙
          colourPullback (deRhamMap (labelsFirst L e)) ⋙
            tensorRight ((toSheafColours _).obj (hoObj (labelsChainSheaf hG e hv₀))) ⟶
        (hoFunctor.map N).toFunctor ⋙ tupleColours L s ⋙
          colourPullback (deRhamMap (labelsLast L e)),
      ∀ F, (colourPullback (deRhamMap (labelsLast L e))).IsUniversalArrowTo (η.app F) := by
  obtain ⟨C, rfl⟩ : ∃ C : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject n).points) : SSet.{u + 1}) _⦋0⦌,
      (toFullFibre _ _).app _ C = c₀ := exists_toFullFibre_eq c₀
  obtain ⟨η, hη⟩ := exists_naturalArrow_of_sections hG hL hA hU (C := SSet.const C)
    ((congrArg (IsAction χ hχ e · _ _) (SSet.const_comp C (toFullFibre _ _))).mpr h)
  have h₀ : (SSet.const C ≫ chainSheaves hG e : D ⟶ _) = SSet.const (labelsChainSheaf hG e hv₀) :=
    (SSet.const_comp _ _).trans (congrArg (fun V => SSet.const ((Prestack.underlyingPullback
      (deRhamMap (labelsChainColour hG e))).app _ V)) (colourSheaves_app_eq hG s hv₀ hc₀))
  obtain ⟨i⟩ := nonempty_tensorRight_iso_const (hoFunctor.map M).toFunctor (tupleColours L s)
    (colourPullback (deRhamMap (labelsFirst L e))) (toSheafColours _) (labelsChainSheaf hG e hv₀)
  rw [← h₀] at i
  exact Functor.IsUniversalArrowTo.exists_natTrans i
    (Iso.refl ((hoFunctor.map N).toFunctor ⋙ tupleColours L s)) hη

end MainEquivalence

/-- **The universal arrow of an action of a colour with one label is natural in the crystal.** -/
theorem Tori.exists_naturalArrow_of_isAction {e : Fin 1 → Fin s}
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
      SSet.{u + 1}) _⦋0⦌} (hc₀ : c₀.1.1 = ⟨_, v₀, hv₀⟩) {D : SSet.{u + 1}} [Quasicategory D]
    {M N : D ⟶ halfTwistedProd L (pointsStack X (ULift.{u} (Fin s)))}
    (h : IsAction χ hχ e (SSet.const c₀ : D ⟶ _) (M ≫ crystalsToFibre hG s)
      (N ≫ crystalsToFibre hG s)) :
    ∃ η : (hoFunctor.map M).toFunctor ⋙ tupleColours L s ⋙
          colourPullback (deRhamMap (firstTuple L e)) ⋙
            tensorRight ((toSheafColours _).obj (hoObj (chainSheaf hG hv₀ (e := e)))) ⟶
        (hoFunctor.map N).toFunctor ⋙ tupleColours L s ⋙
          colourPullback (deRhamMap (lastTuple L e)),
      ∀ F, (colourPullback (deRhamMap (lastTuple L e))).IsUniversalArrowTo (η.app F) :=
  MainEquivalence.exists_naturalArrow_of_isAction hG hv₀ hL hA hU hc₀ h

end SatakeTheory

end
