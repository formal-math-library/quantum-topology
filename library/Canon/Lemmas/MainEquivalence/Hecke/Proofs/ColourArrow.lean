import Canon.Lemmas.MainEquivalence.Crystals.Proofs.TensorClasses
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.Linear

/-!
# Universal arrows of values of colours

On the chains of the action of a Hecke colour the kernel of the colour, multiplied with the pullback
of a half-twisted crystal from the first bundle, has an arrow universal to pullback of the value of
the colour from the last one.  It is natural in the crystal, so it is compatible with algebras that
act on the crystal.

## Main results

* `SatakeTheory.MainEquivalence.exists_naturalArrow_of_isColourValue`: the natural arrow.
* `SatakeTheory.MainEquivalence.exists_arrow_of_isColourValue`: the arrow of one crystal with an
  algebra that acts.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  MonoidalCategory CartesianMonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
  SatakeTheory.HeckeKernel SatakeTheory.Tori HeckeActionOperad
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)

noncomputable section

/-- Natural universal arrows between equal functors. -/
theorem CategoryTheory.Functor.IsUniversalArrowTo.exists_of_eq {C D V W : Type*} [Category* C]
    [Category* D] [Category* V] [Category* W] {P P' : C ⥤ W} {Q Q' : C ⥤ D} (hP : P' = P)
    (hQ : Q' = Q) {R : W ⥤ V} {q : D ⥤ V} {θ : P ⋙ R ⟶ Q ⋙ q}
    (h : ∀ F, q.IsUniversalArrowTo (θ.app F)) :
    ∃ η : P' ⋙ R ⟶ Q' ⋙ q, ∀ F, q.IsUniversalArrowTo (η.app F) := by
  subst hP hQ
  exact ⟨θ, h⟩

namespace SatakeTheory.MainEquivalence

section Stable

variable {k : Type u} [Field k] [CharZero k] {Y Y' Z : Prestack k} {S T : Z ⟶ Y}

set_option backward.isDefEq.respectTransparency false in
/-- Natural universal arrows of colours are natural universal arrows of sheaves. -/
theorem exists_sheafArrow {C : Type*} [Category* C] {K : sheafColours Z}
    {P Q : C ⥤ StableHomotopy (isStableCategory_qcoh Y)}
    (η : P ⋙ toSheafColours Y ⋙ colourPullback S ⋙ tensorRight K ⟶
      Q ⋙ toSheafColours Y ⋙ colourPullback T)
    (hη : ∀ F, (colourPullback T).IsUniversalArrowTo (η.app F)) :
    ∃ θ : P ⋙ hoPull S ⋙ hoTensor (toSkeleton K) ⟶ Q ⋙ hoPull T,
      ∀ F, (hoPull T).IsUniversalArrowTo (θ.app F) := by
  have h (Y : Prestack k) : Functor.IsEquivalence
      (C := StableHomotopy (isStableCategory_qcoh Y)) (toSheafColours Y) :=
    Operators.isEquivalence_underlyingToColours (sheafTensor Y)
  have := h Z
  have := h Y
  obtain ⟨j⟩ := nonempty_toSheafColours_comp_tensorRight_iso K
  let i₁ : toSheafColours Y ⋙ colourPullback S ≅ hoPull S ⋙ toSheafColours Z :=
    Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback S)
  let i₂ : toSheafColours Y ⋙ colourPullback T ≅ hoPull T ⋙ toSheafColours Z :=
    Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback T)
  exact Functor.IsUniversalArrowTo.exists_lift i₂ (G := P ⋙ hoPull S ⋙ hoTensor (toSkeleton K))
    (Functor.isoWhiskerLeft (P ⋙ hoPull S) j.symm ≪≫
      Functor.isoWhiskerLeft P (Functor.isoWhiskerRight i₁.symm (tensorRight K))) η hη

/-- Natural universal arrows of colours, as arrows of triangulated categories. -/
theorem exists_stableArrow {C D : SSet.{u + 1}} {hC : IsStableCategory C} {M N : C ⟶ D}
    {j : D ⟶ QCoh Y} {S' : Z ⟶ Y'} {i : C ⟶ QCoh Y'}
    (h : (M ≫ j) ≫ underlyingPullback S = i ≫ underlyingPullback S') {K : sheafColours Z}
    (η : (hoFunctor.map M).toFunctor ⋙ ((hoFunctor.map j).toFunctor ⋙ toSheafColours Y) ⋙
        colourPullback S ⋙ tensorRight K ⟶
      (hoFunctor.map N).toFunctor ⋙ ((hoFunctor.map j).toFunctor ⋙ toSheafColours Y) ⋙
        colourPullback T)
    (hη : ∀ F, (colourPullback T).IsUniversalArrowTo (η.app F)) :
    ∃ θ : StableHomotopy.map hC _ i ⋙ hoPull S' ⋙ hoTensor (toSkeleton K) ⟶
        StableHomotopy.map hC _ (N ≫ j) ⋙ hoPull T,
      ∀ F, (hoPull T).IsUniversalArrowTo (θ.app F) := by
  let P (F : C ⟶ D) : StableHomotopy hC ⥤ StableHomotopy (isStableCategory_qcoh Y) :=
    (hoFunctor.map F).toFunctor ⋙ (hoFunctor.map j).toFunctor
  have e (F : C ⟶ D) : StableHomotopy.map hC _ (F ≫ j) = P F :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp F j)
  obtain ⟨θ, hθ⟩ := exists_sheafArrow (P := P M) (Q := P N) η hη
  have e' : StableHomotopy.map hC (isStableCategory_qcoh Y') i ⋙ hoPull S' = P M ⋙ hoPull S := by
    rw [← e, ← StableHomotopy.map_comp, ← StableHomotopy.map_comp, h]
  exact Functor.IsUniversalArrowTo.exists_of_eq (R := hoTensor (toSkeleton K)) e' (e N) hθ

/-- An element of the centre of the points that fixes the sheaf of a product arrow fixes the tensor
product. -/
theorem hoCentre_app_hoTensor {W Y : ClassicalPrestack k} {z : W.baseCenter}
    {S T : W.toBasedCategory ⥤ᵇ Y.toBasedCategory} {K : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    {M N : (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} (h : HasProductArrow z S T K M N)
    {x : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    (hx : (underlyingPullback (deRhamMap S)).app _ M = x) :
    have := quasicategory_qcoh W.deRham
    (W.hoCentre z).app ((hoTensor (sheafClass K)).obj (hoObj x)) = 𝟙 _ := by
  subst hx
  have := quasicategory_qcoh W.deRham
  obtain ⟨Q, -, -, hz, hQ⟩ := h
  obtain ⟨i⟩ := sheafClass_eq_iff.1 ((hQ.trans ((congrArg _ (pullbackClass_sheafClass _ _)).trans
    (mul_comm _ _))).trans (sheafClass_hoTensor (sheafClass K) (hoObj _)).symm)
  have hn := (W.hoCentre z).naturality i.hom
  rw [hz] at hn
  exact (cancel_epi i.hom).1 (hn.trans ((Category.id_comp _).trans (Category.comp_id _).symm))

end Stable

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}

variable (L) in
/-- The first bundle of the chains of an action with its root. -/
abbrev firstRoot (e : Fin 1 → Fin 1) :
    (actionFibre L e).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory :=
  rootFunctor L (GlobalCut.start (mapOperation (colourAction.{u + 1} 0 e)))

omit [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
variable (L) in
/-- Crystals on bundles pull back to the chains along the first bundle. -/
theorem halfTwistedFst_firstTuple :
    (halfTwistedFst L (pointsStack X (Labels.{u} 0)) ≫
      (halfTwistedProd L (pointsStack X (Labels.{u} 0))).ι) ≫
        dmodPullback (firstTuple L (id : Fin (0 + 1) → Fin (0 + 1))) =
      (halfTwisted L).ι ≫ dmodPullback (firstRoot L id) := by
  rw [halfTwistedFst_ι, Category.assoc, ← dmodPullback_comp_eq]
  rfl

omit [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The pullback of one crystal on bundles to the chains along the first bundle. -/
theorem halfTwistedFst_firstTuple_app (F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    (underlyingPullback (deRhamMap (firstTuple L (id : Fin (0 + 1) → Fin (0 + 1))))).app _
        ((halfTwistedFst L (pointsStack X (Labels.{u} 0))).app _ F).1 =
      (underlyingPullback (deRhamMap (firstRoot L id))).app _ F.1 :=
  ElementsModule.app_eq_of_comp (halfTwistedFst_firstTuple L) F

variable (hH : HopfAlgebra.IsReductive k H) (hb : IsColourValue hS hG b)
  (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌)
  {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)
  (h₀ : ((fibreMap S hS.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O)).1.1 = ⟨_, v₀, hv₀⟩)

include hH hb h₀

/-- **The universal arrow of the values of a colour** is natural in the half-twisted crystal. -/
theorem exists_naturalArrow_of_isColourValue :
    let p := hoPull (deRhamMap (firstRoot L id))
    let q := hoPull (deRhamMap (lastTuple L (id : Fin (0 + 1) → Fin (0 + 1))))
    ∃ η : ofHalfTwisted L ⋙ p ⋙ hoTensor (sheafClass (chainSheaf hG hv₀ (e := id))) ⟶
      valuesAlong b O ⋙ q, ∀ F, q.IsUniversalArrowTo (η.app F) := by
  have := (isStableCategory_halfTwisted L).quasicategory
  have e₁ : SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _ =
      SSet.const (X := (halfTwisted L : SSet.{u + 1})) ((fibreMap S hS.choose _).app _
        ((fromSpreadSheaves X BG 0).app _ O)) := by
    rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
  obtain ⟨η, hη⟩ := SatakeTheory.Tori.exists_naturalArrow_of_isAction hG hv₀
    (leftFibrations_chains (X := X) hH).1
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)
    (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG) h₀
    ((congrArg (fun c => IsAction χ hχ id c _ _) e₁).mp (hb.isAction O))
  exact exists_stableArrow (halfTwistedFst_firstTuple L) η hη

/-- **The universal arrow of a value of a colour**, with an algebra that acts. -/
theorem exists_arrow_of_isColourValue {F : StableHomotopy (isStableCategory_halfTwisted L)}
    {A : Type u} [CommRing A] [Algebra k A] (α : A →ₐ[k] End ((ofHalfTwisted L).obj F))
    (β : A →ₐ[k] End ((valuesAlong b O).obj F))
    (hαβ : ∀ (a : A) (f : F ⟶ F), (ofHalfTwisted L).map f = α a → β a = (valuesAlong b O).map f) :
    let p := hoPull (deRhamMap (firstRoot L id))
    let q := hoPull (deRhamMap (lastTuple L (id : Fin (0 + 1) → Fin (0 + 1))))
    let K := hoTensor (sheafClass (chainSheaf hG hv₀ (e := id)))
    ∃ η : K.obj (p.obj ((ofHalfTwisted L).obj F)) ⟶ q.obj ((valuesAlong b O).obj F),
      q.IsUniversalArrowTo η ∧ (∀ r, K.map (p.map (α r)) ≫ η = η ≫ q.map (β r)) ∧
        ((actionFibre L id).hoCentre (startCentre L (mapOperation (colourAction.{u + 1} 0
          id)))).app (K.obj (p.obj ((ofHalfTwisted L).obj F))) = 𝟙 _ := by
  intro p q K
  obtain ⟨η, hη⟩ := exists_naturalArrow_of_isColourValue hH hb O hv₀ h₀
  refine ⟨η.app F, hη F, fun r => ?_, ?_⟩
  · obtain ⟨f, hf⟩ := (ofHalfTwisted L).map_surjective (α r)
    rw [hαβ r f hf]
    exact (congrArg (fun z => K.map (p.map z) ≫ η.app F) hf.symm).trans (η.naturality f)
  · obtain ⟨F, rfl⟩ := Truncated.HomotopyCategory.mk_surjective F
    exact hoCentre_app_hoTensor (hb.hasProductArrow O hH hv₀ h₀ F)
      (halfTwistedFst_firstTuple_app F)

end SatakeTheory.MainEquivalence

end
