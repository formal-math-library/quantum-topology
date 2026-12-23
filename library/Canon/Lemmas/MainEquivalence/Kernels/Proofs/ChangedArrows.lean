import Canon.Lemmas.MainEquivalence.Hecke.Proofs.NaturalArrow
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.FixedPointValues
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibreProductColours
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ModifiedSteps

/-!
# The universal arrow of a Hecke colour at changed bundles

A bundle with a section on the disc at a rational point is changed by the points of the affine
Grassmannian there.  The value of a Hecke colour at the changed bundles is a direct image from the
affine Grassmannian, because the chains that end in a changed bundle are its points.  The universal
arrow is natural in the crystal.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main definitions and results

* `SatakeTheory.MainEquivalence.bundleColours`: half-twisted crystals in the monoidal category.
* `SatakeTheory.MainEquivalence.exists_valueArrow`: the universal arrow of a colour.
* `SatakeTheory.MainEquivalence.exists_gluedArrow`: the universal arrow at the changed bundles.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry SatakeTheory.ModuleFibre
  SatakeTheory.HeckeKernel SatakeTheory.Tori MonoidalCategory CartesianMonoidalCategory
  SatakeTheory.CoarseFunctor HopfAlgebra
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsProj fiberProduct fiberProductFst
  fiberProductSnd)
open DerivedGeometry.Prestack (underlyingPullback QCoh)
open InfinityCat.Operators (underlyingToColoursIso)

namespace SatakeTheory.MainEquivalence

section Functors

variable {D ℬ 𝒲 : Type*} [Category* D] [Category* ℬ] [Category* 𝒲] {T : D ⥤ 𝒲} {A : D ⥤ ℬ}

/-- Products after pullback. -/
def tensorPullbackIso {ℛ ℰ : Type*} [Category* ℛ] [Category* ℰ] [MonoidalCategory ℛ]
    [MonoidalCategory ℰ] {p : ℬ ⥤ 𝒲} (i : T ≅ A ⋙ p) {f : 𝒲 ⥤ ℛ} (φ : ℛ ⥤ ℰ) [φ.Monoidal] (K : ℛ)
    {r : ℬ ⥤ ℰ} (e : r ≅ (p ⋙ f) ⋙ φ) :
    A ⋙ r ⋙ tensorRight (φ.obj K) ≅ (T ⋙ f ⋙ tensorRight K) ⋙ φ :=
  Functor.isoWhiskerLeft A (Functor.isoWhiskerRight e _) ≪≫
    Functor.isoWhiskerRight i.symm (f ⋙ φ ⋙ tensorRight (φ.obj K)) ≪≫
      Functor.isoWhiskerLeft T (Functor.isoWhiskerLeft f (Functor.Monoidal.commTensorRight φ K))

/-- Values after pullback. -/
def valuePullbackIso {𝒰 : Type*} [Category* 𝒰] {c : 𝒲 ⥤ ℬ} (i : A ≅ T ⋙ c) {g g' : 𝒲 ⥤ 𝒰}
    (j : g ≅ g') {r : ℬ ⥤ 𝒰} (e : g = c ⋙ r) : T ⋙ g' ≅ A ⋙ r :=
  Functor.isoWhiskerLeft T (j.symm ≪≫ eqToIso e) ≪≫ Functor.isoWhiskerRight i.symm r

end Functors

/-- Sheaves that are pulled back, in the monoidal categories. -/
theorem nonempty_colourPullback_iso_of_eq {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}
    {φ : Y ⟶ Z} {D : SSet.{u + 1}} {f : D ⟶ (QCoh Z : SSet.{u + 1})}
    {g : D ⟶ (QCoh Y : SSet.{u + 1})} (h : f ≫ underlyingPullback φ = g) :
    Nonempty ((hoFunctor.map g).toFunctor ⋙ toSheafColours Y ≅
      (hoFunctor.map f).toFunctor ⋙ toSheafColours Z ⋙ colourPullback φ) := by
  subst h
  rw [hoFunctor.map_comp]
  exact ⟨Functor.isoWhiskerLeft (hoFunctor.map f).toFunctor
    (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)).symm⟩

section Bundles

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (L : StackLine (bunStack X (hopfGroup k H)))

/-- The crystals on the gerbe of square roots of half-twisted crystals, in the monoidal category. -/
abbrev bundleColours : hoFunctor.obj (halfTwisted L : SSet.{u + 1}) ⥤
    sheafColours (squareRootGerbe L).deRham :=
  (hoFunctor.map (halfTwisted L).ι).toFunctor ⋙ toSheafColours _

variable {L}

/-- Crystals from the first bundle of a chain, multiplied with a crystal on the chains. -/
theorem nonempty_firstColours_iso {E : ClassicalPrestack k} {s : ℕ} {e : Fin 1 → Fin s}
    (φ : E.toBasedCategory ⥤ᵇ (actionFibre L e).toBasedCategory)
    (K : sheafColours (actionFibre L e).deRham) :
    Nonempty (bundleColours L ⋙
        colourPullback (deRhamMap (φ.comp (rootFunctor L (GlobalCut.start _)))) ⋙
          tensorRight ((colourPullback (deRhamMap φ)).obj K) ≅
      ((hoFunctor.map (halfTwistedFst L (pointsStack X (ULift.{u} (Fin s))))).toFunctor ⋙
        tupleColours L s ⋙ colourPullback (deRhamMap (firstTuple L e)) ⋙ tensorRight K) ⋙
          colourPullback (deRhamMap φ)) := by
  let p := fiberProductFst (squareRootGerbe L).toFinal (pointsStack X (ULift.{u} (Fin s))).toFinal
  obtain ⟨i⟩ := nonempty_colourPullback_iso_of_eq (φ := deRhamMap p) (f := (halfTwisted L).ι)
    (g := halfTwistedFst L (pointsStack X (ULift.{u} (Fin s))) ≫ (halfTwistedProd L _).ι)
      (Subcomplex.lift_ι _ _).symm
  rw [hoFunctor.map_comp] at i
  have e : colourPullback (deRhamMap (φ.comp (rootFunctor L (GlobalCut.start _)))) =
      (colourPullback (deRhamMap p) ⋙ colourPullback (deRhamMap (firstTuple L e))) ⋙
        colourPullback (deRhamMap φ) := by
    rw [← colourPullback_deRhamMap_comp, ← colourPullback_deRhamMap_comp]
    rfl
  have i : (hoFunctor.map (halfTwistedFst L (pointsStack X (ULift.{u} (Fin s))))).toFunctor ⋙
      tupleColours L s ≅ bundleColours L ⋙ colourPullback (deRhamMap p) := i
  exact ⟨tensorPullbackIso i (colourPullback (deRhamMap φ)) K (eqToIso e)⟩

variable {BG : Prestack k}
  {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
  (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌)

/-- The values of a colour at the last bundles of chains at constant points. -/
theorem nonempty_valueColours_iso {U : ClassicalPrestack k}
    (M : U.toBasedCategory ⥤ᵇ (heckeAt L pointOperation.{u} x).toBasedCategory) :
    Nonempty (((hoFunctor.map (lift (SSet.const O) (𝟙 _) ≫ a)).toFunctor ⋙
        tupleColours L (0 + 1)) ⋙ colourPullback (deRhamMap ((M.comp (elementsProj _ _)).comp
          (lastTuple L (id : Fin (0 + 1) → Fin (0 + 1))))) ≅
      (hoFunctor.map (actionAtPoint a x O)).toFunctor ⋙ bundleColours L ⋙
        colourPullback (deRhamMap (M.comp (lastBundle L pointOperation.{u} x)))) := by
  have h : ((lift (SSet.const O) (𝟙 _) ≫ a) ≫ (halfTwistedProd L _).ι) ≫
      underlyingPullback (deRhamMap (withConstant x (squareRootGerbe L))) =
        actionAtPoint a x O ≫ (halfTwisted L).ι :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (atConstant_ι L x).symm).trans
      (Category.assoc _ _ _).symm)
  obtain ⟨i⟩ := nonempty_colourPullback_iso_of_eq h
  obtain ⟨j⟩ := nonempty_colourPullback_iso (BasedCategory.whiskerLeft M
    (constantTupleAt x (rootFunctor L (finish _)) (rootedPoints L pointOperation.{u})))
  rw [hoFunctor.map_comp, hoFunctor.map_comp (lift (SSet.const O) (𝟙 _) ≫ a)] at i
  have i : (hoFunctor.map (actionAtPoint a x O)).toFunctor ⋙ bundleColours L ≅
    ((hoFunctor.map (lift (SSet.const O) (𝟙 _) ≫ a)).toFunctor ⋙ tupleColours L (0 + 1)) ⋙
      colourPullback (deRhamMap (withConstant x (squareRootGerbe L))) := i
  exact ⟨valuePullbackIso i j (colourPullback_deRhamMap_comp
    (M.comp (lastBundle L pointOperation.{u} x)) (withConstant x (squareRootGerbe L)))⟩

end Bundles

section Values

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
  {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨0⟩) ((squareRootGerbeProj L).obj b))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (ha : IsColourValue hS hG a) (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌)
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)
  (h₀ : ((fibreMap S hS.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O)).1.1 = ⟨_, v₀, hv₀⟩)

include hH ha h₀ in
/-- **The universal arrow of a colour is natural** in the crystal. -/
theorem exists_valueArrow :
    ∃ η : (hoFunctor.map (halfTwistedFst L (pointsStack X (Labels.{u} 0)))).toFunctor ⋙
          tupleColours L (0 + 1) ⋙
            colourPullback (deRhamMap (firstTuple L (id : Fin (0 + 1) → Fin (0 + 1)))) ⋙
              tensorRight ((toSheafColours _).obj (hoObj (chainSheaf hG hv₀ (e := id)))) ⟶
        (hoFunctor.map (lift (SSet.const O) (𝟙 _) ≫ a)).toFunctor ⋙ tupleColours L (0 + 1) ⋙
          colourPullback (deRhamMap (lastTuple L (id : Fin (0 + 1) → Fin (0 + 1)))),
      ∀ A, (colourPullback _).IsUniversalArrowTo (η.app A) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have := (isStableCategory_halfTwisted L).quasicategory
  exact Tori.exists_naturalArrow_of_isAction hG hv₀ hL hA
    (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG) h₀
      ((congrArg (IsAction χ hχ _ · _ _) (SSet.const_comp O
        (fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _))).mp (ha.isAction O))

include ha h₀ in
/-- **The universal arrow of a colour at the changed bundles.** -/
theorem exists_gluedArrow
    {V : ((grassmannianGerbeAt (H := H) (x ⟨0⟩)).prod
        ((canonicalFibre hH 𝒜 F (x ⟨0⟩)).prod (sliceBase b))).toBasedCategory ⥤ᵇ
      (fiberProduct (lastTuple L (id : Fin (0 + 1) → Fin (0 + 1)))
        ((changeChain hH 𝒜 F hG (e := id) σ hL).comp (lastTuple L id))).toBasedCategory}
    (hV : IsPointEquivalence V) (ν : V.comp (fiberProductSnd _ _) ⟶ fiberProductSnd _ _) :
    ∃ η : (ofHalfTwisted L ⋙ toSheafColours _) ⋙ colourPullback (deRhamMap
            ((V.comp (fiberProductFst _ _)).comp (rootFunctor L (GlobalCut.start _)))) ⋙
          tensorRight ((colourPullback (deRhamMap (V.comp (fiberProductFst _ _)))).obj
            ((toSheafColours _).obj (hoObj (chainSheaf hG hv₀ (e := id))))) ⟶
        (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
          (actionAtPoint a x O) ⋙ (ofHalfTwisted L ⋙ toSheafColours _) ⋙ colourPullback (deRhamMap
            (modifiedRoot hH 𝒜 F hG (e := (id : Fin (0 + 1) → Fin (0 + 1))) σ hL))) ⋙
              colourPullback (deRhamMap (fiberProductSnd _ _)),
      ∀ A, (colourPullback _).IsUniversalArrowTo (η.app A) := by
  obtain ⟨η, hη⟩ := exists_valueArrow hH hG ha O hv₀ h₀
  obtain ⟨θ, hθ⟩ := exists_naturalColoursOfPairs (Q := (hoFunctor.map (lift (SSet.const O) (𝟙 _) ≫
    a)).toFunctor ⋙ tupleColours L (0 + 1)) _ (isUniversallyLeftAdjointable_endTuple hH) hV ν hη
  obtain ⟨i⟩ := nonempty_firstColours_iso (L := L) (V.comp (fiberProductFst _ _))
    ((toSheafColours _).obj (hoObj (chainSheaf hG hv₀ (e := id))))
  obtain ⟨j⟩ := nonempty_valueColours_iso (a := a) x O
    ((modifiedChain hH 𝒜 F hG (e := id) σ hL).comp (elementsProj _ _))
  obtain ⟨θ', hθ'⟩ := Functor.IsUniversalArrowTo.exists_natTrans (η := θ) i j hθ
  exact ⟨θ', hθ'⟩

end Values

end SatakeTheory.MainEquivalence

end
