import Canon.Lemmas.MainEquivalence.Crystals.Proofs.InverseAtPoints
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LastSlice
import Canon.Lemmas.MainEquivalence.Kernels.CommonPart
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalWindow

/-!
# Values of a colour over the chart of a bundle

Let one Hecke colour act on a family of half-twisted crystals.  Over the affine scheme of a bundle
with a root and points, its values are the direct images of one family of crystals on the chains
whose last bundle comes from the given one.

## Main results

* `SatakeTheory.MainEquivalence.exists_sliceArrow`: universal arrows over the scheme of the bundle.
* `SatakeTheory.MainEquivalence.exists_sliceFamily`: the family of crystals, with its values.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack LanglandsStatement LanglandsStatement.ModuleOperation
open ClassicalLanglands LanglandsTheory LanglandsTheory.Hecke AlgebraicGeometry SatakeTheory.OneLabel
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp qcohHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Squares of functors that keep universal arrows, after an equivalence. -/
theorem exists_square_of_equivalence {A B C D E : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] {F : A ⥤ C} {U : A ⥤ B} [U.IsEquivalence] {T : B ⥤ C}
    (e : F ≅ U ⋙ T) {p : C ⥤ D} {q : B ⥤ E} {q' : A ⥤ E} {r : E ⥤ D} (i : T ⋙ p ≅ q ⋙ r)
    (h : ∀ {M N} {θ : M ⟶ T.obj N}, T.IsUniversalArrowTo θ →
      r.IsUniversalArrowTo (p.map θ ≫ i.hom.app N)) (j : U ⋙ q ≅ q') :
    ∃ i' : F ⋙ p ≅ q' ⋙ r, ∀ {M N} {θ : M ⟶ F.obj N}, F.IsUniversalArrowTo θ →
      r.IsUniversalArrowTo (p.map θ ≫ i'.hom.app N) := by
  refine ⟨Functor.isoWhiskerRight e p ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft U i ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight j r, fun {M N θ} hθ => ?_⟩
  have h₁ := (Functor.IsUniversalArrowTo.map_equivalence_iff (K := 𝟭 _) (U := U) (G' := T)
    (Functor.rightUnitor _ ≪≫ e) θ).2 hθ
  have h₂ : T.IsUniversalArrowTo (θ ≫ e.hom.app N) := by simpa using h₁
  have h₃ := (Functor.IsUniversalArrowTo.postcomp_iff (j.hom.app N) _).2 (h h₂)
  simpa using h₃

/-- Such a square takes families of universal arrows to families of universal arrows. -/
theorem exists_family_of_square {A B C D E : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] {T : B ⥤ C} {p : C ⥤ D} {q : B ⥤ E} {r : E ⥤ D}
    (i : T ⋙ p ≅ q ⋙ r) (h : ∀ {M N} {θ : M ⟶ T.obj N}, T.IsUniversalArrowTo θ →
      r.IsUniversalArrowTo (p.map θ ≫ i.hom.app N)) {M : A ⥤ C} {N : A ⥤ B} (θ : M ⟶ N ⋙ T)
    (hθ : ∀ F, T.IsUniversalArrowTo (θ.app F)) :
    ∃ θ' : M ⋙ p ⟶ (N ⋙ q) ⋙ r, ∀ F, r.IsUniversalArrowTo (θ'.app F) :=
  ⟨Functor.whiskerRight θ p ≫ Functor.whiskerLeft N i.hom, fun F => h (hθ F)⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {Y Z : HeckeActionOperad.{u + 1}} {h : Y ⟶ Z}
  {a : Fin Y.points.index.card} (ha : actingInputs (mapOperation h) = {a})

variable (L Z) in
/-- The bundle of a chain by which no colour acts, with its root and the points. -/
abbrev idleTuple : (rootedCurveFibre L (identityOperation Z)).toBasedCategory ⥤ᵇ
    (rootedTuples L Z.size).toBasedCategory :=
  cutTuple L (GlobalCut.start (identityOperation Z))

include hH in
/-- **The universal arrow over the chart of a bundle.** -/
theorem exists_sliceArrow (v : (rootedCurveFibre L (identityOperation Z)).obj) :
    ∃ i : sheafPullback (deRhamMap (lastPair L h)) ⋙
          sheafPullback (deRhamMap (elementsProj (rootedTarget (toEnd h) L) _)) ≅
        sheafPullback (deRhamMap (pointFunctor (rootedTuples L Z.size)
            (𝟙 (pointSpec ((idleTuple L Z).obj v))))) ⋙
          sheafPullback (deRhamMap (chartMap (lastChain L h) v)),
      ∀ {M : qcohHo.obj (op (deRham (rootedTarget (toEnd h) L)))}
        {N : qcohHo.obj (op (deRham (rootedTuples L Z.size)))}
        {θ : M ⟶ (sheafPullback (deRhamMap (lastPair L h))).obj N},
        (sheafPullback (deRhamMap (lastPair L h))).IsUniversalArrowTo θ →
          (sheafPullback (deRhamMap (chartMap (lastChain L h) v))).IsUniversalArrowTo
            ((sheafPullback (deRhamMap (elementsProj _ _))).map θ ≫ i.hom.app N) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := fun Y : Prestack k => (Prestack.isStableCategory_qcoh Y).quasicategory
  have hC : (sheafPullback (deRhamMap (idleTuple L Z))).IsEquivalence :=
    isEquivalence_hoFunctor_map (ClassicalPrestack.isEquivalence_pullback_deRhamMap _
      fun R _ => isEquivalence_fibre_startFunctor (isIdle_identityOperation Z) L R)
  obtain ⟨i₁, h₁⟩ := exists_chartArrow (lastChain L h) v
    (isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd (descended_and_adjointable_toEnd hH).2
      ((forgetCurveRoots L (identityOperation Z)).comp (BasedFunctor.id _)))
  let e' : pointSpec ((idleTuple L Z).obj v) ⟶ pointSpec v := 𝟙 (pointSpec v)
  have : IsIso e' := inferInstanceAs (IsIso (𝟙 (pointSpec v)))
  obtain ⟨i₂⟩ := (CoarseFunctor.Frame.areNaturallyEquivalent_pointFunctor_comp (idleTuple L Z)
    (𝟙 (pointSpec v)) e'
    ((Category.comp_id _).trans ((algSpec (CommRingCat.of k)).map_id _))).nonempty_iso_hoFunctor
  exact exists_square_of_equivalence (U := sheafPullback (deRhamMap (idleTuple L Z))) (eqToIso
    ((congrArg sheafPullback (deRhamMap_comp _ _)).trans (sheafPullback_comp _ _))) i₁ h₁
    (eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm ≪≫ i₂)

include hH ha in
/-- **The universal arrow of a family of half-twisted crystals** over the chart of a bundle. -/
theorem exists_sliceFamily (v : (rootedCurveFibre L (identityOperation Z)).obj)
    {D : Type*} [Category* D] {P : D ⥤ HoCrystals (rootedCurveFibre L (mapOperation h))}
    {N : D ⥤ HoCrystals (rootedTuples L Z.size)}
    (η : P ⟶ N ⋙ sheafPullback (deRhamMap (endTuple L h)))
    (hη : ∀ F, (sheafPullback (deRhamMap (endTuple L h))).IsUniversalArrowTo (η.app F))
    (hP : ∀ F, ((rootedCurveFibre L (mapOperation h)).hoCentre
      (startCentre L (mapOperation h))).app (P.obj F) = 𝟙 (P.obj F)) :
    ∃ (M : D ⥤ HoCrystals (rootedTarget (toEnd h) L))
      (θ : M ⋙ sheafPullback (deRhamMap (elementsProj (rootedTarget (toEnd h) L) _)) ⟶
        (N ⋙ sheafPullback (deRhamMap (pointFunctor (rootedTuples L Z.size)
          (𝟙 (pointSpec ((idleTuple L Z).obj v)))))) ⋙
            sheafPullback (deRhamMap (chartMap (lastChain L h) v))),
      (∀ F, (sheafPullback (deRhamMap (chartMap (lastChain L h) v))).IsUniversalArrowTo
        (θ.app F)) ∧
      Nonempty (M ⋙ sheafPullback (deRhamMap (toRootedTarget (L := L) (toEnd h))) ≅ P) := by
  have := fun Y : Prestack k => (Prestack.isStableCategory_qcoh Y).quasicategory
  obtain ⟨i, hi⟩ := exists_lastRoot hH (L := L) ha
  let q := sheafPullback (deRhamMap (toRootedTarget (L := L) (toEnd h)))
  obtain ⟨M, -, ⟨j⟩⟩ := exists_commonPart (M := P) (u := 𝟭 _) (q := q) (Z := ⊤)
    (fun G _ X => bijective_map_toRootedTarget hH ha G X) fun F => by
      obtain ⟨M, j, -⟩ := hi (hη F) (hP F)
      exact ⟨M, trivial, ⟨j.symm⟩⟩
  obtain ⟨θ, hθ, -⟩ := exists_universal_commonPart (u := 𝟭 _) (q := q)
    (Functor.rightUnitor _ ≪≫ i) (fun F X => bijective_map_toRootedTarget hH ha (M.obj F) X)
    (fun F X => Function.bijective_id) j η hη
  obtain ⟨i', hi'⟩ := exists_sliceArrow hH (L := L) (h := h) v
  obtain ⟨θ', hθ'⟩ := exists_family_of_square i' hi' θ hθ
  exact ⟨M, θ', hθ', ⟨j ≪≫ Functor.rightUnitor _⟩⟩

end SatakeTheory.MainEquivalence

end
