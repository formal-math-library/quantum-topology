import Canon.Lemmas.MainEquivalence.Local.MappedGysinValues
import Canon.Lemmas.MainEquivalence.Local.Proofs.StrictValues
import Canon.Lemmas.SatakeTheory.Existence.Assembly.JoinedGenerators.FibreRetracts
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.MemberFunctors
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TwistedStrata
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.ImageFunctors

/-!
# Maps of Hecke colours that vanish where the labels are apart

A Satake functor takes sheaves on the spectral side over two labels to Hecke colours. It is full on
maps from a value at one of the labels to an object with a twice shifted value on the diagonal, as
far as they are zero where the labels are apart. All of these maps go through the Gysin map of the
unit object.

## Main results

* `SatakeTheory.MainEquivalence.exists_hoColours_map_comp_eq`: such maps go through the Gysin map.
* `SatakeTheory.MainEquivalence.exists_hoColours_map_eq`: they come from the spectral side.
-/

universe u v₁ u₁

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  SSet DerivedGeometry LanglandsTheory InfinityCat FactorisationOperad TensorCat Simplicial
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {BG : Prestack k} [InnerFibration (representationFamily.proj X BG)]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hH : HopfAlgebra.IsReductive k H}
  {hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))}
  {hr : IsCoCartesianFibration (representationFamily.proj X BG)}

/-- Let `t : J ⟶ N` be a map to a Gysin value of the unit object whose image is not zero, where `J`
is a join of unit objects, and let `t' : J' ⟶ N'` be `t` with a further value joined to it. **A map
of Hecke colours that is zero where the labels are apart**, from the image of `J'` to that of an
object `K` with a twice shifted value on the diagonal, is the image of a map through `t'`. -/
theorem exists_hoColours_map_comp_eq {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] [RightRigidCategory C]
    {R : OneLabelFunctor C (indexFunctor (representationFamily.proj X BG))}
    [PreservesFiniteCoproducts R.toFiber] [Quasicategory (localHeckeSheaves k H X)]
    {Φ : representationFamily X BG ⟶ localHeckeSheaves k H X}
    {hΦ : PreservesValuesAndColimits (representationFamily.proj X BG)
      (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) Φ}
    {hP : HasTuples (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)))}
    (hF : HasStrictValues hL hH hq (imageFunctor hq hP R hΦ))
    (hF𝒬 : ∀ V, halfTwisted k H X ((imageFunctor hq hP R hΦ).toFunctor.obj V))
    (hFu : (imageFunctor hq hP R hΦ).KeepsUnitsIn (halfTwisted k H X) hP)
    (hFf : (imageFunctor hq hP R hΦ).IsFullyFaithful) {m : ℕ} {f : steps m ⟶ single twoLabels}
    {J N J' N' K : StableHomotopy (isStableCategory_fibreQCat
      (representationPoints.toOperation X BG) (representationPoints.toAlgebras X BG)
      (single twoLabels))} {t : J ⟶ N}
    (hJ : R.IsValueJoin (fun _ => 𝟙_ _) f (((spectralRealisation hr).incl _).obj J))
    (hN : IsGysinValue R (spectralRealisation hr) (𝟙_ _) N) (ht : (hoColours hΦ _).map t ≠ 0)
    {V : C} {j : twoLabels.{u + 1}.Label}
    {i : R.add (hasSheafTuples_representationPoints X BG).hasTuples
      (((spectralRealisation hr).incl _).obj J) V ⟶ ((spectralRealisation hr).incl _).obj J'}
    (hi : (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian
      (attachStep (c := twoLabels) rfl j (Equiv.swap 0 1)) i)
    {i₁ : R.add (hasSheafTuples_representationPoints X BG).hasTuples
      (((spectralRealisation hr).incl _).obj N) V ⟶ ((spectralRealisation hr).incl _).obj N'}
    (hi₁ : (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian
      (attachStep (c := twoLabels) rfl j (Equiv.swap 0 1)) i₁) {t' : J' ⟶ N'}
    (e : R.addMap (hasSheafTuples_representationPoints X BG).hasTuples
      (((spectralRealisation hr).incl _).map t) (𝟙 V) ≫ i₁ =
        i ≫ ((spectralRealisation hr).incl _).map t') {W : C}
    (hK : ∃ (A : _) (a : R.toFunctor.obj W ≅ ((spectralRealisation hr).incl _).obj A),
      (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (steps 1)) a.hom ∧
        Nonempty ((sheafTransport hr (mergeLabels 1)).obj K ≅ A⟦(2 : ℤ)⟧))
    (φ : (hoColours hΦ _).obj J' ⟶ (hoColours hΦ _).obj K)
    (hφ : (sheafTransport hq (separateLabels 1)).map φ = 0) :
    ∃ g : N' ⟶ K, (hoColours hΦ _).map (t' ≫ g) = φ := by
  have := quasicategory_of_innerFibration (representationFamily.proj X BG)
  let α : ∀ Y, (spectralRealisation hr).incl Y ⋙ mapHo Φ ≅
      hoColours hΦ Y ⋙ (localRealisation hL hH hq).incl Y := fun Y => fibreHoMapIso hΦ.choose Y
  have hα : ∀ Y A, (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 Y) ((α Y).hom.app A) := fun Y A =>
    IsHomLift.id ((localRealisation hL hH hq).obj_incl ((hoColours hΦ Y).obj A))
  have hS : ∀ Y, IsExactFunctor (hoColours hΦ Y) := fun Y =>
    StableHomotopy.isExactFunctor_map.{u, u + 1} (hΦ.choose_spec.2 _)
  have hc {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z) :
      Nonempty (sheafTransport hr f ⋙ hoColours hΦ Z ≅ hoColours hΦ Y ⋙ sheafTransport hq f) :=
    nonempty_fibreTransport_comp_fibreFunctor _ _ hΦ.choose hr hq
      (fun e he => isCoCartesianEdge_of_preservesValuesAndColimits hr hq hΦ he) f
  obtain ⟨_, -⟩ : ∃ _ : (hoColours hΦ (steps 1)).CommShift ℤ, (hoColours hΦ _).IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map.{u, u + 1} (hΦ.choose_spec.2 _)
  have : ∀ Y, ((halfTwisted k H X).inverseImage
      ((localRealisation hL hH hq).incl Y)).IsTriangulated :=
    fun Y => isTriangulated_halfTwisted hH Y
  have hs : R.KeepsTriangles (hasSheafTuples_representationPoints X BG).hasTuples
      (spectralRealisation hr) :=
    (keepsColimits_sheafTransport hr (labelledRepresentations X BG) fun σ c => by
      obtain ⟨_, _, f, rfl⟩ := ComposableArrows.mk₁_surjective σ
      exact hasAdjointablePush_representationPoints X BG f c).keepsTriangles
  have hs' : (imageFunctor hq hP R hΦ).KeepsTriangles hP (localRealisation hL hH hq) :=
    (keepsColimits_sheafTransport hq (localLabelledSpace hL hH)
      (hasAdjointablePush_of_reductive hH)).keepsTriangles
  have := preservesFiniteCoproducts_imageFunctor hq hP hΦ (F := R)
  have hJ' : (imageFunctor hq hP R hΦ).IsValueJoin (fun _ => 𝟙_ C) f
      (((localRealisation hL hH hq).incl _).obj ((hoColours hΦ _).obj J)) :=
    hJ.map (keepsAt_of_preservesValuesAndColimits hr hq hΦ) fun V =>
      ⟨Iso.refl _, IsHomLift.id ((imageFunctor hq hP R hΦ).obj_toFunctor V)⟩
  have h𝒬 := isTupleClass_halfTwisted (X := X) hH
  exact exists_map_comp_eq_of_apart_attach α hα hS hc h𝒬 hF𝒬 (isStrataClass_halfTwisted hH hq) hFu
    hFf hs hs' (hJ'.mem h𝒬 hF𝒬) hN
    (fun _ _ => hF.surjective_comp hJ' (hN.map α hα hS hc) ht) hi hi₁ e hK φ hφ

/-- **A map of Hecke colours that is zero where the labels are apart** comes from the spectral side,
if it goes from the image of the join of a value after units to that of an object with a twice
shifted value on the diagonal, and if some map from the unit to a Gysin value has a nonzero
image. -/
theorem exists_hoColours_map_eq {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
    [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] [RightRigidCategory C]
    {R : OneLabelFunctor C (indexFunctor (representationFamily.proj X BG))}
    [PreservesFiniteCoproducts R.toFiber] [Quasicategory (localHeckeSheaves k H X)]
    {Φ : representationFamily X BG ⟶ localHeckeSheaves k H X}
    {hΦ : PreservesValuesAndColimits (representationFamily.proj X BG)
      (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) Φ}
    {hP : HasTuples (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)))}
    (hF : HasStrictValues hL hH hq (imageFunctor hq hP R hΦ))
    (hF𝒬 : ∀ V, halfTwisted k H X ((imageFunctor hq hP R hΦ).toFunctor.obj V))
    (hFu : (imageFunctor hq hP R hΦ).KeepsUnitsIn (halfTwisted k H X) hP)
    (hFf : (imageFunctor hq hP R hΦ).IsFullyFaithful) {m : ℕ} {f : steps m ⟶ single twoLabels}
    {J N J' K : StableHomotopy (isStableCategory_fibreQCat (representationPoints.toOperation X BG)
      (representationPoints.toAlgebras X BG) (single twoLabels))} {t : J ⟶ N}
    (hJ : R.IsValueJoin (fun _ => 𝟙_ _) f (((spectralRealisation hr).incl _).obj J))
    (hN : IsGysinValue R (spectralRealisation hr) (𝟙_ _) N) (ht : (hoColours hΦ _).map t ≠ 0)
    {V : C} {j : twoLabels.{u + 1}.Label}
    {i : R.add (hasSheafTuples_representationPoints X BG).hasTuples
      (((spectralRealisation hr).incl _).obj J) V ⟶ ((spectralRealisation hr).incl _).obj J'}
    (hi : (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian
      (attachStep (c := twoLabels) rfl j (Equiv.swap 0 1)) i) {W : C}
    (hK : ∃ (A : _) (a : R.toFunctor.obj W ≅ ((spectralRealisation hr).incl _).obj A),
      (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (steps 1)) a.hom ∧
        Nonempty ((sheafTransport hr (mergeLabels 1)).obj K ≅ A⟦(2 : ℤ)⟧))
    (φ : (hoColours hΦ _).obj J' ⟶ (hoColours hΦ _).obj K)
    (hφ : (sheafTransport hq (separateLabels 1)).map φ = 0) :
    ∃ d : J' ⟶ K, (hoColours hΦ _).map d = φ := by
  obtain ⟨N', i₁, hi₁⟩ := OneLabelFunctor.exists_attach
    (hP := (hasSheafTuples_representationPoints X BG).hasTuples) (F := R) (spectralRealisation hr)
    rfl N V j
  obtain ⟨t', ht', -⟩ := (spectralRealisation hr).existsUnique_desc i hi
    (R.addMap _ (((spectralRealisation hr).incl _).map t) (𝟙 V) ≫ i₁)
    (isHomLift_comp (R.isHomLift_addMap _ ((spectralRealisation hr).isHomLift t) (𝟙 V))
      hi₁.toIsHomLift (by rw [mapStep_id, Category.id_comp]))
  obtain ⟨g, hg⟩ := exists_hoColours_map_comp_eq hF hF𝒬 hFu hFf hJ hN ht hi hi₁ ht'.symm hK φ hφ
  exact ⟨t' ≫ g, hg⟩

end SatakeTheory.MainEquivalence
