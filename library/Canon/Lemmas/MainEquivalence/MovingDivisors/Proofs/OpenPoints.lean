import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.OpenPushforward
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.TupleTransport
import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.UniversalFrames
import Canon.Lemmas.MainEquivalence.Kernels.Products
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairAction
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.EntryRestriction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HalfTwistedProducts

/-!
# Bundles with a point of an affine open part of the curve

Bundles with a root and a point of an affine open part `W` of the curve are bundles with a root over
the affine scheme `W`.  So a map of sheaves on bundles with a point of the curve vanishes over `W`
if it does on bundles over this scheme.

## Main result

* `SatakeTheory.MainEquivalence.exists_isPullback_overTuples`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite ClassicalLanglands LanglandsSpectral DerivedGeometry
  LanglandsSpectral.FrameTorsor LanglandsStatement LanglandsTheory SatakeTheory.Tori
  SatakeTheory.ModuleFibre
open DerivedGeometry.ClassicalPrestack (deRhamMap pointsMap)
open DerivedGeometry.Prestack hiding deRhamMap
open LanglandsTheory.CrystalPoint (openDeRham)

namespace SatakeTheory.MainEquivalence

/-- The product of a prestack with a map is a base change of the map. -/
theorem isPullback_prodSecondMap {k : Type u} [CommRing k] (R : ClassicalPrestack k)
    {S T : ClassicalPrestack k} (z : S.toBasedCategory ⥤ᵇ T.toBasedCategory) :
    IsPullback (pointsMap (prodSnd R S)) (pointsMap (prodSecondMap R z)) (pointsMap z)
      (pointsMap (prodSnd R T)) := by
  have s : IsPullback (pointsMap (prodSecondMap R z) ≫ pointsMap (prodFst R T))
      (pointsMap (prodSnd R S)) R.pointsProjection (pointsMap z ≫ T.pointsProjection) := by
    rw [ClassicalPrestack.pointsMap_pointsProjection]
    exact isPullback_pointsMap_prod R S
  exact (s.of_right rfl (isPullback_pointsMap_prod R T)).flip

/-- Its de Rham prestack, for maps of functors that are isomorphic to the map. -/
theorem isPullback_points_prodSecondMap {k : Type u} [CommRing k] (R : ClassicalPrestack k)
    {S S' T T' : CommAlgCat.{u} k ⥤ Type u} {z : S ⟶ T} {i : S' ⟶ T'} (w : S ≅ S') (e : T ≅ T')
    (h : w.hom ≫ i = z ≫ e.hom) :
    IsPullback (Hom.points (deRhamMap (prodSnd R (.ofFunctor S)) ≫ (functorDeRham k).map w.hom))
      (Hom.points (deRhamMap (prodSecondMap R (ClassicalPrestack.ofFunctorMap z))))
      (Hom.points ((functorDeRham k).map i))
      (Hom.points (deRhamMap (prodSnd R (.ofFunctor T)) ≫ (functorDeRham k).map e.hom)) := by
  have h₁ := ClassicalPrestack.isPullback_points_deRhamMap
    (isPullback_prodSecondMap R (ClassicalPrestack.ofFunctorMap z))
    ((deRhamMap_comp_eq _ _).trans (deRhamMap_comp_eq _ _).symm)
  have h₂ {F F' : CommAlgCat.{u} k ⥤ Type u} (f : F ≅ F') :
      IsIso (Hom.points ((functorDeRham k).map f.hom)) :=
    ((functorDeRham k ⋙ ObjectProperty.ι _ ⋙ Over.forget _).mapIso f).isIso_hom
  exact h₁.paste_horiz (@IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ (h₂ w) (h₂ e)
    ⟨congrArg (fun f => Hom.points ((functorDeRham k).map f)) h⟩)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Pairs with a point of an open part of a scheme. -/
theorem exists_isPullback_prodSecondMap (R : ClassicalPrestack k) {S : CommAlgCat.{u} k}
    (z : (algSpec (.of k)).obj (op S) ⟶ X) [IsOpenImmersion z.left] :
    ∃ a : (R.prod (affineBase S)).deRham ⟶
        (CrystalPoint.schemePrestack (openOver z.left.opensRange)).deRham,
      IsPullback (Hom.points a) (Hom.points (deRhamMap (prodSecondMap R
          (pointsOver (κ := ULift.{u} (Fin 1)) fun _ => z)))) (Hom.points (openDeRham _))
        (Hom.points (deRhamMap (prodSnd R (pointsStack X (ULift.{u} (Fin 1)))) ≫
          deRhamMap (tupleEntry X ⟨0⟩))) := by
  have hr : Set.range z.left = Set.range z.left.opensRange.ι :=
    (Scheme.Opens.range_ι z.left.opensRange).symm
  have hz := IsOpenImmersion.isoOfRangeEq_hom_fac z.left z.left.opensRange.ι hr
  let j : (algSpec (.of k)).obj (op S) ≅ openOver z.left.opensRange :=
    Over.isoMk (IsOpenImmersion.isoOfRangeEq z.left z.left.opensRange.ι hr)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.hom) hz).trans (Over.w z)))
  have hj : j.hom ≫ openι z.left.opensRange = z := Over.OverMorphism.ext hz
  let w : coyoneda.obj (op S) ≅ (Scheme.schemePoints (.of k)).obj (openOver z.left.opensRange) :=
    (schemePointsCorepresentable (k := .of k) S).toIso ≪≫ (Scheme.schemePoints (.of k)).mapIso j
  let e : (algSpec (.of k)).rightOp ⋙ markedPoints X (ULift.{u} (Fin 1)) ≅
      (Scheme.schemePoints (.of k)).obj X :=
    ⟨CrystalPoint.tuplePointHom X _, CrystalPoint.constantTupleHom X _,
      CrystalPoint.tuplePointHom_comp_constantTupleHom X _, rfl⟩
  refine ⟨_, isPullback_points_prodSecondMap R w e ?_⟩
  ext B f
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hj)

attribute [local instance] additiveColours

/-- **Sheaves on bundles with a root and a point of an affine open part `W`** of the curve are
sheaves on bundles over this affine scheme. -/
theorem exists_isPullback_overTuples [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    (L : StackLine (bunStack X (hopfGroup k H))) {S : CommAlgCat.{u} k}
    (z : (algSpec (.of k)).obj (op S) ⟶ X) [IsOpenImmersion z.left] {W : X.left.Opens}
    (hW : z.left.opensRange = W) :
    ∃ (Z : Prestack k) (a : Z ⟶ (CrystalPoint.schemePrestack (openOver W)).deRham)
      (i : Z ⟶ (rootedTuples L 1).deRham),
      IsPullback (Hom.points a) (Hom.points i) (Hom.points (openDeRham W))
        (Hom.points (actingTuple L (id : Fin (0 + 1) → Fin 1) ≫
          entryPoint X (⟨0⟩ : ULift.{u} (Fin 1)))) ∧
      ∀ {F G : sheafColours (rootedTuples L 1).deRham} {g : F ⟶ G},
        (colourPullback (deRhamMap (overTuples L fun _ : Fin 1 => z))).map g = 0 →
          (colourPullback i).map g = 0 := by
  subst hW
  let p := pointsOver (κ := ULift.{u} (Fin 1)) fun _ => z
  obtain ⟨a, h⟩ := exists_isPullback_prodSecondMap (squareRootGerbe L) z
  have e : actingTuple L (id : Fin (0 + 1) → Fin 1) ≫ entryPoint X (⟨0⟩ : ULift.{u} (Fin 1)) =
      deRhamMap (prodSnd (squareRootGerbe L) _) ≫ deRhamMap (tupleEntry X ⟨0⟩) := by
    rw [← stackTuples_entryPoint]
    exact (congrArg (· ≫ entryPoint X _) (actingTuple_eq_tuplePart L 0)).trans
      (Category.assoc _ _ _)
  refine ⟨_, a, deRhamMap (prodSecondMap _ p), e ▸ h, fun {F G g} hg => ?_⟩
  have : (colourPullback (deRhamMap (overPairs L S))).IsEquivalence :=
    isEquivalence_colourPullback (isPointEquivalence_overPairs L S).isPointwiseEquivalence
  have := additive_colourPullback (deRhamMap (overPairs L S))
  let i := eqToIso ((colourPullback_comp rfl).symm.trans (congrArg colourPullback
    (deRhamMap_comp_eq (overPairs L S) (prodSecondMap _ p))))
  refine (colourPullback (deRhamMap (overPairs L S))).map_injective
    ((cancel_mono (i.hom.app G)).1 ((i.hom.naturality g).trans ?_))
  rw [hg, Limits.comp_zero, Functor.map_zero, Limits.zero_comp]

end SatakeTheory.MainEquivalence

end
