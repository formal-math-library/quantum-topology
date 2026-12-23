import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.PointColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.ZeroOverTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedSections

/-!
# Sections over frames, for tuples of points

Let `x` be a point of a proper curve.  A sheaf on framed bundles gives one on `W_Ran`: its sections
over the extensions of a bundle to `x` with a frame.  On the prestack of tuples of points this sheaf
consists of the sections over frames at `x` of the bundles near the entries of the tuple.

## Main results

* `SatakeTheory.CoarseFunctor.FramedFamily.isPullback_forgetTuples`: forgetting the frame and the
  point, for tuples of points and for all finite subsets.
* `SatakeTheory.CoarseFunctor.FramedFamily.exists_tupleSections`: the sections over frames.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsStatement

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Couniversal arrows between equal objects. -/
theorem exists_couniversal_of_eq {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {M : C}
    {P Q Q' : D} (hQ : Q = Q') {hP : F.obj M = P} {θ : P ⟶ Q}
    (hθ : ∀ Z, Function.Bijective fun φ : Z ⟶ M => F.map φ ≫ eqToHom hP ≫ θ) :
    ∃ ε : F.obj M ⟶ Q', (∀ Z, Function.Bijective fun φ : Z ⟶ M => F.map φ ≫ ε) ∧
      Arrow.mk ε = Arrow.mk θ := by
  subst hQ
  exact ⟨eqToHom hP ≫ θ, hθ, Arrow.arrow_mk_eqToHom_comp θ hP⟩

namespace FramedFamily

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : (algebraPoints X).sections) {W E : Prestack k} (e : E ⟶ W)
  (he : SSet.leftFibrations (Hom.points e)) (J : Type u) [Finite J] [Nonempty J]

/-- The map of the prestack of tuples to that of all finite subsets. -/
theorem map_toSubsets_allSpreadIso (W : Prestack k) :
    (spreads X W).map (toSubsets (.tuples X J)) ≫ (allSpreadIso X W).hom =
      (tuplesSpreadIso X W J).hom ≫ spreadRange X W J :=
  (spreads_map_toRan W _ (SubsetFamily.toKind_subset _)).trans
    ((Iso.inv_comp_eq _).1 (tuplesSpreadIso_inv_toRan X W J))

/-- Forgetting the frame and the point, for tuples and for all finite subsets. -/
theorem map_withPointMap_forgetTuples :
    (framedSpreads x e he).map (withPointMap x (toSubsets (.tuples X J))) ≫
      forgetPoint x e he (.ofKind ⊤) ≫ (allSpreadIso X W).hom =
        forgetTuples J e he ≫ spreadRange X W J :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (map_withPointMap_forgetPoint x e he (toSubsets (.tuples X J)))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (map_toSubsets_allSpreadIso J W)).trans
        (Category.assoc _ _ _).symm)))

/-- **Forgetting the frame and the point changes base** from all finite subsets to tuples. -/
theorem isPullback_forgetTuples :
    IsPullback (Hom.points ((framedSpreads x e he).map (withPointMap x (toSubsets (.tuples X J)))))
      (Hom.points (forgetTuples J e he))
      (Hom.points (forgetPoint x e he (.ofKind ⊤) ≫ (allSpreadIso X W).hom))
      (Hom.points (spreadRange X W J)) := by
  have : IsIso (Hom.points (allSpreadIso X W).hom) := isIso_points_toRan X W
  have : IsIso (Hom.points (tuplesSpreadIso X W J).hom) :=
    ⟨Hom.points (tuplesSpreadIso X W J).inv,
      congrArg Hom.points (tuplesSpreadIso X W J).hom_inv_id,
      congrArg Hom.points (tuplesSpreadIso X W J).inv_hom_id⟩
  exact (isPullback_forgetPoint x e he (toSubsets (.tuples X J))
    (SubsetFamily.toKind_subset _)).paste_vert
      (IsPullback.of_vert_isIso ⟨congrArg Hom.points (map_toSubsets_allSpreadIso J W)⟩)

variable [CharZero k] [IsProper X.hom] {M : qcohHo.obj (op (ranSpread X W))}
  {N : qcohHo.obj (op ((framedSpreads x e he).obj (all x)))}
  {ε : (sheafPullback (forgetPoint x e he (.ofKind ⊤) ≫ (allSpreadIso X W).hom)).obj M ⟶
    (sheafPullback ((framedSpreads x e he).map (toAll _))).obj N}

/-- **Sections over frames restrict to tuples.** -/
theorem exists_tupleSections (hε : ∀ Z, Function.Bijective fun φ : Z ⟶ M =>
      (sheafPullback (forgetPoint x e he (.ofKind ⊤) ≫ (allSpreadIso X W).hom)).map φ ≫ ε) :
    ∃ ε' : (sheafPullback (forgetTuples J e he)).obj ((sheafPullback (spreadRange X W J)).obj M) ⟶
        (sheafPullback ((framedSpreads x e he).map (toAll (withPoint x (.tuples X J))))).obj N,
      (∀ Z, Function.Bijective fun φ : Z ⟶ (sheafPullback (spreadRange X W J)).obj M =>
        (sheafPullback (forgetTuples J e he)).map φ ≫ ε') ∧
      Arrow.mk ε' = Arrow.mk ((sheafPullback ((framedSpreads x e he).map
        (withPointMap x (toSubsets (.tuples X J))))).map ε) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hJ : IsUniversallyLeftAdjointable (spreadRange X W J) :=
    (SubsetFamily.isAdjointable_tuples X J).of_isPullback
      ((isDiscreteLeftFibration_functorDeRham _).leftFibrations_of_comp
        (Hom.points_proj _) ((functorDeRham k).obj _).property)
      (isPullback_spreadRange_tuples X W J).flip
  have w : (framedSpreads x e he).map (withPointMap x (toSubsets (.tuples X J))) ≫
      (framedSpreads x e he).map (toAll (withPoint x (.ofKind ⊤))) =
        (framedSpreads x e he).map (toAll (withPoint x (.tuples X J))) :=
    ((framedSpreads x e he).map_comp _ _).symm
  exact exists_couniversal_of_eq
    (Functor.congr_obj ((sheafPullback_comp _ _).symm.trans (congrArg sheafPullback w)) N)
    (bijective_push_of_adjointable hJ (leftFibrations_spreadRange X W J)
      (isPullback_forgetTuples x e he J) (map_withPointMap_forgetTuples x e he J) hε)

end FramedFamily

end SatakeTheory.CoarseFunctor

end
