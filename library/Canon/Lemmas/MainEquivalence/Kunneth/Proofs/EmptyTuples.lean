import Canon.Lemmas.FurtherTheory.RestrictionOnPointCurve
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.SchemeCover
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Proofs.PointPerfect

/-!
# Tuples of no points

The tuples of no points are the point.  So the tuples of finitely many points of a smooth proper
scheme have perfect covers, also if there are none.

## Main results

* `SatakeTheory.MainEquivalence.isIso_toPoint_tuplesDeRham`: the tuples of no points.
* `SatakeTheory.MainEquivalence.exists_isPerfectCover_of_finite`: perfect covers.
-/

noncomputable section

universe u

open CategoryTheory Limits SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  AlgebraicGeometry LanglandsStatement SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- **The tuples of no points** are the point. -/
theorem isIso_toPoint_tuplesDeRham (ι : Type u) [IsEmpty ι] :
    IsIso (toPoint (tuplesDeRham X ι)) :=
  have (A : CommAlgCat.{u} k) : Unique ((tupleFunctor X ι).obj A) :=
    (Equiv.ulift (α := ι → ((specOver.obj A).unop ⟶ X))).unique
  isIso_of_isIso_points (FurtherTheory.isIso_nerveElements_hom _ _)

/-- **The tuples of finitely many points have perfect covers.** -/
theorem exists_isPerfectCover_of_finite [CharZero k] [Smooth X.hom] [IsProper X.hom] (ι : Type u)
    [Finite ι] : ∃ (Y : Prestack k) (q : Y ⟶ tuplesDeRham X ι), IsPerfectCover q := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · have := isIso_toPoint_tuplesDeRham X ι
    have := (isCoCartesianFamily_moduleFamilyProj k).1.1
    have := quasicategory_moduleFamily k
    have h := isPointwiseEquivalence_id (point k)
    have : (sheafPullback (𝟙 (point k))).IsEquivalence := h.isEquivalence_qcohHo_map
    have : IsIso (𝟙 (point k) : point k ⟶ point k).hom.left :=
      inferInstanceAs (IsIso (𝟙 (point k).points))
    exact ⟨_, _, IsPerfectCover.comp_isIso
      ⟨SatakeTheory.RankOne.DerivedGeometry.Prestack.isPerfectArtinStack_pointPrestack k,
        LanglandsTheory.Hecke.isUniversallyLeftAdjointable_of_isPointwiseEquivalence h,
        MorphismProperty.rlp_of_isIso _ _, inferInstance⟩ (inv (toPoint (tuplesDeRham X ι)))⟩
  · exact exists_isPerfectCover_tuplesDeRham X ι

end SatakeTheory.MainEquivalence

end
