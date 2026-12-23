import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveProjection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveWeights
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.Proofs.RanTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.SpreadTStructure

/-!
# The t-structure by strata for a reductive group

Let `B` be the classifying stack of a connected reductive group and `X` a smooth proper curve.  The
sheaves on the spread prestacks `B_{X^J}` that are connective on all strata are the connective parts
of t-structures, which restrict exactly to diagonals.  They define a t-structure on the sheaves over
the Ran space.

## Main results

* `SatakeTheory.CoarseFunctor.exists_tStructure_reductive`: tuples of points.
* `SatakeTheory.CoarseFunctor.exists_tStructure_reductive_ran`: the Ran space.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral Triangulated SatakeTheory.Tori
  MonoidalCategory LanglandsTheory.RanTuples

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {B : Prestack k} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k H ⟶ B.obj}
  (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H)
  (hL : IsPerfectArtinStack (localSystems X B))

include hη hH hL

/-- **The t-structure by strata for a reductive group.** -/
theorem exists_tStructure_reductive (J : Type u) [Finite J] [Nonempty J] :
    ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh (spreadPrestack X B J))),
      (∀ Z, t.le 0 Z ↔ strataConnective (spreadProj X B J) Z) ∧
      (∀ Z, t.ge 1 Z ↔ ∀ (K : Type u) [Finite K] (f : J → K), Function.Surjective f →
        IsOrthogonalToConnective ((sheafPullback (spreadDiagonal X B f)).obj Z)) ∧
      (t.ge 0).IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ)) ∧
      ∀ Z, (∀ d, t.ge d Z) → IsZero Z := by
  obtain ⟨L, x, l₀, h₀, hx, hw⟩ := exists_hasWeights_of_isReductive hH hη
  have : Algebra.Smooth k H := hH.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨-, w, -⟩ := LanglandsTheory.exists_trivialLocalSystem X η
  have := quasicategory_dgAlgebra k
  refine exists_tStructure_strata X hη.2.1 (splitsInvariants_classifyingStack hH hη) w h₀ hw
    (fun l => (hx l).1) (fun l => ?_) fun K _ _ => ?_
  · obtain ⟨-, y, hy, hy'⟩ := hx l
    exact ⟨x l, y, hy, hy', rfl⟩
  · obtain ⟨G, a, hG, -⟩ := exists_cocontinuous_pushforward_reductive (X := X) (J := K) hη hH hL
      (isCoCartesianFamily_moduleFamilyProj k)
    have := fun Y : Prestack k => (isStableCategory_qcoh Y).quasicategory
    exact ⟨_, ⟨a.homotopyCategoryAdjunction⟩, DiscreteDiagram.preservesCoproducts.{u, u + 1} G.hom
      (isCocomplete_qcoh _) fun S _ => (preservesSmallColimits_iff _).1 hG _ fun _ => ‹Small.{u} S›⟩

/-- **The t-structure on sheaves over the Ran space** for a reductive group is read on the powers of
the curve, by strata. -/
theorem exists_tStructure_reductive_ran :
    ∃ (t : ∀ n : ℕ, TStructure (StableHomotopy
        (isStableCategory_qcoh (spreadPrestack X B (Labels.{u} n)))))
      (T : TStructure (StableHomotopy (isStableCategory_qcoh (ranSpread X B)))),
      (∀ n, (∀ Z, (t n).le 0 Z ↔ strataConnective (spreadProj X B (Labels.{u} n)) Z) ∧
        (∀ Z, (t n).ge 1 Z ↔ ∀ (K : Type u) [Finite K] (f : Labels.{u} n → K),
          Function.Surjective f →
            IsOrthogonalToConnective ((sheafPullback (spreadDiagonal X B f)).obj Z)) ∧
        ((t n).ge 0).IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ)) ∧
        ∀ Z, (∀ d, (t n).ge d Z) → IsZero Z) ∧
      ∀ d M, (T.le d M ↔ ∀ n, (t n).le d ((StableHomotopy.map (isStableCategory_qcoh _)
          (isStableCategory_qcoh _)
            (underlyingPullback (spreadRange X B (Labels.{u} n)))).obj M)) ∧
        (T.ge d M ↔ ∀ n, (t n).ge d ((StableHomotopy.map (isStableCategory_qcoh _)
          (isStableCategory_qcoh _)
            (underlyingPullback (spreadRange X B (Labels.{u} n)))).obj M)) := by
  choose t h₁ h₂ h₃ h₄ using fun n : ℕ => exists_tStructure_reductive X hη hH hL (Labels.{u} n)
  obtain ⟨T, hT⟩ := exists_tStructure_ranSpread X B t fun φ hφ =>
    exact_spreadDiagonal (fun ⟨j⟩ => (hφ j).imp' ULift.up fun _ e => congrArg ULift.up e)
      (h₁ _) (h₁ _)
  exact ⟨t, T, fun n => ⟨h₁ n, h₂ n, h₃ n, h₄ n⟩, hT⟩

end SatakeTheory.CoarseFunctor

end
