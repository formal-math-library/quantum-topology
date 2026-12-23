import Canon.Lemmas.MainEquivalence.Crystals.GluedSchemes
import Canon.Lemmas.MainEquivalence.Crystals.ShiftSquares
import Canon.Lemmas.MainEquivalence.ProjectiveLine.ChartPresentation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Crystals glue with their translates

Inverse images of sheaves commute with shifts in one way. The crystals on a scheme covered by two
open subschemes glue from the crystals on these, and the agreement on the intersection is compatible
with this.

## Main definition

* `SatakeTheory.CoarseFunctor.commShiftHoPull`: inverse images commute with shifts.

## Main result

* `SatakeTheory.CoarseFunctor.exists_commutesWithShift`: crystals on covered schemes.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry
open DerivedGeometry.Prestack (isStableCategory_qcoh preservesSmallColimits_underlyingPullback_field
  underlyingPullback)

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} (f : X ⟶ Y)

/-- Inverse images of sheaves commute with shifts. -/
@[implicit_reducible] def commShiftHoPull : (hoPull f).CommShift ℤ :=
  StableHomotopy.commShift.{u, u + 1} _ _ (preservesSmallColimits_underlyingPullback_field f)

attribute [local instance] commShiftHoPull

/-- With this commutation they are exact. -/
theorem isTriangulated_hoPull : (hoPull f).IsTriangulated :=
  StableHomotopy.isTriangulated_commShift.{u, u + 1}
    (preservesSmallColimits_underlyingPullback_field f)

/-- **Crystals on a scheme covered by two open subschemes glue**, compatibly with shifts. -/
theorem exists_commutesWithShift {W U₀ U₁ U₀₁ : Over (Spec (CommRingCat.of k))} {i : U₀ ⟶ W}
    {j : U₁ ⟶ W} {a : U₀₁ ⟶ U₀} {b : U₀₁ ⟶ U₁} [IsOpenImmersion i.left] [IsOpenImmersion j.left]
    (sq : IsPullback a b i j) (hcov : ∀ x, x ∈ Set.range i.left ∨ x ∈ Set.range j.left) :
    ∃ P : Triangulated.GluedPair (hoPull (schemeDeRhamMap i)) (hoPull (schemeDeRhamMap j))
      (hoPull (schemeDeRhamMap a)) (hoPull (schemeDeRhamMap b)), P.CommutesWithShift := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  obtain ⟨P, hP⟩ := exists_gluedPair_scheme (isEquivalence_toAnimated k) sq hcov
  refine ⟨P, fun M => ?_⟩
  have w : underlyingPullback (schemeDeRhamMap i) ≫ underlyingPullback (schemeDeRhamMap a) =
      underlyingPullback (schemeDeRhamMap j) ≫ underlyingPullback (schemeDeRhamMap b) := by
    rw [← Prestack.underlyingPullback_comp, ← Prestack.underlyingPullback_comp,
      schemeDeRhamMap_square sq.w]
  have key := StableHomotopy.commShift_square.{u, u + 1} (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) (hD' := isStableCategory_qcoh _) (hE := isStableCategory_qcoh _)
    (preservesSmallColimits_underlyingPullback_field (schemeDeRhamMap i))
    (preservesSmallColimits_underlyingPullback_field (schemeDeRhamMap j))
    (preservesSmallColimits_underlyingPullback_field (schemeDeRhamMap a))
    (preservesSmallColimits_underlyingPullback_field (schemeDeRhamMap b)) w
    (Prestack.sheafPullback_square (schemeDeRhamMap_square sq.w)) M
  exact (congrArg (fun t : _ ≅ _ => _ ≫ _ ≫ (shiftFunctor (StableHomotopy
    (isStableCategory_qcoh (LanglandsStatement.schemeDeRham U₀₁))) (1 : ℤ)).map t.hom)
      (hP M)).trans (key.trans (congrArg (fun t : _ ≅ _ => t.hom ≫ _) (hP _)).symm)

end SatakeTheory.CoarseFunctor

end
