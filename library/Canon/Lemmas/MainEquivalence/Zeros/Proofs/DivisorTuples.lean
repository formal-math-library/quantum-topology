import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.ClassicalBaseChange
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SliceCriterion
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AffineSpaceCrystalsPoints
import Canon.Lemmas.MainEquivalence.Zeros.DivisorMap
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleLabels

/-!
# Lines of divisors on the de Rham prestack of tuples

The line of the divisor of a tuple of points gives a map from the de Rham prestack of the tuples of
points of a curve to that of the lines on the curve.  It does not depend on the order of the points.

## Main definitions

* `MainEquivalence.schemeTuple`, `MainEquivalence.tupleMap`: the tuples of points that a scheme with
  maps to the curve parametrises.
* `MainEquivalence.divisorOfTuple`: the line of a divisor.

## Main results

* `MainEquivalence.tuplesDiagonal_divisorOfTuple`: permutations of the points.
* `MainEquivalence.isPullback_divisorOfTuple`: the tuples over the chart of a line.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack
  ClassicalLanglands LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.Tori
open DerivedGeometry.Prestack (dgPointsMap)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

namespace MainEquivalence

variable {k : Type u} [Field k]

section Tuples

variable {X T : Over (Spec (CommRingCat.of k))} {ι : Type u}

/-- The tuples of points of `X` at the points of a scheme with maps to `X`. -/
def schemeTupleMap (y : ι → (T ⟶ X)) : (Scheme.schemePoints (.of k)).obj T ⟶
    (algSpec (.of k)).rightOp ⋙ markedPoints X ι where
  app _ := ↾fun t i => t ≫ y i
  naturality _ _ _ := by
    ext t
    exact funext fun i => Category.assoc _ _ _

/-- The tuples of points of `X` that a scheme with maps to `X` parametrises. -/
def schemeTuple (y : ι → (T ⟶ X)) :
    (schemePointsPrestack T).toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory :=
  ofFunctorMap (schemeTupleMap y)

/-- The map to the tuples of points of `X` from a scheme with maps to `X`. -/
def tupleMap (y : ι → (T ⟶ X)) : (schemePointsPrestack T).deRham ⟶ tuplesDeRham X ι :=
  deRhamMap (schemeTuple y) ≫ stackTuples X ι

/-- Maps of schemes that permute the points. -/
theorem deRhamMap_tupleMap {a : T ⟶ T} {y : ι → (T ⟶ X)} {σ : ι → ι}
    (h : ∀ i, a ≫ y i = y (σ i)) :
    deRhamMap (ofFunctorMap ((Scheme.schemePoints _).map a)) ≫ tupleMap y =
      tupleMap y ≫ tuplesDiagonal X σ := by
  have h₀ : (Scheme.schemePoints (CommRingCat.of k)).map a ≫ schemeTupleMap y =
      schemeTupleMap y ≫ (algSpec (.of k)).rightOp.whiskerLeft (markedPointsDiagonal X σ) := by
    ext A t
    exact funext fun i => (Category.assoc _ _ _).trans (congrArg (t ≫ ·) (h i))
  have h₁ : (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map a)).comp (schemeTuple y) =
      (schemeTuple y).comp (pointsStackMap X σ) :=
    congrArg ofFunctorMap h₀
  rw [tupleMap, ← Category.assoc, ← deRhamMap_comp', h₁, deRhamMap_comp', Category.assoc,
    pointsStackMap_stackTuples, Category.assoc]

end Tuples

variable [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
  (ι : Type u) [Fintype ι]

/-- **The line of a divisor**, as a map from the tuples of points. -/
def divisorOfTuple : tuplesDeRham X ι ⟶ (bunStack X (lineUnits k)).deRham :=
  have := isIso_stackTuples X ι
  inv (stackTuples X ι) ≫ deRhamMap (divisorMap X ι)

variable {X ι} in
/-- The line of a divisor does not depend on the order of the points. -/
theorem tuplesDiagonal_divisorOfTuple (e : ι ≃ ι) :
    tuplesDiagonal X e ≫ divisorOfTuple X ι = divisorOfTuple X ι := by
  have := isIso_stackTuples X ι
  rw [← cancel_epi (stackTuples X ι), ← Category.assoc, ← pointsStackMap_stackTuples]
  simp only [divisorOfTuple, Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← deRhamMap_comp', pointsStackMap_comp_divisorMap]

/-- The tuples of points with a map from a line to the line of the divisor are a fibre product. -/
theorem isPullback_divisorOfTuple (ℓ : (bunStack X (lineUnits k)).obj) :
    IsPullback (dgPointsMap (deRhamMap (sliceMap (divisorMap X ι) ℓ)))
      (dgPointsMap (deRhamMap (elementsProj (pointsStack X ι) _) ≫ stackTuples X ι))
      (dgPointsMap (deRhamMap (elementsProj (bunStack X (lineUnits k)) (coyoneda.obj (op ℓ)))))
      (dgPointsMap (divisorOfTuple X ι)) := by
  have := isIso_stackTuples X ι
  have w₀ := (deRhamMap_sliceMap_comp (divisorMap X ι) ℓ).symm
  have h := (Prestack.isPullback_dgPointsMap_of_points (isPullback_points_deRhamMap
    (isPullback_pointsMap_sliceMap (divisorMap X ι) ℓ).flip w₀).flip w₀.symm)
  have hi : dgPointsMap (stackTuples X ι) ≫ dgPointsMap (inv (stackTuples X ι)) = 𝟙 _ := by
    rw [← Prestack.dgPointsMap_comp, IsIso.hom_inv_id, Prestack.dgPointsMap_id]
  have hi' : dgPointsMap (inv (stackTuples X ι)) ≫ dgPointsMap (stackTuples X ι) = 𝟙 _ := by
    rw [← Prestack.dgPointsMap_comp, IsIso.inv_hom_id, Prestack.dgPointsMap_id]
  refine h.of_iso (Iso.refl _) (Iso.refl _) ⟨_, _, hi, hi'⟩ (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp [Prestack.dgPointsMap_comp]
  · simp
  · simp [divisorOfTuple, Prestack.dgPointsMap_comp, reassoc_of% hi]

end MainEquivalence
