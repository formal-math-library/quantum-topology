import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.ActionEdges
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples
import Canon.Lemmas.SatakeTheory.Existence.Pairs.ExternalProduct

/-!
# Products of monoidal functors by the action on the middle spaces

The sheaves on the tuples with a bundle for each class of labels act on those on the middle spaces
of kernels.  So a monoidal functor to the first over one label and one to the second have a product
to the second.

## Main definitions and results

* `SatakeTheory.actionFunctor`: the product.
* `SatakeTheory.isExchangedBy_actionFunctor`: its convolutions in both orders.
-/

universe u v₁ u₁ v₂ u₂

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (W : Prestack k) (τ : PointwiseTensor (moduleFamilyProj k))

/-- The sheaves on the tuples with a bundle for each class of labels. -/
instance quasicategory_spaceSheaves : Quasicategory (spaceSheaves (spectralSpace X W)) :=
  have : InnerFibration (spaceSheaves.proj (spectralSpace X W)) :=
    (isCoCartesianFibration_spectralSheaves X W).1
  quasicategory_of_innerFibration (spaceSheaves.proj (spectralSpace X W))

section

include hH

theorem quasicategory_middleSheaves : Quasicategory (middleSheaves k H (spectralSpace X W)) :=
  have : InnerFibration (middleSheaves.proj k H (spectralSpace X W)) :=
    (isCoCartesianFibration_middleSheaves (X := X) hH W).1
  quasicategory_of_innerFibration (middleSheaves.proj k H (spectralSpace X W))

/-- The pairs of a sheaf on the tuples and one on the middle spaces. -/
theorem isCoCartesianFibration_actionPairs : IsCoCartesianFibration
    (pullback.snd (spaceSheaves.proj (spectralSpace X W))
      (middleSheaves.proj k H (spectralSpace X W)) ≫ middleSheaves.proj k H (spectralSpace X W)) :=
  pullback.condition (f := spaceSheaves.proj (spectralSpace X W))
    (g := middleSheaves.proj k H (spectralSpace X W)) ▸
      (isCoCartesianFibration_spectralSheaves X W).comp_of_isPullback
        (isCoCartesianFibration_middleSheaves hH W) (IsPullback.of_hasPullback _ _)

theorem quasicategory_actionPairs : Quasicategory (pullback
    (spaceSheaves.proj (spectralSpace X W)) (middleSheaves.proj k H (spectralSpace X W))) :=
  have := (isCoCartesianFibration_actionPairs (X := X) hH W).1
  quasicategory_of_innerFibration (pullback.snd (spaceSheaves.proj (spectralSpace X W))
    (middleSheaves.proj k H (spectralSpace X W)) ≫ middleSheaves.proj k H (spectralSpace X W))

end

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D]
  (F : OneLabelFunctor C (indexFunctor (spaceSheaves.proj (spectralSpace X W))))
  (G : OneLabelFunctor D (indexFunctor (middleSheaves.proj k H (spectralSpace X W))))

/-- **The product by the action** of two monoidal functors to the sheaves over one label. -/
def actionFunctor :
    OneLabelFunctor (C × D) (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) :=
  have := quasicategory_middleSheaves (X := X) hH W
  have := quasicategory_actionPairs (X := X) hH W
  .external (spaceAction_proj _ H τ) (isCoCartesianFibration_actionPairs hH W)
    (fun _ => isCoCartesianEdge_spaceAction hH W τ) (hasTuples_spectralSheaves X W)
    (hasTuples_middleSheaves hH W) (hasTuples_middleSheaves hH W) F G

variable {F G}

/-- **The convolutions of products in both orders** are compared by pairs of maps. -/
theorem isExchangedBy_actionFunctor {U V : C × D} {c : U ⊗ V ⟶ V ⊗ U} (h₁ : F.IsExchangedBy c.1)
    (h₂ : G.IsExchangedBy c.2) : (actionFunctor hH W τ F G).IsExchangedBy c :=
  have := quasicategory_middleSheaves (X := X) hH W
  have := quasicategory_actionPairs (X := X) hH W
  .external (spaceAction_proj _ H τ) (isCoCartesianFibration_actionPairs hH W)
    (fun _ => isCoCartesianEdge_spaceAction hH W τ) (hasTuples_spectralSheaves X W)
    (hasTuples_middleSheaves hH W) (hasTuples_middleSheaves hH W) h₁ h₂

end SatakeTheory
