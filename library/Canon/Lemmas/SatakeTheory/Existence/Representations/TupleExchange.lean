import Canon.Comodule.Forgetful
import Canon.Lemmas.SatakeTheory.Existence.OrderReversal
import Canon.Lemmas.SatakeTheory.Existence.Representations.TupleAlgebra

/-!
# The monoidal functor of tuples of representations is commutative

Let the target have an involution that turns the orders of operations round, and let it act on the
images of tuples of representations by the operations alone.  Then the monoidal functor of tuples
of representations is commutative.

## Main results

* `SatakeTheory.StepTuple.exists_swap`: the exchange of a pair.
* `SatakeTheory.StepTuple.isExchanged_oneLabelFunctor`
-/

universe v w u

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad MonoidalCategory
  DerivedGeometry DerivedGeometry.ComoduleTuple
open scoped TensorProduct
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.StepTuple

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- The map over the operation with its orders turned round. -/
@[simps]
def reverse {X Y : StepTuple k H} (f : X ⟶ Y) : X ⟶ Y where
  operation := reverseHom f.operation
  map := f.map
  index_eq := f.index_eq

/-- Convolution of two steps in the other order. -/
theorem reverseHom_convolveSteps :
    reverseHom (convolveSteps.{w} 1) = swapSteps ≫ convolveSteps 1 := by
  rw [← joinSteps_swap_mergeLabels, ← OrderReversal.reverseHom_joinSteps]
  refine (congrArg reverseHom joinSteps_mergeLabels.symm).trans ?_
  refine (reverseOrders.map_comp _ _).trans (congrArg (_ ≫ ·) ?_)
  exact reverseOrders_map_eq _ fun _ _ _ _ h => h

/-- The members of exchanged steps. -/
theorem swapSteps_singleStep (i : Fin 2) :
    swapSteps.{w} ≫ singleStep i = singleStep (Equiv.swap 0 1 i) := by
  have key : ∀ i : Fin 2, singleStep.{w} i = positionMap (steps 2) i := fun i =>
    selectSteps_eq_positionMap _
  rw [key, key]
  exact swapSteps_positionMap i

/-- The exchange of a pair of representations. -/
theorem exists_swap (V W : FDComod.{u, u} k H) :
    ∃ s : ofReps ![V, W] ⟶ ofReps ![W, V], s ≫ first W V = second V W ∧
      s ≫ second W V = first V W ∧ reverse (mul V W) ≫ mapRep (β_ V W).hom = s ≫ mul W V := by
  have e₀ : (second V W).operation = swapSteps ≫ singleStep 0 := (swapSteps_singleStep 0).symm
  have e₁ : (first V W).operation = swapSteps ≫ singleStep 1 := (swapSteps_singleStep 1).symm
  obtain ⟨s, ho, h₁, h₂⟩ := exists_toPair _ _ _ e₀ e₁
  refine ⟨s, h₁, h₂, hom_ext_value ?_ fun v => ?_⟩
  · exact ((Category.comp_id _).trans reverseHom_convolveSteps).trans
      (congrArg (· ≫ convolveSteps 1) ho).symm
  · rw [value_comp_mapRep, value_comp_mul, h₁, h₂]
    rfl

variable {𝒳 : Type w} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  (hP : HasTuples P) (Φ : StepTuple k H ⥤ 𝒳)
  (hΦ : ∀ {X Y : StepTuple k H} (f : X ⟶ Y), P.IsHomLift f.operation (Φ.map f))
  (hΦc : ∀ {X Y : StepTuple k H} (f : X ⟶ Y), (toFinPtd k H).IsStronglyCocartesian
    ((toFinPtd k H).map f.map) f.map → P.IsStronglyCocartesian f.operation (Φ.map f))

/-- **The monoidal functor of tuples of representations is commutative.** -/
theorem isExchanged_oneLabelFunctor (τ : OrderReversal P)
    (hτ : ∀ {X Y : StepTuple k H} (f : X ⟶ Y), τ.map (Φ.map f) = Φ.map (reverse f)) :
    (oneLabelFunctor hP.hasStepTuples Φ hΦ hΦc).IsExchanged := by
  refine τ.isExchanged hP.hasImages _ fun V W s h₁ h₂ => ?_
  obtain ⟨s', h₁', h₂', h⟩ := exists_swap V W
  have key : ∀ i : Fin 2, singleStep.{u + 1} i = positionMap (steps 2) i := fun i =>
    selectSteps_eq_positionMap _
  obtain rfl : s = Φ.map s' := hP.hom_ext_pair (Y := steps 2) (b₀ := (0 : Fin 2))
    (b₁ := (1 : Fin 2)) (by decide) (by decide) (key 0 ▸ hΦc _ (isStronglyCocartesian_member _ 0))
    (key 1 ▸ hΦc _ (isStronglyCocartesian_member _ 1))
    (h₁.trans ((congrArg Φ.map h₁').symm.trans (Φ.map_comp _ _)))
    (h₂.trans ((congrArg Φ.map h₂').symm.trans (Φ.map_comp _ _)))
  refine (congrArg (· ≫ Φ.map (mapRep (β_ V W).hom)) (hτ (mul V W))).trans ?_
  exact (Φ.map_comp _ _).symm.trans ((congrArg Φ.map h).trans (Φ.map_comp _ _))

end SatakeTheory.StepTuple
