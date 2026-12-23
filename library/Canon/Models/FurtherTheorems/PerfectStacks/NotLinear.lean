import Canon.Lemmas.FurtherTheory.LinearFunctors.VaryingTensors
import Canon.Lemmas.FurtherTheory.RelativeTensor.ZeroFactor
import Canon.Lemmas.FurtherTheorems.PerfectStacks.PerfectPullback
import Canon.Models.FurtherTheorems.PerfectStacks.PerfectModule
import Canon.Models.FurtherTheorems.PerfectStacks.SmallTensor.PerfectPoint
import Canon.Models.FurtherTheorems.PerfectStacks.SmallTensor.PerfectUnitLaw

/-!
# An exact functor over the perfect complexes that is not linear

The perfect complexes on `Spec k`, for a nonzero ring `k`, have an endomorphism that keeps the
acting complexes, is exact on the complexes without acting ones and is not linear.

## Main results

* `FurtherTheorems.PerfectStacks.exists_exact_over_base_not_linear`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet Opposite InfinityCat
open DerivedGeometry.Prestack

namespace FurtherTheorems.PerfectStacks

/-- If a unit is initial, then so is every object whose tensor products are right exact. -/
theorem isHomInitial_of_isMonoidalUnit {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      (deltaUnderlying 1 p : SSet.{u})} (hT : IsMonoidalProduct p T)
    {x t : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌}
    (ht : SSet.IsRightExact (lift (𝟙 _) (SSet.const t) ≫ T)) (hx : IsMonoidalUnit p x)
    (h : IsHomInitial (deltaUnderlying 1 p : SSet.{u}) x) :
    IsHomInitial (deltaUnderlying 1 p : SSet.{u}) t := by
  have := hT.1.isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u}
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := quasicategory_fibre p _
  obtain ⟨e, he⟩ :=
    (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_unit_left hT hx).symm.exists_edge t
  have e₁ : (lift (𝟙 _) (SSet.const t) ≫ T).app (op ⦋0⦌) x =
      (lift (SSet.const x) (𝟙 _) ≫ T).app (op ⦋0⦌) t := congrArg (T.app (op ⦋0⦌))
    (Prod.ext (InfinityCat.const_app_vertex x t).symm (InfinityCat.const_app_vertex t x))
  exact FurtherTheory.isHomInitial_of_isInvertibleEdge he (e₁ ▸
    isStronglyInitial_app_of_isRightExact ht (isStronglyInitial_of_isHomInitial h)).isHomInitial

/-- **Linearity is a condition.**  Over a nonzero ring `k` the perfect complexes on `Spec k`, as a
module over themselves, have an endomorphism that keeps the acting complexes and is right exact on
the complexes without acting ones, but is not linear. -/
theorem exists_exact_over_base_not_linear (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ (F : perfModule (𝟙 (point k)) ⟶ perfModule (𝟙 (point k)))
      (h : F ≫ perfActing (𝟙 (point k)) = perfActing (𝟙 (point k))),
      SSet.IsRightExact (fibreMap F
        (p := perfActing (𝟙 (point k)) ≫ associativeMonoidal (perfProj (point k)))
        (q := perfActing (𝟙 (point k)) ≫ associativeMonoidal (perfProj (point k)))
        (by rw [← Category.assoc, h]) (NDelta.pt fun _ => ⦋0⦌)) ∧
      ¬ IsLinearFunctor (associativeMonoidal (perfProj (point k))) (perfActing (𝟙 (point k)))
        (perfActing (𝟙 (point k))) F := by
  have hs := isSmallStable_perf (DerivedGeometry.FurtherTheory.isPerfectQC_point k)
  have key := FurtherTheory.UnitValue.exists_not_isLinearFunctor (isDeltaMonoidal_perf (point k))
    hs.1 fun x hx h => by
      obtain ⟨t, ht⟩ := exists_not_isHomInitial_perf_point k
      have := isSymmetricMonoidal_perfProj (point k)
      have := hs.1.quasicategory
      have := isIso_associativeUnderlying (perfProj (point k))
      have := (perfMonoidal (point k)).underlyingQCat.property
      obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (perfMonoidal (point k))
      exact ht (isHomInitial_of_isMonoidalUnit hT.isMonoidalProduct
        ((isRightExact_conj (associativeUnderlying (perfProj (point k)))
          (isRightExact_tensor_of_isDualisable hT (isDualisable_perfProj (point k)))).1 t) hx h.1)
  rw [← perfMonoidalPullback_id] at key
  exact key

end FurtherTheorems.PerfectStacks
