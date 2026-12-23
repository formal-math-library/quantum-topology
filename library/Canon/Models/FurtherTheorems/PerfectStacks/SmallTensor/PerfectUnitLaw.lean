import Canon.Lemmas.InfinityCat.MonoidalProductOfSymmetric
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.TensorComm
import Canon.Lemmas.FurtherTheorems.PerfectStacks.Rigid
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.UnitLaw
import Canon.Models.FurtherTheorems.PerfectStacks.SmallTensor.Perfect

/-!
# The unit law for perfect complexes

Tensoring with an object that has a dual is a left adjoint, so the tensor product of perfect
complexes is exact in each variable.  Along a map `X ⟶ Y` of perfect stacks the perfect complexes on
`X` are therefore the tensor product of those on `X` and those on `Y` over those on `Y`.

## Main results

* `FurtherTheorems.PerfectStacks.isRightExact_tensor_of_isDualisable`
* `FurtherTheorems.PerfectStacks.exists_isSmallStableTensor_perf`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheorems.PerfectStacks

/-- If every object has a dual, then the tensor product is exact in each variable. -/
theorem isRightExact_tensor_of_isDualisable {C : SymmetricMonoidalInfinityCategory.{u}}
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T)
    (h : ∀ x, IsDualisable C.proj x) :
    (∀ y, SSet.IsRightExact (lift (𝟙 _) (SSet.const y) ≫ T)) ∧
      ∀ x, SSet.IsRightExact (lift (SSet.const x) (𝟙 _) ≫ T) := by
  have := C.underlyingQCat.property
  have key : ∀ x, SSet.IsRightExact (lift (SSet.const x) (𝟙 _) ≫ T) := fun x => by
    obtain ⟨y, hy⟩ := h x
    obtain ⟨hp⟩ := nonempty_exactPairing_of_isDualPair (isOperatorCategory_homotopyIndex C)
      (objColour x) (objColour y) hy
    let _ : ExactPairing (objColour y) (objColour x) := BraidedCategory.exactPairing_swap _ _
    obtain ⟨adj⟩ := exists_adjunction_of_exactPairing hT x y
    exact (isRightExact_iff_isColimitCocone _).2 fun K _ c z hc => adj.isColimitCocone_comp hc
  exact ⟨fun y => FoundationalLemmas.isRightExact_of_areNaturallyEquivalent
    (areNaturallyEquivalent_tensor_comm hT _ _).symm (key y), key⟩

/-- A functor of two variables that is exact in each of them stays so when both sides are moved
along an isomorphism. -/
theorem isRightExact_conj {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (U : X ⟶ Y) [IsIso U]
    {T : Y ⊗ Y ⟶ Y} (h : (∀ y, SSet.IsRightExact (lift (𝟙 _) (SSet.const y) ≫ T)) ∧
      ∀ x, SSet.IsRightExact (lift (SSet.const x) (𝟙 _) ≫ T)) :
    (∀ y, SSet.IsRightExact (lift (𝟙 _) (SSet.const y) ≫ (U ⊗ₘ U) ≫ T ≫ inv U)) ∧
      ∀ x, SSet.IsRightExact (lift (SSet.const x) (𝟙 _) ≫ (U ⊗ₘ U) ≫ T ≫ inv U) := by
  have hU := (isEquivalence_of_isIso U).isRightExact
  have hU' := (isEquivalence_of_isIso (inv U)).isRightExact
  refine ⟨fun y => ?_, fun x => ?_⟩
  · have e := isRightExact_comp (isRightExact_comp hU (h.1 (U.app _ y))) hU'
    rw [← Category.assoc U, comp_lift, Category.comp_id, comp_const] at e
    rwa [lift_map_assoc, Category.id_comp, const_comp, ← Category.assoc]
  · have e := isRightExact_comp (isRightExact_comp hU (h.2 (U.app _ x))) hU'
    rw [← Category.assoc U, comp_lift, Category.comp_id, comp_const] at e
    rwa [lift_map_assoc, Category.id_comp, const_comp, ← Category.assoc]

variable {k : Type u} [CommRing k]

/-- **The unit law for perfect complexes.**  Let `f : X ⟶ Y` be a map of perfect stacks.  Then the
perfect complexes on `X` are the tensor product of those on `X` and those on `Y` over those on
`Y`. -/
theorem exists_isSmallStableTensor_perf {X Y : Prestack k} (hX : IsPerfectQC X) (hY : IsPerfectQC Y)
    (f : X ⟶ Y) :
    ∃ P, IsSmallStableTensor.{u} (associativeMonoidal (perfProj Y))
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal (perfProj X)) (perfMonoidalPullback f))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (perfProj Y)) (𝟙 _))
      (T := deltaUnderlying 1 (associativeMonoidal (perfProj X))) P := by
  have := isSymmetricMonoidal_perfProj X
  have := isSymmetricMonoidal_perfProj Y
  have hsX := isSmallStable_perf hX
  have := hsX.1.quasicategory
  have := isIso_associativeUnderlying (perfProj X)
  have := (perfMonoidal X).underlyingQCat.property
  let U := associativeUnderlying (perfProj X)
  obtain ⟨T, hT⟩ := exists_tensorProduct (perfMonoidal X)
  have hC := isRightExact_tensor_of_isDualisable hT (isDualisable_perfProj X)
  have hμ := isRightExact_conj U hC
  exact exists_isSmallStableTensor_rightModuleOfFunctor
    (isDeltaMonoidal_associativeMonoidal (perfProj Y))
    (isDeltaMonoidal_associativeMonoidal (perfProj X)) (isMonoidalFunctor_perfMonoidalPullback f)
    (isSmallStable_perf hY) hsX (isRightExact_perfPullback hX hY f) hT.isMonoidalProduct hμ.1 hμ.2

end FurtherTheorems.PerfectStacks
