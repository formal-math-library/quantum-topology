import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Chart.Proofs.SplitCospanLocality

/-!
# Local systems are local along the squares of split sequences

Over a field of characteristic zero the tensor product of the square of a split sequence with an
algebra of finite type is, up to maps bijective on homology, the square of an extended sequence.
So maps out of the de Rham prestack of a scheme into a classifying stack are local along the
square, as the classifying stack is.

## Main results

* `LanglandsSpectral.isLocalAlong_cone_localSystems`
-/

universe u

open CategoryTheory Limits Opposite Simplicial AlgebraicGeometry InfinityCat CommDGAlgCat
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne _root_.LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {R R' : Type u} [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {φ : R →ₐ[k] R'} {M M₁ M₀ : Type u}
  [AddCommGroup M] [Module R M] [Module k M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  [IsScalarTower k R M]
  [AddCommGroup M₁] [Module R' M₁] [Module k M₁] [Module R'ᵐᵒᵖ M₁] [IsCentralScalar R' M₁]
  [IsScalarTower k R' M₁]
  [AddCommGroup M₀] [Module R' M₀] [Module k M₀] [Module R'ᵐᵒᵖ M₀] [IsCentralScalar R' M₀]
  [IsScalarTower k R' M₀]
  (Q : SplitSemilinearSequence φ M M₁ M₀) (m : ℕ)
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {Z : Prestack k}

/-- **Local systems are local along the square of a split sequence**, in every nonzero degree and
in degree zero when the last module is trivial. -/
theorem isLocalAlong_cone_localSystems (X : Over (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom] {η : classifyingPoints k H ⟶ Z.obj}
    (hη : IsClassifyingStack k H η) (hm : m ≠ 0 ∨ Subsingleton M₀) :
    SSet.IsLocalAlong (coneInclusion (Q.cone (m : ℤ)))
      (LanglandsStatement.localSystems X Z).obj := by
  have hT := isEquivalence_toAnimated k
  obtain ⟨S₀, e, α, hα⟩ := Q.exists_family_comparison m
  let c : Under S₀ := Under.mk (𝟙 S₀)
  have hQ : ∀ l, ∀ i < 0, ((coneFunctor (Q.cone (m : ℤ))).obj l).obj.deg i = ⊥ := fun l => by
    match l with
    | WithInitial.star => exact squareZeroShift_connective k _ _ (Int.natCast_nonneg m)
    | WithInitial.of WalkingCospan.left =>
      exact squareZeroShift_connective k _ _ (Int.natCast_nonneg m)
    | WithInitial.of WalkingCospan.one =>
      exact squareZeroShift_connective k _ _ (Int.natCast_nonneg m)
    | WithInitial.of WalkingCospan.right =>
      exact fun i hi => (Submodule.eq_bot_iff _).2 fun _ hx =>
        eq_zero_of_mem_degreeZeroDeg hi.ne hx
  refine (isLocalAlong_resolvedDiagram_iff α hQ (fun l => Q.family_connective e m l c) hα
    (LanglandsStatement.localSystems X Z).property).2 ?_
  refine LanglandsStatement.isLocalAlong_mappingFibration_schemeDeRham hT X
    ((Q.underExtend e c).cone (m : ℤ)) Z.property fun B => ?_
  let S' : StrictSemifree k := ⟨tensor ((resolutionAlgebras k).obj B) S₀.obj,
    isSemifree_tensor (isSemifree_semifreeResolution _) S₀.property⟩
  let g : S₀ ⟶ S' := ObjectProperty.homMk (tensorRight _ S₀.obj)
  let c' : Under S₀ := Under.mk g
  let f : c ⟶ c' := Under.homMk g (Category.id_comp g)
  have hg : IsFlatMap f.right.hom :=
    isFlatMap_tensorRight_of_fromGround S₀.obj (isFlatMap_fromGround_resolution B) S₀.property
  exact isLocalAlong_tensorConeInclusion_of_natTrans hT S₀.property
    ((Q.underExtend e c).cone (m : ℤ)) B
    (X := (Q.family e m).obj c) (Y := (Q.family e m).obj c') rfl ((Q.family e m).map f)
    ((Q.familyUnit e m).app c) ((Q.familyUnit e m).app c') ((Q.familyUnit e m).naturality f)
    (fun l => Q.family_connective e m l c) (fun l => Q.family_connective e m l c')
    (fun l => Q.isPushout_familyUnit e m l f) (fun l => Q.isFlatMap_family e m l f hg) Z.property
    ((Q.underExtend e c').isLocalAlong_cone_classifyingStack m hη
      (hm.imp id fun h => SplitSemilinearSequence.subsingleton_underCorner e h c'))

end SatakeTheory.RankOne.LanglandsSpectral

end
