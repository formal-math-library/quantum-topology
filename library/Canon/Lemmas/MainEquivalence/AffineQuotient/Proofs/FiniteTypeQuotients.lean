import Canon.Lemmas.MainEquivalence.AffineMaps.Proofs.Coverings
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.Existence

/-!
# Quotients of affine schemes of finite type

The quotient stack of an affine scheme of finite type by an affine algebraic group is of finite type
over the classifying stack: this is so over the trivial torsor, and torsors are trivial étale
locally.

## Main results

* `DerivedGeometry.finiteType_piZeroMap`: maps to an algebra of finite type.
* `MainEquivalence.IsAffineQuotient.isAffineMorphismWith_finiteType`: the quotient stacks.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open InfinityCat.LeftLocalization InfinityCat.mappingFibration SatakeTheory.DerivedFoundations

namespace DerivedGeometry

/-- A map to the discrete algebra of an algebra of finite type is of finite type on `π₀`. -/
theorem finiteType_piZeroMap {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] {a b : (animatedAlgebras k) _⦋0⦌} (e : Edge a b)
    (hb : b = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k R))) :
    (animatedAlgebras.piZeroMap e.edge).FiniteType := by
  obtain rfl := hb.trans (DiscreteValues.discreteSimplex_mk₀ R)
  obtain ⟨i⟩ := DiscreteValues.nonempty_piZero_ofAlgebra (k := k) R
  have h := (DiscreteValues.app_endpoints (animatedAlgebras.piZero k) e).2
  let c := animatedAlgebras.piZeroChain (e.edge : (animatedAlgebras k).obj (op ⦋1⦌))
  have : Algebra.FiniteType k (c.obj (1 : Fin 2)) :=
    .equiv ‹Algebra.FiniteType k R› (CommAlgCat.algEquivOfIso (i.symm ≪≫ eqToIso h))
  rw [← RingHom.finiteType_algebraMap] at this
  exact RingHom.FiniteType.of_comp_finiteType (f := algebraMap k _)
    ((c.map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.comp_algebraMap.symm ▸ this)

end DerivedGeometry

namespace MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H R : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing R] [Algebra k R] [Algebra.FiniteType k R] {BG Z : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {c : AffineCoaction k H R}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}

/-- **The quotient stack of an affine scheme of finite type** is of finite type over the classifying
stack. -/
theorem IsAffineQuotient.isAffineMorphismWith_finiteType (hη : IsClassifyingStack k H η)
    (h : IsAffineQuotient η c ζ f) :
    IsAffineMorphismWith BG.proj {e | (animatedAlgebras.piZeroMap e).FiniteType}
      (Prestack.Hom.points f) := by
  have := quasicategory_of_leftFibrations hη.1
  let v := torsorVertex H η
  have hv : leftFibrations (sliceEnd v) := leftFibrations_sliceEnd v
  have := quasicategory_of_leftFibrations hv
  have hf : leftFibrations f.hom.left := h.leftFibrations_points
  obtain ⟨w, hw, hwR⟩ := h.exists_isStronglyInitial_over hη
  -- over the trivial torsor
  let i := (pullbackSymmetry f.hom.left (sliceEnd v)).hom
  have hi : i ≫ pullback.fst (sliceEnd v) f.hom.left = pullback.snd f.hom.left (sliceEnd v) :=
    pullbackSymmetry_hom_comp_fst _ _
  obtain ⟨α⟩ := (isStronglyInitial_identityArrow v).nonempty_edge
    ((pullback.fst (sliceEnd v) f.hom.left).app _ (i.app _ w))
  have key : IsAffineMorphismWith (sliceEnd v ≫ BG.proj)
      {e | (animatedAlgebras.piZeroMap e).FiniteType} (pullback.fst (sliceEnd v) f.hom.left) := by
    refine isAffineMorphismWith_piZeroMap_of_isStronglyInitial (P := fun f => f.FiniteType)
      RingHom.finiteType_respectsIso RingHom.finiteType_stableUnderComposition
      (fun _ => .id _) (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hv hη.1)
      (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ hf)
      ((h.isAffineMorphism hη).of_isPullback (IsPullback.of_hasPullback _ _).flip hv)
      RingHom.finiteType_isStableUnderBaseChange (isStronglyInitial_identityArrow v)
      ((isStronglyInitial_app_iff_of_isIso i w).2 hw) α
      (finiteType_piZeroMap (R := R) (α.map (sliceEnd v ≫ BG.proj)) ?_)
    rw [← hwR, ← Prestack.Hom.points_proj f, pullback.condition_assoc]
    exact congrArg ((sliceEnd v ≫ BG.proj).app _) (congrArg (fun g => g.app _ w) hi)
  -- torsors are trivial étale locally
  refine isAffineMorphismWith_piZeroMap_of_covering (W := BG.obj) (V := Z.obj) (f := f.hom)
    (P := fun f => f.FiniteType) RingHom.finiteType_respectsIso
    RingHom.finiteType_stableUnderComposition (fun _ => .id _)
    RingHom.FiniteType.codescendsAlong_faithfullyFlat hf h.isUniversalMapTo.2.1 hη.2.1 fun y => ?_
  obtain ⟨y', e, he, ⟨d⟩⟩ := exists_covering_edge_trivialTorsor (isEquivalence_toAnimated k) hη y
  obtain ⟨z, -, rfl, -⟩ := hv.exists_edge_lift (identityArrow v)
    (d.ofEq (sliceEnd_identityArrow v).symm rfl)
  exact ⟨_, e, he, _, sliceEnd v, hv, ⟨z, rfl⟩, key⟩

end MainEquivalence

end
