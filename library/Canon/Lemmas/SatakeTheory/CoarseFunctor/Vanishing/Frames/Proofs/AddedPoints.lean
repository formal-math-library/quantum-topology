import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.AdjointableFamilies
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.ShrinkFibration

/-!
# Pushforward along addition of points

Let `X` be a proper curve.  A map of families of finite subsets of `X` that keeps the subsets, such
as the addition of further points to subsets, gives a map of the prestacks of pairs of an index and
a map to `W` from the neighbourhood of its subset.  Pullback of sheaves along it has a left adjoint
that is kept by base change, also for the prestacks with a frame at a point of the subsets.

See more: Gaitsgory, *Contractibility of the space of rational maps*, Section 1.5.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.IsAdjointableMap`: the maps of families.
* `SatakeTheory.CoarseFunctor.IsAdjointableMap.toKind`: addition of points, with
  `SatakeTheory.CoarseFunctor.IsAdjointableMap.union_map` and
  `SatakeTheory.CoarseFunctor.IsAdjointableMap.union_lift` for unions with another family.
* `SatakeTheory.CoarseFunctor.IsAdjointableMap.spreads`,
  `SatakeTheory.CoarseFunctor.IsAdjointableMap.framedSpreads`: the prestacks.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral SSet
open FurtherNotions
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable algebraPoints)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {A B C : SubsetFamily X}

/-- The maps of families that keep the subsets such that pullback along the map of indices has a
left adjoint, universally. -/
structure IsAdjointableMap (f : A ⟶ B) : Prop where
  /-- The subsets are kept. -/
  subset : f.index ≫ B.subset = A.subset
  /-- The left adjoint. -/
  index : IsUniversallyLeftAdjointable ((functorDeRham k).map f.index)

namespace IsAdjointableMap

theorem comp {f : A ⟶ B} {g : B ⟶ C} (hf : IsAdjointableMap f) (hg : IsAdjointableMap g) :
    IsAdjointableMap (f ≫ g) where
  subset := (Category.assoc f.index g.index C.subset).trans
    ((congrArg (f.index ≫ ·) hg.subset).trans hf.subset)
  index := isUniversallyLeftAdjointable_functorDeRham_comp hf.index hg.index

/-- **Addition of points** to subsets of a kind. -/
theorem toKind {U : Subfunctor (finiteSubsets (algebraPoints X))} (hA : A.IsAdjointable)
    (h : ∀ R n, A.subset.app R n ∈ U.obj R) : IsAdjointableMap (SubsetFamily.toKind h) :=
  ⟨SubsetFamily.toKind_subset h, hA.toKind h⟩

/-- **Unions with another family.** -/
theorem union_map {f : A ⟶ B} (hf : IsAdjointableMap f) (C : SubsetFamily X) :
    IsAdjointableMap (SubsetFamily.union.map f C) :=
  ⟨SubsetFamily.union.map_subset hf.subset C,
    isUniversallyLeftAdjointable_functorDeRham_prodLeft hf.index C.index⟩

/-- Unions of another family. -/
theorem union_lift {f : A ⟶ B} (hf : IsAdjointableMap f) (C : SubsetFamily X) :
    IsAdjointableMap (SubsetFamily.union.lift SubsetFamily.union.fst
      (SubsetFamily.union.snd ≫ f) : C.union A ⟶ C.union B) where
  subset := by
    have h : FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ C.subset)
        (FunctorToTypes.prod.snd ≫ f.index ≫ B.subset) ≫ subsetUnion (algebraPoints X) =
        (C.union A).subset := by
      rw [hf.subset]
      rfl
    exact h
  index := isUniversallyLeftAdjointable_functorDeRham_prodRight hf.index C.index

/-- **Pullback along a map of spread prestacks has a left adjoint**, universally. -/
theorem spreads {f : A ⟶ B} (hf : IsAdjointableMap f) (W : Prestack k) :
    IsUniversallyLeftAdjointable ((spreads X W).map f) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact hf.index.of_isPullback
    ((Prestack.isDiscreteLeftFibration_functorDeRham _).leftFibrations_of_comp
      (Prestack.Hom.points_proj ((functorDeRham k).map f.index))
      ((functorDeRham k).obj A.index).property)
    (spreadOver.isPullback_shrink_toBase W f.index hf.subset f.subset_le).flip

/-- **Pullback along a map of framed prestacks has a left adjoint**, universally. -/
theorem framedSpreads {x : (algebraPoints X).sections} {A B : FramedFamily x} {f : A ⟶ B}
    (hf : IsAdjointableMap f.hom) {W E : Prestack k} (e : E ⟶ W)
    (he : leftFibrations (Prestack.Hom.points e)) :
    IsUniversallyLeftAdjointable ((framedSpreads x e he).map f) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact (hf.spreads W).of_isPullback (leftFibrations_spreads_map W f.hom)
    (isPullback_forgetFrame (pointValue x W) e he f).flip

end IsAdjointableMap

end SatakeTheory.CoarseFunctor

end
