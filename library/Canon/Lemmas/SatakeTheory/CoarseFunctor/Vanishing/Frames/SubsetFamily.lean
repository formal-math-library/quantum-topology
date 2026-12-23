import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.ShrinkSquare

/-!
# Families of finite subsets, and the prestacks over them

The families of finite subsets of the points of a curve form a category: a map sends each index to
one with a smaller subset.  The pairs of an index and a map to `W` from the de Rham stack of the
neighbourhood of its subset are a strict functor of the family, by restriction.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.SubsetFamily X`: the category.
* `SatakeTheory.CoarseFunctor.spreads X W`: the functor to prestacks.
* `SatakeTheory.CoarseFunctor.isPullback_spreads_map`: pullbacks of families give strict pullbacks.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral
  FurtherNotions

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- A family of finite subsets of the points of a curve. -/
structure SubsetFamily where
  /-- The functor of indices. -/
  index : CommAlgCat.{u} k ⥤ Type u
  /-- The subset of an index. -/
  subset : index ⟶ finiteSubsets (Prestack.algebraPoints X)

namespace SubsetFamily

variable {X}

/-- A map of families sends each index to one with a smaller subset. -/
@[ext]
structure Hom (A B : SubsetFamily X) where
  /-- The map of indices. -/
  index : A.index ⟶ B.index
  /-- The subset becomes smaller. -/
  subset_le (R) (n) : (B.subset.app R (index.app R n)).1 ⊆ (A.subset.app R n).1

instance : Category (SubsetFamily X) where
  Hom := Hom
  id A := ⟨𝟙 _, fun _ _ => subset_rfl⟩
  comp f g := ⟨f.index ≫ g.index, fun R n => (g.subset_le R _).trans (f.subset_le R n)⟩

end SubsetFamily

/-- The prestacks over families of finite subsets, as a functor. -/
def spreads : SubsetFamily X ⥤ Prestack k where
  obj A := spreadOver X W (familyMap X A.subset)
  map f := spreadOver.shrink W f.index f.subset_le
  map_id _ := spreadOver.shrink_id W rfl _
  map_comp _ _ := (spreadOver.shrink_comp W rfl _ _ _).symm

variable {X}

/-- **Pullbacks of families give strict pullbacks of prestacks**, if the horizontal maps keep the
subsets. -/
theorem isPullback_spreads_map {A B C D : SubsetFamily X} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D}
    {l : C ⟶ D} (sq : IsPullback f.index g.index h.index l.index)
    (hf : f.index ≫ B.subset = A.subset) (hl : l.index ≫ D.subset = C.subset) :
    IsPullback (Prestack.Hom.points ((spreads X W).map f))
      (Prestack.Hom.points ((spreads X W).map g)) (Prestack.Hom.points ((spreads X W).map h))
      (Prestack.Hom.points ((spreads X W).map l)) :=
  spreadOver.isPullback_shrink W sq hf hl _ _ _ _

end SatakeTheory.CoarseFunctor

end
