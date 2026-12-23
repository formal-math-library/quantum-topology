import Canon.HigherFusion.FusionTwo.Classification.Centre
import Canon.Lemmas.ShortProofs.FusionTwo.UnitCondensate
import Canon.TensorCat.Centralizer

/-!
# Contexts of invertible bimodules

A linear Gray category with semisimple categories of 2-morphisms, adjoints, duals and fusion units,
and a central functor onto the Müger centres of the endomorphisms of its units.  Each unit detects
the endomorphisms of its object, and no 2-category of morphisms is zero.  Then each 2-category of
morphisms is an invertible bimodule: its composites with the one in the other direction reach the
unit.

## Main definitions and results

* `ShortProofs.HigherFusion.InvertibleContext k X`: these conditions.
* `ShortProofs.HigherFusion.InvertibleContext.invertible`: the units are condensates of composites.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory Limits TensorCat HigherFusion

namespace ShortProofs.HigherFusion

/-- A linear Gray category with a central functor from `E` is a *context of invertible bimodules*
when it has semisimple categories of 2-morphisms, adjoints, duals and fusion units, `E` is
identified with the Müger centre of the endomorphisms of each unit, each unit detects the
endomorphisms of its object and no 2-category of morphisms is zero. -/
structure InvertibleContext (k : Type w) [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [BraidedCategory E] {ι : Type} (X : CentralCat.{w, u} k ι E) :
    Prop where
  /-- The categories of 2-morphisms are finite semisimple. -/
  isFiniteSemisimple (i j : ι) (x y : X.toGrayCat.hom i j) : Linear.IsFiniteSemisimple k (x ⟶ y)
  /-- Every 1-morphism of the 2-categories of morphisms has adjoints. -/
  hasAdjoints {i j : ι} {x y : X.toGrayCat.hom i j} (f : x ⟶ y) : HasAdjoints f
  /-- Every object has duals. -/
  hasDuals : X.toGrayCat.HasDuals
  /-- The endomorphisms of each unit form a fusion category. -/
  isFusion (i : ι) : IsFusion k (X.toGrayCat.EndUnit i)
  /-- `E` is identified with the Müger centre of the endomorphisms of each unit. -/
  mugerCenter_eq (i : ι) : (X.central.fn i).Full ∧ (X.central.fn i).Faithful ∧
    (X.central.fn i).essImage = mugerCenter (X.toGrayCat.EndUnit i)
  /-- Each unit detects the endomorphisms of its object. -/
  detectedByUnit (i : ι) :
    (X.toGrayCat.hom i i).DetectedBy fun _ : PUnit.{1} => X.toGrayCat.unit i
  /-- No 2-category of morphisms is zero. -/
  exists_not_isZero (i j : ι) : ∃ x : X.toGrayCat.hom i j, ¬ IsZero (𝟙 x)

namespace InvertibleContext

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {ι : Type} {X : CentralCat.{w, u} k ι E}

/-- The bimodules are invertible: the unit of `i` is a condensate of sums of composites of a
morphism from `i` to `j` and one back. -/
theorem invertible (h : InvertibleContext k X) (i j : ι) : (X.toGrayCat.hom i i).IsCondensate
    (fun p : X.toGrayCat.hom i j × X.toGrayCat.hom j i => X.toGrayCat.tensor p.1 p.2)
    (X.toGrayCat.unit i) :=
  FusionTwo.isCondensate_unit_through X.toGrayCat h.isFusion h.hasAdjoints h.hasDuals
    h.exists_not_isZero i j

end InvertibleContext

end ShortProofs.HigherFusion
