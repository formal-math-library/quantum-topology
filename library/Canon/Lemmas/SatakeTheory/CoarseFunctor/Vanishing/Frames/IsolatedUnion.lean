import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.IsolatedPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Products

/-!
# Unions of finite subsets in which a point is isolated

A point `x` is isolated in the union of two finite subsets exactly if it is isolated in both.  So
these subsets are a part of all finite subsets that contain `x` that is closed under unions and
under parts.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.FramedFamily.isolatedUnion`: the union.
* `SatakeTheory.CoarseFunctor.FramedFamily.isPullback_isolatedUnion`: the pairs with such a union.
* `SatakeTheory.CoarseFunctor.FramedFamily.isPullback_pointToIsolated`: the subset `{x}`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory
open DerivedGeometry.Prestack (algebraPoints)

noncomputable section

namespace SatakeTheory.CoarseFunctor.FramedFamily

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : (algebraPoints X).sections)

/-- The union of two subsets in which the point is isolated. -/
def isolatedUnion : isolated x ⊗ isolated x ⟶ isolated x :=
  ObjectProperty.homMk (SubsetFamily.toKind fun _ n =>
    ⟨Set.mem_union_left _ n.1.2.1, fun q hq => hq.elim (n.1.2.2 q) (n.2.2.2 q)⟩)

theorem isolatedUnion_toAll : isolatedUnion x ≫ (isolated x).toAll =
    ((isolated x).toAll ⊗ₘ (isolated x).toAll) ≫ MonObj.mul :=
  rfl

/-- **The point is isolated in both parts** of a subset in which it is isolated. -/
theorem isPullback_isolatedUnion :
    IsPullback ((isolated x).toAll ⊗ₘ (isolated x).toAll).hom.index (isolatedUnion x).hom.index
      (MonObj.mul : all x ⊗ all x ⟶ all x).hom.index (isolated x).toAll.hom.index :=
  .of_forall_isPullback_app fun _ => (Types.isPullback_iff _ _ _ _).2
    ⟨rfl, fun _ _ h => Prod.ext (Subtype.ext (congrArg (·.1.1) h.1))
      (Subtype.ext (congrArg (·.2.1) h.1)), fun p q h => by
        have h' : p.1.1.1 ∪ p.2.1.1 = q.1.1 := congrArg (·.1.1) h
        exact ⟨(⟨p.1.1, p.1.2, fun r hr => q.2.2 r (h' ▸ Set.mem_union_left _ hr)⟩,
          ⟨p.2.1, p.2.2, fun r hr => q.2.2 r (h' ▸ Set.mem_union_right _ hr)⟩), rfl,
            Subtype.ext (congrArg (·.1) h)⟩⟩

/-- The subset `{x}` is a part of the subsets in which `x` is isolated. -/
theorem isPullback_pointToIsolated : IsPullback (𝟙 (point x) : point x ⟶ point x).hom.index
    (pointToIsolated x).hom.index (point x).toAll.hom.index (isolated x).toAll.hom.index :=
  .of_forall_isPullback_app fun _ => (Types.isPullback_iff _ _ _ _).2
    ⟨rfl, fun _ _ _ => rfl, fun p _ h => ⟨p, rfl, Subtype.ext (congrArg (·.1) h)⟩⟩

end SatakeTheory.CoarseFunctor.FramedFamily

end
