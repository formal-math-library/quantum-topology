import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedFamily

/-!
# Finite subsets in which a point is isolated

A point `x` of a curve is isolated in a finite subset when the other points of the subset differ
from `x` over all non-zero algebras.  These subsets form a family, and so does the point alone.

## Main definitions

* `SatakeTheory.CoarseFunctor.FramedFamily.isolated x`: the family.
* `SatakeTheory.CoarseFunctor.FramedFamily.pointToIsolated x`: the inclusion of the point.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsSpectral
open DerivedGeometry.Prestack (algebraPoints)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : (algebraPoints X).sections)

/-- The finite subsets in which a point is isolated. -/
def isolatedSubsets : Subfunctor (finiteSubsets (algebraPoints X)) where
  obj R := {S | x.1 R ∈ S.1 ∧ ∀ q ∈ S.1, q = x.1 R ∨
    ∀ (R' : CommAlgCat.{u} k) (f : R ⟶ R'), Nontrivial R' → (algebraPoints X).map f q ≠ x.1 R'}
  map {R R'} f S h := by
    refine ⟨⟨_, h.1, x.2 f⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    refine (h.2 q hq).imp (fun h => (congrArg _ h).trans (x.2 f)) fun h R'' g hR => ?_
    rw [← Functor.map_comp_apply]
    exact h R'' (f ≫ g) hR

namespace FramedFamily

/-- The finite subsets in which the point is isolated. -/
def isolated : FramedFamily x :=
  ⟨.ofKind (isolatedSubsets x), fun _ S => S.2.1⟩

/-- The point is isolated in the set that it forms. -/
def pointToIsolated : point x ⟶ isolated x :=
  ObjectProperty.homMk (SubsetFamily.toKind fun _ _ =>
    ⟨Set.mem_singleton _, fun _ h => .inl h⟩)

end FramedFamily

end SatakeTheory.CoarseFunctor

end
