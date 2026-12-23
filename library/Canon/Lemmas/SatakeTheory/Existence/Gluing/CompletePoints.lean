import Canon.Lemmas.SatakeTheory.Completion.Complete

/-!
# Points whose algebra is complete along a locus

## Main definitions and results

* `SatakeTheory.IsCompleteAt β z S`: the algebra of the point `z` is complete along the locus that a
  condition `S` on the edges out of it cuts out.
* `SatakeTheory.IsCompleteAt.map`: completeness at the image of a point.
-/

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry

namespace SatakeTheory

variable {k : Type u} [CommRing k]

/-- The point `z` of a space over animated algebras is *complete* along the locus of a condition on
the edges out of it: its algebra is complete along finitely many functions, and these are nilpotent
at the end of an edge exactly when the edge satisfies the condition. -/
def IsCompleteAt {V : SSet.{u + 1}} (β : V ⟶ animatedAlgebras k)
    (z : V _⦋0⦌) (S : ∀ y : V _⦋0⦌, SSet.Edge z y → Prop) : Prop :=
  ∃ t : Finset ((animatedAlgebras.piZeroChain (β.app _ z)).obj 0),
    IsCompleteAlong (β.app _ z) (t : Set ((animatedAlgebras.piZeroChain (β.app _ z)).obj 0)) ∧
      ∀ (y : V _⦋0⦌) (g : SSet.Edge z y), S y g ↔ ∀ f ∈ t,
        IsNilpotent ((nerve.homEquiv ((g.map β).map (animatedAlgebras.piZero k))).hom f)

/-- Functions have the same images along edges over one edge of algebras. -/
theorem isNilpotent_homEquiv_iff {A B B' : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B)
    (e' : SSet.Edge A B') (h : e.edge = e'.edge)
    (f : (animatedAlgebras.piZeroChain A).obj 0) :
    IsNilpotent ((nerve.homEquiv (e.map (animatedAlgebras.piZero k))).hom f) ↔
      IsNilpotent ((nerve.homEquiv (e'.map (animatedAlgebras.piZero k))).hom f) := by
  obtain rfl : B = B' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  obtain rfl : e = e' := SSet.Edge.ext h
  rfl

/-- Completeness at a point is completeness at its image under a map over animated algebras. -/
theorem IsCompleteAt.map {V T : SSet.{u + 1}} {β : V ⟶ animatedAlgebras k}
    {β' : T ⟶ animatedAlgebras k} {c : V ⟶ T} (hc : c ≫ β' = β) {z : V _⦋0⦌}
    {S : ∀ y : V _⦋0⦌, SSet.Edge z y → Prop} (h : IsCompleteAt β z S)
    {S' : ∀ y : T _⦋0⦌, SSet.Edge (c.app _ z) y → Prop}
    (hS : ∀ (y' : T _⦋0⦌) (g' : SSet.Edge (c.app _ z) y'), ∃ (y : V _⦋0⦌) (g : SSet.Edge z y),
      β.app _ g.edge = β'.app _ g'.edge ∧ (S' y' g' ↔ S y g)) : IsCompleteAt β' (c.app _ z) S' := by
  subst hc
  obtain ⟨t, ht, h⟩ := h
  refine ⟨t, ht, fun y' g' => ?_⟩
  obtain ⟨y, g, hg, hS⟩ := hS y' g'
  exact hS.trans ((h y g).trans (forall₂_congr fun f _ =>
    isNilpotent_homEquiv_iff (g.map (c ≫ β')) (g'.map β') hg f))

end SatakeTheory
