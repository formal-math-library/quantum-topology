import Canon.Lemmas.InfinityCat.CartesianEdgeOp
import Canon.Lemmas.SatakeTheory.DisjointAction.PullPushPrisms

/-!
# Canonical equivalences are pull-pushes of one another

A map of families that keeps coCartesian edges makes any canonical equivalence a pull-push of any
other one with the same first side, as soon as the second sides of triangles over that of the other
one are Cartesian.

## Main result

* `SatakeTheory.CanonicalEquivalence.isPullPushOf`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace SatakeTheory

variable {X S : SSet.{u}} {p : X ⟶ S} {s t t' v w w' : S _⦋0⦌} {f : Edge s t} {g : Edge t v}
  {e : Edge s v} {f' : Edge s t'} {g' : Edge t' v} {σ : Edge.CompStruct f g e}
  {σ' : Edge.CompStruct f' g' e}

/-- **Canonical equivalences are pull-pushes of one another**: let a map of families keep
coCartesian edges, and let the second side of a triangle over `τ` be Cartesian whenever the other
two sides are images of coCartesian edges.  Then each canonical equivalence of a square with first
side `f` is the pull-push of each one over `τ`. -/
theorem CanonicalEquivalence.isPullPushOf [Quasicategory S] [InnerFibration p]
    {R : Under (Over.mk p)} [InnerFibration R.right.hom]
    (hR : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge R.right.hom (R.hom.left.app _ e))
    {d : Edge t w} {x : Edge s w} {b : Edge s w'} {i : Edge w' w} {τ : Edge.CompStruct f d x}
    {τ' : Edge.CompStruct b i x}
    (hd : ∀ z : R.right.left _⦋2⦌, R.right.hom.app _ z = τ.simplex →
      (∃ a, IsCoCartesianEdge p a ∧ R.hom.left.app _ a = R.right.left.δ 2 z) →
      (∃ a, IsCoCartesianEdge p a ∧ R.hom.left.app _ a = R.right.left.δ 1 z) →
      IsCartesianEdge R.right.hom (R.right.left.δ 0 z))
    (E : CanonicalEquivalence p σ σ') (D : CanonicalEquivalence p τ τ') : E.IsPullPushOf D R := by
  obtain ⟨a, c, ha, hc, y, z, hy, hz, y₁, z₁, h, hg, hh⟩ := E.exists_prisms hR hd D
  exact ⟨a, c, ha, hc, _, _, _, ⟨y, hy, rfl, rfl, y₁⟩, ⟨z, hz, h.symm, rfl, z₁⟩, fun k =>
    isCoCartesianEdge_op_of_isCartesianEdge (hh k), hg.2⟩

end SatakeTheory
