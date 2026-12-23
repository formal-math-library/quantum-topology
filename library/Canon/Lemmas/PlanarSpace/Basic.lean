/-
Spaces in which points and arcs do not separate and Jordan curves do.
-/
import Canon.Lemmas.Jordan.Theta
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Topology.ArcInPath

/-!
# Planar spaces

A space is called planar here if it separates in the way of the plane: points and arcs do not
separate its connected open subsets, two compact sets that meet in a point or in an arc separate
two points only if one of them does (Janiszewski's theorem), and every Jordan curve separates the
space.  A small open piece of any factor of a 3-manifold with the line has this property, and a
connected, locally path connected, locally compact metric space with this property is a surface.

The inside of a set is taken with respect to a base point `o`: it consists of the points of the
complement that lie in another component of it than `o`.

## Main definitions

* `Jordan.IsPlanar`: planar spaces.
* `Jordan.outsideFrom`, `Jordan.insideFrom`, `Jordan.cellFrom`: the component of the base point in
  the complement of a set, the rest of the complement, and its union with the set.

## Main results

* `Jordan.exists_isArc_subset`: connected open subsets are arcwise connected.
-/

open Set Metric Topology

namespace Jordan

/-- The set `A` is a point or an arc. -/
def IsPointOrArc {Z : Type*} [TopologicalSpace Z] (A : Set Z) : Prop :=
  (∃ p, A = {p}) ∨ ∃ p q, IsArc A p q

/-- A space separates like the plane: points and arcs do not separate connected open sets,
Janiszewski's theorem holds for two compact sets that meet in a point or an arc, and Jordan curves
separate the space. -/
structure IsPlanar (Z : Type*) [TopologicalSpace Z] : Prop where
  /-- Points and arcs do not separate connected open sets. -/
  isPreconnected_sdiff {U A : Set Z} (hU : IsOpen U) (hc : IsPreconnected U) (hA : IsPointOrArc A)
    (hAU : A ⊆ U) : IsPreconnected (U \ A)
  /-- Two compact sets that meet in a point or an arc separate two points only if one of them
  does. -/
  mem_connectedComponentIn_union {K₁ K₂ : Set Z} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (h : IsPointOrArc (K₁ ∩ K₂)) {a b : Z} (hab₁ : b ∈ connectedComponentIn K₁ᶜ a)
    (hab₂ : b ∈ connectedComponentIn K₂ᶜ a) : b ∈ connectedComponentIn (K₁ ∪ K₂)ᶜ a
  /-- A Jordan curve separates the space. -/
  not_isPreconnected_compl {J : Set Z} (hJ : IsJordanCurve J) : ¬ IsPreconnected Jᶜ

section From

variable {Z : Type*} [TopologicalSpace Z]

/-- The component of the base point `o` in the complement of `K`. -/
def outsideFrom (o : Z) (K : Set Z) : Set Z := connectedComponentIn Kᶜ o

/-- The points of the complement of `K` that lie in another component of it than `o`. -/
def insideFrom (o : Z) (K : Set Z) : Set Z := (K ∪ outsideFrom o K)ᶜ

/-- The closed cell of `K`: its inside with respect to the base point `o`, together with `K`. -/
def cellFrom (o : Z) (K : Set Z) : Set Z := insideFrom o K ∪ K

end From

section Arc

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- In a path connected subset of a Hausdorff space two points are joined by an arc. -/
theorem exists_isArc_of_isPathConnected {N : Set X} (hN : IsPathConnected N) {p q : X}
    (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) : ∃ A ⊆ N, IsArc A p q := by
  obtain ⟨P, hP⟩ := hN.joinedIn p hp q hq
  obtain ⟨P', hinj, hsub⟩ := P.exists_injective_range_subset hpq
  exact ⟨range P', hsub.trans (range_subset_iff.2 hP), IsArc.of_path P' hinj⟩

/-- **Connected open sets are arcwise connected** in a locally path connected Hausdorff space. -/
theorem exists_isArc_subset [LocallyPathConnectedSpace X] {W : Set X} (hW : IsOpen W)
    (hc : IsPreconnected W) {x y : X} (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) :
    ∃ A ⊆ W, IsArc A x y :=
  exists_isArc_of_isPathConnected (hW.isConnected_iff_isPathConnected.1 ⟨⟨x, hx⟩, hc⟩) hx hy hxy

end Arc

end Jordan
