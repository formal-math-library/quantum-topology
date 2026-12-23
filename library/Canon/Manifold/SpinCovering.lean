/-
Spin structures on surfaces and on oriented 1-manifolds, as double coverings of spaces of
tangent vectors.
-/
import Canon.Manifold.Orientation
import Canon.Lemmas.Topology.TwoPointFibres
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Spin structures as double coverings of spaces of tangent vectors

A spin structure on a surface `Σ` is a two-sheeted covering of the space of nonzero tangent
vectors of `Σ` whose part over each punctured tangent plane is connected, that is, is the
nontrivial double covering of that punctured plane. A spin structure on an oriented 1-manifold
`S` is a two-sheeted covering of the space of tangent vectors of `S` pointing in the positive
direction. A two-sheeted covering has a deck automorphism, which exchanges the two points of
every fibre. An involution `T` of a vector space grades it mod 2 by its eigenspaces for the
eigenvalues `1` and `-1`.

## Main definitions

* `IsDoubleCovering p`: the map `p` is a two-sheeted covering map.
* `IsDoubleCovering.sheetSwap`: the deck automorphism of a two-sheeted covering.
* `Manifold.Orientation.IsPositive o v`: the tangent vector `v` points in the positive direction
  of the orientation `o`.
* `Manifold.IsSpinStructure B p`: the map `p`, to the space `B` of nonzero tangent vectors of a
  surface or of positive tangent vectors of an oriented 1-manifold, is a spin structure.
* `Module.End.involutionGrading T`: the mod 2 grading by the eigenspaces of `T` for `1` and `-1`.
-/

open scoped Manifold
open Module

noncomputable section

section DoubleCovering

variable {P B : Type*} [TopologicalSpace P] [TopologicalSpace B] {p : P → B}

/-- The map `p : P → B` is a two-sheeted covering map, also called a double covering: it is a
covering map, and every fibre `p ⁻¹' {b}` has exactly two points. -/
def IsDoubleCovering (p : P → B) : Prop :=
  IsCoveringMap p ∧ ∀ b, (p ⁻¹' {b}).ncard = 2

namespace IsDoubleCovering

/-- The other point of the fibre of the two-sheeted covering `p` through the point `y`: the
point `y'` of `P` with `y' ≠ y` and `p y' = p y`, of which there is exactly one. -/
def otherPoint (h : IsDoubleCovering p) (y : P) : P :=
  Classical.choose (show ∃ y', y' ≠ y ∧ p y' = p y from
    (Set.existsUnique_ne_of_ncard_preimage_eq_two h.2 y).exists)

theorem otherPoint_ne (h : IsDoubleCovering p) (y : P) : h.otherPoint y ≠ y :=
  (Classical.choose_spec (show ∃ y', y' ≠ y ∧ p y' = p y from
    (Set.existsUnique_ne_of_ncard_preimage_eq_two h.2 y).exists)).1

theorem apply_otherPoint (h : IsDoubleCovering p) (y : P) : p (h.otherPoint y) = p y :=
  (Classical.choose_spec (show ∃ y', y' ≠ y ∧ p y' = p y from
    (Set.existsUnique_ne_of_ncard_preimage_eq_two h.2 y).exists)).2

theorem otherPoint_otherPoint (h : IsDoubleCovering p) (y : P) :
    h.otherPoint (h.otherPoint y) = y :=
  Set.eq_of_ne_of_ncard_preimage_eq_two h.2 (h.otherPoint_ne _) (h.apply_otherPoint _)
    (h.otherPoint_ne y).symm (h.apply_otherPoint y).symm

theorem continuous_otherPoint (h : IsDoubleCovering p) : Continuous h.otherPoint :=
  h.1.continuous_of_ne_of_comp_eq h.2 h.otherPoint_ne h.apply_otherPoint

/-- The deck automorphism of the two-sheeted covering `p : P → B`, the map exchanging its two
sheets: the homeomorphism of `P` onto itself sending each point `y` to the other point of its
fibre, the point `y'` with `y' ≠ y` and `p y' = p y`. It is its own inverse.

See more: moore-segal-dbranes-ktheory-2d-tft p.16 -/
def sheetSwap (h : IsDoubleCovering p) : P ≃ₜ P where
  toFun := h.otherPoint
  invFun := h.otherPoint
  left_inv := h.otherPoint_otherPoint
  right_inv := h.otherPoint_otherPoint
  continuous_toFun := h.continuous_otherPoint
  continuous_invFun := h.continuous_otherPoint

end IsDoubleCovering

end DoubleCovering

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {P : Type*} [TopologicalSpace P]

/-- The tangent vector `v` of the manifold `M` points in the positive direction for the
orientation `o`: the family indexed by `Fin (finrank ℝ E)` all of whose members are `v` is a
basis of the tangent space at the foot point of `v`, with the orientation that `o` gives there.
On a 1-manifold this says that `v` is a nonzero vector of its tangent line, on the positive
side. -/
def Orientation.IsPositive (o : Orientation I M) (v : TangentBundle I M) : Prop :=
  ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I v.proj),
    b.orientation = o.toFun v.proj ∧ ∀ i, b i = v.2

/-- The map `p : P → B`, from a topological space `P` to a set `B` of tangent vectors of the
manifold `M`, is a **spin structure** on `M`. It is a two-sheeted covering map, that is, a
covering map each of whose fibres has exactly two points, and one of two cases holds. In the
first, `M` is a surface, `B` is the space of its nonzero tangent vectors, and for every point
`x` of `M` the part of `P` lying over the punctured tangent plane at `x`, the set of the points
of `P` that `p` sends to nonzero tangent vectors at `x`, is connected, which says that `p`
restricts there to the nontrivial double covering of the punctured plane. In the second, `M` is
a 1-manifold with an orientation `o`, and `B` is the space of its tangent vectors pointing in
the positive direction for `o`, those `v` for which the one-member family `v` is a basis of its
tangent line with the orientation given by `o`.

See more: moore-segal-dbranes-ktheory-2d-tft p.15
See more: moore-segal-dbranes-ktheory-2d-tft p.16
Convention: the dimension of the model space, `2` or `1`, tells the two cases apart, and in dimension `1` the orientation is the one whose positive tangent vectors form `B`; the manifold is of class `C¹` and may have boundary; `P` is any topological space; the ribbon neighbourhood of a curve is not treated. -/
structure IsSpinStructure (B : Set (TangentBundle I M)) (p : P → B) : Prop where
  /-- The map is a two-sheeted covering map. -/
  isDoubleCovering : IsDoubleCovering p
  /-- The manifold is a surface with its nonzero tangent vectors, the covering being connected
  over each punctured tangent plane, or an oriented 1-manifold with its positive tangent
  vectors. -/
  surface_or_curve :
    (finrank ℝ E = 2 ∧ B = {v | v.2 ≠ 0} ∧ ∀ x : M, IsConnected {y : P | (p y).1.proj = x}) ∨
      (finrank ℝ E = 1 ∧ ∃ o : Orientation I M, B = {v | o.IsPositive v})

end Manifold

/-- The mod 2 grading of a module `V` by an endomorphism `T`, meant for an involution: its piece
of degree `0` is the eigenspace of `T` for the eigenvalue `1`, the submodule of the vectors `v`
with `T v = v`, and its piece of degree `1` is the eigenspace of `T` for the eigenvalue `-1`, the
submodule of the vectors `v` with `T v = -v`.

See more: moore-segal-dbranes-ktheory-2d-tft p.16
Convention: degrees are the elements of `ZMod 2`, the even piece being the eigenspace for `1`; the scalars form any commutative ring; `T` is not required to be an involution, and when `T * T = 1` and `2` is invertible the two pieces are complementary submodules. -/
def Module.End.involutionGrading {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) (i : ZMod 2) : Submodule K V :=
  Module.End.eigenspace T ((-1) ^ i.val)
