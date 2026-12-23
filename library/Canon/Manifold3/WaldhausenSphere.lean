/-
Standard Heegaard splittings of the three-sphere.
-/
import Canon.Manifold3.Stabilisation
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Standard Heegaard splittings of the three-sphere

Two descriptions of the standard Heegaard splitting of genus `g` of the unit sphere of `ℝ⁴`: as
a `g`-fold stabilisation of the two hemispheres, and through a regular neighbourhood in `ℝ³` of a
wedge of `g` round circles in a plane.

## Main definitions

* `Manifold3.IsStandardHeegaardSplitting g H₁ H₂`: the pair `(H₁, H₂)` is obtained from a copy of
  the two closed hemispheres under a diffeomorphism of the sphere by `g` successive stabilisations,
  each on either piece.
* `Manifold3.IsPlanarCircleWedge g Γ`: the subset `Γ` of `ℝ³` is a wedge of `g` round circles in
  the plane `z = 0`.
* `Manifold3.IsSmoothRegularNeighbourhood Γ N`: the subset `N` of `ℝ³` is a closed smooth regular
  neighbourhood of the tame compact polyhedron `Γ`.
* `FurtherTheory.IsStabilisedHemispheres g H₁ H₂`: the pair `(H₁, H₂)` is a standard genus-`g`
  splitting in the narrow sense, the end of `g` successive stabilisations of the hemispheres
  themselves.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- The pair `(H₁, H₂)` of subsets of the unit sphere of `ℝ⁴` is a standard Heegaard splitting of
genus `g`: the last term of a sequence of `g` successive stabilisations.  The sequence begins with
the image of the pair of closed hemispheres `(x₃ ≥ 0, x₃ ≤ 0)` under a diffeomorphism of the
sphere, the coordinates being numbered from `0` to `3`, and each stabilisation adds its tube to
either piece.

Up to isotopy of the sphere these are the splittings that are built from the hemispheres themselves
with every tube on the first piece (`Checks.isStandardHeegaardSplitting_iff_sequence_isotopy`).  The
notion is symmetric in the two pieces and is carried along by diffeomorphisms of the sphere.
Standard splittings of one genus are isotopic
(`Manifold3.IsStandardHeegaardSplitting.exists_isotopy`); they are the images, under diffeomorphisms
of the sphere, of a neighbourhood of a plane wedge of `g` circles and of the rest of the sphere
(`Manifold3.isStandardHeegaardSplitting_iff_exists_isPlanarCircleWedge`).

See more: standard notion (Waldhausen, Heegaard-Zerlegungen der 3-Sphäre, construction of the standard splittings)
Convention: wider than sequences from the hemispheres with every arc in the second piece: any diffeomorphic image of the hemispheres may begin the sequence, standard being meant up to diffeomorphism of the sphere, and the arc of a step may lie in either piece; isotopy is said separately. -/
def IsStandardHeegaardSplitting :
    ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → Prop
  | 0, H₁, H₂ =>
    ∃ e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      e '' {x | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3} = H₁ ∧
        e '' {x | (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} = H₂
  | g + 1, H₁, H₂ =>
    ∃ K₁ K₂, IsStandardHeegaardSplitting g K₁ K₂ ∧
      (IsStabilisation K₁ K₂ H₁ H₂ ∨ IsStabilisation K₂ K₁ H₂ H₁)

/-- The subset `Γ` of `ℝ³` is a wedge of `g` round circles in the plane `z = 0`: it is the union
of a point `p` of this plane and of `g` circles of the plane through `p`, any two of which meet
in `p` alone.  A regular neighbourhood of `Γ` and the rest of the three-sphere are, up to
diffeomorphism, the `g`-fold stabilisation of the two hemispheres
(`Manifold3.isStandardHeegaardSplitting_iff_exists_isPlanarCircleWedge`).

Two of the circles are tangent at `p`, and for `g = 0` the set is `{p}`.  The `i`-th circle has
centre `c i`, and its radius, the distance from `c i` to `p`, is positive.

See more: scharlemann-thin-position p.30
Convention: the source's standard splitting is made precise by a planar wedge of circles with a single common point. -/
def IsPlanarCircleWedge (g : ℕ) (Γ : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (p : EuclideanSpace ℝ (Fin 3)) (c : Fin g → EuclideanSpace ℝ (Fin 3)),
    p 2 = 0 ∧ (∀ i, c i 2 = 0 ∧ c i ≠ p) ∧
      (∀ i j, i ≠ j →
        {x | x 2 = 0 ∧ dist x (c i) = dist p (c i)} ∩
          {x | x 2 = 0 ∧ dist x (c j) = dist p (c j)} = {p}) ∧
      Γ = insert p (⋃ i, {x | x 2 = 0 ∧ dist x (c i) = dist p (c i)})

/-- The subset `N` of `ℝ³` is a closed smooth regular neighbourhood of `Γ`.

The set `Γ` is a tame compact polyhedron: a homeomorphism `h` of `ℝ³` carries it onto the union of
the simplices of a finite simplicial complex `K`.  The set `N` is compact and is the sublevel set
`{ρ ≤ ε}` at some `ε > 0` of a smooth function `ρ ≥ 0` whose zero set is `Γ` and which has no
critical point in `N` outside `Γ`.  So `N` is a compact domain with smooth boundary `ρ = ε`, and
the gradient flow of `ρ` makes `N \ Γ` a collar of the boundary.

Up to isotopies of space with compact support these are the derived neighbourhoods of `Γ` in
triangulations of space, possibly curved, which have `Γ` as a finite subcomplex; any such
triangulation gives them all (`Manifold3.isotopic_isSmoothRegularNeighbourhood_iff` and
`Manifold3.IsSmoothRegularNeighbourhood.isotopic_derived`, in the file
`Canon/Lemmas/RegularNeighbourhood/Proofs/Triangulation.lean`).  For a wedge of round circles in a
plane see also `Manifold3.IsPlanarCircleWedge.exists_isSmoothRegularNeighbourhood`.

See more: standard textbooks
Convention: a regular neighbourhood of a set that is not a smooth submanifold is given by a smooth function cutting out the set, in place of a triangulation; it is a neighbourhood whose complement of the set is a product with the boundary. -/
def IsSmoothRegularNeighbourhood (Γ N : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∃ (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
      (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
      K.faces.Finite ∧ h '' Γ = K.space) ∧
    IsCompact N ∧ ∃ (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ),
      0 < ε ∧ ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ x, ρ x = 0 ↔ x ∈ Γ) ∧ N = {x | ρ x ≤ ε} ∧
        ∀ x ∈ N, x ∉ Γ → fderiv ℝ ρ x ≠ 0

end Manifold3

namespace FurtherTheory

open Manifold3

/-- The pair `(H₁, H₂)` of subsets of the unit sphere of `ℝ⁴` is a standard genus-`g` splitting in
the sense of the construction: it ends a sequence of `g` successive stabilisations which begins
with the closed hemispheres `(x₃ ≥ 0, x₃ ≤ 0)` themselves, the coordinates being numbered from `0`
to `3`.  At each step the arc lies in the second piece, so its tube joins the first piece.  Every
unknotted arc, every closed tubular neighbourhood of it and every smoothing of the corners give the
same up to isotopy (`FurtherTheory.isotopic_isStabilisedHemispheres_iff`).

The tube of a step is a round one in a chart adapted to the arc.  The notion
`Manifold3.IsStandardHeegaardSplitting` allows a diffeomorphism of the sphere and tubes on either
piece, which adds nothing up to isotopy (`FurtherTheory.isStandardHeegaardSplitting_iff_isotopic`).

See more: standard notion (Waldhausen, Heegaard-Zerlegungen der 3-Sphäre, construction of the standard splittings)
Convention: stabilisation acts on an ordered pair, the arc of every step lying in the second piece and its tube joining the first; the start is the exact pair of hemispheres. Narrower than `Manifold3.IsStandardHeegaardSplitting`, which allows arcs in either piece and diffeomorphisms of the sphere. -/
def IsStabilisedHemispheres :
    ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → Prop
  | 0, H₁, H₂ =>
    H₁ = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3} ∧
      H₂ = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0}
  | g + 1, H₁, H₂ =>
    ∃ K₁ K₂, IsStabilisedHemispheres g K₁ K₂ ∧ IsStabilisation K₁ K₂ H₁ H₂

end FurtherTheory
