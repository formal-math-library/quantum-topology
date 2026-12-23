/-
Links of the 3-sphere with Seifert fibred complements: statement.
-/
import Canon.Knot.Basic
import Canon.Knot.SeifertLink
import Canon.Knot.Tame
import Canon.Knot.TorusKnot
import Canon.Manifold3.SeifertFibred
import Canon.Manifold3.SeifertManifold
import Canon.TopManifold.Boundary
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Knot and link complements that admit a Seifert fibration

The complement of a tame knot in the 3-sphere admits a Seifert fibration exactly when the knot is
a torus knot.  More generally, the links whose complements admit a Seifert fibration are the
links `S(p, q | X)`, unions of fibres of a Seifert fibration of the 3-sphere, and the key-chain
links, and the complement of `S(p, q | ∅)` is the interior of a Seifert manifold over a sphere
with holes, with two slopes.

The 3-sphere is the unit sphere of Euclidean 4-space.  A knot is a subset of it and a link is a
smooth embedding of circles; complements carry the subspace topology.
-/

open Metric

open scoped Manifold

namespace Manifold3

/-- **Links of the 3-sphere with Seifert fibred complements.**

* Let `K` be a tame knot in the 3-sphere.  The complement of `K`, an open 3-manifold, admits a
  Seifert fibration if and only if `K` is a torus knot, that is, `K` is ambient isotopic to a
  simple closed curve lying on the standard unknotted torus of the 3-sphere; the unknot is such
  a knot.
* The complement of a link in the 3-sphere, with at least one component, admits a Seifert
  fibration if and only if the link is ambient isotopic to one of the links `S(p, q | X)`, with
  `p` and `q` not zero, or to a key-chain link.
* Let `p` and `q` be integers other than zero, put `p′ = p / gcd(p, q)` and
  `q′ = q / gcd(p, q)`, and let `m` and `l` be integers with `p′ m − l q′ = 1`.  Then the
  complement of `S(p, q | ∅)` is homeomorphic to the interior of the Seifert manifold that the
  source writes `M(0, gcd(p, q); m/q′, l/p′)`: with every circle oriented as boundary of the
  base, as `Manifold3.IsSeifertManifold` has it, the slopes are `m/q′` and `-l/p′`.

First proved or stated (we believe): Seifert (1933), Topologie dreidimensionaler gefaserter Räume; Burde–Zieschang (1966), Eine Kennzeichnung der Torusknoten; Burde–Murasugi (1970), Links and Seifert fiber spaces [extension to links].
See more: budney-jsj-knot-complements p.10
Convention: S³ is the unit sphere of ℝ⁴; links have n+1 components; complements, fibrations, homeomorphisms topological, so M(0, gcd; m/q′, l/p′) enters by its interior, second slope −l/p′ (otherwise the claim as we formalise it fails: as we read the paper, α₁β₂−α₂β₁ = ±1 gives the 2nd circle an orientation that differs from Hatcher's); first sentence stated with its converse.

Catalogue: qt-thm-knot-complement-is-seifert-fibred-iff-torus-knot -/
theorem nonempty_seifertFibration_compl_iff_isTorusKnot :
    (∀ K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Knot.IsTame K →
      (Nonempty (SeifertFibration ↥Kᶜ) ↔ Knot.IsTorusKnot K)) ∧
    (∀ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)),
      Nonempty (SeifertFibration ↥(L.carrier)ᶜ) ↔
        (∃ (p q : ℤ) (X : Set (Fin 2)), p ≠ 0 ∧ q ≠ 0 ∧
          Knot.AmbientIsotopic L.carrier (Knot.seifertLink p q X)) ∨
        ∃ k : ℕ, Knot.AmbientIsotopic L.carrier (Knot.keyChainLink k)) ∧
    ∀ p q m l : ℤ, p ≠ 0 → q ≠ 0 →
      p / (Int.gcd p q : ℤ) * m - l * (q / (Int.gcd p q : ℤ)) = 1 →
      ∃ (X : Type) (_ : TopologicalSpace X),
        IsSeifertManifold 0 (Int.gcd p q)
            [(m : ℚ) / ((q / (Int.gcd p q : ℤ) : ℤ) : ℚ),
              -((l : ℚ) / ((p / (Int.gcd p q : ℤ) : ℤ) : ℚ))] X ∧
          Nonempty (↥(Knot.seifertLink p q ∅)ᶜ ≃ₜ ↥(TopManifold.boundary 3 X)ᶜ) :=
  sorry

end Manifold3
