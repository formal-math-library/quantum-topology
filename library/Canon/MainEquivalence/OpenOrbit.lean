import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineAction
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Open orbits in affine schemes

Let an affine group `G = Spec H` act on an affine scheme `Spec R`, let `v` be a point of it over the
ground field and `I` a stable ideal of `R`.  The orbit map takes `g` to `g v`.  The orbit is the
complement of the zeros of `I`, with the stabiliser `P`, if `P` consists of the points that fix `v`
and the orbit map is a flat covering of this complement.  An example is the cone of the highest
weight vectors of a representation, without its vertex.  There the orbit map has sections over open
pieces.  In general it has none: the squares of the units act on the line, and the orbit of `1` is
the line without its origin, but a unit is not locally a square.

## Main definitions

* `MainEquivalence.orbitMap c v`: the orbit map, on functions.
* `MainEquivalence.IsStabiliser c v π`: the stabiliser is the subgroup of `π`.
* `MainEquivalence.IsOpenOrbit c v π I`: the orbit is the complement of the zeros of `I`, with
  stabiliser the subgroup of `π`.
-/

noncomputable section

universe u

open SatakeTheory.DerivedFoundations
open scoped TensorProduct

namespace MainEquivalence

variable {k H R P : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing P] [HopfAlgebra k P]

/-- The orbit map `g ↦ g v` of a point `v`, as a map of functions. -/
def orbitMap (c : AffineCoaction k H R) (v : R →ₐ[k] k) : R →ₐ[k] H :=
  translate c.coact (AlgHom.id k H) ((Algebra.ofId k H).comp v)

/-- The stabiliser of `v` is the closed subgroup of `π`. -/
structure IsStabiliser (c : AffineCoaction k H R) (v : R →ₐ[k] k) (π : H →ₐc[k] P) : Prop where
  surjective : Function.Surjective π
  /-- The subgroup fixes `v`. -/
  comp_orbitMap : (π : H →ₐ[k] P).comp (orbitMap c v) = (Algebra.ofId k P).comp v
  /-- The points that fix `v` lie in the subgroup. -/
  exists_comp_eq {A : Type u} [CommRing A] [Algebra k A] {g : H →ₐ[k] A}
    (hg : g.comp (orbitMap c v) = (Algebra.ofId k A).comp v) :
    ∃ p : P →ₐ[k] A, p.comp (π : H →ₐ[k] P) = g

/-- The orbit of `v` is the complement of the zeros of the stable ideal `I`, and the stabiliser of
`v` is the closed subgroup of `π`.  The orbit map is flat and its image is this complement, so that
the orbit is the quotient of the group by the stabiliser in the flat topology. -/
structure IsOpenOrbit (c : AffineCoaction k H R) (v : R →ₐ[k] k) (π : H →ₐc[k] P)
    (I : Ideal R) : Prop extends IsStabiliser c v π where
  /-- The ideal is stable. -/
  coact_mem {r : R} (hr : r ∈ I) :
    c.coact r ∈ I.map (Algebra.TensorProduct.includeRight : R →ₐ[k] H ⊗[k] R)
  /-- The ideal is the unit ideal at `v`. -/
  map_eq_top : I.map v = ⊤
  /-- The orbit map is flat. -/
  flat_orbitMap : (orbitMap c v).toRingHom.Flat
  /-- The points where the ideal is not zero lie in the orbit. -/
  mem_range {q : PrimeSpectrum R} (hq : ¬ I ≤ q.asIdeal) :
    q ∈ Set.range (PrimeSpectrum.comap (orbitMap c v).toRingHom)

end MainEquivalence

end
