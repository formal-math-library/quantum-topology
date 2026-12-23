/-
Proof of the mutation invariance of 2-parallels.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Absorption
import Canon.Lemmas.LinkPoly.HomflyMap
import Canon.Lemmas.LinkPoly.HomflyScalars
import Canon.Lemmas.LinkPoly.Mutation.Parallel.WritheShift
import Canon.Lemmas.LinkPoly.Mutation.ParallelCable
import Canon.Lemmas.LinkPoly.Mutation.Polynomials
import Canon.LinkPoly.Mutation.Statements

/-!
# HOMFLY-PT polynomials of 2-parallels of mutant knots

* `LinkPoly.homfly_twoParallel_eq_of_isMutant_proved`: two mutant knots have 2-parallels with one
  HOMFLY-PT polynomial.

Route: Lickorish and Lipson's argument on diagrams.  Mutant knots have codes of any given writhe
that differ by turning a disc, and the 2-parallel with linking number the writhe is the 2-cable
(`Knot.Link.IsMutant.exists_discMutation_writhe`).  With the circle of the disc drawn, the cable
is glued from an inside and an outside with eight marks; layered insides of one type act as one
functional, the twists of the groups are absorbed by the doubled code, and a finite check finds
for every pairing a type that the turn keeps (`LinkPoly.Mutation.homflyValue_cable_two_eq`).
This is done over a ring with a point where `a = 1` and `z = 0`, and mapped to Laurent
polynomials.
-/

open scoped Manifold
open LaurentPolynomial

namespace LinkPoly

/-- Mutant knots have 2-parallels with one HOMFLY-PT polynomial.

Route: Lickorish and Lipson, *Polynomials of 2-cable-like links*, on diagrams.
`Knot.Link.IsMutant.exists_discMutation_writhe` gives codes differing by turning a disc, and
`LinkPoly.Mutation.homflyValue_cable_two_eq` compares their 2-cables over a ring with a point where
`a = 1` and `z = 0`.  Within it, skein theory writes the doubled disc by layered tangles, which
have the value of their turn if the turn keeps their type (`turnFixed_of_sameType`,
`value_turnBy_eq_of_sameType`), and the crossings of two parallel strands are absorbed
(`absorbs_doubled`, `value_eq_of_turnFixed`).  `Homfly.polynomial_eq_homflyValue` carries the values
to the polynomials. -/
theorem homfly_twoParallel_eq_of_isMutant_proved
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : K.IsMutant K') (n : ℤ)
    (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hL : Knot.IsParallelLink (Manifold.sphereOrientation 3) n K L)
    (hL' : Knot.IsParallelLink (Manifold.sphereOrientation 3) n K' L') :
    Homfly.polynomial L' = Homfly.polynomial L := by
  obtain ⟨M, M', P, o, P', o', μ, hM, hM', hP, hP', hcurl, hcar, hw, hw'⟩ :=
    h.exists_discMutation_writhe n
  obtain ⟨oE, hoE⟩ := P.exists_orientation_cable_const o 2
  obtain ⟨oE', hoE'⟩ := P'.exists_orientation_cable_const o' 2
  have hS : P.IsDiagramOfSphere o K := ⟨M, hM, hP⟩
  have hS' : P'.IsDiagramOfSphere o' K' := ⟨M', hM', hP'⟩
  obtain ⟨R, hR, hD, a, z, δ, hδ, hδ0, hz, ⟨e, hea, hez, hed⟩, φ, hφa, hφz⟩ :=
    exists_homflyScalars
  have hrel : T 1 * φ δ = ((Homfly.laurentV⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) -
      ((Homfly.laurentV⁻¹⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) := by
    rw [← hφz, ← map_mul, hδ, map_sub, ← hφa, ← map_inv]
    rfl
  rw [Homfly.polynomial_eq_homflyValue hrel L (hS.cable_of_isParallelLink hoE (hw.symm ▸ hL)),
    Homfly.polynomial_eq_homflyValue hrel L' (hS'.cable_of_isParallelLink hoE' (hw'.symm ▸ hL')),
    ← hφz, ← hφa, ← Descent.homflyValue_map, ← Descent.homflyValue_map,
    Mutation.homflyValue_cable_two_eq hδ hδ0 hz e hea hez hed μ o o' hcar hP.numComponents_eq
      hP'.numComponents_eq oE oE' hoE hoE']

end LinkPoly
