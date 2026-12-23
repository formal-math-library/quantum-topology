/-
A certificate vector for one step, polynomial in the darts of the stage.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.CarrierSize
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.StepVector
import Canon.Lemmas.NormalSurfaces.Knottedness.CoreBound

/-!
# A short vector for one step

A normal surface with indecomposable weight has a carrier with at most as many points as the square
of the darts, and the core of the cut along its double has polynomially many codes. So when the
data of a purge write no more than a few numbers for each code of the core, the step is named
by a vector whose length and bits are polynomial in the darts of the stage.

## Main definitions

* `Knottedness.stepBound`: the polynomial.

## Main results

* `PatternedComplex.Pattern.IsNormal.exists_short_step`.
-/

namespace NormalSurfaces.Knottedness

open Polynomial

/-- The bound on length and bits of the vector of a step, in the darts of the stage. -/
noncomputable def stepBound : ℕ[X] :=
  X + 3 * X ^ 2 + 36 * ((2 * X + X ^ 2) * X) + (X ^ 2 * (X ^ 2 + 3) + X ^ 2 + X + 4)

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} {P : C.Pattern}

/-- **A short vector for a step**: when every compressed description of the double of a normal
surface with indecomposable weight has data of a purge, written with at most twelve numbers for
each code of the core, some short vector makes the step that purge. -/
theorem IsNormal.exists_short_step (h : P.IsNormal) (hC : C.IsSpherical)
    (hind : (carrier h).IsIndecomposable (carrierWeight h)) {Ok : DartTable → Prop}
    (hdata : ∀ m, (Carrier.blow (solvesMatching_carrierWeight h).two_mul).IsCompressedBy m →
      ∃ p t, m.purgeTable p = some t ∧ Ok t ∧
        (∀ a, (∃ r ∈ p, a ∈ r.node ∨ a ∈ r.out) → ∃ e,
          (Carrier.blow (solvesMatching_carrierWeight h).two_mul).cutCode e = a) ∧
        (writePurgeData p).length ≤ 12 * m.coreCodes.length) :
    ∃ v t, v.length ≤ stepBound.eval C.size ∧ (∀ x ∈ v, x < 2 ^ stepBound.eval C.size) ∧
      stepTable C.table v = some t ∧ Ok t := by
  obtain ⟨m, hm, hN, hvec⟩ :=
    CarrierVector.exists_short_stepVector h hind (sum_carrier_count_le h hC)
  obtain ⟨p, t, htab, hok, hp, hlen⟩ := hdata m hm
  obtain ⟨v, hv, hb, hs⟩ := hvec p hp
  have hcore : m.coreCodes.length ≤ 3 * ((2 * C.size + C.size ^ 2) * C.size) :=
    (hm.length_coreCodes_le (h.isEdgeOnce_carrier.blow _)).trans
      (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ (Nat.add_le_add_left hN _)))
  refine ⟨v, t, hv.trans ?_, fun x hx => (hb x hx).trans_le (Nat.pow_le_pow_right two_pos ?_),
    hs.trans htab, hok⟩ <;>
    simp only [stepBound, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] <;> omega

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
