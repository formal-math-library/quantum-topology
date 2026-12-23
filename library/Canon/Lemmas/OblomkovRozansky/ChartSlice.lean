import Canon.OblomkovRozansky.FreeHilbert

/-!
# Slices on the charts of the free flag Hilbert scheme

The charts of the stable locus are the loci where a chart minor is nonzero.  The Borel subgroup acts
freely on each of them: every orbit meets the slice of the triples whose matrix of word vectors is
lower unitriangular in one point, and one element of the group leads there.

## Main results

* `OblomkovRozansky.evalAt_chartMinor_ne_zero_iff`: the Borel subgroup acts freely on a chart, with
  a slice.
* `OblomkovRozansky.mem_stableLocus_iff_exists_chartMinor`: the charts cover the stable locus.
-/

open Matrix MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ}

/-- **The Borel subgroup acts freely on a chart, with a slice.**  The minor of `w` is nonzero at
`(X, Y, v)` exactly when one and only one `b` in `B` carries the triple to `(b X b⁻¹, b Y b⁻¹, b v)`
for which the vectors of the words `w` form a lower unitriangular matrix. -/
theorem evalAt_chartMinor_ne_zero_iff (p : FreeTriple n) (w : Fin n → List (Fin 2)) :
    evalAt p (chartMinor w) ≠ 0 ↔ ∃! b : borelSubgroup n, IsLowerUnitriangular
      (wordMatrix (conj (b : GL (Fin n) ℂ) p.pair) ((b : GL (Fin n) ℂ).1 *ᵥ p.v) w) := by
  rw [evalAt_chartMinor]
  constructor
  · intro h
    obtain ⟨g, ⟨hg, hslice⟩, huniq⟩ := existsUnique_conj_isLowerUnitriangular h.isUnit
    exact ⟨⟨g, hg⟩, hslice, fun b hb => Subtype.ext (huniq b ⟨b.2, hb⟩)⟩
  · rintro ⟨b, hb, -⟩ h
    have h₁ := cornerMinors_wordMatrix_conj (Z := p.pair) (v := p.v) b.2 w
    rw [h, mul_zero, cornerMinors, Finset.prod_eq_one fun i _ => hb.cornerMinor i] at h₁
    exact one_ne_zero h₁

/-- The charts cover the stable locus and nothing more. -/
theorem mem_stableLocus_iff_exists_chartMinor (p : FreeTriple n) :
    p ∈ stableLocus n ↔ ∃ w, evalAt p (chartMinor w) ≠ 0 := by
  refine ⟨fun h => ?_, fun ⟨w, hw⟩ => ?_⟩
  · obtain ⟨w, hw⟩ := (mem_stableLocus_iff_exists_chart p).1 h
    exact ⟨_, hw⟩
  · rw [evalAt_chartMinor] at hw
    exact isCyclic_of_isUnit_cornerMinors hw.isUnit

end OblomkovRozansky
