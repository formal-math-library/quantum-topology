/-
A stage failing the final test has a step named by a short vector.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Competitor
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Indecomposable
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.DoubleNormal
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LeastExists
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.ShortStep
import Canon.Lemmas.NormalSurfaces.Knottedness.LeastRun

/-!
# A step exists

A good stage that fails the final test has a best surface, and as the weight of that surface is
indecomposable a short vector names the cut along its double with any purge data for it.  So what
some passing data give for each such cut is the result of some step by a short vector.

## Main results

* `PatternedComplex.IsGoodStage.exists_short_step`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Pattern

variable {C : PatternedComplex}

/-- **A step by a short vector**: on a good stage failing the test it has any property of the
results of passing short data for the cuts along doubles of best surfaces. -/
theorem IsGoodStage.exists_short_step (hG : C.IsGoodStage)
    {Good : PatternedComplex → Prop}
    (hpurge : ∀ (P Q : C.Pattern) s, P.IsBestSurface s → Q.IsDouble P → Q.IsNormal →
      ∀ m, Q.IsCompressedBy m → ∃ p C', m.purgeTable p = some C'.table ∧
        (∀ a, (∃ r ∈ p, a ∈ r.node ∨ a ∈ r.out) → ∃ e, Q.cutCode e = a) ∧
        (writePurgeData p).length ≤ 12 * m.coreCodes.length ∧ Good C')
    (hfail : ¬ C.PassesEndTest) :
    ∃ v C', v.length ≤ stepBound.eval C.size ∧ (∀ x ∈ v, x < 2 ^ stepBound.eval C.size) ∧
      stepTable C.table v = some C'.table ∧ Good C' := by
  obtain ⟨P₀, hP₀⟩ := hG.exists_isLeastSurface hfail
  obtain ⟨P, s, hbest⟩ := exists_isBestSurface hP₀ (hP₀.isNormal hG)
  have hN := hbest.isNormal
  have hd : (Carrier.blow (solvesMatching_carrierWeight hN).two_mul).IsDouble P := by
    have := Carrier.isDouble_blow (solvesMatching_carrierWeight hN)
    rwa [hN.blow_carrier] at this
  obtain ⟨v, t, hv, hb, hstep, C', rfl, hok⟩ := hN.exists_short_step hG.spherical
    (hbest.isIndecomposable_carrierWeight hG hN) (Ok := fun t => ∃ C', C'.table = t ∧ Good C')
    fun m hm => by
      obtain ⟨p, C', htab, hcode, hlen, hgood⟩ := hpurge P _ s hbest hd (hd.isNormal hN) m hm
      exact ⟨p, _, htab, ⟨C', rfl, hgood⟩, hcode, hlen⟩
  exact ⟨v, C', hv, hb, hstep, hok⟩

end NormalSurfaces.Knottedness.PatternedComplex
