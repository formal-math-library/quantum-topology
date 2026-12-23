/-
The values of webs of the half-plane kill the interior relators.
-/
import Canon.Lemmas.Skein.SLnCounit.InteriorBallMoves
import Canon.Lemmas.Skein.SLnCounit.InteriorSinkSourceRelation

/-!
# The interior relations for the values of webs

The crossing, twist and trivial knot relations and the relation of a sink next to a source hold
for the values of stated webs of the half-plane, so the linear extension of the values vanishes
on the interior relators.

## Main results

* `Skein.SLnCounit.sum_webVal_eq_zero_of_mem_interiorRelators`: the four relations together.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace Skein.SLnCounit

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] (v : Rˣ)

/-- **The values of webs kill the interior relators.** -/
theorem sum_webVal_eq_zero_of_mem_interiorRelators (hn : 2 ≤ n)
    {c : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n →₀ R}
    (hc : c ∈ FramedWeb.interiorRelators n Skein.halfPlaneOrientation (v ^ 2)) :
    (c.sum fun W r => r * webVal v W) = 0 := by
  show Finsupp.linearCombination R (webVal v) c = 0
  rcases hc with ((⟨W, h, rfl⟩ | ⟨W, h, rfl⟩) | ⟨W, h, rfl⟩) | ⟨W₀, W, h, rfl⟩ <;>
    simp only [map_sub, map_sum, Finsupp.linearCombination_single, smul_eq_mul, one_mul]
  exacts [sum_webVal_eq_zero_of_crossing v hn h, sum_webVal_eq_zero_of_twist v hn h,
    sum_webVal_eq_zero_of_unknot v hn h, sum_webVal_eq_zero_of_sinkSource v hn h]

end Skein.SLnCounit

end
