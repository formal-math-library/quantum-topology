/-
Rank one for the quantum trace on the idempotents of the paths of alcove diagrams.
-/
import Canon.Lemmas.VerlindeSL.AlcoveIdemCompression
import Canon.Lemmas.VerlindeSL.AlcoveIdemOrthogonal
import Canon.Lemmas.VerlindeSL.AlcoveRetract
import Canon.Lemmas.VerlindeSL.DetShift
import Canon.Lemmas.VerlindeSL.RankOneAlcove

/-!
# The idempotents of the paths of alcove diagrams have rank one

Let `q ^ 2` have order `l > n ≥ 2`. The idempotents `VerlindeSL.alcoveIdem` of the paths of
alcove diagrams of `SL_n` on the comodules of words satisfy the hypotheses of
`VerlindeSL.isRankOne_heckeEnd_alcove`: the element of the empty path is `1`, the element of a
path followed by a step is the element of the path times a polynomial in the Jucys–Murphy
element of the last strand (`VerlindeSL.exists_alcoveElt_succ`), they are idempotents
(`VerlindeSL.alcoveIdem_comp_self`) that compress the Hecke algebra to scalars
(`VerlindeSL.alcoveIdem_comp_heckeEnd_comp`), two paths to one diagram give isomorphic images
(`VerlindeSL.exists_alcoveIdem_iso`), and every rectangle with `n` rows has a path whose
idempotent factors through the unit comodule as a retraction
(`VerlindeSL.exists_unit_retract_alcoveIdem_of_rect`). Hence the idempotents of all paths of
alcove diagrams have rank one for the quantum trace (`VerlindeSL.isRankOne_alcoveIdem`): they
are not negligible and compress every endomorphism of the words to a scalar modulo negligible
endomorphisms.
-/

open CategoryTheory QuantumGroup KazhdanWenzl TraceRankOne

namespace VerlindeSL

variable {q : ℂˣ} {n l : ℕ}

/-- **Rank one on the paths of alcove diagrams.** If `q ^ 2` has order `l > n ≥ 2`, the
idempotent on words of every path of alcove diagrams of `SL_n` has rank one for the quantum
trace. -/
theorem isRankOne_alcoveIdem (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l) (m : ℕ)
    (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ) :
    IsRankOne (quantumTraceB (OqSL.wordComodule q n m)) (alcoveIdem q n l m μ s) := by
  refine isRankOne_heckeEnd_alcove (by omega) hl hnl (alcoveElt q n l) (alcoveIdem_zero q n l)
    (alcoveIdem_comp_self hl hnl) (fun m μ ν h s => ?_) (alcoveIdem_comp_heckeEnd_comp hl hnl)
    (exists_alcoveIdem_iso hn hl hnl)
    (exists_unit_retract_alcoveIdem_of_rect (by omega) hl hnl) m μ s
  obtain ⟨Q, hQ, hs⟩ := exists_alcoveElt_succ q n
    (sq_ne_one_of_one_lt_orderOf (by omega)) l m μ ν h
  exact ⟨Q, hQ, congrArg _ (hs s)⟩

end VerlindeSL
