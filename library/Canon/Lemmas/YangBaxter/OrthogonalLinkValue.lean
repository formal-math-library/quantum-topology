/-
The quantum invariant of the orthogonal groups and the invariant of a framed link.
-/
import Canon.Lemmas.MixedLemmas.YangBaxter.LinkValue

/-!
# The quantum invariant of `so_N` and framed links

The quantum `(so_N, V)` invariant `YangBaxter.orthogonalInvariant` of a link is the
Reshetikhin–Turaev invariant of the link for the quantum group of `so_N` and its vector
representation, with the framing corrected.

## Main results

* `MixedLemmas.VectorRep.isLinkValue_iff_orthogonalInvariant`
-/

open QuantumGroup QuantumInvariant YangBaxter Bialgebra.FRT

open scoped Manifold

namespace MixedLemmas.VectorRep

/-- **The quantum `(so_N, V)` invariant** of a closed braid is `q ^ (-(N - 1) e)` times the
Reshetikhin–Turaev invariant of the link with its blackboard framing, for the vector representation
of the quantum group of `so_N`; here `e` is the exponent sum of the braid. -/
theorem isLinkValue_iff_orthogonalInvariant {k : Type*} [Field k] {s : kˣ} (hs : ¬ IsOfFinOrder s)
    {odd : Bool} {n : ℕ}
    (hn : (ClassicalSeries.orthogonal odd).minParam ≤ n) {m r : ℕ}
    {w : List (Fin (r - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → ReshetikhinTuraev.Component w} (h : Braid.IsFramedClosure w L e)
    {a : Fin ((ClassicalSeries.orthogonal odd).dim n)} (ha : (a.rev : ℕ) = 0) (x : k) :
    let S := ClassicalSeries.orthogonal odd
    let q : kˣ := (s ^ (S.cartanDatum n).index) ^ S.scale
    IsLinkValue (S.cartanDatum n) s L
        (fun _ => FurtherTheory.ClassicalRMatrix.coordinate S n a) x ↔
      orthogonalInvariant (S.dim n) (q : k) r w =
        (q : k) ^ (-(((S.dim n : ℤ) - 1) * wordExponent w)) * x := by
  intro S q
  refine (isLinkValue_iff (S := S) nofun hn hs h ha x).trans (eq_comm.trans ?_)
  exact (mul_right_inj' (zpow_ne_zero _ q.ne_zero)).symm

end MixedLemmas.VectorRep
