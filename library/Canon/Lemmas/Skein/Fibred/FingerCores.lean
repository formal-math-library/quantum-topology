/-
The centre lines of the finger of three strands with two pairs of turn-backs, unwrapped.
-/
import Canon.Lemmas.Skein.TwoStrand.Cores

/-!
# The cores of the finger in unwrapped coordinates

Three parallel strands `out`, `inn`, `far` of which `out` and `inn` run once round a hole and
come back, with the pair `out`, `inn` replaced by its turn-backs over a zone `A` and the pair
`far`, `inn` by its turn-backs over a zone `B`, form one strand `far` with a thin finger.  This
file records the centre lines of this configuration in coordinates `p = (y, X, W)` in which the
way round the hole is unwrapped: `y` is the height along the strands, with period `P` round the
hole, cut in the gap of the zone `A`; `X` is the position across and `W` the depth.

## Main definition

* `Skein.Fibred.fingerCores s μ a P`.
-/

open Set

noncomputable section

namespace Skein.Fibred

/-- **The cores of the finger in unwrapped coordinates** `p = (y, X, W)`: the lines `far`
(`X = 3 s`, `W = 0`), `inn` (`X = 0`, `W = 4 s`) and `out` (`X = -3 s`, `W = 0`) outside the
zone `B` (the heights `[a/8, 7a/8]`) and the zone `A` (the heights `[-7a/8, -a/8]`, seen again
at `[P - 7a/8, P - a/8]`), together with the centre lines of the turn-backs of `far` and `inn`
in the zone `B` and of `out` and `inn` in the zone `A` — the upper half of the latter at the
bottom of the unwrapped picture, the lower half at its top — in the tilted planes through the
two lines of each pair. -/
def fingerCores (s μ a P : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 1 = 3 * s ∧ p 2 = 0 ∧ 3 * a / 8 ≤ |p 0 - a / 2|} ∪
  {p | p 1 = 0 ∧ p 2 = 4 * s ∧ 3 * a / 8 ≤ |p 0 - a / 2| ∧ -(a / 8) ≤ p 0 ∧
    p 0 ≤ P - 7 * a / 8} ∪
  {p | p 1 = -(3 * s) ∧ p 2 = 0 ∧ -(a / 8) ≤ p 0 ∧ p 0 ≤ P - 7 * a / 8} ∪
  (fun q : EuclideanSpace ℝ (Fin 3) =>
      (!₂[a / 2 + q 0, 3 * s / 2 + 3 / 5 * q 1, 2 * s - 4 / 5 * q 1] :
        EuclideanSpace ℝ (Fin 3))) '' TwoStrand.turnBackCores (5 * s / 2) μ (3 * a / 8) ∪
  (fun q : EuclideanSpace ℝ (Fin 3) =>
      (!₂[-(a / 2) + q 0, -(3 * s / 2) + 3 / 5 * q 1, 2 * s + 4 / 5 * q 1] :
        EuclideanSpace ℝ (Fin 3))) ''
    (TwoStrand.turnBackCores (5 * s / 2) μ (3 * a / 8) ∩ {q | 0 < q 0}) ∪
  (fun q : EuclideanSpace ℝ (Fin 3) =>
      (!₂[P - a / 2 + q 0, -(3 * s / 2) + 3 / 5 * q 1, 2 * s + 4 / 5 * q 1] :
        EuclideanSpace ℝ (Fin 3))) ''
    (TwoStrand.turnBackCores (5 * s / 2) μ (3 * a / 8) ∩ {q | q 0 < 0})

end Skein.Fibred
