import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.BraidValue
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.TripleCollapse

/-!
# The value of a letter at a family

For a family `S` on the strands of `n` nested cups the letter at the two outer positions has as
value two associators of merged chords, the exponential of `± π i` times the chord of the two
right strands, and two associators back; an inner letter has that value at the family of the
strands inside. This is the value at `S` of the series `letterValue` of the KZ associator, when
`S` is the family of chords divided by `2 π i`.

## Main definitions

* `Canon.Kontsevich.ClosedBraid.clusterPhi`: the associator of three clusters.
* `Canon.Kontsevich.ClosedBraid.letterOperator`: the value of a letter.
-/

noncomputable section

namespace Canon.Kontsevich.ClosedBraid

open NilpotentODE FiniteType.CupTree
open IsInfinitesimalBraidFamily (merge)

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {N m : ℕ}

/-- The associator of the merged chords of the clusters `0, 1` and `1, 2`; strands sent to `3` are
bare. -/
def clusterPhi (f : Fin N → Fin 4) (S : Fin N → Fin N → 𝔸) : 𝔸 :=
  phi (merge f S 0 1) (merge f S 1 2)

/-- The value at a family of the exchange of the two outer right strands. -/
def outerOperator (S : Fin ((m + 2) + (m + 2)) → Fin ((m + 2) + (m + 2)) → 𝔸) (b : Bool) : 𝔸 :=
  clusterPhi (blockMap 3 2 1 0 1) S * clusterPhi (blockMap 3 3 1 0 2) S *
    NormedSpace.exp ((((if b then Real.pi else -Real.pi : ℝ) : ℂ) * Complex.I) •
      S (rightStrand 0) (rightStrand 1)) *
    clusterPhi (blockMap 3 3 2 1 0) S * clusterPhi (blockMap 3 0 2 1 1) S

/-- The value of a letter at a family. -/
def letterOperator : ∀ {n : ℕ}, (Fin (n + n) → Fin (n + n) → 𝔸) → Fin (n - 1) → Bool → 𝔸
  | 0, _, i, _ => i.elim0
  | 1, _, i, _ => i.elim0
  | _ + 2, S, i, b => Fin.cases (outerOperator S b)
      (fun j => letterOperator (fun a c => S (innerEmb _ a) (innerEmb _ c)) j b) i

end Canon.Kontsevich.ClosedBraid
