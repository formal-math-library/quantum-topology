import Canon.Other.Proofs.Braid.LabelledClosure
import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Lemmas.Braid.Word.BandGenerator
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The model links of Seifert manifolds over an oriented base

The closure of a pure braid: the strand at `0` is the centre, each chain is a run of strands, the
first linked once with the centre and each with the next, and each of the handles is a pair of
strands whose loops round the centre enter by their commutator, so that with the centre they make
Borromean rings. The centre and the handles are framed zero and a chain by its integers.

## Main definitions

* `Canon.chainMatrix`: the matrix whose first column is the continued fraction of a chain;
* `Canon.BraidGroup.seifertBraid`: the braid;
* `Canon.SpatialFramedLink.IsSeifertModel`: the framed link.
-/

noncomputable section

namespace Canon

/-- The product of the matrices `!![c, -1; 1, 0]`: its first column `(P, Q)` has
`P / Q = c₁ - 1 / (c₂ - ⋯)`. -/
def chainMatrix (l : List ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (l.map fun c => !![c, -1; 1, 0]).prod

/-- The number of strands of the model: the centre, the chains and two for each handle. -/
def seifertStrands (cs : List (List ℤ)) (h : ℕ) : ℕ :=
  1 + cs.flatten.length + 2 * h

/-- The framings of the model, by position. -/
def seifertFraming (cs : List (List ℤ)) (p : ℕ) : ℤ :=
  ((0 : ℤ) :: cs.flatten).getD p 0

namespace BraidGroup

variable (n : ℕ)

/-- The clasps of a chain of `l` strands at the positions after `o`, the first with the centre. -/
def chainBraid (o l : ℕ) : BraidGroup n :=
  ((List.range l).map fun j => natBand n (if j = 0 then 0 else o + j) (o + j + 1) ^ 2).prod

/-- The clasps of all chains, the first beginning after the position `o`. -/
def chainsBraid : List (List ℤ) → ℕ → BraidGroup n
  | [], _ => 1
  | c :: cs, o => chainBraid n o c.length * chainsBraid cs (o + c.length)

/-- The commutators of the handles, the first at the positions after `o`. -/
def handlesBraid : ℕ → ℕ → BraidGroup n
  | 0, _ => 1
  | h + 1, o => natBand n 0 (o + 1) ^ 2 * natBand n 0 (o + 2) ^ 2 *
      (natBand n 0 (o + 1) ^ 2)⁻¹ * (natBand n 0 (o + 2) ^ 2)⁻¹ * handlesBraid h (o + 2)

/-- The pure braid of the model. -/
def seifertBraid (cs : List (List ℤ)) (h : ℕ) : BraidGroup (seifertStrands cs h) :=
  chainsBraid _ cs 0 * handlesBraid _ h cs.flatten.length

end BraidGroup

/-- The framed link is, framings apart, the closure of the model braid with its components
numbered by the positions through `e`, and its framing numbers are those of the model. -/
def SpatialFramedLink.IsSeifertModel (L : SpatialFramedLink) (cs : List (List ℤ)) (h : ℕ)
    (e : Fin (seifertStrands cs h) ≃ Fin L.numComponents) : Prop :=
  (∃ (φ : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
    (hφ : ∀ i, IsFraming (L.curve i) (φ i)),
      (BraidGroup.seifertBraid cs h).IsLabelledClosure ⟨L.toLink, φ, hφ⟩ e) ∧
    ∀ p, L.framingNumber (e p) = seifertFraming cs p

end Canon

end
