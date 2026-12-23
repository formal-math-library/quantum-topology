import Canon.Other.Proofs.CharacterVariety.FockGoncharov.Lamination
import Canon.Other.Proofs.Skein.QuantumTrace.ClassicalTrace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The canonical pairings of laminations with the opposite moduli spaces

An integral A-lamination gives a function on the positive points of `X_{PSL₂,S}` and an integral
X-lamination one on the positive points of `A_{SL₂,S}`. Curves are followed from edge to edge
through their normal position: a loop gives the trace of a power of a product of shear and turn
matrices, and a curve between holes gives its lambda length by the Ptolemy relation.

## Main definitions

* `Canon.TriangleGluing.shearOfLambda`: the canonical map from `A` to `X`;
* `Canon.TriangleGluing.IntegralALamination.pairing`: the function of an A-lamination;
* `Canon.TriangleGluing.IntegralXLamination.pairing`: the function of an X-lamination.
-/

noncomputable section

namespace Canon.TriangleGluing

open scoped Classical

variable {E F : Type*} (G : TriangleGluing E F)

/-- The other side of the edge on a given side of a face. For a boundary edge it is the given
side itself, a default that is not meant. -/
def oppositeSide (p : F × Fin 3) : F × Fin 3 :=
  if h : ∃ q : F × Fin 3, q ≠ p ∧ G.side q.1 q.2 = G.side p.1 p.2 then h.choose else p

namespace NormalCurveSystem

variable {G} (l : G.NormalCurveSystem)

/-- A strand `((f, n), i)` is a curve entering the face `f` through its side `n` at the point
number `i`, counted from zero from vertex `n`. The strand that follows it: it turns left round
vertex `n`, ends at the opposite vertex, or turns right round vertex `n + 1`. -/
def next (s : (F × Fin 3) × ℕ) : Option ((F × Fin 3) × ℕ) :=
  if s.2 < l.corner (s.1.1, s.1.2 + 2) then some (G.oppositeSide (s.1.1, s.1.2 + 2), s.2)
  else if s.2 < l.corner (s.1.1, s.1.2 + 2) + l.spoke s.1 then none
  else some (G.oppositeSide (s.1.1, s.1.2 + 1),
    l.crossings (G.oppositeSide (s.1.1, s.1.2 + 1)) - (l.crossings s.1 - s.2))

/-- The strand met `k` steps after a given one, if the curve has not ended before. -/
def strandAt (s : (F × Fin 3) × ℕ) : ℕ → Option ((F × Fin 3) × ℕ)
  | 0 => some s
  | k + 1 => (strandAt s k).bind l.next

/-- The sides of faces through which a curve passes, in order, starting from a given strand. -/
def itinerary (s : (F × Fin 3) × ℕ) (k : ℕ) : Option (F × Fin 3) :=
  (l.strandAt s k).map Prod.fst

/-- The strand at the same point of the same curve, followed the other way. -/
def reverseStrand (s : (F × Fin 3) × ℕ) : (F × Fin 3) × ℕ :=
  (G.oppositeSide s.1, l.crossings s.1 - 1 - s.2)

/-- The number of steps after which a strand of a closed curve is met again. -/
def loopLength (s : (F × Fin 3) × ℕ) : ℕ := sInf {k | 0 < k ∧ l.strandAt s k = some s}

/-- The monodromy once around the closed curve through a strand at the point with coordinates
`X`: for each strand met, the matrix `diag (√X, 1/√X)` of the edge crossed times that of the
turn that follows. -/
def monodromy (X : PositivePoints E) (s : (F × Fin 3) × ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (((List.range (l.loopLength s)).filterMap (l.strandAt s)).map fun t =>
    Matrix.diagonal ![√(X.1 (G.side t.1.1 t.1.2)), (√(X.1 (G.side t.1.1 t.1.2)))⁻¹] *
      turnMatrix ℝ (decide (t.2 < l.corner (t.1.1, t.1.2 + 2)))).prod

/-- The lambda length of the rest of a curve that ends within `fuel` steps, given the lambda
lengths from its first end to the two vertices of the side it enters through, left one first: the
Ptolemy relation gives the one to the opposite vertex. -/
def arcLengthFrom (A : PositivePoints E) : ℕ → (F × Fin 3) × ℕ → ℝ × ℝ → ℝ
  | 0, _, _ => 0
  | fuel + 1, s, LR =>
    let W := (LR.1 * A.1 (G.side s.1.1 (s.1.2 + 1)) + LR.2 * A.1 (G.side s.1.1 (s.1.2 + 2))) /
      A.1 (G.side s.1.1 s.1.2)
    match l.next s with
    | none => W
    | some t =>
      arcLengthFrom A fuel t (if s.2 < l.corner (s.1.1, s.1.2 + 2) then (LR.1, W) else (W, LR.2))

variable [Fintype F]

/-- All strands of the system. -/
def strands : Finset ((F × Fin 3) × ℕ) :=
  Finset.univ.biUnion fun p => (Finset.range (l.crossings p)).image (Prod.mk p)

/-- The strands of the closed curves: those that are met again. -/
def loopStrands : Finset ((F × Fin 3) × ℕ) :=
  l.strands.filter fun s => ∃ k, 0 < k ∧ l.strandAt s k = some s

/-- The strands of the closed curves parallel to the one through a given strand: those whose
itinerary is a shift of that of the strand or of that of its reverse. -/
def loopClass (s : (F × Fin 3) × ℕ) : Finset ((F × Fin 3) × ℕ) :=
  l.loopStrands.filter fun t => ∃ k, l.itinerary t = (fun j => l.itinerary s (k + j)) ∨
    l.itinerary t = fun j => l.itinerary (l.reverseStrand s) (k + j)

/-- The number of parallel copies of the closed curve through a strand: the number of strands
with the same itinerary. -/
def multiplicity (s : (F × Fin 3) × ℕ) : ℕ :=
  (l.loopStrands.filter fun t => l.itinerary t = l.itinerary s).card

/-- The product over the classes of parallel closed curves, each with its number `k` of copies,
of the trace of the `k`-th power of the monodromy; this trace is the same for all strands of a
class and is written as their mean, so that no strand has to be chosen. -/
def loopsValue (X : PositivePoints E) : ℝ :=
  ∏ C ∈ l.loopStrands.image l.loopClass,
    (∑ s ∈ C, (l.monodromy X s ^ l.multiplicity s).trace) / C.card

/-- The lambda length of the curve that starts by the `j`-th segment from the vertex opposite to
the side `p`. -/
def arcLength (A : PositivePoints E) (p : F × Fin 3) (j : ℕ) : ℝ :=
  l.arcLengthFrom A l.strands.card (l.reverseStrand (p, l.corner (p.1, p.2 + 2) + j))
    (A.1 (G.side p.1 (p.2 + 1)), A.1 (G.side p.1 (p.2 + 2)))

/-- The product of the lambda lengths of the curves that join holes; each curve is met from both
of its ends, hence the square roots. -/
def arcsValue (A : PositivePoints E) : ℝ :=
  ∏ p, ∏ j ∈ Finset.range (l.spoke p), √(l.arcLength A p j)

end NormalCurveSystem

variable [Fintype F]

/-- The canonical map `A_{SL₂,S} → X_{PSL₂,S}` on positive points: the cross ratio at an edge,
which is the product over its two sides `(f, n)` of `A(f, n + 1) / A(f, n + 2)`.


-/
def shearOfLambda (A : PositivePoints E) : PositivePoints E :=
  ⟨fun e => ∏ p ∈ G.incidenceFinset e,
      A.1 (G.side p.1 (p.2 + 1)) / A.1 (G.side p.1 (p.2 + 2)),
    fun _ => Finset.prod_pos fun _ _ => div_pos (A.2 _) (A.2 _)⟩

variable {G}

/-- The canonical function `I_A(l)` of an integral A-lamination on the positive points of
`X_{PSL₂,S}`, in edge coordinates `X`. A class of `k` parallel loops contributes the trace of
the `k`-th power of its monodromy, and the curve of weight `w` around a hole the `w`-th power of
the eigenvalue on the framing line, which is the product of `√X` over the ends of edges at the
hole.


-/
def IntegralALamination.pairing (l : G.IntegralALamination) (X : PositivePoints E) : ℝ :=
  l.toNormalCurveSystem.loopsValue X *
    ∏ p : F × Fin 3, √(X.1 (G.side p.1 p.2)) ^ l.weight (G.holeAt p)

/-- The canonical function `I_X(l)` of an integral X-lamination on the positive points of
`A_{SL₂,S}`, in edge coordinates `A`. When all holes are oriented by the surface, a class of `k`
parallel loops contributes the positive trace of the `k`-th power of its monodromy and each curve
between holes its lambda length; reversed holes are reached by equivariance under `(ℤ/2)ⁿ`.


-/
def IntegralXLamination.pairing [Fintype E] (l : G.IntegralXLamination) (A : PositivePoints E) :
    ℝ :=
  let B := G.decorationAction l.reversed A
  l.toNormalCurveSystem.loopsValue (G.shearOfLambda B) * l.toNormalCurveSystem.arcsValue B *
    ∏ e, B.1 e ^ l.edgeArc e

end Canon.TriangleGluing

end
