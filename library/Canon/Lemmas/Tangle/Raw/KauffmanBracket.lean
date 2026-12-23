/-
The Kauffman bracket of a raw code of a tangle diagram.
-/
import Canon.Tangle.KauffmanBracket
import Canon.Lemmas.Tangle.Raw.Basic

/-!
# The Kauffman bracket of a raw code

The resolutions of a diagram code, their curves and the brackets `TangleB.PD.bracket` and
`TangleB.PD.normalizedBracket`, stated for raw codes.  The constructions used in the proofs about
the bracket (renaming end points, adding crossings and cups at the boundary) produce raw codes;
the definitions here are those of `Canon.Tangle.KauffmanBracket` word for word, and the two agree
on the raw code of a diagram code by definition.

## Main definitions

* `TangleB.RawPD.bracket`, `TangleB.RawPD.normalizedBracket`: the brackets of a raw code.
* `TangleB.PD.bracket_toRaw`, `TangleB.PD.normalizedBracket_toRaw`: the brackets of a diagram code
  are those of its raw code.
-/

namespace TangleB

namespace RawPD

variable {a b : ℕ}

/-- A resolution of a raw code chooses one of the two resolutions at every crossing: `false` is
the `0`-resolution and `true` the `1`-resolution. -/
abbrev State (D : RawPD a b) : Type := D.Crossing → Bool

/-- The resolution `s` at the crossings, as a pairing of the four ends at each crossing: the
`0`-resolution joins each end of the strand in front to the next end clockwise, the
`1`-resolution to the next end counterclockwise. -/
def smooth (D : RawPD a b) (s : D.State) (x : D.Crossing × ZMod 4) : D.Crossing × ZMod 4 :=
  if D.isOver x = s x.1 then (x.1, x.2 + 1) else (x.1, x.2 - 1)

/-- The pairs of ends that are joined by the arcs replacing the crossings in the resolution `s`:
two pairs at each crossing, one containing the end `0` and one containing the end `2`. -/
def joins (D : RawPD a b) (s : D.State) : List (D.Dart × D.Dart) :=
  (List.finRange D.numCrossings).flatMap fun c =>
    [(Sum.inl (c, 0), Sum.inl (D.smooth s (c, 0))),
      (Sum.inl (c, 2), Sum.inl (D.smooth s (c, 2)))]

/-- The curves of the resolution `s`: the arcs of the raw code joined, one pair of ends after
the other, wherever an arc of the resolution replaces a crossing; the pairing that is left, and
the number of closed curves. -/
def resolve (D : RawPD a b) (s : D.State) : (D.Dart → D.Dart) × ℕ :=
  (D.joins s).foldl TemperleyLiebB.joinStep (D.edge, D.loops)

/-- The end point at the other end of the curve of the resolution `s` that starts at the end
point `p`; the value `p` stands for the case that it ends at a crossing. -/
def partner (D : RawPD a b) (s : D.State) (p : Fin a ⊕ Fin b) : Fin a ⊕ Fin b :=
  Sum.elim (fun _ => p) id ((D.resolve s).1 (Sum.inr p))

/-- The number of closed curves of the resolution `s`. -/
def numCircles (D : RawPD a b) (s : D.State) : ℕ :=
  (D.resolve s).2

/-- The crossingless pairing of the end points by the curves of the resolution `s`, when these
curves do not cross each other. -/
def pairing (D : RawPD a b) (s : D.State) (h : TemperleyLiebB.IsDiagram (D.partner s)) :
    TemperleyLiebB.Diagram a b :=
  ⟨D.partner s, h⟩

/-- The bracket `⟨D⟩` of a raw code: the sum over all resolutions `s` of the crossings of
`(-q⁻¹) ^ i * (q + q⁻¹) ^ j` times the pairing of the end points by the arcs of `s`, where `i`
is the number of crossings that get the `1`-resolution and `j` the number of closed curves of
`s`.  A resolution whose arcs pair the end points in a way that is not crossingless contributes
zero; this does not happen for a planar raw code. -/
noncomputable def bracket (D : RawPD a b) : TemperleyLiebB.Diagram a b →₀ LaurentPolynomial ℤ :=
  ∑ s : D.State,
    if h : TemperleyLiebB.IsDiagram (D.partner s) then
      Finsupp.single (D.pairing s h)
        ((-LaurentPolynomial.T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
          (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ D.numCircles s)
    else 0

/-- The number `y(D)` of crossings of an oriented raw code whose `0`-resolution respects the
orientation. -/
def yCount (D : RawPD a b) (o : D.Orientation) : ℕ :=
  (Finset.univ.filter fun c : D.Crossing => ∀ i : ZMod 4,
    o.out (Sum.inl (D.smooth (fun _ => false) (c, i))) = !o.out (Sum.inl (c, i))).card

/-- The number `x(D)` of crossings of an oriented raw code whose `1`-resolution respects the
orientation. -/
def xCount (D : RawPD a b) (o : D.Orientation) : ℕ :=
  (Finset.univ.filter fun c : D.Crossing => ∀ i : ZMod 4,
    o.out (Sum.inl (D.smooth (fun _ => true) (c, i))) = !o.out (Sum.inl (c, i))).card

/-- The normalised bracket `K(D) = (-1) ^ x(D) * q ^ (2 * x(D) - y(D)) * ⟨D⟩` of an oriented raw
code. -/
noncomputable def normalizedBracket (D : RawPD a b) (o : D.Orientation) :
    TemperleyLiebB.Diagram a b →₀ LaurentPolynomial ℤ :=
  ((-1 : LaurentPolynomial ℤ) ^ D.xCount o *
      LaurentPolynomial.T (2 * (D.xCount o : ℤ) - D.yCount o)) •
    D.bracket

end RawPD

namespace PD

variable {a b : ℕ}

/-- The arcs of a resolution of a diagram code are those of its raw code. -/
theorem smooth_toRaw (D : PD a b) (s : D.State) (x : D.Crossing × ZMod 4) :
    D.toRaw.smooth s x = D.smooth s x :=
  rfl

/-- The curves of a resolution of a diagram code are those of its raw code. -/
theorem resolve_toRaw (D : PD a b) (s : D.State) : D.toRaw.resolve s = D.resolve s :=
  rfl

/-- The pairing of the end points by a resolution of a diagram code is that of its raw code. -/
theorem partner_toRaw (D : PD a b) (s : D.State) : D.toRaw.partner s = D.partner s :=
  rfl

/-- The closed curves of a resolution of a diagram code are those of its raw code. -/
theorem numCircles_toRaw (D : PD a b) (s : D.State) : D.toRaw.numCircles s = D.numCircles s :=
  rfl

/-- The bracket of a diagram code is the bracket of its raw code. -/
theorem bracket_toRaw (D : PD a b) : D.toRaw.bracket = D.bracket :=
  rfl

/-- The counts of crossings of an oriented diagram code are those of its raw code. -/
theorem yCount_toRaw (D : PD a b) (o : D.Orientation) : D.toRaw.yCount o.toRaw = D.yCount o :=
  rfl

/-- The counts of crossings of an oriented diagram code are those of its raw code. -/
theorem xCount_toRaw (D : PD a b) (o : D.Orientation) : D.toRaw.xCount o.toRaw = D.xCount o :=
  rfl

/-- The normalised bracket of an oriented diagram code is that of its raw code. -/
theorem normalizedBracket_toRaw (D : PD a b) (o : D.Orientation) :
    D.toRaw.normalizedBracket o.toRaw = D.normalizedBracket o :=
  rfl

end PD

end TangleB
