/-
The invariant of coloured links computed with the MOY calculus.
-/
import Canon.LinkPoly.FoamEvaluation.Resolution
import Canon.LinkPoly.MOYEvaluation
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The coloured `gl_N` invariant by MOY calculus

A crossing with colours `a` at the lower left and `b` at the lower right stands for the
alternating sum of its ladders `Γ₀, …, Γ_m`, `m = min (a, b)`, with powers of `q`:
`Σ (-1)ʳ qᶜ⁺ʳ Γᵣ` at a positive crossing and `Σ (-1)ʳ q⁻ᶜ⁻ʳ Γᵣ` at a negative one, where
`c = a (N - a)` if `a = b` and `c = -m` otherwise.

## Main definitions

* `GlFoam.DrawnDiagram.stateDegree`, `GlFoam.DrawnDiagram.stateShift`: the homological degree and
  the power of `q` of a choice of resolutions.
* `GlFoam.DrawnDiagram.colouredMOYInvariant`: the invariant of a drawn coloured diagram.
-/

namespace GlFoam

namespace DrawnDiagram

variable (D : DrawnDiagram)

open Classical in
/-- The sign of a crossing, `1` or `-1`. -/
noncomputable def crossingSign (c : Fin D.numCrossings) : ℤ :=
  if D.IsPositive c then 1 else -1

/-- The power of `q` of the ladder `Γ₀` at a positive crossing: `a (N - a)` for equal colours,
which makes the invariant unchanged by kinks, and `-min (a, b)` for different ones. -/
noncomputable def baseShift (N : ℕ) (c : Fin D.numCrossings) : ℤ :=
  if D.leftColour c = D.rightColour c then (D.leftColour c : ℤ) * ((N : ℤ) - D.leftColour c)
  else -((min (D.leftColour c) (D.rightColour c) : ℕ) : ℤ)

/-- The homological degree of a choice of resolutions: the sum of the choices at negative
crossings less those at positive ones.  The elementary foams raise the degree of foams by `1`, so
a differential lowers the power of `q` of a choice by `1` and raises this degree by `1`. -/
noncomputable def stateDegree (r : D.State) : ℤ :=
  -∑ c, D.crossingSign c * (r c : ℕ)

/-- The power of `q` of a choice of resolutions. -/
noncomputable def stateShift (N : ℕ) (r : D.State) : ℤ :=
  ∑ c, D.crossingSign c * (D.baseShift N c + (r c : ℕ))

/-- The `gl_N` invariant of a coloured link diagram by the calculus of Murakami, Ohtsuki and
Yamada: over all choices of a ladder at each crossing, the sum of the evaluations of the webs,
with a sign for the parity of the homological degree and the power of `q` of the choice.  With
every colour `1` it satisfies the skein relation of quantum `sl(N)`, and a circle of colour `k`
has the quantum binomial `[N choose k]` as its value.  It is the invariant of the mirror image by
the crossing formula of Murakami, Ohtsuki and Yamada, with their framing factor and their signs
(`GlFoam.DrawnDiagram.colouredMOYInvariant_eq_moyInvariant`).

See more: Murakami, Ohtsuki, Yamada, Homfly polynomial via an invariant of colored plane graphs, §5
See more: khovanov-sl3-link-homology p.6
Convention: a crossing of colours a, b is Σ_r (-1)^r q^(ε(c+r)) Γ_r, ε = ±1 the sign of the library's skein relation of quantum sl(n) (mirror of Khovanov–Rozansky's), c = a(N-a) for a = b (framing removed), else -min(a,b); MOY's constant sign for a ≠ b is omitted, such crossings being paired. -/
noncomputable def colouredMOYInvariant (N : ℕ) : LaurentPolynomial ℤ :=
  ∑ r : D.State, LaurentPolynomial.C (((D.stateDegree r).negOnePow : ℤˣ) : ℤ) *
    LaurentPolynomial.T (D.stateShift N r) * (D.resolution r).moyEvaluation N

end DrawnDiagram

end GlFoam
