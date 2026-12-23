import Canon.Vassiliev.Symbol
import Canon.Jacobi.Primitive
import Canon.Braid.Closure
import Canon.Lemmas.Braid.ClosureStrands
import Canon.MelvinMorton.HighestOrderPart
import Canon.MelvinMorton.AlexanderConway
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The weight systems of the Melvin–Morton conjecture

The highest order part `MM` of the coloured Jones polynomial and the Alexander–Conway power
series `A` are power series invariants of knots. Their symbols `S_MM` and `S_A` are the weight
systems to which the Melvin–Morton conjecture is reduced; they are given here as linear
functionals on the space of closed diagrams.

A function of braid words that takes the same value on all words with one closure defines an
invariant of links: its value on a link is its value on any braid word whose closure is the link.
A knot invariant with values in power series in `h` whose coefficient of `hⁿ` is a Vassiliev
invariant of order at most `n` has a symbol: the sum over `n` of the symbols in order `n` of its
coefficients, a function on the chord diagrams of all orders. Since chord diagrams span the space
of closed diagrams, the symbol is a linear functional on that space.

* `MelvinMorton.highestOrderSymbol`: the weight system `S_MM = symb(MM)`.
* `MelvinMorton.alexanderConwaySymbol`: the weight system `S_A = symb(A)`.

`S_MM` is built with `Braid.closureValue f L`, the value on the link `L` of the function `f` of
braid words, and `S_A` with `Braid.closureValueNeZero f L`, the same value for a function of the
braid words on at least one strand, on which alone the Alexander–Conway power series is defined.
Both are built with `Vassiliev.seriesSymbol f`, the symbol of the power series invariant `f` of
knots as a linear functional on the space of closed diagrams.
-/

open scoped Manifold

namespace Braid

/-- The value on the oriented link `L` in `ℝ³` of a function `f` of braid words, on any number
of strands, that is used to define a link invariant: the value `f n w` at a word `w` on `n`
strands whose braid has closure `L`. It is the common value of `f` on all such words, and zero
when `L` is the closure of no braid word or when two braid words with closure `L` give different
values of `f`; neither happens for a function that is invariant under the Markov moves. -/
noncomputable def closureValue {α : Type*} [Zero α] (f : (n : ℕ) → List (Fin (n - 1) × Bool) → α)
    {m : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) : α :=
  open Classical in
  if h : ∃ x : α,
      (∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L → f n w = x
  then h.choose else 0

/-- The value on the oriented link `L` in `ℝ³`, with at least one component, of a function `f`
of the braid words on at least one strand that is used to define a link invariant: the value
`f n w` at a word `w` on `n` strands whose braid has closure `L`. Such a word is on at least one
strand (`Braid.IsClosure.neZero_of_word`), so that `f` has a value at it. As for
`Braid.closureValue`, which takes a function of the words on any number of strands, it is the
common value of `f` on all such words, and zero when `L` is the closure of no braid word or when
two braid words with closure `L` give different values of `f`. -/
noncomputable def closureValueNeZero {α : Type*} [Zero α]
    (f : (n : ℕ) → [NeZero n] → List (Fin (n - 1) × Bool) → α) {m : ℕ} [NeZero m]
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) : α :=
  open Classical in
  if h : ∃ x : α,
      (∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool))
        (hw : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L),
        haveI := hw.neZero_of_word
        f n w = x
  then h.choose else 0

end Braid

namespace Vassiliev

variable (R : Type*) [CommRing R]

/-- The linear functional `S` on the space of closed diagrams takes, on every chord diagram `D`
on one circle, the value at `D` of the symbol of the coefficient of `hⁿ` of the power series
invariant `f` of knots in `ℝ³`, where `n` is the order of `D`. -/
def IsSeriesSymbol
    (f : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries R)
    (S : Jacobi.ClosedSpace R →ₗ[R] R) : Prop :=
  ∀ D : ChordDiagram.OnCircles 1,
    IsSymbolAt (fun K => PowerSeries.coeff D.order (f K)) D
      (S (Jacobi.TangleSpace.of R _ (Jacobi.ofChordDiagram D)))

variable {R}

/-- The symbol of a power series invariant `f = ∑ fₙ hⁿ` of knots in `ℝ³`, as a linear functional
on the space of closed diagrams: its value on a chord diagram `D` of order `n`, read as a closed
diagram, is the value at `D` of the symbol of `fₙ`, that is, the value of the extension of `fₙ` on
the singular knots with chord diagram `D`. Chord diagrams span the closed diagrams, which
determines the functional. It is zero if no linear functional, or more than one, has these
values on chord diagrams. -/
noncomputable def seriesSymbol
    (f : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries R) :
    Jacobi.ClosedSpace R →ₗ[R] R :=
  open Classical in
  if h : ∃! S : Jacobi.ClosedSpace R →ₗ[R] R, IsSeriesSymbol R f S then h.choose else 0

end Vassiliev

namespace MelvinMorton

/-- The weight system `S_MM`: the symbol of the highest order part `MM` of the coloured Jones
polynomial, as a linear functional on the space of closed diagrams over `ℚ`. Here `MM` is the
power series invariant of knots in `ℝ³` whose value on the closure of a braid word `w` on `m`
strands is the highest order part of the family `J^k`, `k ≥ 1`, of the unframed coloured Jones
polynomials of `w` with value `[k]` on the unknot, expanded in `h` with `q = e^h`. The symbol of
`MM = ∑ MMₙ hⁿ` is the linear functional whose value on a chord diagram `D` of order `n`, read
as a closed diagram, is the value at `D` of the symbol of the Vassiliev invariant `MMₙ`.

See more: cdm-vassiliev-book p.410 ; cdm-vassiliev-book p.409
Convention: the invariant of a knot is the highest order part of a braid word with that closure, and is zero if no braid word has that closure or two such words give different parts; the symbol is zero unless exactly one linear functional has the stated values on chord diagrams. -/
noncomputable def highestOrderSymbol : Jacobi.ClosedSpace ℚ →ₗ[ℚ] ℚ :=
  Vassiliev.seriesSymbol (Braid.closureValue highestOrderPart)

/-- The weight system `S_A`: the symbol of the Alexander–Conway power series `A`, as a linear
functional on the space of closed diagrams over `ℚ`. Here `A` is the power series invariant of
knots in `ℝ³` whose value on the closure of the braid of a word `w` is the Alexander–Conway power
series of that braid, formed from the Conway polynomial of the closure. The symbol of
`A = ∑ Aₙ hⁿ` is the linear functional whose value on a chord diagram `D` of order `n`, read as a
closed diagram, is the value at `D` of the symbol of the Vassiliev invariant `Aₙ`.

See more: cdm-vassiliev-book p.410 ; cdm-vassiliev-book p.325
Convention: a knot's series is that of a braid word with that closure, zero if no word has that closure or two give different series; the symbol is read on closed diagrams, isolated chords not divided out, zero unless exactly one linear functional has the stated values on chord diagrams. -/
noncomputable def alexanderConwaySymbol : Jacobi.ClosedSpace ℚ →ₗ[ℚ] ℚ :=
  Vassiliev.seriesSymbol (Braid.closureValueNeZero fun m [NeZero m] w =>
    alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w)))

end MelvinMorton
