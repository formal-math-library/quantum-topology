import Canon.Lemmas.TemperleyLieb.PairSum
import Canon.TemperleyLieb.MarkovTrace

/-!
# The Kauffman state sum of a tangle code at a unit

For a unit `A` of a commutative ring, the Kauffman bracket of a tangle code is the combination of
Temperley–Lieb diagrams `∑ A ^ a * A⁻¹ ^ b * δ ^ c • π`, summed over the resolutions of the code,
where the resolution gives the `A`-smoothing to `a` crossings and the `B`-smoothing to `b`
crossings, has `c` closed curves and pairs the end points as `π` does, and
`δ = -A ^ 2 - A⁻¹ ^ 2` (`TangleB.RawPD.kauffmanSumAt`).  Closing it up by a pairing `κ` of the end
points gives the state sum of the code closed up by `κ` (`TangleB.RawPD.closedSumAt`,
`TangleB.RawPD.pairSum_kauffmanSumAt`); for the pairing of each bottom point with the top point
above it this is the Markov trace (`TangleB.RawPD.markovTrace_kauffmanSumAt`).

## Main statements

* `TemperleyLiebB.markovTrace_eq_pairSum`: the Markov trace closes a combination of diagrams by
  the arcs joining each bottom point to the top point above it;
* `TangleB.RawPD.closedSumAt`, `TangleB.RawPD.kauffmanSumAt`: the state sum of a tangle code closed
  up, and the bracket of the code in the Temperley–Lieb category, at a unit;
* `TangleB.RawPD.pairSum_kauffmanSumAt`, `TangleB.RawPD.markovTrace_kauffmanSumAt`: closing the
  bracket.
-/

namespace TemperleyLiebB

variable {R : Type*} [CommRing R]

/-- The Markov trace of a combination of diagrams is its value closed up by the arcs that join
each bottom point to the top point above it. -/
theorem markovTrace_eq_pairSum (δ : R) (n : ℕ) (x : Diagram n n →₀ R) :
    markovTrace R δ n x = pairSum δ Sum.swap x := by
  have h : (fun a : Diagram n n => δ ^ a.closureLoops) =
      fun a => δ ^ StateCircles.numCircles a.1 Sum.swap :=
    funext fun a => by rw [Diagram.closureLoops, closureLoops_eq_numCircles a.isPairing]
  show Finsupp.lift R R (Diagram n n) (fun a => δ ^ a.closureLoops) x = _
  rw [h]
  rfl

end TemperleyLiebB

namespace TangleB

namespace RawPD

open TemperleyLiebB

variable {R : Type*} [CommRing R] {a b : ℕ}

/-- The Kauffman state sum of a tangle code closed up by a map `κ` of its end points, at a unit
`A` of a commutative ring: the sum over all resolutions `s` of
`A ^ a * A⁻¹ ^ b * (-A ^ 2 - A⁻¹ ^ 2) ^ c`, where `a` is the number of crossings with
`s c = false`, `b` the number of crossings with `s c = true` and `c` the number of closed curves
of the resolution closed up by `κ`, the closed components without crossings included.  The
closed curves are the classes of the darts under the arcs of the code, the arcs of the
resolution at the crossings and `κ` at the end points. -/
noncomputable def closedSumAt (A : Rˣ) (X : RawPD a b) (κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b) : R :=
  ∑ s : X.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
    ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
    (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^
      (X.loops + StateCircles.numCircles X.edge (Sum.map (X.smooth s) κ))

/-- The Kauffman bracket of a tangle code at a unit `A` of a commutative ring, a combination of
Temperley–Lieb diagrams: the sum over all resolutions `s` of
`A ^ a * A⁻¹ ^ b * (-A ^ 2 - A⁻¹ ^ 2) ^ c` times the crossingless pairing of the end points by
the curves of `s`, where `a` is the number of crossings with `s c = false`, `b` the number of
crossings with `s c = true` and `c` the number of closed curves of `s`.  A resolution whose
curves do not pair the end points without crossings contributes zero. -/
noncomputable def kauffmanSumAt (A : Rˣ) (X : RawPD a b) : Diagram a b →₀ R :=
  ∑ s : X.State,
    if h : IsDiagram (X.partner s) then
      Finsupp.single (X.pairing s h)
        ((A : R) ^ (Finset.univ.filter fun c => s c = false).card *
          ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ X.numCircles s)
    else 0

/-- **Closing the bracket of a tangle code.**  If every resolution of the code pairs the end
points without crossings, the bracket of the code closed up by a pairing `κ` of the end points
is the state sum of the code closed up by `κ`. -/
theorem pairSum_kauffmanSumAt (A : Rˣ) (X : RawPD a b) (hd : ∀ s, IsDiagram (X.partner s))
    {κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b} (hκ : ∀ p, κ (κ p) = p) (hκf : ∀ p, κ p ≠ p) :
    pairSum (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) κ (X.kauffmanSumAt A) = X.closedSumAt A κ := by
  unfold kauffmanSumAt closedSumAt
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dif_pos (hd s), pairSum_single, mul_assoc, ← pow_add]
  have h := X.numCircles_add_numCircles s (Function.Involutive.toPerm κ hκ) hκ hκf
  have e : ((X.pairing s (hd s)).1 : Fin a ⊕ Fin b → Fin a ⊕ Fin b) = X.partner s := rfl
  rw [e]
  exact congrArg (fun k => _ * _ ^ k) h

/-- The Markov trace of the bracket of a tangle code with as many bottom as top points, every
resolution of which pairs the end points without crossings, is the state sum of the code closed
up by the arcs that join each bottom point to the top point above it. -/
theorem markovTrace_kauffmanSumAt {n : ℕ} (A : Rˣ) (X : RawPD n n)
    (hd : ∀ s, IsDiagram (X.partner s)) :
    markovTrace R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n (X.kauffmanSumAt A) =
      X.closedSumAt A Sum.swap := by
  refine (markovTrace_eq_pairSum _ n (X.kauffmanSumAt A)).trans ?_
  exact pairSum_kauffmanSumAt A X hd (fun p => Sum.swap_swap p) fun p => by
    rcases p with p | p <;> simp

end RawPD

end TangleB
