/-
The local identities of the arrow bracket at the three Reidemeister moves.
-/
import Canon.Lemmas.Virtual.Arrow.LocalState

/-!
# The local identities at the three Reidemeister moves

The states of the arrows of a move on Gauss diagrams, with the arcs between neighbouring ends
contracted, give the same formal sums on the two sides of the move: for the first move up to the
factor `-A ^ (±3)`, for the second against two arrows left out, for the third against the ends
exchanged by `GaussDiagramB.triangleSwap`.  The identities are checked by computation for every
choice of signs and orders.
-/

namespace Virtual.Arrow

/-- The arc between two ends that follow each other: it goes from the side after the first end to
the side before the second, the first end being `x` for `o = 1` and `y` for `o = -1`. -/
def innerArc {k : ℕ} (o : ℤˣ) (x y : Fin k × Bool) : Side k × Side k :=
  if o = 1 then ((x, true), (y, false)) else ((y, true), (x, false))

/-- The inner arc at a first move, the head following the tail exactly if `o = 1`. -/
def omega1Arcs (o : ℤˣ) : List (Side 1 × Side 1) :=
  [innerArc o (0, false) (0, true)]

/-- The inner arcs at a second move: the tail of the arrow `0` comes first exactly if `u = 1`, its
head exactly if `v = 1`. -/
def omega2Arcs (u v : ℤˣ) : List (Side 2 × Side 2) :=
  [innerArc u (0, false) (1, false), innerArc v (0, true) (1, true)]

/-- The inner arcs at a third move on the arrows `0`, `1`, `2` with the signs `e` and the
orientation `o`, in the orders that `GaussDiagramB.VirtualEquiv.IsOmega3Move` prescribes. -/
def omega3Arcs (e : Fin 3 → ℤˣ) (o : ℤˣ) : List (Side 3 × Side 3) :=
  [innerArc (o * e 0 * e 2) (GaussDiagramB.tail 0) (GaussDiagramB.tail 1),
    innerArc (o * e 0 * e 1) (GaussDiagramB.head 0) (GaussDiagramB.tail 2),
    innerArc o (GaussDiagramB.head 1) (GaussDiagramB.head 2)]

/-- The data of a state at a third move after the exchange, in the positions before the
exchange. -/
def omega3Data (e t : Fin 3 → ℤˣ) : (Side 3 → Side 3) × (Side 3 → ℤ) :=
  positionData (GaussDiagramB.triangleSwap 0 1 2) (localData e t)

/-- At a first move every loop that closes in the contraction is free of cusps. -/
theorem closedFlat_omega1 (e : Fin 1 → ℤˣ) (o : ℤˣ) (t : Fin 1 → ℤˣ) :
    ClosedFlat (localData e t) (omega1Arcs o) := by
  have key : ∀ s o t₀ : ℤˣ, ClosedFlat (localData (fun _ : Fin 1 => s) fun _ => t₀) (omega1Arcs o) :=
    by decide +kernel
  rw [show e = fun _ => e 0 from funext fun i => congrArg e (Subsingleton.elim i 0),
    show t = fun _ => t 0 from funext fun i => congrArg t (Subsingleton.elim i 0)]
  exact key _ _ _

/-- At a second move every loop that closes in the contraction is free of cusps. -/
theorem closedFlat_omega2 (s u v : ℤˣ) (t : Fin 2 → ℤˣ) :
    ClosedFlat (localData ![s, -s] t) (omega2Arcs u v) := by
  have key : ∀ s u v t₀ t₁ : ℤˣ, ClosedFlat (localData ![s, -s] ![t₀, t₁]) (omega2Arcs u v) := by
    decide +kernel
  have ht : t = ![t 0, t 1] := by funext i; fin_cases i <;> rfl
  rw [ht]; exact key _ _ _ _ _

/-- At a third move every loop that closes in the contraction is free of cusps, on both sides of
the move. -/
theorem closedFlat_omega3 (e : Fin 3 → ℤˣ) (o : ℤˣ) (t : Fin 3 → ℤˣ) :
    ClosedFlat (localData e t) (omega3Arcs e o) ∧ ClosedFlat (omega3Data e t) (omega3Arcs e o) := by
  have key : ∀ a b c o x y z : ℤˣ,
      ClosedFlat (localData ![a, b, c] ![x, y, z]) (omega3Arcs ![a, b, c] o) ∧
        ClosedFlat (omega3Data ![a, b, c] ![x, y, z]) (omega3Arcs ![a, b, c] o) := by
    decide +kernel
  have he : e = ![e 0, e 1, e 2] := by funext i; fin_cases i <;> rfl
  have ht : t = ![t 0, t 1, t 2] := by funext i; fin_cases i <;> rfl
  rw [he, ht]; exact key _ _ _ _ _ _ _

/-- In the absence of the arrows of a first move the inner arc joins two different straight
strands. -/
theorem closedCount_straight_omega1 (o : ℤˣ) : closedCount (straightData 1) (omega1Arcs o) = 0 := by
  revert o; decide +kernel

/-- In the absence of the arrows of a second move the inner arcs join different straight
strands. -/
theorem closedCount_straight_omega2 (u v : ℤˣ) :
    closedCount (straightData 2) (omega2Arcs u v) = 0 := by
  revert u v; decide +kernel

variable {R : Type*} [CommRing R]

/-- The first move multiplies the value by `-A ^ 3` at a positive arrow and by `-A ^ (-3)` at a
negative one. -/
theorem sum_omega1 (e : Fin 1 → ℤˣ) (o : ℤˣ) (u : Rˣ)
    (F : (Side 1 → Side 1) × (Side 1 → ℤ) → R) :
    ∑ t, ((u ^ localExponent e t : Rˣ) : R) *
        loopValue u ^ closedCount (localData e t) (omega1Arcs o) *
        F (contractAll (localData e t) (omega1Arcs o)) =
      -((u ^ (3 * (e 0 : ℤ)) : Rˣ) : R) * F (contractAll (straightData 1) (omega1Arcs o)) := by
  have key : ∀ s o : ℤˣ, SameCoeff
      (expandTerms (LocalTerms (localExponent fun _ : Fin 1 => s)
        (fun t => localData (fun _ => s) t) (omega1Arcs o)))
      [((dataTable (contractAll (straightData 1) (omega1Arcs o)), 3 * (s : ℤ)), -1)] := by
    decide +kernel
  rw [show e = fun _ => e 0 from funext fun i => congrArg e (Subsingleton.elim i 0),
    ← localValue_localTerms, localValue_eq_expandTerms, (key (e 0) o).sum_eq
      fun i : List (Side 1 × ℤ) × ℤ => ((u ^ i.2 : Rˣ) : R) * Function.extend dataTable F 0 i.1]
  simp [dataTable_injective.extend_apply]

/-- The second move keeps the value: the states of its two arrows sum to the value with both
left out. -/
theorem sum_omega2 (e : Fin 2 → ℤˣ) (he : e 0 * e 1 = -1) (a b : ℤˣ) (u : Rˣ)
    (F : (Side 2 → Side 2) × (Side 2 → ℤ) → R) :
    ∑ t, ((u ^ localExponent e t : Rˣ) : R) *
        loopValue u ^ closedCount (localData e t) (omega2Arcs a b) *
        F (contractAll (localData e t) (omega2Arcs a b)) =
      F (contractAll (straightData 2) (omega2Arcs a b)) := by
  have key : ∀ x y a b : ℤˣ, x * y = -1 → SameCoeff
      (expandTerms (LocalTerms (localExponent ![x, y]) (fun t => localData ![x, y] t)
        (omega2Arcs a b)))
      [((dataTable (contractAll (straightData 2) (omega2Arcs a b)), 0), 1)] := by
    decide +kernel
  rw [show e = ![e 0, e 1] by funext i; fin_cases i <;> rfl, ← localValue_localTerms,
    localValue_eq_expandTerms, (key _ _ a b he).sum_eq
      fun i : List (Side 2 × ℤ) × ℤ => ((u ^ i.2 : Rˣ) : R) * Function.extend dataTable F 0 i.1]
  simp [dataTable_injective.extend_apply]

/-- The third move keeps the value: the states of its three arrows give the same sum before and
after the exchange of the ends. -/
theorem sum_omega3 (e : Fin 3 → ℤˣ) (o : ℤˣ) (u : Rˣ)
    (F : (Side 3 → Side 3) × (Side 3 → ℤ) → R) :
    ∑ t, ((u ^ localExponent e t : Rˣ) : R) *
        loopValue u ^ closedCount (localData e t) (omega3Arcs e o) *
        F (contractAll (localData e t) (omega3Arcs e o)) =
      ∑ t, ((u ^ localExponent e t : Rˣ) : R) *
        loopValue u ^ closedCount (omega3Data e t) (omega3Arcs e o) *
        F (contractAll (omega3Data e t) (omega3Arcs e o)) := by
  have key : ∀ a b c o : ℤˣ, SameCoeff
      (expandTerms (LocalTerms (localExponent ![a, b, c]) (fun t => localData ![a, b, c] t)
        (omega3Arcs ![a, b, c] o)))
      (expandTerms (LocalTerms (localExponent ![a, b, c]) (fun t => omega3Data ![a, b, c] t)
        (omega3Arcs ![a, b, c] o))) := by
    decide +kernel
  rw [show e = ![e 0, e 1, e 2] by funext i; fin_cases i <;> rfl, ← localValue_localTerms,
    ← localValue_localTerms]
  exact localValue_eq_of_sameCoeff (key _ _ _ o) u F

end Virtual.Arrow
