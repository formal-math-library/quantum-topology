/-
The word in the Artin generators of a sliced link diagram.
-/
import Canon.Lemmas.StrandChord.SlicedPlat.Reduction
import Canon.Lemmas.StrandChord.PlatClosure

/-!
# The plat word of a sliced diagram

The braid by which the events of a sliced diagram are laid down as a plat is written as one word
in the Artin generators and their inverses, read from the top down: a maximum is a pair of the
unborn edges that slides to its place, a minimum a pair that slides to the ended edges.

* `StrandChord.SlicedPlat.slideWord`, `eventWord`, `eventsWord`.
* `StrandChord.SlicedPlat.mk_eventsWord`: the word represents the braid of the events.
* `StrandChord.SlicedPlat.comb_eventsWord`: the plat closure of the word is the closing map at
  the value of the events.
-/

namespace StrandChord

namespace SlicedPlat

open Braid BraidGroup

variable (N : ℕ)

/-- The letter `i` with the exponent given by `b`, and the empty word when there is none. -/
def letterWord (i : ℕ) (b : Bool) : List (Fin (N - 1) × Bool) :=
  if hi : i < N - 1 then [(⟨i, hi⟩, b)] else []

/-- The word that carries the pair at the places `i + k`, `i + k + 1` on top to the places `i`,
`i + 1` below. -/
def slideWord (i : ℕ) : ℕ → List (Fin (N - 1) × Bool)
  | 0 => []
  | k + 1 => slideWord (i + 1) k ++ letterWord N i true ++ letterWord N (i + 1) true

/-- The exchange in front of or behind a slide, as a word. -/
def flipWord (M : ℕ) (flip : Bool) : List (Fin (N - 1) × Bool) :=
  if flip then letterWord N M true else []

/-- The word of one event below `d` ended pairs and `m` live edges. -/
def eventWord : Event → ℕ → ℕ → List (Fin (N - 1) × Bool)
  | .cross i b, d, _ => letterWord N (2 * d + i) b
  | .cap i fl, d, m => flipWord N (2 * d + m) fl ++ slideWord N (2 * d + i) (m - i)
  | .cup i fl, d, _ => slideWord N (2 * d) i ++ flipWord N (2 * d) fl

/-- The word of a list of events, read from the top down. -/
def eventsWord : List Event → ℕ → ℕ → List (Fin (N - 1) × Bool)
  | [], _, _ => []
  | e :: l, d, m => eventWord N e d m ++ eventsWord l (e.next d m).1 (e.next d m).2

variable {N}

/-- The braid of a concatenation is the product of the braids. -/
theorem mk_append (v w : List (Fin (N - 1) × Bool)) :
    BraidGroup.mk N (FreeGroup.mk (v ++ w)) =
      BraidGroup.mk N (FreeGroup.mk v) * BraidGroup.mk N (FreeGroup.mk w) := by
  rw [← map_mul, FreeGroup.mul_mk]

/-- The braid of the empty word. -/
theorem mk_nil : BraidGroup.mk N (FreeGroup.mk []) = 1 :=
  map_one (BraidGroup.mk N)

/-- The braid of a letter. -/
theorem mk_letterWord (i : ℕ) (b : Bool) :
    BraidGroup.mk N (FreeGroup.mk (letterWord N i b)) =
      if b then letterBraid N i else (letterBraid N i)⁻¹ := by
  unfold letterWord letterBraid
  split_ifs with hi hb
  · subst hb
    rfl
  · rw [Bool.not_eq_true] at hb
    subst hb
    rw [show FreeGroup.mk [((⟨i, hi⟩ : Fin (N - 1)), false)] = (FreeGroup.of ⟨i, hi⟩)⁻¹ from rfl,
      map_inv]
    rfl
  · exact mk_nil
  · rw [inv_one]
    exact mk_nil

/-- The braid of a slide. -/
theorem mk_slideWord (i k : ℕ) :
    BraidGroup.mk N (FreeGroup.mk (slideWord N i k)) = slideBraid N i k := by
  induction k generalizing i with
  | zero => exact mk_nil
  | succ k ih =>
    simp only [slideWord, slideBraid, mk_append, ih, mk_letterWord, if_true]

/-- The braid of an exchange. -/
theorem mk_flipWord (M : ℕ) (fl : Bool) :
    BraidGroup.mk N (FreeGroup.mk (flipWord N M fl)) = flipBraid N M fl := by
  cases fl
  · exact mk_nil
  · exact (mk_letterWord M true).trans (if_pos rfl)

/-- **The word of the events represents their braid.** -/
theorem mk_eventsWord (l : List Event) (d m : ℕ) :
    BraidGroup.mk N (FreeGroup.mk (eventsWord N l d m)) = eventsBraid N l d m := by
  induction l generalizing d m with
  | nil => exact mk_nil
  | cons e l ih =>
    show BraidGroup.mk N (FreeGroup.mk (eventWord N e d m ++ _)) = eventBraid N e d m * _
    rw [mk_append, ih]
    congr 1
    cases e with
    | cross i b => exact mk_letterWord _ b
    | cap i fl => simp only [eventWord, eventBraid, mk_append, mk_slideWord, mk_flipWord]
    | cup i fl => simp only [eventWord, eventBraid, mk_append, mk_slideWord, mk_flipWord]

/-- **The plat of a sliced diagram.**  The plat closure of the word of a valid list of events is
the closing map at the value of the events. -/
theorem comb_eventsWord {R : Type*} [CommRing R] [Algebra ℚ R]
    {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) {n k : ℕ} (l : List Event)
    (hl : Valid n l 0 0) (f : Fin k → Fin n) :
    Plat.comb h (eventsWord (2 * n) l 0 0) f =
      Plat.kappaC R (eventsValue (2 * n) h l 0 0).right f
        (eventsValue (2 * n) h l 0 0).left.val := by
  have hτ : toPerm (2 * n) (eventsBraid (2 * n) l 0 0) =
      (braidRep h (2 * n) (eventsBraid (2 * n) l 0 0)).right :=
    (right_braidRepOfPair h.isBraidingPair (2 * n) _).symm
  unfold Plat.comb
  rw [mk_eventsWord, hτ, ← right_eventsValue h l 0 0]
  have := map_eventsBraid h
    (Plat.isClosing_kappaC (R := R) (eventsValue (2 * n) h l 0 0).right f) l 0 0 hl 1 (Subgroup.one_mem _) (by rw [one_mul, right_eventsValue])
  simpa only [one_mul] using this

end SlicedPlat

end StrandChord
