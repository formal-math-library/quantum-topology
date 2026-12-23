/-
A ring round two neighbouring strands of opposite directions.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.DrawsRing

/-!
# A ring round a pair

The levels of a ring round an innermost pair of neighbouring strands, with the left side of the
ring directed downwards, draw a maximum, four crossings and a minimum.  In a diagram that has
these levels the component of the ring consists of exactly the points of the ring.

* `SkeinStructure.LoopExpansion.ringPairShapes`, `ringPairSlabs`: the levels and their slabs.
* `SkeinStructure.LoopExpansion.drawsLevels_ringPairShapes`: the levels draw the slabs.
-/

open Autonomous.WordCat TangleB TangleB.RibbonCat
open Kontsevich (Level)

namespace SkeinStructure.LoopExpansion

/-- The levels of a ring round the pair in the place of the leaf `i` of `t`, from the top down. -/
abbrev ringPairShapes (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) : List Level.Shape :=
  ringBundleShapes true (.of () * .of ()) t i hi

/-- The slabs of a ring round the pair `a`, `b` between the words `L` and `R`, from the top
down: its left side, directed downwards, passes the pair to the left and back. -/
def ringPairSlabs (a b : Bool) (L R : List Bool) : List (Slab RibbonCat.sig) :=
  [⟨L ++ [a, b], .cap false, R⟩, ⟨L ++ [a], .box (true, true, b), false :: R⟩,
    ⟨L, .box (true, true, a), b :: false :: R⟩, ⟨L, .box (true, a, true), b :: false :: R⟩,
    ⟨L ++ [a], .box (true, b, true), false :: R⟩, ⟨L ++ [a, b], .cup true, R⟩]

/-- The levels of a ring round a pair. -/
theorem ringPairShapes_eq (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    ∃ (T : FreeMagma Unit) (hT : i + 2 < T.length) (S₁ S₂ : FreeMagma Unit)
      (h₁ : i + 1 < S₁.length) (h₂ : i < S₂.length) (M : Fin 8 → Level.Shape),
      T.length = t.length + 2 ∧ S₁.length = t.length + 2 ∧ S₂.length = t.length + 2 ∧
      (∀ m, ∃ rev u k A B C hk, M m = Level.Shape.move rev u k A B C (hi := hk) ∧
        u.length + (A.length + B.length + C.length) = t.length + 4) ∧
      ringPairShapes t i hi =
        [.cap T (i + 2) (hi := hT), M 0, M 1, .crossing true S₁ (i + 1) (hi := h₁), M 2,
          .crossing true S₂ i (hi := h₂), M 3, M 4, .crossing true S₂ i (hi := h₂), M 5,
          .crossing true S₁ (i + 1) (hi := h₁), M 6, M 7, .cup T (i + 2) (hi := hT)] := by
  have e1 : ((.of () : FreeMagma Unit)).length = 1 := rfl
  have e2 : ((.of () * .of ()) : FreeMagma Unit).length = 2 := rfl
  have e3 : (((.of () * .of ()) * .of ()) : FreeMagma Unit).length = 3 := rfl
  set u := graftLeaf (.of () * .of () : FreeMagma Unit) t i
  have hu : u.length = t.length + 1 := by
    have : u.length + 1 = t.length + 2 := e2 ▸ length_graftLeaf (.of () * .of ()) t hi
    omega
  have hiu : i < u.length := by omega
  refine ⟨graftLeaf ((.of () * .of ()) * .of ()) t i, _, graftLeaf (.of () * .of ()) u i,
    graftLeaf (.of () * .of ()) u i, add_lt_length_graftLeaf _ u hiu (Nat.lt_succ_self _),
    add_lt_length_graftLeaf (j := 0) _ u hiu (FreeMagma.length_pos _),
    ![.move false t i (.of () * .of ()) (.of ()) (.of ()) (hi := hi),
      .move true u i (.of ()) (.of ()) (.of ()) (hi := hiu),
      .move false u i (.of ()) (.of ()) (.of ()) (hi := hiu),
      .move true u i (.of ()) (.of ()) (.of ()) (hi := hiu),
      .move false u i (.of ()) (.of ()) (.of ()) (hi := hiu),
      .move true u i (.of ()) (.of ()) (.of ()) (hi := hiu),
      .move false u i (.of ()) (.of ()) (.of ()) (hi := hiu),
      .move true t i (.of () * .of ()) (.of ()) (.of ()) (hi := hi)], ?_, ?_, ?_, ?_, rfl⟩
  · have := length_graftLeaf ((.of () * .of ()) * .of () : FreeMagma Unit) t hi
    omega
  · have := length_graftLeaf (.of () * .of () : FreeMagma Unit) u hiu
    omega
  · have := length_graftLeaf (.of () * .of () : FreeMagma Unit) u hiu
    omega
  · intro m
    fin_cases m <;> exact ⟨_, _, _, _, _, _, _, rfl, by simp [FreeMagma.length] <;> omega⟩

/-- **A ring round a pair draws its slabs.** -/
theorem drawsLevels_ringPairShapes (a b : Bool) (t : FreeMagma Unit) {i : ℕ} (hi : i < t.length)
    (L R : List Bool) (hL : L.length = i) (ht : t.length = L.length + R.length + 1) :
    DrawsLevels (ringPairShapes t i hi) (ringPairSlabs a b L R) (L ++ a :: b :: R)
      (L ++ a :: b :: R) := by
  have h := drawsLevels_ringBundleShapes false (.of () * .of ()) t i hi L [a, b] R hL rfl ht
  simpa [ringPairShapes, ringPairSlabs, strandOver, braidSlabs] using h

end SkeinStructure.LoopExpansion
