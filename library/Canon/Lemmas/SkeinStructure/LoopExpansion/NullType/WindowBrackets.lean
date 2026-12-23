/-
Levels with a bundle of three strands that draw a window.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowWord
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.DrawsLevels

/-!
# The levels of a window

A window is drawn by four crossings and three moves of brackets inside a bundle of its three
strands, wherever the bundle sits among the brackets of the cut.

## Main definitions

* `SkeinStructure.NullType.tripleTree`: the brackets with a pair at the bundle.
* `SkeinStructure.NullType.windowShapes`: the levels inside the bundle.

## Main results

* `SkeinStructure.NullType.drawsLevels_windowShapes`, `chain_windowShapes`: they draw the window.
-/

open Autonomous.WordCat TangleB
open Kontsevich (Level)
open Kontsevich.Level.Shape SkeinStructure.LoopExpansion

namespace SkeinStructure.NullType

/-- One letter. -/
abbrev leaf : FreeMagma Unit := .of ()

/-- The brackets of a cut with a pair in the place of the leaf `i` of `t`. -/
def tripleTree (t : FreeMagma Unit) (i : ℕ) : FreeMagma Unit :=
  graftLeaf (leaf * leaf) t i

/-- Both leaves of the grafted pair are leaves of the brackets. -/
theorem lt_length_tripleTree {t : FreeMagma Unit} {i : ℕ} (hi : i < t.length) :
    i < (tripleTree t i).length ∧ i + 1 < (tripleTree t i).length :=
  ⟨add_lt_length_graftLeaf (j := 0) (leaf * leaf) t hi (by decide),
    add_lt_length_graftLeaf (j := 1) (leaf * leaf) t hi (by decide)⟩

/-- The levels of a window inside its bundle at the leaf `i` of `t`, from the top down, the outer
crossings of the kinds `s` and `!s`, the inner ones `p`. -/
def windowShapes (p : Bool × Bool) (s : Bool) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    List Level.Shape :=
  [.crossing (!s) (tripleTree t i) (i + 1) (hi := (lt_length_tripleTree hi).2),
    .move false t i leaf leaf leaf (hi := hi),
    .crossing p.2 (tripleTree t i) i (hi := (lt_length_tripleTree hi).1),
    .move true t i leaf leaf leaf (hi := hi),
    .crossing p.1 (tripleTree t i) (i + 1) (hi := (lt_length_tripleTree hi).2),
    .move false t i leaf leaf leaf (hi := hi),
    .crossing s (tripleTree t i) i (hi := (lt_length_tripleTree hi).1)]

/-- The levels inside the bundle join its two bracketings. -/
theorem chain_windowShapes (p : Bool × Bool) (s : Bool) (t : FreeMagma Unit) (i : ℕ)
    (hi : i < t.length) :
    LoopExpansion.IsChain (NonAssocWord.substAt (rightWord leaf leaf leaf) t i)
      (windowShapes p s t i hi)
      (NonAssocWord.substAt (leftWord leaf leaf leaf) t i) := by
  have er : NonAssocWord.substAt pair (tripleTree t i) (i + 1) =
      NonAssocWord.substAt (rightWord leaf leaf leaf) t i := by
    rw [tripleTree, substAt_graftLeaf _ _ _ hi (by decide)]
    rfl
  have el : NonAssocWord.substAt pair (tripleTree t i) i =
      NonAssocWord.substAt (leftWord leaf leaf leaf) t i := by
    rw [tripleTree]
    exact (substAt_graftLeaf pair (leaf * leaf) t (i := i) (j := 0) hi (by decide)).trans rfl
  refine LoopExpansion.IsChain.cons er (LoopExpansion.IsChain.cons er.symm
    (LoopExpansion.IsChain.cons el (LoopExpansion.IsChain.cons el.symm
      (LoopExpansion.IsChain.cons er (LoopExpansion.IsChain.cons er.symm
        (LoopExpansion.IsChain.cons el ?_))))))
  exact el ▸ LoopExpansion.IsChain.nil _

/-- A window is drawn by its levels inside any brackets with the leaf of its bundle. -/
theorem drawsLevels_windowShapes (W : Window) (s : Bool) (t : FreeMagma Unit)
    (ht : t.length = W.left.length + W.right.length + 1) :
    DrawsLevels (windowShapes W.inner s t W.left.length (by omega)) (W.slabs s).reverse W.top
      W.bot := by
  obtain ⟨L, u, v, x, R, p⟩ := W
  simp only [Window.slabs, Window.top, Window.bot, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append] at ht ⊢
  have hi : L.length < t.length := by omega
  have hT : (tripleTree t L.length).length = L.length + R.length + 2 := by
    have := length_graftLeaf (leaf * leaf) t hi
    have e : (leaf * leaf).length = 2 := rfl
    rw [tripleTree]
    omega
  have c4 := draws₁_crossing (!s) v u (tripleTree t L.length) (L ++ [x]) R
    (lt_length_tripleTree hi).2 (by simp) (by simp [hT]; omega)
  have c3 := draws₁_crossing p.2 v x (tripleTree t L.length) L (u :: R)
    (lt_length_tripleTree hi).1 rfl (by simp [hT]; omega)
  have c2 := draws₁_crossing p.1 u x (tripleTree t L.length) (L ++ [v]) R
    (lt_length_tripleTree hi).2 (by simp) (by simp [hT]; omega)
  have c1 := draws₁_crossing s u v (tripleTree t L.length) L (x :: R)
    (lt_length_tripleTree hi).1 rfl (by simp [hT]; omega)
  have mv : ∀ (rev : Bool) (Z : List Bool), Z.length = L.length + R.length + 3 →
      (Level.Shape.move rev t L.length leaf leaf leaf (hi := hi)).Draws₁ none Z Z :=
    fun rev Z hZ => draws₁_move' _ _ _ _ _ _ _ (by simp [ht]; omega)
  simp only [List.append_assoc, List.singleton_append] at c4 c2
  have body := DrawsLevels.cons c4 <| DrawsLevels.cons (mv false (L ++ x :: v :: u :: R)
      (by simp; omega)) <| DrawsLevels.cons c3 <|
    DrawsLevels.cons (mv true (L ++ v :: x :: u :: R) (by simp; omega)) <| DrawsLevels.cons c2 <|
    DrawsLevels.cons (mv false (L ++ v :: u :: x :: R) (by simp; omega)) <|
    DrawsLevels.single c1
  simpa [windowShapes] using body

end SkeinStructure.NullType
