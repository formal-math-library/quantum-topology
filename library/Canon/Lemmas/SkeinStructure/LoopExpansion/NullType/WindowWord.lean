/-
The slabs of a window of a node.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.BracketLevels

/-!
# The slabs of a window

Near the bigon of the first and the last core of a node, crossed by the middle core, three strands
make a braid of four crossings: the two outer ones are of one pair of strands and the two inner
ones carry the third strand through.  The two states of a node differ in the outer crossings, the
strand of this pair that is in front being in front at both.

## Main definitions

* `SkeinStructure.NullType.Window`: the strands at the sides, the three signs, the inner kinds.
* `SkeinStructure.NullType.Window.slabs`: the four slabs in a state, from the bottom up.
* `SkeinStructure.NullType.windowsWord`: windows one above the other between two words.
-/

open Autonomous.WordCat TangleB

namespace SkeinStructure.NullType

/-- A window: the signs of the strands on the left, of its three strands at the bottom and of
those on the right, and the kinds of its two inner crossings. -/
structure Window where
  /-- The strands on the left. -/
  left : List Bool
  /-- The first strand at the bottom. -/
  first : Bool
  /-- The second strand at the bottom. -/
  second : Bool
  /-- The third strand at the bottom, which is carried through. -/
  third : Bool
  /-- The strands on the right. -/
  right : List Bool
  /-- The kinds of the two inner crossings. -/
  inner : Bool × Bool

/-- The word at the bottom of a window. -/
def Window.bot (W : Window) : List Bool :=
  W.left ++ W.first :: W.second :: W.third :: W.right

/-- The word at the top of a window. -/
def Window.top (W : Window) : List Bool :=
  W.left ++ W.third :: W.first :: W.second :: W.right

/-- The four slabs of a window from the bottom up, the outer crossings of the kinds `s` and
`!s`. -/
def Window.slabs (W : Window) (s : Bool) : List (Slab RibbonCat.sig) :=
  [⟨W.left, .box (s, W.first, W.second), W.third :: W.right⟩,
    ⟨W.left ++ [W.second], .box (W.inner.1, W.first, W.third), W.right⟩,
    ⟨W.left, .box (W.inner.2, W.second, W.third), W.first :: W.right⟩,
    ⟨W.left ++ [W.third], .box (!s, W.second, W.first), W.right⟩]

/-- The windows in the states `b`, one above the other between two words, from the bottom up. -/
def windowsWord {m : ℕ} (U : List (Slab RibbonCat.sig)) (W : Fin m → Window)
    (V : List (Slab RibbonCat.sig)) (b : Fin m → Bool) : List (Slab RibbonCat.sig) :=
  U ++ (List.ofFn fun i => (W i).slabs (b i)).flatten ++ V

/-- A window is a path of slabs. -/
theorem Window.isPath_slabs (W : Window) (s : Bool) :
    IsPath (S := RibbonCat.sig) W.bot (W.slabs s) W.top := by
  simp [Window.slabs, Window.bot, Window.top, IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod]

end SkeinStructure.NullType
