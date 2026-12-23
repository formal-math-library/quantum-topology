/-
Tangles whose diagram has at most one node: the level structure read off the word, and the
standard position in which the arcs are numbered from left to right.
-/
import Canon.Lemmas.Tangle.MorseWord

/-!
# Tangles with at most one node

* `TangleB.IsOneNode T z₀ x₀ L R g`: the level structure of a tangle whose diagram has no node
  (`g = none`) or exactly one node, of kind `g`, at the point `(x₀, z₀)` of the plane.
* `TangleB.IsStrandArc`, `TangleB.ArcLT`, `TangleB.IsTurnArcAt`, `TangleB.IsCrossPair`: an arc on
  which the height is monotone, two arcs in left-to-right order on every level, an arc with one
  turning point, and two arcs that cross once.
* `TangleB.HasNodeArcs T z₀ x₀ g`: the arcs through the node and the strands beside them, before
  the arcs are numbered.
* `TangleB.IsStd T z₀ L R g`: the arcs of `T` are numbered from left to right as the strands of
  the word `L`, the arcs through the node, and the strands of the word `R`.
-/

open Set Autonomous.WordCat

namespace TangleB

variable {a c : ℕ}

/-- The node of a tangle with at most one node: for `none` no point of the tangle lies over the
point `q` of the plane, and for `some g` the point `q` is a node of kind `g`. -/
def IsNodeOrNone (T : TangleB a c) (q : ℝ × ℝ) : Option (Gen RibbonCat.sig) → Prop
  | none => ∀ j ∈ T.jets, proj j.1 ≠ q
  | some g => T.IsNode q g

/-- The level structure of a tangle whose diagram has at most one node.  The level `z₀` reads as
the strands `L` on the left of the point `(x₀, z₀)` and the strands `R` on its right; this point
is a node of kind `g`, strictly inside the box, or for `g = none` no point of the tangle lies
over it; and every other level of the box is regular. -/
structure IsOneNode (T : TangleB a c) (z₀ x₀ : ℝ) (L R : List Bool)
    (g : Option (Gen RibbonCat.sig)) : Prop where
  mem_Icc : z₀ ∈ Icc 0 T.height
  mem_Ioo : g ≠ none → z₀ ∈ Ioo 0 T.height
  left : T.IsStrandWord 0 x₀ z₀ L
  right : T.IsStrandWord x₀ T.width z₀ R
  node : T.IsNodeOrNone (x₀, z₀) g
  regular : ∀ z ∈ Icc 0 T.height, z ≠ z₀ → ∃ l, T.IsLevelWord 0 T.width z l

/-- The height is strictly monotone along the `i`-th arc: decreasing when `d` holds, so that the
arc is directed downwards, and increasing otherwise. -/
def IsStrandArc (T : TangleB a c) (i : Fin a) (d : Bool) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1,
    if d = true then (deriv (T.arc i) t).2.2 < 0 else 0 < (deriv (T.arc i) t).2.2

/-- The `i`-th arc lies on the left of the `j`-th arc on every level that meets both. -/
def ArcLT (T : TangleB a c) (i j : Fin a) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = (T.arc j t').2.2 →
    (T.arc i t).1 < (T.arc j t').1

/-- The `i`-th arc has exactly one turning point, at the parameter `τ` and the height `z₀`: a
nondegenerate maximum of the height when `top` holds, with both end points on the bottom face,
and a nondegenerate minimum otherwise, with both end points on the top face.  The arc passes its
turning point from left to right exactly when `s` holds, and of two of its points at the same
height the earlier one is then the one on the left. -/
structure IsTurnArcAt (T : TangleB a c) (i : Fin a) (top s : Bool) (z₀ τ : ℝ) : Prop where
  mem_Ioo : τ ∈ Ioo (0 : ℝ) 1
  height_eq : (T.arc i τ).2.2 = z₀
  deriv_eq : (deriv (T.arc i) τ).2.2 = 0
  second : if top = true then deriv (deriv fun t => (T.arc i t).2.2) τ < 0
    else 0 < deriv (deriv fun t => (T.arc i t).2.2) τ
  before : ∀ t ∈ Ico (0 : ℝ) τ,
    if top = true then 0 < (deriv (T.arc i) t).2.2 else (deriv (T.arc i) t).2.2 < 0
  after : ∀ t ∈ Ioc τ (1 : ℝ),
    if top = true then (deriv (T.arc i) t).2.2 < 0 else 0 < (deriv (T.arc i) t).2.2
  zero_eq : (T.arc i 0).2.2 = if top = true then 0 else T.height
  one_eq : (T.arc i 1).2.2 = if top = true then 0 else T.height
  fst_deriv : if s = true then 0 < (deriv (T.arc i) τ).1 else (deriv (T.arc i) τ).1 < 0
  legs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, t < t' →
    (T.arc i t).2.2 = (T.arc i t').2.2 →
    if s = true then (T.arc i t).1 < (T.arc i t').1 else (T.arc i t').1 < (T.arc i t).1

/-- The arcs `i` and `j` cross once, at the height `z₀`: below this height the arc `i` is on the
left of `j`, above it on the right, and at this height the two arcs lie over the same point of
the plane, with `i` in front exactly when `p` holds. -/
def IsCrossPair (T : TangleB a c) (i j : Fin a) (p : Bool) (z₀ : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = (T.arc j t').2.2 →
    ((T.arc i t).2.2 < z₀ → (T.arc i t).1 < (T.arc j t').1) ∧
    (z₀ < (T.arc i t).2.2 → (T.arc j t').1 < (T.arc i t).1) ∧
    ((T.arc i t).2.2 = z₀ → (T.arc i t).1 = (T.arc j t').1 ∧
      if p = true then (T.arc i t).2.1 < (T.arc j t').2.1
      else (T.arc j t').2.1 < (T.arc i t).2.1)

/-- The number of arcs through a node: none without a node, two at a crossing, one at a turning
point. -/
def nodeArcs : Option (Gen RibbonCat.sig) → ℕ
  | none => 0
  | some (.box _) => 2
  | some (.cup _) => 1
  | some (.cap _) => 1

/-- The arcs through the node `(x₀, z₀)` of a tangle with at most one node, before the arcs are
numbered.  Without a node every arc is a strand.  At a crossing of kind `(p, s, t)` every arc is
a strand, and two distinct arcs `A` and `B` with the directions `s` and `t` pass over the node
and cross once there, `A` in front exactly when `p` holds.  At a cup or a cap of sign `s` one
arc has its only turning point over the node, and every other arc is a strand. -/
def HasNodeArcs (T : TangleB a c) (z₀ x₀ : ℝ) : Option (Gen RibbonCat.sig) → Prop
  | none => ∀ i, ∃ d, T.IsStrandArc i d
  | some (.box g) => (∀ i, ∃ d, T.IsStrandArc i d) ∧ ∃ A B : Fin a, A ≠ B ∧
      (∃ t ∈ Icc (0 : ℝ) 1, proj (T.arc A t) = (x₀, z₀)) ∧ T.IsStrandArc A g.2.1 ∧
      T.IsStrandArc B g.2.2 ∧ T.IsCrossPair A B g.1 z₀
  | some (.cup s) => ∃ (k : Fin a) (τ : ℝ), T.IsTurnArcAt k false s z₀ τ ∧
      (T.arc k τ).1 = x₀ ∧ ∀ i, i ≠ k → ∃ d, T.IsStrandArc i d
  | some (.cap s) => ∃ (k : Fin a) (τ : ℝ), T.IsTurnArcAt k true s z₀ τ ∧
      (T.arc k τ).1 = x₀ ∧ ∀ i, i ≠ k → ∃ d, T.IsStrandArc i d

/-- The arcs through the node of a tangle in standard position, `n` being the number of strands
on the left of the node: at a crossing of kind `(p, s, t)` the arcs `n` and `n + 1` are strands
with the directions `s` and `t` that cross once, the arc `n` passing in front exactly when `p`
holds; at a cup or a cap of sign `s` the arc `n` has one turning point, a minimum or a maximum,
passed from left to right exactly when `s` holds. -/
def IsStdNode (T : TangleB a c) (z₀ : ℝ) (n : ℕ) : Option (Gen RibbonCat.sig) → Prop
  | none => True
  | some (.box g) => ∃ (hA : n < a) (hB : n + 1 < a), T.IsStrandArc ⟨n, hA⟩ g.2.1 ∧
      T.IsStrandArc ⟨n + 1, hB⟩ g.2.2 ∧ T.IsCrossPair ⟨n, hA⟩ ⟨n + 1, hB⟩ g.1 z₀
  | some (.cup s) => ∃ (h : n < a) (τ : ℝ), T.IsTurnArcAt ⟨n, h⟩ false s z₀ τ
  | some (.cap s) => ∃ (h : n < a) (τ : ℝ), T.IsTurnArcAt ⟨n, h⟩ true s z₀ τ

/-- A tangle with at most one node, of kind `g` and at the height `z₀`, is in standard position:
its arcs are numbered from left to right, first the strands with the directions `L`, then the
arcs through the node, then the strands with the directions `R`; an arc with a smaller number is
on the left of an arc with a larger number on every level that meets both, except for the two
arcs of a crossing. -/
structure IsStd (T : TangleB a c) (z₀ : ℝ) (L R : List Bool) (g : Option (Gen RibbonCat.sig)) :
    Prop where
  length_eq : a = L.length + nodeArcs g + R.length
  mem_Ioo : g ≠ none → z₀ ∈ Ioo 0 T.height
  left : ∀ (i : Fin a) (d : Bool), L[i.val]? = some d → T.IsStrandArc i d
  right : ∀ (i : Fin a) (d : Bool), L.length + nodeArcs g ≤ i.val →
    R[i.val - (L.length + nodeArcs g)]? = some d → T.IsStrandArc i d
  lt : ∀ i j : Fin a, i < j →
    ¬(nodeArcs g = 2 ∧ i.val = L.length ∧ j.val = L.length + 1) → T.ArcLT i j
  node : T.IsStdNode z₀ L.length g

end TangleB
