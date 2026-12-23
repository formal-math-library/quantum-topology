import Canon.Other.Proofs.FiniteType.Goussarov.CkMove
import Canon.Other.Proofs.FiniteType.Clasper.Basic
import Canon.Other.Proofs.FiniteType.SurfaceStringLink
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Tangles in a slab with fixed vertical lines

String links in the slab `ℝ² × [0, 1]` that miss finitely many fixed vertical lines model the
string links in a thickened surface: the slab less the lines is a thickened planar region. A box
move inserts the pure braid of a tree in a box in the open slab that the tangle and the fixed
lines cross in straight slots; the slots on fixed lines are the obstacles, which stay where they
are.

## Main definitions

* `Canon.SlabTangle`: tangles in the slab off the fixed lines;
* `Canon.SlabTangle.IsIsotopic`, `Canon.SlabTangle.IsBoxMove`, `Canon.SlabTangle.IsCongruent`;
* `Canon.SlabMap`: a map of the slab less the lines into a thickened surface.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The fixed vertical lines: `h` of them, to the right of `n` points of the plane. -/
def fixedLines (n h : ℕ) : Set V :=
  {p | ∃ j : Fin h, p 0 = (n + j : ℕ) + 1 ∧ p 1 = 0}

/-- `n` arcs in the slab, the `i`-th vertical near its ends over the point `(i + 1, 0)`, that
miss each other and the `h` fixed lines. -/
structure SlabTangle (n h : ℕ) where
  /-- The arcs, of which only the values on `[0, 1]` matter. -/
  toFun : Fin n → ℝ → V
  smooth : ∀ i, ContDiff ℝ ∞ (toFun i)
  deriv_ne_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (toFun i) t ≠ 0
  vertical : ∃ δ > (0 : ℝ), ∀ i t, t < δ ∨ 1 - δ < t → toFun i t = !₂[(i : ℝ) + 1, 0, t]
  mem_slab : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, toFun i t 2 ∈ Ioo (0 : ℝ) 1
  injective : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    toFun i s = toFun j t → i = j ∧ s = t
  avoids : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, toFun i t ∉ fixedLines n h

namespace SlabTangle

variable {n h : ℕ}

/-- The points of a tangle. -/
def image (γ : SlabTangle n h) : Set V := ⋃ i, γ.toFun i '' Icc 0 1

/-- One smooth family of tangles, uniformly vertical near the ends, leads from `γ` to `γ'`. -/
def Joined (γ γ' : SlabTangle n h) : Prop :=
  ∃ Ψ : ℝ → SlabTangle n h, (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (Ψ q.1).toFun i q.2) ∧
    (∃ δ > (0 : ℝ), ∀ u i t, t < δ ∨ 1 - δ < t → (Ψ u).toFun i t = !₂[(i : ℝ) + 1, 0, t]) ∧
    ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (Ψ 0).toFun i t = γ.toFun i t ∧ (Ψ 1).toFun i t = γ'.toFun i t

/-- Tangles are isotopic when smooth families of tangles lead from one to the other. -/
def IsIsotopic (γ γ' : SlabTangle n h) : Prop := Relation.EqvGen Joined γ γ'

/-- The box around `N` slots, with room above and below the tracks of a braid. -/
def slotBox (N : ℕ) : Set V :=
  {x | x 0 ∈ Icc (0 : ℝ) (N + 1) ∧ x 1 ∈ Icc (-1 : ℝ) 1 ∧ x 2 ∈ Icc (-1 : ℝ) 2}

/-- The straight slot in position `p` of a box. -/
def slot {N : ℕ} (p : Fin N) : Set V := BraidWord.strand ([] : BraidWord N) p '' Icc (-1) 2

/-- `X` puts the braid `g` in a box with the obstacles `obst` held in place: the tracks of a word
for `g`, moved by a diffeomorphism of the space that is the identity outside the box and brings
those at the obstacles back to the straight slots. -/
def IsInsertion {N : ℕ} (obst : Finset (Fin N)) (g : BraidGroup N) (X : Fin N → Set V) : Prop :=
  ∃ (w : BraidWord N) (Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V), BraidGroup.ofWord w = g ∧
    (∀ x ∉ slotBox N, Φ x = x) ∧
    (∀ p, X p = Φ '' (BraidWord.strand w p '' Icc (-1) 2)) ∧ ∀ p ∈ obst, X p = slot p

/-- The tangle `γ` crosses the box of the chart `e` in straight slots off the obstacles, the
fixed lines cross it in the obstacles, and `γ'` is `γ` with `X` inserted in the box. -/
def IsInserted {N : ℕ} (e : V → V) (obst : Finset (Fin N)) (X : Fin N → Set V)
    (γ γ' : SlabTangle n h) : Prop :=
  Skein.IsPositiveEmbedding (standardOrientation 3) e ∧
    (∀ x ∈ slotBox N, e x 2 ∈ Ioo (0 : ℝ) 1) ∧
    fixedLines n h ∩ e '' slotBox N = e '' ⋃ p ∈ obst, slot p ∧
    γ.image ∩ e '' slotBox N = e '' ⋃ p ∉ obst, slot p ∧
    γ'.image ∩ e '' slotBox N = e '' ⋃ p ∉ obst, X p ∧
    ∀ i, γ.toFun i '' Icc 0 1 \ e '' slotBox N = γ'.toFun i '' Icc 0 1 \ e '' slotBox N

/-- A box move of weight at least `w`: the braid of a tree on `N + 2` slots, or its inverse, is
inserted, and `w` is at most its number of nodes and slots off the obstacles. -/
def IsBoxMove (w : ℕ) (γ γ' : SlabTangle n h) : Prop :=
  ∃ (N : ℕ) (t : BraidWord (N + 2)) (obst : Finset (Fin (N + 2))) (X : Fin (N + 2) → Set V)
    (e : V → V), (BraidWord.IsTreeWord N t ∨ BraidWord.IsTreeWord N (BraidWord.invWord t)) ∧
    obst ≠ Finset.univ ∧
    w ≤ N + (N + 2 - obst.card) ∧ IsInsertion obst (BraidGroup.ofWord t) X ∧
    IsInserted e obst X γ γ'

/-- Congruence modulo box moves of weight at least `w`. -/
def IsCongruent (w : ℕ) (γ γ' : SlabTangle n h) : Prop :=
  Relation.EqvGen (fun g g' => IsBoxMove w g g' ∨ Joined g g') γ γ'

end SlabTangle

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n : ℕ}

/-- A map of the slab less the fixed lines into a thickened surface: a positive open embedding
of the open part, which near the ends takes the vertical lines over the points `(i + 1, 0)` to
those over the points `x i`, height to height. -/
structure SlabMap (o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval))
    (x : Fin n → S) (h : ℕ) where
  /-- The map. -/
  toFun : V → S × unitInterval
  isPositiveEmbeddingOn :
    Clasper.IsPositiveEmbeddingOn o ({p | p 2 ∈ Ioo (0 : ℝ) 1} \ fixedLines n h) toFun
  straight : ∃ δ > (0 : ℝ), ∀ i : Fin n, ∀ t ∈ Icc (0 : ℝ) 1, t < δ ∨ 1 - δ < t →
    toFun !₂[(i : ℝ) + 1, 0, t] = (x i, projIcc 0 1 zero_le_one t)

namespace SlabMap

variable {o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)} {x : Fin n → S}
  {h : ℕ}

/-- The string link `L` is the image of the tangle `γ`. -/
def IsImage (F : SlabMap o x h) (γ : SlabTangle n h) (L : SurfaceStringLink I x) : Prop :=
  ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, L.toProperLink.arc i t = F.toFun (γ.toFun i t)

end SlabMap

end Canon
