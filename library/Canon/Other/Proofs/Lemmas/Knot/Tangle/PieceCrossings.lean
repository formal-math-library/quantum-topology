import Canon.Other.Proofs.Knot.Tangle.SlicedCode
import Canon.Other.Proofs.Knot.Tangle.StrandTrace
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finsupp.Basic

/-!
# Signed crossing numbers of the pieces of strand

Reading a coupon-free sliced diagram from the bottom, each crossing counts with its sign for the
pair of the pieces of its lower and of its upper strand; where a maximum joins two pieces the
numbers are pushed forward. At the top these are the signed numbers of crossings of each component
under each component. A word with labels on its strands has such numbers for each pair of labels.

## Main definitions

* `Canon.SlicedTangle.labelCrossings`: the numbers for the labels of a word.
* `Canon.SlicedTangle.pieceCrossings`: the numbers for the pieces of a diagram.
-/

noncomputable section

namespace Canon.SlicedTangle

universe u

variable {κ : Type u} {s : List (TangleEnd κ)}

/-- The sign of a crossing. -/
def crossingUnit (a b : TangleEnd κ) (o : Bool) : ℤ := if crossingIsPositive a b o then 1 else -1

/-- The crossing of a slice, counted for the labels of its lower and of its upper strand. -/
def Slice.labelCrossing (x : Slice κ (NoCoupon κ)) : κ × κ →₀ ℤ :=
  match x.gen with
  | .crossing a b o => Finsupp.single (if o then (b.1, a.1) else (a.1, b.1)) (crossingUnit a b o)
  | _ => 0

/-- The signed numbers of crossings of each pair of labels in a word, the lower label first. -/
def labelCrossings (w : List (Slice κ (NoCoupon κ))) : κ × κ →₀ ℤ :=
  (w.map Slice.labelCrossing).sum

@[simp]
theorem labelCrossings_nil : labelCrossings ([] : List (Slice κ (NoCoupon κ))) = 0 := rfl

@[simp]
theorem labelCrossings_cons (x : Slice κ (NoCoupon κ)) (w : List (Slice κ (NoCoupon κ))) :
    labelCrossings (x :: w) = x.labelCrossing + labelCrossings w := by
  simp [labelCrossings]

@[simp]
theorem labelCrossings_append (w w' : List (Slice κ (NoCoupon κ))) :
    labelCrossings (w ++ w') = labelCrossings w + labelCrossings w' := by
  simp [labelCrossings]

namespace StrandTrace

/-- The piece above a maximum that holds a piece below it. -/
def capPiece (l r : List (TangleEnd κ)) (a : TangleEnd κ) :
    ∀ p : StrandTrace s (l ++ ([a, a.flip] ++ r)),
      Fin p.numPieces → Fin (p.addCap l r a).numPieces
  | ⟨0, top, _⟩ => (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
  | ⟨n + 1, top, bottom⟩ =>
    let x := top (middle l [a, a.flip] r ⟨0, by simp⟩)
    let y := top (middle l [a, a.flip] r ⟨1, by simp⟩)
    if h : x = y then Fin.cast (by rw [StrandTrace.addCap, dif_pos h])
    else fun z => Fin.cast (by rw [StrandTrace.addCap, dif_neg h]) (absorb x y h z)

/-- The piece above a slice that holds a piece below it. -/
def slicePiece : ∀ (x : Slice κ (NoCoupon κ)) (p : StrandTrace s x.src),
    Fin p.numPieces → Fin (addSlice x p).numPieces
  | ⟨_, .crossing _ _ _, _⟩, _ => _root_.id
  | ⟨_, .cup _, _⟩, _ => Fin.castSucc
  | ⟨l, .cap a, r⟩, p => capPiece l r a p
  | ⟨_, .coupon box, _⟩, _ => nomatch box

/-- The crossing of a slice, counted for the pieces of its lower and of its upper strand. -/
def sliceCrossing : ∀ (x : Slice κ (NoCoupon κ)) (p : StrandTrace s x.src),
    Fin (addSlice x p).numPieces × Fin (addSlice x p).numPieces →₀ ℤ
  | ⟨l, .crossing a b o, r⟩, p =>
    let i := p.top (middle l [a, b] r ⟨0, by simp⟩)
    let j := p.top (middle l [a, b] r ⟨1, by simp⟩)
    Finsupp.single (if o then (j, i) else (i, j)) (crossingUnit a b o)
  | ⟨_, .cup _, _⟩, _ => 0
  | ⟨_, .cap _, _⟩, _ => 0
  | ⟨_, .coupon box, _⟩, _ => nomatch box

/-- The signed numbers of crossings of the pieces after a word of slices, from those of the pieces
below it: at each slice they are pushed forward and its crossing is added. -/
def wordCrossings : ∀ {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ)))
    (h : IsPath t w u) (p : StrandTrace s t), (Fin p.numPieces × Fin p.numPieces →₀ ℤ) →
      (Fin (p.addWord w h).numPieces × Fin (p.addWord w h).numPieces →₀ ℤ)
  | _, _, [], h, p, M =>
    have e : p.numPieces = (p.addWord [] h).numPieces := by cases h; rfl
    M.mapDomain (Prod.map (Fin.cast e) (Fin.cast e))
  | _, _, x :: w, h, p, M =>
    let q : StrandTrace s x.src := h.1.symm ▸ p
    have e : p.numPieces = q.numPieces := by obtain ⟨h, -⟩ := h; cases h; rfl
    let φ := fun z => slicePiece x q (Fin.cast e z)
    wordCrossings w h.2 (addSlice x q) (M.mapDomain (Prod.map φ φ) + sliceCrossing x q)

theorem wordCrossings_nil {t : List (TangleEnd κ)}
    (h : IsPath t ([] : List (Slice κ (NoCoupon κ))) t)
    (p : StrandTrace s t) (M : Fin p.numPieces × Fin p.numPieces →₀ ℤ) :
    wordCrossings [] h p M = M := by
  show M.mapDomain (Prod.map (Fin.cast rfl) (Fin.cast rfl)) = M
  exact Finsupp.mapDomain_id

theorem wordCrossings_cons {u : List (TangleEnd κ)} (x : Slice κ (NoCoupon κ))
    (w : List (Slice κ (NoCoupon κ))) (h : IsPath x.src (x :: w) u) (p : StrandTrace s x.src)
    (M : Fin p.numPieces × Fin p.numPieces →₀ ℤ) :
    wordCrossings (x :: w) h p M = wordCrossings w h.2 (addSlice x p)
      (M.mapDomain (Prod.map (slicePiece x p) (slicePiece x p)) + sliceCrossing x p) :=
  rfl

end StrandTrace

/-- The signed numbers of crossings of a diagram for each pair of its pieces of strand, the piece
of the lower strand first. -/
def pieceCrossings {t : List (TangleEnd κ)} (d : SlicedTangle κ (NoCoupon κ) s t) :
    Fin d.strandTrace.numPieces × Fin d.strandTrace.numPieces →₀ ℤ :=
  StrandTrace.wordCrossings d.slices d.isPath (StrandTrace.initial s) 0

end Canon.SlicedTangle
