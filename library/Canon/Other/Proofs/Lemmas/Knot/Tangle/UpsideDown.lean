import Canon.Other.Proofs.Knot.Tangle.Sliced

/-!
# A sliced diagram upside down

Reflecting a coupon-free sliced diagram in a horizontal line, while keeping the directions in
which the ends point, gives a diagram of the mirror image of the link with every strand reversed.
In a unitary category it is the diagram of the adjoint morphism.
-/

namespace Canon.SlicedTangle

universe u

variable {κ : Type u}

/-- An elementary tangle upside down: minima and maxima change places, and at a crossing the
other strand comes from the lower left and lies on the other side. -/
def Generator.upsideDown : Generator κ (NoCoupon κ) → Generator κ (NoCoupon κ)
  | .crossing a b o => .crossing b a (!o)
  | .cup a => .cap a
  | .cap a => .cup a
  | .coupon box => box.elim

/-- Turning an elementary tangle upside down twice gives it back. -/
@[simp]
theorem Generator.upsideDown_upsideDown (g : Generator κ (NoCoupon κ)) :
    g.upsideDown.upsideDown = g := by
  cases g with
  | coupon box => exact box.elim
  | _ => simp [Generator.upsideDown]

/-- The bottom ends of an elementary tangle upside down are the top ends of the tangle. -/
@[simp]
theorem Generator.src_upsideDown (g : Generator κ (NoCoupon κ)) : g.upsideDown.src = g.tgt := by
  cases g with
  | coupon box => exact box.elim
  | _ => rfl

/-- The top ends of an elementary tangle upside down are the bottom ends of the tangle. -/
@[simp]
theorem Generator.tgt_upsideDown (g : Generator κ (NoCoupon κ)) : g.upsideDown.tgt = g.src := by
  cases g with
  | coupon box => exact box.elim
  | _ => rfl

/-- A slice upside down. -/
def Slice.upsideDown (x : Slice κ (NoCoupon κ)) : Slice κ (NoCoupon κ) :=
  ⟨x.left, x.gen.upsideDown, x.right⟩

/-- The bottom ends of a slice upside down are the top ends of the slice. -/
@[simp]
theorem Slice.src_upsideDown (x : Slice κ (NoCoupon κ)) : x.upsideDown.src = x.tgt := by
  simp [Slice.upsideDown, Slice.src, Slice.tgt]

/-- The top ends of a slice upside down are the bottom ends of the slice. -/
@[simp]
theorem Slice.tgt_upsideDown (x : Slice κ (NoCoupon κ)) : x.upsideDown.tgt = x.src := by
  simp [Slice.upsideDown, Slice.src, Slice.tgt]

/-- Slices read from the top and each turned upside down lead back. -/
theorem IsPath.upsideDown {s t : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))}
    (h : IsPath s w t) : IsPath t (w.reverse.map Slice.upsideDown) s := by
  induction w generalizing s with
  | nil => exact (show s = t from h).symm
  | cons x w ih =>
    rw [List.reverse_cons, List.map_append]
    exact (ih h.2).append ⟨x.src_upsideDown, (x.tgt_upsideDown.trans h.1)⟩

/-- A sliced diagram upside down, its ends pointing as before. -/
def upsideDown {s t : List (TangleEnd κ)} (d : SlicedTangle κ (NoCoupon κ) s t) :
    SlicedTangle κ (NoCoupon κ) t s :=
  ⟨d.slices.reverse.map Slice.upsideDown, d.isPath.upsideDown⟩

end Canon.SlicedTangle
