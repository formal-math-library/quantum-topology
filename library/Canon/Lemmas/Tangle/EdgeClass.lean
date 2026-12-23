/-
Segments in a set of points of space as elements of its fundamental group.
-/
import Canon.Lemmas.Tangle.ComplementPaths

/-!
# Segments as elements of the fundamental group

Every point in the path component of a base point `b` is tied to `b` by a path, `b` itself by the
constant one.  So every path in this component has a class in the fundamental group at `b`, and a
product of paths the product of the classes.  A loop at `b` has its own class.  In a set `S` of
points of space the classes of straight segments satisfy `edge x y * edge y z = edge x z` for three
points of a convex part of `S`.

Products are written in the order of the paths, hence in the opposite of Mathlib's group.

## Main definitions

* `TangleB.pathClass`: the class of a path.
* `TangleB.edge`: the class of a segment.
-/

open Set unitInterval MulOpposite

noncomputable section

namespace TangleB

section PathClass

variable {X : Type*} [TopologicalSpace X] {b x y z : X}

/-- A class of paths from `b` to a point of its path component, constant for `b` itself. -/
def tether (h : Joined b x) : Path.Homotopic.Quotient b x :=
  open Classical in
  if e : x = b then (Path.Homotopic.Quotient.refl b).cast rfl e else .mk h.somePath

theorem tether_self (h : Joined b b) : tether h = .refl b := by
  rw [tether, dif_pos rfl]
  rfl

theorem joined_of_quotient (q : Path.Homotopic.Quotient x y) : Joined x y := by
  induction q using Path.Homotopic.Quotient.ind with | mk p => exact ⟨p⟩

/-- The class of a path in the fundamental group at `b`, its ends being tied to `b`; trivial when
the path is not in the path component of `b`. -/
def pathClass (b : X) (q : Path.Homotopic.Quotient x y) : (FundamentalGroup X b)ᵐᵒᵖ :=
  open Classical in
  if h : Joined b x then
    op (FundamentalGroup.fromPath
      ((tether h).trans (q.trans (tether (h.trans (joined_of_quotient q))).symm)))
  else 1

/-- The class of a product of paths. -/
theorem pathClass_trans (q : Path.Homotopic.Quotient x y) (r : Path.Homotopic.Quotient y z) :
    pathClass b (q.trans r) = pathClass b q * pathClass b r := by
  by_cases h : Joined b x
  · rw [pathClass, pathClass, pathClass, dif_pos h, dif_pos h,
      dif_pos (h.trans (joined_of_quotient q)), ← op_mul, FundamentalGroup.mul_def]
    congr 2
    simp only [Path.Homotopic.Quotient.trans_assoc]
    congr 2
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  · rw [pathClass, pathClass, pathClass, dif_neg h, dif_neg h,
      dif_neg fun h' => h (h'.trans (joined_of_quotient q).symm), one_mul]

/-- The class of a path in the other direction. -/
theorem pathClass_symm (q : Path.Homotopic.Quotient x y) :
    pathClass b q.symm = (pathClass b q)⁻¹ := by
  have h : pathClass b (.refl x) = 1 := by
    have := pathClass_trans (b := b) (.refl x) (.refl x)
    rw [Path.Homotopic.Quotient.refl_trans] at this
    exact mul_eq_left.1 this.symm
  exact eq_inv_of_mul_eq_one_right
    (by rw [← pathClass_trans, Path.Homotopic.Quotient.trans_symm, h])

/-- A loop at `b` has its own class. -/
theorem pathClass_self (q : Path.Homotopic.Quotient b b) :
    pathClass b q = op (FundamentalGroup.fromPath q) := by
  have hr : (Path.Homotopic.Quotient.refl b).symm = .refl b := by
    have := Path.Homotopic.Quotient.symm_trans (Path.Homotopic.Quotient.refl b)
    rwa [Path.Homotopic.Quotient.trans_refl] at this
  rw [pathClass, dif_pos (Joined.refl b), tether_self, Path.Homotopic.Quotient.refl_trans, hr,
    Path.Homotopic.Quotient.trans_refl]

end PathClass

variable {S K : Set (ℝ × ℝ × ℝ)} {x y z : ℝ × ℝ × ℝ}

/-- The class of the segment from `x` to `y` in the fundamental group of `S`; trivial when the
segment is not in `S`. -/
def edge (b : S) (x y : ℝ × ℝ × ℝ) : (FundamentalGroup S b)ᵐᵒᵖ :=
  open Classical in
  if h : ∀ t : I, segPoint x y t ∈ S then pathClass b (.mk (segPath x y h)) else 1

variable {b : S}

theorem edge_eq (h : ∀ t : I, segPoint x y t ∈ S) :
    edge b x y = pathClass b (.mk (segPath x y h)) := dif_pos h

/-- **The triangle rule**: three points of a convex part of the set. -/
theorem edge_mul_edge (hK : Convex ℝ K) (hKS : K ⊆ S) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    edge b x y * edge b y z = edge b x z := by
  rw [edge_eq fun t => hKS (segPoint_mem_of_convex hK hx hy t),
    edge_eq fun t => hKS (segPoint_mem_of_convex hK hy hz t),
    edge_eq fun t => hKS (segPoint_mem_of_convex hK hx hz t), ← pathClass_trans,
    ← Path.Homotopic.Quotient.mk_trans]
  congr 1
  exact Path.Homotopic.Quotient.eq.2 (homotopic_of_mem_convex hK hKS _ _
    (trans_mem (s := Subtype.val ⁻¹' K) (fun t => segPoint_mem_of_convex hK hx hy t)
      fun t => segPoint_mem_of_convex hK hy hz t) fun t => segPoint_mem_of_convex hK hx hz t)

theorem edge_self (hx : x ∈ S) : edge b x x = 1 :=
  mul_eq_left.1 (edge_mul_edge (convex_singleton x) (singleton_subset_iff.2 hx) (mem_singleton x)
    (mem_singleton x) (mem_singleton x))

theorem inv_edge (hK : Convex ℝ K) (hKS : K ⊆ S) (hx : x ∈ K) (hy : y ∈ K) :
    (edge b x y)⁻¹ = edge b y x :=
  inv_eq_of_mul_eq_one_right ((edge_mul_edge hK hKS hx hy hx).trans (edge_self (hKS hx)))

end TangleB
