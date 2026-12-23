/-
The algebraic intersection number of two flows on a planar code vanishes.
-/
import Canon.Lemmas.Diagram.PlanarityCriterion
import Mathlib.Tactic.LinearCombination

/-!
# Intersection of two flows on a planar code

Two flows on the edges of a code drawn on the sphere that share no edge meet only at the vertices.
Their algebraic intersection number, the sum of the local numbers `flowMeet` over the vertices,
vanishes, because one of them is the coboundary of a function on the faces and that function is
constant along each edge of the other.  The virtual crossings of a virtual diagram are vertices of
such a code, which gives bounds by the number of virtual crossings.

## Main results

* `Diagram.PD.flowMeet`: the local intersection number of two flows at a vertex.
* `Diagram.PD.IsPlanar.sum_flowMeet_eq_zero`: the total intersection number is zero.
* `Diagram.PD.IsPlanar.abs_sum_flowMeet_le_card`: the part of the total away from a set of
  vertices, at each of which the local number is at most one in size, is bounded by their number.
* `Diagram.PD.Orientation.part`, `Diagram.PD.Orientation.abs_flowMeet_part_le_one`: the two
  flows that a two-colouring of the edges of an oriented code cuts out of the diagram.
-/

namespace Diagram

namespace PD

/-- The local intersection number of two flows at a vertex, from their values `a` and `b` on the
four darts in counterclockwise order: each value of `a` is multiplied with the sum of the values of
`b` on the darts before it.  For two straight passages it is the sign of the pair formed by the
direction of `b` and the direction of `a`. -/
def flowMeet (a b : ZMod 4 → ℤ) : ℤ :=
  a 1 * b 0 + a 2 * (b 0 + b 1) + a 3 * (b 0 + b 1 + b 2)

/-- A sum over `ZMod 4` has four terms. -/
theorem sum_zmod_four {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

variable {D : PD}

/-- On a planar code two flows that share no edge have intersection number zero. -/
theorem IsPlanar.sum_flowMeet_eq_zero (hD : D.IsPlanar) (a b : D.Dart → ℤ)
    (ha : ∀ d, a (D.edge d) = -a d) (hac : ∀ c, ∑ i : ZMod 4, a (c, i) = 0)
    (hb : ∀ d, b (D.edge d) = -b d) (hbc : ∀ c, ∑ i : ZMod 4, b (c, i) = 0)
    (hab : ∀ d, a d * b d = 0) :
    ∑ c, flowMeet (fun i => a (c, i)) (fun i => b (c, i)) = 0 := by
  obtain ⟨g, hface, hjump⟩ := hD.exists_flow_potential b hb hbc
  have hrot : ∀ d, g (D.rot d) = g (D.edge d) := fun d => by
    have h := hface (D.edge d)
    rwa [D.edge_edge] at h
  have htotal : ∑ d, (a d : ℚ) * g d = 0 := by
    have h1 : ∑ d, (a (D.edge d) : ℚ) * g (D.edge d) = ∑ d, (a d : ℚ) * g d :=
      Equiv.sum_comp D.edgePerm fun d => (a d : ℚ) * g d
    have h2 : ∀ d, (a (D.edge d) : ℚ) * g (D.edge d) = -((a d : ℚ) * g d) := fun d => by
      have h := congrArg (fun z : ℤ => (z : ℚ)) (hab d)
      push_cast at h
      rw [ha d]
      push_cast
      linear_combination h - (a d : ℚ) * hjump d
    simp only [h2, Finset.sum_neg_distrib] at h1
    linarith
  have hlocal : ∀ c, ((flowMeet (fun i => a (c, i)) (fun i => b (c, i)) : ℤ) : ℚ) =
      -∑ i : ZMod 4, (a (c, i) : ℚ) * g (c, i) := fun c => by
    have key : ∀ i : ZMod 4, g (c, i + 1) = g (c, i) - (b (c, i) : ℚ) := fun i => by
      rw [hjump (c, i), ← hrot (c, i)]
      show g (c, i + 1) = g (c, i) - (g (c, i) - g (c, i + 1))
      ring
    have h1 : g (c, 1) = g (c, 0) - (b (c, 0) : ℚ) := key 0
    have h2 : g (c, 2) = g (c, 1) - (b (c, 1) : ℚ) := key 1
    have h3 : g (c, 3) = g (c, 2) - (b (c, 2) : ℚ) := key 2
    have h4 : ((∑ i : ZMod 4, a (c, i) : ℤ) : ℚ) = 0 := by rw [hac c, Int.cast_zero]
    rw [sum_zmod_four] at h4 ⊢
    simp only [flowMeet]
    push_cast at h4 ⊢
    linear_combination g (c, 0) * h4 + (a (c, 1) : ℚ) * h1 + (a (c, 2) : ℚ) * (h1 + h2) +
      (a (c, 3) : ℚ) * (h1 + h2 + h3)
  rw [Fintype.sum_prod_type] at htotal
  have h : ((∑ c, flowMeet (fun i => a (c, i)) (fun i => b (c, i)) : ℤ) : ℚ) = 0 := by
    rw [Int.cast_sum, Finset.sum_congr rfl fun c _ => hlocal c, Finset.sum_neg_distrib, htotal,
      neg_zero]
  exact_mod_cast h

/-- On a planar code the intersection number of two flows that share no edge, taken outside a set
`s` of vertices, is at most the number of vertices in `s` in size, if every local number in `s` is
at most one in size. -/
theorem IsPlanar.abs_sum_flowMeet_le_card (hD : D.IsPlanar) (a b : D.Dart → ℤ)
    (ha : ∀ d, a (D.edge d) = -a d) (hac : ∀ c, ∑ i : ZMod 4, a (c, i) = 0)
    (hb : ∀ d, b (D.edge d) = -b d) (hbc : ∀ c, ∑ i : ZMod 4, b (c, i) = 0)
    (hab : ∀ d, a d * b d = 0) (s : Finset D.Crossing)
    (hs : ∀ c ∈ s, |flowMeet (fun i => a (c, i)) (fun i => b (c, i))| ≤ 1) :
    |∑ c ∈ sᶜ, flowMeet (fun i => a (c, i)) (fun i => b (c, i))| ≤ (s.card : ℤ) := by
  have h := hD.sum_flowMeet_eq_zero a b ha hac hb hbc hab
  rw [← Finset.sum_add_sum_compl s, add_comm] at h
  rw [eq_neg_of_add_eq_zero_left h, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hs).trans ?_)
  simp

namespace Orientation

variable (o : D.Orientation)

/-- The flow carried in the direction of the orientation by the edges where `p` is true: `1` on
a dart that leaves its vertex, `-1` on a dart that arrives, `0` where `p` is false. -/
def part (p : D.Dart → Bool) (d : D.Dart) : ℤ :=
  bif p d then (bif o.out d then 1 else -1) else 0

/-- If `p` is constant on every edge, the oriented edges where it holds change sign along edges,
as those of a flow do. -/
theorem part_edge {p : D.Dart → Bool} (hp : ∀ d, p (D.edge d) = p d) (d : D.Dart) :
    o.part p (D.edge d) = -o.part p d := by
  simp only [part, hp d, o.out_edge d]
  cases p d <;> cases o.out d <;> rfl

/-- The edges where `p` holds and those where it fails share no edge. -/
theorem part_mul_part_not (p : D.Dart → Bool) (d : D.Dart) :
    o.part p d * o.part (fun e => !p e) d = 0 := by
  simp only [part]
  cases p d <;> simp

/-- At a vertex the two parts together are the four oriented strand ends, so if one part is
balanced there, so is the other. -/
theorem sum_part_not {p : D.Dart → Bool} {c : D.Crossing}
    (h : ∑ i : ZMod 4, o.part p (c, i) = 0) :
    ∑ i : ZMod 4, o.part (fun e => !p e) (c, i) = 0 := by
  have h0 := o.out_opp (c, 0)
  have h1 := o.out_opp (c, 1)
  simp only [opp, zero_add, show (1 : ZMod 4) + 2 = 3 by decide] at h0 h1
  rw [sum_zmod_four] at h ⊢
  simp only [part] at h ⊢
  rw [h0, h1] at h ⊢
  revert h
  cases o.out (c, 0) <;> cases o.out (c, 1) <;> cases p (c, 0) <;> cases p (c, 1) <;>
    cases p (c, 2) <;> cases p (c, 3) <;> decide

/-- Where both strands keep their colour through a vertex, the colouring is balanced there. -/
theorem sum_part_of_straight {p : D.Dart → Bool} {c : D.Crossing}
    (h : ∀ i, p (c, i + 2) = p (c, i)) : ∑ i : ZMod 4, o.part p (c, i) = 0 := by
  have h0 := o.out_opp (c, 0)
  have h1 := o.out_opp (c, 1)
  have q0 := h 0
  have q1 := h 1
  simp only [opp, zero_add, show (1 : ZMod 4) + 2 = 3 by decide] at h0 h1 q0 q1
  rw [sum_zmod_four]
  simp only [part]
  rw [h0, h1, q0, q1]
  cases o.out (c, 0) <;> cases o.out (c, 1) <;> cases p (c, 0) <;> cases p (c, 1) <;> decide

/-- The two colours meet at most once in size at each vertex where one of them is balanced. -/
theorem abs_flowMeet_part_le_one {p : D.Dart → Bool} {c : D.Crossing}
    (h : ∑ i : ZMod 4, o.part p (c, i) = 0) :
    |flowMeet (fun i => o.part (fun e => !p e) (c, i)) (fun i => o.part p (c, i))| ≤ 1 := by
  have h0 := o.out_opp (c, 0)
  have h1 := o.out_opp (c, 1)
  simp only [opp, zero_add, show (1 : ZMod 4) + 2 = 3 by decide] at h0 h1
  rw [sum_zmod_four] at h
  simp only [flowMeet, part] at h ⊢
  rw [h0, h1] at h ⊢
  revert h
  cases o.out (c, 0) <;> cases o.out (c, 1) <;> cases p (c, 0) <;> cases p (c, 1) <;>
    cases p (c, 2) <;> cases p (c, 3) <;> decide

end Orientation

end PD

end Diagram
