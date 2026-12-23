/-
The change of the corner numbers under the slide of any run at a vertex of a pants pattern.
-/
import Canon.Lemmas.Surface.PantsPattern.RunShift
import Canon.Lemmas.Surface.VertexSlide.Step

/-!
# The slide of a run at a vertex of a pants pattern, on the corners

The slide of a run at the vertex on the common curve of two pairs of pants `p` and `p'` of a
pants pattern changes the number of points on every edge by `Surface.PantsPattern.runShift`.
This file reads the change in the triangles: the sides of the five triangles of `p` and of the
five triangles of `p'` change by a table in the labels of the sides
(`Surface.PantsPattern.localRunShift`), the sides of the triangles of the other pairs of pants
do not change, and twice a corner number changes by the changes on the two sides at the
corner minus the change on the opposite side (`Surface.PantsPattern.localCornerRunShift`).

## Main definitions

* `Surface.PantsPattern.localRunShift`, `Surface.PantsPattern.localCornerRunShift`: the change
  of the numbers of points on the sides, and twice the change of the corner numbers, in the
  five triangles of one of the two pairs of pants, as tables on which everything is decided.

## Main statements

* `Surface.PantsPattern.runShift_side_left`, `Surface.PantsPattern.runShift_side_right`,
  `Surface.PantsPattern.runShift_side_of_ne`: the change on the sides of the triangles.
* `Surface.PantsPattern.two_mul_eq_add_localCornerRunShift_left`,
  `Surface.PantsPattern.two_mul_eq_add_localCornerRunShift_right`,
  `Surface.PantsPattern.cornerNumber_eq_of_ne_of_ne`: the corner numbers after the slide of a
  run, in the triangles of `p`, of `p'` and of the other pairs of pants.
-/

open Sum

namespace Surface

open IdealRealization

namespace PantsPattern

variable {P Γ : Type*} {Q : PantsPattern P Γ} {p p' : P} {j j' : Fin 3}

/-- The change of the number of points on the sides of the triangles of a pair of pants of the
colour `c` under a slide at its port `j`, through the labels of the sides: `n` on the boundary
curve at the port `j`, and `s₁`, `s₂`, `s₃`, `s₄` on the four arcs with an end at the port
`j`, in the order in which they leave the port: the arc of the colour `c` to the port `j + 1`,
the arc of the colour `c` from the port `j - 1`, the arc of the other colour from the port
`j - 1` and the arc of the other colour to the port `j + 1`. -/
def localRunShift (c : Bool) (j : Fin 3) (n s₁ s₂ s₃ s₄ : ℤ) : Fin 3 ⊕ Fin 3 × Bool → ℤ
  | .inl l => if l = j then n else 0
  | .inr (l, b) =>
      if l = j then (if b = c then s₁ else s₄)
      else if l = j - 1 then (if b = c then s₂ else s₃) else 0

/-- Twice the change of the corner numbers of the triangles of a pair of pants of the colour
`c` under a slide at its port `j`: the changes on the two sides at the corner minus the change
on the side opposite to it. -/
def localCornerRunShift (c : Bool) (j : Fin 3) (n s₁ s₂ s₃ s₄ : ℤ) (t : Bool ⊕ Fin 3)
    (l : Fin 3) : ℤ :=
  localRunShift c j n s₁ s₂ s₃ s₄ (localSide c t l) +
    localRunShift c j n s₁ s₂ s₃ s₄ (localSide c t (l + 2)) -
      localRunShift c j n s₁ s₂ s₃ s₄ (localSide c t (l + 1))

/-- The table of the changes on the arcs of a pair of pants, through the places of the arcs
at the port. -/
theorem arcEnd_elim_eq_localRunShift (c : Bool) (j : Fin 3) (n : ℤ) (s : Fin 4 → ℤ)
    (x : Fin 3 × Bool) :
    (arcEnd c j x).elim 0 s = localRunShift c j n (s 0) (s 1) (s 2) (s 3) (inr x) := by
  obtain ⟨l, b⟩ := x
  simp only [arcEnd, localRunShift]
  split_ifs <;> rfl

/-- The shift of a run on the sides of the triangles of the first pair of pants, through the
labels of the sides. -/
theorem runShift_side_left (a : ZMod 10) (m : ℕ) (t : Bool ⊕ Fin 3) (l : Fin 3) :
    Q.runShift p j p' j' a m (Q.side (p, t) l) =
      localRunShift (Q.colour p) j (endShift a m 0 + endShift a m 5) (endShift a m 1)
        (endShift a m 2) (endShift a m 3) (endShift a m 4) (localSide (Q.colour p) t l) := by
  rw [side_eq]
  rcases localSide (Q.colour p) t l with l₀ | x
  · have e : Q.curve p l₀ = Q.curve p j ↔ l₀ = j :=
      ⟨fun e => (Q.curve_injective rfl e).2, fun e => by rw [e]⟩
    simp only [Sum.map_inl, runShift, localRunShift, e]
  · simp only [Sum.map_inr, runShift, if_true]
    exact arcEnd_elim_eq_localRunShift (Q.colour p) j _
      (fun i : Fin 4 => endShift a m ((i : ℕ) + 1)) x

/-- The shift of a run on the sides of the triangles of the second pair of pants, through the
labels of the sides. -/
theorem runShift_side_right (hc : Q.colour p' = !Q.colour p) (h : Q.curve p' j' = Q.curve p j)
    (a : ZMod 10) (m : ℕ) (t : Bool ⊕ Fin 3) (l : Fin 3) :
    Q.runShift p j p' j' a m (Q.side (p', t) l) =
      localRunShift (Q.colour p') j' (endShift a m 0 + endShift a m 5) (endShift a m 6)
        (endShift a m 7) (endShift a m 8) (endShift a m 9) (localSide (Q.colour p') t l) := by
  have hpp : p' ≠ p := by
    rintro rfl
    cases hp : Q.colour p' <;> simp [hp] at hc
  rw [side_eq]
  rcases localSide (Q.colour p') t l with l₀ | x
  · have e : Q.curve p' l₀ = Q.curve p j ↔ l₀ = j' := by
      rw [← h]
      exact ⟨fun e => (Q.curve_injective rfl e).2, fun e => by rw [e]⟩
    simp only [Sum.map_inl, runShift, localRunShift, e]
  · simp only [Sum.map_inr, runShift, if_neg hpp, if_true]
    exact arcEnd_elim_eq_localRunShift (Q.colour p') j' _
      (fun i : Fin 4 => endShift a m ((i : ℕ) + 6)) x

/-- A run does not change the numbers of points on the sides of the triangles of the other
pairs of pants. -/
theorem runShift_side_of_ne (hc : Q.colour p' = !Q.colour p) (h : Q.curve p' j' = Q.curve p j)
    (a : ZMod 10) (m : ℕ) {q : P} (hq : q ≠ p) (hq' : q ≠ p') (t : Bool ⊕ Fin 3) (l : Fin 3) :
    Q.runShift p j p' j' a m (Q.side (q, t) l) = 0 := by
  rw [side_eq]
  rcases localSide (Q.colour q) t l with l₀ | x
  · have e : Q.curve q l₀ ≠ Q.curve p j := by
      intro e
      by_cases hcq : Q.colour q = Q.colour p
      · exact hq (Q.curve_injective hcq e).1
      · have hcq' : Q.colour q = Q.colour p' := by
          rw [hc]
          cases hq1 : Q.colour q <;> cases hp1 : Q.colour p <;> simp_all
        exact hq' (Q.curve_injective hcq' (e.trans h.symm)).1
    simp only [Sum.map_inl, runShift, if_neg e]
  · simp only [Sum.map_inr, runShift, if_neg hq, if_neg hq']

variable {x x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ} {a : ZMod 10} {m : ℕ}

/-- **The corner numbers after the slide of a run, in the first pair of pants.**  Twice the
number of arcs around a corner of a triangle of `p` changes by `localCornerRunShift`. -/
theorem two_mul_eq_add_localCornerRunShift_left (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j)
    (hstep : ∀ f l, ((x' f l + x' f (l + 1) : ℕ) : ℤ) = (x f l + x f (l + 1) : ℕ) +
      slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' a) m (f, l) +
      slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' a) m (partner Q.side f l))
    (t : Bool ⊕ Fin 3) (l : Fin 3) :
    2 * (x' (p, t) l : ℤ) = 2 * (x (p, t) l : ℤ) +
      localCornerRunShift (Q.colour p) j (endShift a m 0 + endShift a m 5) (endShift a m 1)
        (endShift a m 2) (endShift a m 3) (endShift a m 4) t l := by
  have key := two_mul_cornerNumber_eq (y := x (p, t)) (y' := x' (p, t))
    (r := fun l => Q.runShift p j p' j' a m (Q.side (p, t) l))
    (fun l => by rw [hstep, add_assoc, slideShift_add_partner hc h]) l
  rw [key, runShift_side_left, runShift_side_left, runShift_side_left, localCornerRunShift]
  ring

/-- **The corner numbers after the slide of a run, in the second pair of pants.**  Twice the
number of arcs around a corner of a triangle of `p'` changes by `localCornerRunShift`. -/
theorem two_mul_eq_add_localCornerRunShift_right (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j)
    (hstep : ∀ f l, ((x' f l + x' f (l + 1) : ℕ) : ℤ) = (x f l + x f (l + 1) : ℕ) +
      slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' a) m (f, l) +
      slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' a) m (partner Q.side f l))
    (t : Bool ⊕ Fin 3) (l : Fin 3) :
    2 * (x' (p', t) l : ℤ) = 2 * (x (p', t) l : ℤ) +
      localCornerRunShift (Q.colour p') j' (endShift a m 0 + endShift a m 5) (endShift a m 6)
        (endShift a m 7) (endShift a m 8) (endShift a m 9) t l := by
  have key := two_mul_cornerNumber_eq (y := x (p', t)) (y' := x' (p', t))
    (r := fun l => Q.runShift p j p' j' a m (Q.side (p', t) l))
    (fun l => by rw [hstep, add_assoc, slideShift_add_partner hc h]) l
  rw [key, runShift_side_right hc h, runShift_side_right hc h, runShift_side_right hc h,
    localCornerRunShift]
  ring

/-- **The corner numbers after the slide of a run, in the other pairs of pants.**  The slide
of a run at the vertex on the common curve of `p` and `p'` does not change the corner numbers
of the triangles of the other pairs of pants. -/
theorem cornerNumber_eq_of_ne_of_ne (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j)
    (hstep : ∀ f l, ((x' f l + x' f (l + 1) : ℕ) : ℤ) = (x f l + x f (l + 1) : ℕ) +
      slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' a) m (f, l) +
      slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' a) m (partner Q.side f l))
    {q : P} (hq : q ≠ p) (hq' : q ≠ p') (t : Bool ⊕ Fin 3) (l : Fin 3) :
    x' (q, t) l = x (q, t) l := by
  have key := two_mul_cornerNumber_eq (y := x (q, t)) (y' := x' (q, t))
    (r := fun l => Q.runShift p j p' j' a m (Q.side (q, t) l))
    (fun l => by rw [hstep, add_assoc, slideShift_add_partner hc h]) l
  rw [runShift_side_of_ne hc h a m hq hq', runShift_side_of_ne hc h a m hq hq',
    runShift_side_of_ne hc h a m hq hq'] at key
  omega

end PantsPattern

end Surface
