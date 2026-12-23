/-
Slides across a vertex as steps on corner numbers.
-/
import Canon.Lemmas.Surface.VertexSlide.CombOld

/-!
# Steps of corner numbers

A subset in normal position of a triangulated surface is given, up to isotopy, by its corner
numbers: the numbers of its arcs around the corners of the triangles.  The slide of an
innermost run of strands across a vertex (`Surface.IsSlideRun`) turns corner numbers into
corner numbers.  This file records the slide as a relation on corner numbers and its first
properties, which are pure arithmetic.

## Main definitions

* `Surface.IsSlideStep side σ x x'`: the corner numbers `x'` arise from the corner numbers `x`
  by the slide of a run across its vertex.

## Main results

* `Surface.two_mul_cornerNumber_eq`: the change of a corner number in terms of the changes of
  the numbers of points on the three sides of its triangle.
* `Surface.slideShift_add_partner_eq_of_side_eq`: the change of the number of points on an edge
  under a slide is the same at the two sides of the edge.
* `Surface.IsSlideStep.add_eq_partner`: a step keeps the property that the two sides of every
  edge carry the same number of points.
-/

namespace Surface

open IdealRealization

variable {F E : Type*}

/-- The corner numbers `x'` arise from the corner numbers `x` by one slide across a vertex:
some run `c, σ c, …, σ^(m-1) c` of corners can be slid across its vertex
(`Surface.IsSlideRun`), and the numbers of points on the sides which `x'` gives are those of
`x` changed by the shifts of the two ends of each side (`Surface.slideShift`): one point less
on each of the `m + 1` edge ends which the run crosses, one point more on the other edge ends
at the vertex. -/
def IsSlideStep (side : F → Fin 3 → E) (σ : Equiv.Perm (F × Fin 3)) (x x' : F → Fin 3 → ℕ) :
    Prop :=
  ∃ (c : F × Fin 3) (m : ℕ), IsSlideRun σ x c m ∧ ∀ f j, ((x' f j + x' f (j + 1) : ℕ) : ℤ) =
    (x f j + x f (j + 1) : ℕ) + slideShift σ c m (f, j) + slideShift σ c m (partner side f j)

/-- **The change of a corner number.**  If the numbers of points on the three sides of a
triangle change by `r 0`, `r 1`, `r 2`, then twice the number of arcs around the corner `l`
changes by the changes on the two sides at this corner minus the change on the side opposite
to it. -/
theorem two_mul_cornerNumber_eq {y y' : Fin 3 → ℕ} {r : Fin 3 → ℤ}
    (h : ∀ l, ((y' l + y' (l + 1) : ℕ) : ℤ) = (y l + y (l + 1) : ℕ) + r l) (l : Fin 3) :
    2 * (y' l : ℤ) = 2 * (y l : ℤ) + r l + r (l + 2) - r (l + 1) := by
  have h0 := h l
  have h1 := h (l + 1)
  have h2 := h (l + 2)
  rw [add_one_add_one] at h1
  rw [add_two_add_one] at h2
  push_cast at h0 h1 h2
  linarith

variable {side : F → Fin 3 → E}

/-- **The change of the number of points on an edge under a slide.**  The sum of the shifts of
the two ends of an edge is the same at the two sides of the edge: if two sides of triangles
carry the same label, then the shift at the start of one of them plus the shift at the start
of its partner is the same number for both. -/
theorem slideShift_add_partner_eq_of_side_eq (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) (σ : Equiv.Perm (F × Fin 3)) (c : F × Fin 3)
    (m : ℕ) {q q' : F × Fin 3} (hq : side q.1 q.2 = side q'.1 q'.2) :
    slideShift σ c m q + slideShift σ c m (partner side q.1 q.2) =
      slideShift σ c m q' + slideShift σ c m (partner side q'.1 q'.2) := by
  by_cases hqq : q = q'
  · rw [hqq]
  · have e1 : q = partner side q'.1 q'.2 := eq_partner hs hqq hq
    have e2 : partner side q.1 q.2 = q' := by
      rw [e1]
      exact partner_partner hs hb q'.1 q'.2
    rw [e2, ← e1, add_comm]

/-- **A step keeps the numbers on the two sides of an edge equal.**  If the corner numbers `x`
give the same number of points on the two sides of every edge, and `x'` arise from `x` by the
slide of a run across its vertex, then `x'` give the same number of points on the two sides of
every edge. -/
theorem IsSlideStep.add_eq_partner (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) {σ : Equiv.Perm (F × Fin 3)}
    {x x' : F → Fin 3 → ℕ}
    (hx : ∀ f j, x f j + x f (j + 1) = x (partner side f j).1 (partner side f j).2 +
      x (partner side f j).1 ((partner side f j).2 + 1))
    (h : IsSlideStep side σ x x') (f : F) (j : Fin 3) :
    x' f j + x' f (j + 1) = x' (partner side f j).1 (partner side f j).2 +
      x' (partner side f j).1 ((partner side f j).2 + 1) := by
  obtain ⟨c, m, -, hs'⟩ := h
  have h1 := hs' f j
  have h2 := hs' (partner side f j).1 (partner side f j).2
  have h3 := slideShift_add_partner_eq_of_side_eq hs hb σ c m
    (q := partner side f j) (q' := (f, j)) (partner_spec (hb f j)).2
  have h4 := hx f j
  have h5 : ((x' f j + x' f (j + 1) : ℕ) : ℤ) =
      (x' (partner side f j).1 (partner side f j).2 +
        x' (partner side f j).1 ((partner side f j).2 + 1) : ℕ) := by
    rw [h1, h2, ← h4]
    linarith
  exact_mod_cast h5

end Surface
