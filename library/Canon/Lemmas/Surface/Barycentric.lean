/-
The barycentric subdivision of a triangulated surface.
-/
import Canon.Lemmas.Surface.PuncturedTriangulation

/-!
# Barycentric subdivision of a triangulation by closed triangles

Each triangle of a triangulation by closed triangles is cut into six at its centre and at the
middles of its sides.  Every side of the new triangles joins two vertices of different kinds,
old vertices, middles and centres, so its two ends differ.

## Main definitions

* `Surface.Bary.place`: the subdivision map of one of the six pieces.
* `Surface.Bary.subSide`: the labelling of the sides of the pieces.
* `Surface.Bary.back`: the point of the subdivided space over a point of a triangle.

## Main results

* `Surface.PuncturedIdealTriangulation.exists_distinct_ends`: a subdivision, with more vertices,
  in which the two ends of every side differ.
-/

open Topology Set Function

noncomputable section

namespace Surface

namespace Bary

variable {F E : Type*}

theorem fin3_cases : ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by decide

theorem fin3_ne : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by decide

theorem fin3_add : ∀ k : Fin 3,
    k + 1 + 1 = k + 2 ∧ k + 1 + 2 = k ∧ k + 2 + 1 = k ∧ k + 2 + 2 = k + 1 := by decide

/-- The coordinates of a point of the simplex, starting from the vertex `k`. -/
theorem simplex_coords (x : stdSimplex ℝ (Fin 3)) (k : Fin 3) :
    0 ≤ (x : Fin 3 → ℝ) k ∧ 0 ≤ (x : Fin 3 → ℝ) (k + 1) ∧ 0 ≤ (x : Fin 3 → ℝ) (k + 2) ∧
      (x : Fin 3 → ℝ) k + (x : Fin 3 → ℝ) (k + 1) + (x : Fin 3 → ℝ) (k + 2) = 1 := by
  obtain ⟨h0, h1, h2, hs⟩ := stdSimplex_coords x
  have hk : ∀ j, 0 ≤ (x : Fin 3 → ℝ) j := fun j => by fin_cases j <;> assumption
  refine ⟨hk _, hk _, hk _, Eq.trans ?_ hs⟩
  fin_cases k <;> simp <;> ring

/-- Two points with the same coordinates from some vertex on are equal. -/
theorem simplex_ext {x y : stdSimplex ℝ (Fin 3)} (k : Fin 3)
    (h0 : (x : Fin 3 → ℝ) k = (y : Fin 3 → ℝ) k)
    (h1 : (x : Fin 3 → ℝ) (k + 1) = (y : Fin 3 → ℝ) (k + 1))
    (h2 : (x : Fin 3 → ℝ) (k + 2) = (y : Fin 3 → ℝ) (k + 2)) : x = y := by
  refine DFunLike.ext _ _ fun j => ?_
  have := fin3_cases j k
  rcases this with rfl | rfl | rfl <;> assumption

/-- The point of the simplex with coordinates `a`, `b`, `c` from the vertex `k` on. -/
def point (k : Fin 3) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    stdSimplex ℝ (Fin 3) :=
  ⟨fun j => if j = k then a else if j = k + 1 then b else c, fun j => by
    dsimp only; split_ifs <;> assumption, by
    rw [Fin.sum_univ_three]
    fin_cases k <;> simp <;> linarith⟩

@[simp] theorem point_apply_zero (k : Fin 3) {a b c : ℝ} (ha hb hc h) :
    (point k a b c ha hb hc h : Fin 3 → ℝ) k = a := if_pos rfl

@[simp] theorem point_apply_one (k : Fin 3) {a b c : ℝ} (ha hb hc h) :
    (point k a b c ha hb hc h : Fin 3 → ℝ) (k + 1) = b :=
  (if_neg (fin3_ne k).1).trans (if_pos rfl)

@[simp] theorem point_apply_two (k : Fin 3) {a b c : ℝ} (ha hb hc h) :
    (point k a b c ha hb hc h : Fin 3 → ℝ) (k + 2) = c :=
  (if_neg (fin3_ne k).2.1).trans (if_neg (fin3_ne k).2.2)

/-- The piece `(k, false)` runs from the vertex `k` to the middle of the side `k` to the centre,
the piece `(k, true)` from that middle to the vertex `k + 1` to the centre. -/
def place (p : Fin 3 × Bool) (y : stdSimplex ℝ (Fin 3)) : stdSimplex ℝ (Fin 3) :=
  let u := (y : Fin 3 → ℝ) 0
  let v := (y : Fin 3 → ℝ) 1
  let w := (y : Fin 3 → ℝ) 2
  point p.1 (if p.2 then u / 2 + w / 3 else u + v / 2 + w / 3)
    (if p.2 then u / 2 + v + w / 3 else v / 2 + w / 3) (w / 3)
    (by obtain ⟨h0, h1, h2, -⟩ := stdSimplex_coords y; split_ifs <;> positivity)
    (by obtain ⟨h0, h1, h2, -⟩ := stdSimplex_coords y; split_ifs <;> positivity)
    (by obtain ⟨-, -, h2, -⟩ := stdSimplex_coords y; positivity)
    (by obtain ⟨-, -, -, hs⟩ := stdSimplex_coords y; split_ifs <;> linarith)

/-- The subdivision map of a piece is continuous. -/
theorem continuous_place (p : Fin 3 × Bool) : Continuous (place p) := by
  obtain ⟨k, b⟩ := p
  refine continuous_induced_rng.2 (continuous_pi fun j => ?_)
  show Continuous fun y : stdSimplex ℝ (Fin 3) => (place (k, b) y : Fin 3 → ℝ) j
  have h : ∀ i, Continuous fun y : stdSimplex ℝ (Fin 3) => (y : Fin 3 → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rcases fin3_cases j k with rfl | rfl | rfl <;> cases b <;>
    simp only [place, point_apply_zero, point_apply_one, point_apply_two, Bool.false_eq_true,
      if_false, if_true] <;>
    first
    | exact h2.div_const 3
    | exact (h0.div_const 2).add (h2.div_const 3)
    | exact (h0.add (h1.div_const 2)).add (h2.div_const 3)
    | exact (h1.div_const 2).add (h2.div_const 3)
    | exact ((h0.div_const 2).add h1).add (h2.div_const 3)

/-- A point lies in the piece `p`. -/
def InPiece (p : Fin 3 × Bool) (x : stdSimplex ℝ (Fin 3)) : Prop :=
  (x : Fin 3 → ℝ) (p.1 + 2) ≤ (x : Fin 3 → ℝ) (if p.2 then p.1 else p.1 + 1) ∧
    (x : Fin 3 → ℝ) (if p.2 then p.1 else p.1 + 1) ≤
      (x : Fin 3 → ℝ) (if p.2 then p.1 + 1 else p.1)

/-- The coordinates of a point inside a piece. -/
def coords (p : Fin 3 × Bool) (x : stdSimplex ℝ (Fin 3)) (h : InPiece p x) :
    stdSimplex ℝ (Fin 3) :=
  let a := (x : Fin 3 → ℝ) p.1
  let b := (x : Fin 3 → ℝ) (p.1 + 1)
  let c := (x : Fin 3 → ℝ) (p.1 + 2)
  point 0 (if p.2 then 2 * (a - c) else a - b) (if p.2 then b - a else 2 * (b - c)) (3 * c)
    (by obtain ⟨h₁, h₂⟩ := h; split_ifs with hp <;> simp [hp] at h₁ h₂ <;> linarith)
    (by obtain ⟨h₁, h₂⟩ := h; split_ifs with hp <;> simp [hp] at h₁ h₂ <;> linarith)
    (by have := (simplex_coords x p.1).2.2.1; positivity)
    (by have := (simplex_coords x p.1).2.2.2; split_ifs <;> linarith)

/-- Every point lies in a piece. -/
theorem exists_inPiece (x : stdSimplex ℝ (Fin 3)) : ∃ p, InPiece p x := by
  set a := (x : Fin 3 → ℝ) 0
  set b := (x : Fin 3 → ℝ) 1
  set c := (x : Fin 3 → ℝ) 2
  rcases le_total a b with h₁ | h₁ <;> rcases le_total b c with h₂ | h₂ <;>
    rcases le_total a c with h₃ | h₃
  · exact ⟨(1, true), h₁, h₂⟩
  · exact ⟨(1, true), h₁, h₂⟩
  · exact ⟨(1, false), h₃, h₂⟩
  · exact ⟨(0, true), h₃, h₁⟩
  · exact ⟨(2, false), h₁, h₃⟩
  · exact ⟨(2, true), h₂, h₃⟩
  · exact ⟨(2, false), h₁, h₃⟩
  · exact ⟨(0, false), h₂, h₁⟩

/-- The subdivision map undoes the coordinates. -/
theorem place_coords (p : Fin 3 × Bool) (x : stdSimplex ℝ (Fin 3)) (h : InPiece p x) :
    place p (coords p x h) = x := by
  obtain ⟨k, b⟩ := p
  have := (simplex_coords x k).2.2.2
  refine simplex_ext k ?_ ?_ ?_ <;> cases b <;> simp [place, coords, point]

/-- The image of a piece map lies in the piece. -/
theorem inPiece_place (p : Fin 3 × Bool) (y : stdSimplex ℝ (Fin 3)) : InPiece p (place p y) := by
  obtain ⟨h0, h1, h2, -⟩ := stdSimplex_coords y
  obtain ⟨k, b⟩ := p
  cases b <;> simp only [InPiece, place, Bool.false_eq_true, if_false, if_true, point_apply_zero,
    point_apply_one, point_apply_two] <;> constructor <;> linarith

/-- The coordinates undo the subdivision map. -/
theorem coords_place (p : Fin 3 × Bool) (y : stdSimplex ℝ (Fin 3)) :
    coords p (place p y) (inPiece_place p y) = y := by
  obtain ⟨k, b⟩ := p
  obtain ⟨-, -, -, hs⟩ := stdSimplex_coords y
  refine simplex_ext 0 ?_ ?_ ?_ <;> cases b <;>
    simp only [coords, place, point_apply_zero, point_apply_one, point_apply_two,
      Bool.false_eq_true, if_false, if_true] <;> (try simp only [zero_add]) <;> linarith

/-- The two pieces at the middle of a side agree on their common segment. -/
theorem place_middle (k : Fin 3) {x y : stdSimplex ℝ (Fin 3)} (hx : (x : Fin 3 → ℝ) 0 = 0)
    (hy : (y : Fin 3 → ℝ) 1 = 0) (h0 : (y : Fin 3 → ℝ) 2 = (x : Fin 3 → ℝ) 2)
    (h1 : (y : Fin 3 → ℝ) 0 = (x : Fin 3 → ℝ) 1) : place (k, false) x = place (k, true) y := by
  refine simplex_ext k ?_ ?_ ?_ <;> simp [place, hx, hy, h0, h1]

/-- The two pieces at a vertex agree on their common segment. -/
theorem place_vertex (k : Fin 3) {x y : stdSimplex ℝ (Fin 3)} (hx : (x : Fin 3 → ℝ) 1 = 0)
    (hy : (y : Fin 3 → ℝ) 0 = 0) (h0 : (y : Fin 3 → ℝ) 1 = (x : Fin 3 → ℝ) 0)
    (h1 : (y : Fin 3 → ℝ) 2 = (x : Fin 3 → ℝ) 2) :
    place (k, false) x = place (k + 2, true) y := by
  refine simplex_ext k ?_ ?_ ?_ <;> fin_cases k <;> simp [place, point, hx, hy, h0, h1]

variable (side : F → Fin 3 → E) [∀ e, Nonempty {q : F × Fin 3 // side q.1 q.2 = e}]

/-- A chosen side on each edge. -/
def rep (e : E) : F × Fin 3 :=
  (Classical.arbitrary {q : F × Fin 3 // side q.1 q.2 = e}).1

open scoped Classical in
/-- The labelling of the sides of the pieces: the halves of the edges, the segments from a middle
to a centre (`false`) and those from a vertex to a centre (`true`). -/
def subSide (q : F × Fin 3 × Bool) (l : Fin 3) : (E × Bool) ⊕ (F × Fin 3 × Bool) :=
  let f := q.1
  let k := q.2.1
  match q.2.2, l with
  | false, 0 => .inl (side f k, decide ((f, k) = rep side (side f k)))
  | false, 1 => .inr (f, k, false)
  | false, 2 => .inr (f, k, true)
  | true, 0 => .inl (side f k, !decide ((f, k) = rep side (side f k)))
  | true, 1 => .inr (f, k + 1, true)
  | true, 2 => .inr (f, k, false)

/-- The chosen side carries its edge. -/
theorem side_rep (e : E) : side (rep side e).1 (rep side e).2 = e :=
  (Classical.arbitrary {q : F × Fin 3 // side q.1 q.2 = e}).2

/-- Every label of the subdivision is a side. -/
theorem subSide_surjective : ∀ e', ∃ q l, subSide side q l = e' := by
  classical
  rintro (⟨e, b⟩ | ⟨f, k, b⟩)
  · cases b
    · exact ⟨((rep side e).1, (rep side e).2, true), 0, by simp [subSide, side_rep]⟩
    · exact ⟨((rep side e).1, (rep side e).2, false), 0, by simp [subSide, side_rep]⟩
  · cases b
    · exact ⟨(f, k, false), 1, rfl⟩
    · exact ⟨(f, k, false), 2, rfl⟩

/-- A side of a piece on a given label. -/
theorem subSide_eq_inr {q : F × Fin 3 × Bool} {l : Fin 3} {f : F} {k : Fin 3} {b : Bool}
    (h : subSide side q l = .inr (f, k, b)) :
    q.1 = f ∧ (q.2, l) ∈ (if b then [((k, false), 2), ((k + 2, true), 1)]
      else [((k, false), 1), ((k, true), 2)] : List ((Fin 3 × Bool) × Fin 3)) := by
  obtain ⟨f', k', b'⟩ := q
  cases b' <;> fin_cases l <;> simp [subSide] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
    simp <;> decide +revert

/-- Equally labelled halves: a half before and a half after middles of glued sides. -/
theorem subSide_eq_inl {q : F × Fin 3 × Bool} {l : Fin 3} {e : E} {b : Bool}
    (h : subSide side q l = .inl (e, b)) :
    l = 0 ∧ side q.1 q.2.1 = e ∧ ((q.1, q.2.1) = rep side e ↔ q.2.2 ≠ b) := by
  classical
  obtain ⟨f', k', b'⟩ := q
  cases b' <;> fin_cases l <;> simp [subSide] at h <;> obtain ⟨rfl, hb⟩ := h <;>
    refine ⟨rfl, rfl, ?_⟩ <;> cases b <;> simp_all

/-- No label of the subdivision is a side three times. -/
theorem subSide_le_two (hs : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 →
    side q.1 q.2 = side r.1 r.2 → p = q ∨ q = r ∨ p = r)
    (p q r : (F × Fin 3 × Bool) × Fin 3) (h₁ : subSide side p.1 p.2 = subSide side q.1 q.2)
    (h₂ : subSide side q.1 q.2 = subSide side r.1 r.2) : p = q ∨ q = r ∨ p = r := by
  classical
  obtain ⟨⟨f, k, b⟩, l⟩ := p
  obtain ⟨⟨g, j, c⟩, m⟩ := q
  obtain ⟨⟨g', j', c'⟩, m'⟩ := r
  rcases hp : subSide side (f, k, b) l with ⟨e, t⟩ | ⟨f₀, k₀, t⟩
  · obtain ⟨rfl, he, hb⟩ := subSide_eq_inl side hp
    obtain ⟨rfl, hg, hc⟩ := subSide_eq_inl side (h₁.symm.trans hp)
    obtain ⟨rfl, hg', hc'⟩ := subSide_eq_inl side ((h₁.trans h₂).symm.trans hp)
    have key : ∀ {x y : F × Fin 3} {u v : Bool}, x = y → (x = rep side e ↔ u ≠ t) →
        (y = rep side e ↔ v ≠ t) → ((x, u) : (F × Fin 3) × Bool) = (y, v) := by
      rintro x y u v rfl hu hv
      have := hu.symm.trans hv
      cases u <;> cases v <;> cases t <;> simp_all
    rcases hs (f, k) (g, j) (g', j') (he.trans hg.symm) (hg.trans hg'.symm) with h | h | h
    · have := key h hb hc
      simp_all
    · have := key h hc hc'
      simp_all
    · have := key h hb hc'
      simp_all
  · obtain ⟨hf, hb⟩ := subSide_eq_inr side hp
    obtain ⟨hg, hc⟩ := subSide_eq_inr side (h₁.symm.trans hp)
    obtain ⟨hg', hc'⟩ := subSide_eq_inr side ((h₁.trans h₂).symm.trans hp)
    dsimp only at hf hg hg'
    subst hf hg hg'
    cases t <;> simp at hb hc hc' <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      rcases hc' with hc' | hc' <;> simp_all

/-- The point of the subdivided space of a point in a piece of a triangle. -/
def lift (f : F) (p : Fin 3 × Bool) (x : stdSimplex ℝ (Fin 3)) (h : InPiece p x) :
    ClosedRealization (subSide side) :=
  ClosedRealization.mk (subSide side) (f, p.1, p.2) (coords p x h)

/-- The two pieces at the middle of a side agree on their common segment. -/
theorem lift_middle {f : F} {k : Fin 3} {x : stdSimplex ℝ (Fin 3)} (h₁ : InPiece (k, false) x)
    (h₂ : InPiece (k, true) x) : lift side f (k, false) x h₁ = lift side f (k, true) x h₂ := by
  have e : (x : Fin 3 → ℝ) (k + 1) = (x : Fin 3 → ℝ) k := by
    simp [InPiece] at h₁ h₂
    linarith [h₁.2, h₂.2]
  refine ClosedRealization.mk_eq_mk_of_glued ⟨1, 2, by simp, by simp [subSide], ?_, ?_, ?_, ?_⟩ <;>
    simp [coords, point, e]

/-- The two pieces at a vertex agree on their common segment. -/
theorem lift_vertex {f : F} {k k' : Fin 3} (hk : k' = k + 1) {x : stdSimplex ℝ (Fin 3)}
    (h₁ : InPiece (k, true) x) (h₂ : InPiece (k', false) x) :
    lift side f (k, true) x h₁ = lift side f (k', false) x h₂ := by
  subst hk
  obtain ⟨h11, h12, -, -⟩ := fin3_add k
  have e : (x : Fin 3 → ℝ) (k + 2) = (x : Fin 3 → ℝ) k := by
    simp [InPiece, h11, h12] at h₁ h₂
    linarith [h₁.1, h₂.1]
  refine ClosedRealization.mk_eq_mk_of_glued ⟨1, 2, by simp, by simp [subSide], ?_, ?_, ?_, ?_⟩ <;>
    simp [coords, point, h11, h12, e]

/-- At the centre all pieces agree. -/
theorem lift_centre {f : F} {x : stdSimplex ℝ (Fin 3)}
    (hx : ∀ i j, (x : Fin 3 → ℝ) i = (x : Fin 3 → ℝ) j) (p q : Fin 3 × Bool) (hp : InPiece p x)
    (hq : InPiece q x) : lift side f p x hp = lift side f q x hq := by
  have hin : ∀ r, InPiece r x := fun r => ⟨(hx _ _).le, (hx _ _).le⟩
  have hm : ∀ k, lift side f (k, true) x (hin _) = lift side f (k, false) x (hin _) := fun k =>
    (lift_middle side (hin _) (hin _)).symm
  have hv : ∀ k k', k' = k + 1 →
      lift side f (k', false) x (hin _) = lift side f (k, false) x (hin _) := fun k k' h =>
    (lift_vertex side h (hin _) (hin _)).symm.trans (hm k)
  have h0 : ∀ r, lift side f r x (hin r) = lift side f (0, false) x (hin _) := by
    rintro ⟨k, b⟩
    have : lift side f (k, b) x (hin _) = lift side f (k, false) x (hin _) := by
      cases b
      · rfl
      · exact hm k
    rw [this]
    fin_cases k
    exacts [rfl, hv 0 1 rfl, (hv 1 2 rfl).trans (hv 0 1 rfl)]
  exact (h0 p).trans (h0 q).symm

/-- A point has the same image from every piece that holds it. -/
theorem lift_eq_lift {f : F} {x : stdSimplex ℝ (Fin 3)} (p q : Fin 3 × Bool) (hp : InPiece p x)
    (hq : InPiece q x) : lift side f p x hp = lift side f q x hq := by
  by_cases hx : ∀ i j, (x : Fin 3 → ℝ) i = (x : Fin 3 → ℝ) j
  · exact lift_centre side hx p q hp hq
  obtain ⟨k, b⟩ := p
  obtain ⟨j, c⟩ := q
  -- away from the centre only neighbouring pieces share a point
  have hfar : ¬ ((x : Fin 3 → ℝ) k = (x : Fin 3 → ℝ) (k + 1) ∧
      (x : Fin 3 → ℝ) (k + 1) = (x : Fin 3 → ℝ) (k + 2)) := fun h => hx fun i l => by
    rcases fin3_cases i k with e | e | e <;> rcases fin3_cases l k with e' | e' | e' <;>
      rw [e, e'] <;> linarith [h.1, h.2]
  obtain ⟨h11, h12, h21, h22⟩ := fin3_add k
  rcases fin3_cases j k with rfl | rfl | rfl <;> cases b <;> cases c
  · rfl
  · exact lift_middle side hp hq
  · exact (lift_middle side hq hp).symm
  · rfl
  · simp [InPiece, h11, h12] at hp hq
    exact absurd ⟨by linarith, by linarith⟩ hfar
  · simp [InPiece, h11, h12] at hp hq
    exact absurd ⟨by linarith, by linarith⟩ hfar
  · exact lift_vertex side rfl hp hq
  · simp [InPiece, h11, h12] at hp hq
    exact absurd ⟨by linarith, by linarith⟩ hfar
  · simp [InPiece, h21, h22] at hp hq
    exact absurd ⟨by linarith, by linarith⟩ hfar
  · exact (lift_vertex side h21.symm hq hp).symm
  · simp [InPiece, h21, h22] at hp hq
    exact absurd ⟨by linarith, by linarith⟩ hfar
  · simp [InPiece, h21, h22] at hp hq
    exact absurd ⟨by linarith, by linarith⟩ hfar

/-- The point of the subdivided space over a point of a triangle. -/
def back (f : F) (x : stdSimplex ℝ (Fin 3)) : ClosedRealization (subSide side) :=
  lift side f (exists_inPiece x).choose x (exists_inPiece x).choose_spec

/-- Over a point of a piece. -/
theorem back_eq {f : F} {x : stdSimplex ℝ (Fin 3)} (p : Fin 3 × Bool) (h : InPiece p x) :
    back side f x = lift side f p x h :=
  lift_eq_lift side _ p _ h

/-- The first half of a side and the second half of a glued one have one image. -/
theorem back_eq_back_of_half
    (hs : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r)
    {f g : F} {k l : Fin 3} {x y : stdSimplex ℝ (Fin 3)} (hne : (f, k) ≠ (g, l))
    (hside : side f k = side g l) (hx : (x : Fin 3 → ℝ) (k + 2) = 0)
    (hy : (y : Fin 3 → ℝ) (l + 2) = 0) (h0 : (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1))
    (h1 : (y : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) k)
    (hle : (x : Fin 3 → ℝ) (k + 1) ≤ (x : Fin 3 → ℝ) k) : back side f x = back side g y := by
  classical
  have hp : InPiece (k, false) x :=
    ⟨by simp [hx, (simplex_coords x k).2.1], by simpa using hle⟩
  have hq : InPiece (l, true) y :=
    ⟨by simp [hy, h0, (simplex_coords x k).2.1], by simpa [h0, h1] using hle⟩
  rw [back_eq side _ hp, back_eq side _ hq]
  -- exactly one of the two glued sides is the chosen one
  have hrep : decide ((f, k) = rep side (side f k)) = !decide ((g, l) = rep side (side g l)) := by
    rw [← hside]
    rcases hs (f, k) (g, l) (rep side (side f k)) hside (hside.symm.trans (side_rep side _).symm)
      with h | h | h
    · exact absurd h hne
    · simp [h, show (f, k) ≠ rep side (side f k) from fun e => hne (e.trans h.symm)]
    · simp [h, show (g, l) ≠ rep side (side f k) from fun e => hne (h.trans e.symm)]
  refine ClosedRealization.mk_eq_mk_of_glued ⟨0, 0, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · simp [subSide, ← hside, hrep]
  all_goals simp [coords, point, hx, hy, h0, h1]

/-- The point over a point of the glued space. -/
def backMap (hs : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 →
      side q.1 q.2 = side r.1 r.2 → p = q ∨ q = r ∨ p = r) :
    ClosedRealization side → ClosedRealization (subSide side) :=
  Quot.lift (fun p => back side p.1 p.2) fun ⟨f, x⟩ ⟨g, y⟩ => by
    rintro ⟨k, l, hne, hside, hx, hy, h0, h1⟩
    rcases le_total ((x : Fin 3 → ℝ) (k + 1)) ((x : Fin 3 → ℝ) k) with h | h
    · exact back_eq_back_of_half side hs hne hside hx hy h0 h1 h
    · exact (back_eq_back_of_half side hs hne.symm hside.symm hy hx h1.symm h0.symm
        (h0.symm ▸ h1.symm ▸ h)).symm

/-- A point of a piece lies over its image. -/
theorem backMap_mk_place (hs : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 →
      side q.1 q.2 = side r.1 r.2 → p = q ∨ q = r ∨ p = r)
    (q : F × Fin 3 × Bool) (y : stdSimplex ℝ (Fin 3)) :
    backMap side hs (ClosedRealization.mk side q.1 (place q.2 y)) =
      ClosedRealization.mk (subSide side) q y := by
  show back side q.1 (place q.2 y) = _
  rw [back_eq side _ (inPiece_place q.2 y), lift, coords_place]

/-- Glued points of the pieces have one image. -/
theorem mk_place_eq_of_glued
    (hs3 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r) {p q : (_ : F × Fin 3 × Bool) × stdSimplex ℝ (Fin 3)}
    (h : ClosedSideGlued (subSide side) p q) :
    ClosedRealization.mk side p.1.1 (place p.1.2 p.2) =
      ClosedRealization.mk side q.1.1 (place q.1.2 q.2) := by
  obtain ⟨⟨f, k, b⟩, x⟩ := p
  obtain ⟨⟨g, j, c⟩, y⟩ := q
  obtain ⟨l, m, hne, hlab, hx, hy, h0, h1⟩ := h
  dsimp only at hne hlab hx hy h0 h1
  rcases hp : subSide side (f, k, b) l with ⟨e, t⟩ | ⟨f₀, k₀, t⟩
  · -- halves of glued sides
    obtain ⟨rfl, he, hb⟩ := subSide_eq_inl side hp
    obtain ⟨rfl, hg, hc⟩ := subSide_eq_inl side (hlab.symm.trans hp)
    dsimp only at he hb hg hc
    simp only [zero_add] at hx hy h0 h1
    have hkj : (f, k) ≠ (g, j) := fun h => by
      rw [h] at hb
      have hbc := hb.symm.trans hc
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hne (by cases b <;> cases c <;> cases t <;> simp_all)
    have hbc : c = !b := by
      by_contra hne'
      obtain rfl : c = b := by cases b <;> cases c <;> simp_all
      rcases em ((f, k) = rep side e) with h | h
      · exact hkj (h.trans (hc.2 (hb.1 h)).symm)
      · have h' : (g, j) ≠ rep side e := fun h' => h (hb.2 (hc.1 h'))
        rcases hs3 (f, k) (g, j) (rep side e) (he.trans hg.symm)
          (hg.trans (side_rep side e).symm) with
          h'' | h'' | h''
        exacts [hkj h'', h' h'', h h'']
    subst hbc
    refine ClosedRealization.mk_eq_mk_of_glued ⟨k, j, hkj, he.trans hg.symm, ?_, ?_, ?_, ?_⟩ <;>
      cases b <;> simp [place, point, hx, hy, h0, h1] <;> ring
  · -- segments inside a triangle
    obtain ⟨hf, hb⟩ := subSide_eq_inr side hp
    obtain ⟨hg, hc⟩ := subSide_eq_inr side (hlab.symm.trans hp)
    dsimp only at hf hg
    subst hf hg
    congr 1
    cases t <;> simp at hb hc <;> rcases hb with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;>
      rcases hc with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;> simp at hx hy h0 h1
    all_goals first
      | exact absurd rfl hne
      | exact place_middle _ hx hy h0 h1
      | exact (place_middle _ hy hx h1.symm h0.symm).symm
      | exact place_vertex _ hx hy h0 h1
      | exact (place_vertex _ hy hx h1.symm h0.symm).symm

/-- The sum of the squares of the coordinates, on the glued space. -/
def squares : ClosedRealization side → ℝ :=
  Quot.lift (fun p => ∑ i, (p.2 : Fin 3 → ℝ) i ^ 2) fun ⟨f, x⟩ ⟨g, y⟩ => by
    rintro ⟨k, l, -, -, hx, hy, h0, h1⟩
    dsimp only at hx hy h0 h1
    have h : ∀ (z : Fin 3 → ℝ) (i : Fin 3),
        ∑ j, z j ^ 2 = z i ^ 2 + z (i + 1) ^ 2 + z (i + 2) ^ 2 := fun z i => by
      rw [Fin.sum_univ_three]; fin_cases i <;> simp <;> ring
    show ∑ i, (x : Fin 3 → ℝ) i ^ 2 = ∑ i, (y : Fin 3 → ℝ) i ^ 2
    rw [h _ k, h _ l, hx, hy, h0, h1]
    ring

omit [∀ e, Nonempty {q : F × Fin 3 // side q.1 q.2 = e}] in
/-- The two ends of every side of a piece differ. -/
theorem mk_place_corner_ne (q : F × Fin 3 × Bool) (l : Fin 3) :
    ClosedRealization.mk side q.1 (place q.2 (triangleCorner l)) ≠
      ClosedRealization.mk side q.1 (place q.2 (triangleCorner (l + 1))) := fun h => by
  have := congrArg (squares side) h
  obtain ⟨f, k, b⟩ := q
  revert this
  show ∑ i, (place (k, b) (triangleCorner l) : Fin 3 → ℝ) i ^ 2 =
    ∑ i, (place (k, b) (triangleCorner (l + 1)) : Fin 3 → ℝ) i ^ 2 → False
  simp only [Fin.sum_univ_three]
  fin_cases l <;> fin_cases k <;> cases b <;>
    simp [place, point, triangleCorner_apply] <;> norm_num

end Bary

/-- **The barycentric subdivision** of a triangulation by closed triangles has more vertices, and
its triangles are the six pieces of every triangle. -/
theorem PuncturedIdealTriangulation.exists_subdivision {Sbar F E : Type*} [TopologicalSpace Sbar]
    [T2Space Sbar] {P : Set Sbar} (T : PuncturedIdealTriangulation Sbar P F E)
    [∀ e, Nonempty {q : F × Fin 3 // T.side q.1 q.2 = e}] :
    ∃ (V : Set Sbar)
      (T' : PuncturedIdealTriangulation Sbar V (F × Fin 3 × Bool)
        ((E × Bool) ⊕ (F × Fin 3 × Bool))),
      P ⊆ V ∧ T'.side = Bary.subSide T.side ∧
        ∀ q y, T'.faceMap q y = T.faceMap q.1 (Bary.place q.2 y) := by
  have : Finite F := T.finite_faces
  let φ : F × Fin 3 × Bool → stdSimplex ℝ (Fin 3) → Sbar := fun q y =>
    T.faceMap q.1 (Bary.place q.2 y)
  have hinj : ∀ p q : (_ : F × Fin 3 × Bool) × stdSimplex ℝ (Fin 3), φ p.1 p.2 = φ q.1 q.2 →
      Relation.EqvGen (ClosedSideGlued (Bary.subSide T.side)) p q := fun p q h => by
    have := congrArg (Bary.backMap T.side T.side_le_two) (T.toHomeomorph.injective h)
    rw [Bary.backMap_mk_place, Bary.backMap_mk_place] at this
    exact Quot.eqvGen_exact this
  refine ⟨range fun c : (F × Fin 3 × Bool) × Fin 3 => φ c.1 (triangleCorner c.2),
    PuncturedIdealTriangulation.ofFaceMaps (Bary.subSide T.side) (Bary.subSide_surjective T.side)
      (Bary.subSide_le_two T.side T.side_le_two) φ
      (fun q => (T.continuous_faceMap q.1).comp (Bary.continuous_place q.2)) (fun s => ?_)
      (fun p q h => congrArg T.toHomeomorph (Bary.mk_place_eq_of_glued T.side T.side_le_two h))
      hinj rfl, ?_, rfl, fun _ _ => rfl⟩
  · obtain ⟨z, hz⟩ := T.toHomeomorph.surjective s
    obtain ⟨f, x, rfl⟩ := ClosedRealization.exists_rep z
    obtain ⟨p, hp⟩ := Bary.exists_inPiece x
    exact ⟨(f, p), Bary.coords p x hp, by
      simpa [φ, Bary.place_coords, PuncturedIdealTriangulation.faceMap] using hz⟩
  · rw [← T.range_corner]
    rintro _ ⟨⟨f, k⟩, rfl⟩
    refine ⟨((f, k, false), 0), congrArg (T.faceMap f) ?_⟩
    refine Bary.simplex_ext k ?_ ?_ ?_ <;> fin_cases k <;>
      simp [Bary.place, Bary.point, triangleCorner_apply]

/-- **Subdivision.** A triangulation by closed triangles has one with more vertices in which the
two ends of every side differ. -/
theorem PuncturedIdealTriangulation.exists_distinct_ends {Sbar F E : Type*} [TopologicalSpace Sbar]
    [T2Space Sbar] {P : Set Sbar} (T : PuncturedIdealTriangulation Sbar P F E) :
    ∃ (V : Set Sbar)
      (T' : PuncturedIdealTriangulation Sbar V (F × Fin 3 × Bool)
        ((E × Bool) ⊕ (F × Fin 3 × Bool))),
      P ⊆ V ∧ ∀ q l, T'.toHomeomorph (ClosedRealization.mk T'.side q (triangleCorner l)) ≠
        T'.toHomeomorph (ClosedRealization.mk T'.side q (triangleCorner (l + 1))) := by
  have : ∀ e, Nonempty {q : F × Fin 3 // T.side q.1 q.2 = e} := fun e => by
    obtain ⟨f, k, h⟩ := T.side_surjective e
    exact ⟨⟨(f, k), h⟩⟩
  obtain ⟨V, T', hV, -, hT'⟩ := T.exists_subdivision
  refine ⟨V, T', hV, fun q l h => Bary.mk_place_corner_ne T.side q l (T.toHomeomorph.injective ?_)⟩
  exact (hT' _ _).symm.trans (h.trans (hT' _ _))

end Surface
