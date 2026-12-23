/-
Tangles whose arcs rise at unit speed: each arc is the graph `t ↦ (x t, y t, t)` of a curve in the
`(x, y)`-plane over the height `t`.  Their points, velocities and images are explicit, which makes
them convenient examples of tangles with a prescribed projection to the `(x, z)`-plane.
-/
import Canon.Lemmas.Tangle.OfStrands
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set
open scoped ContDiff

namespace TangleB

variable {n : ℕ}

/-- The tangle `T` has no closed components and its `i`-th arc is the graph
`t ↦ (x i t, y i t, t)`. -/
def IsGraphOf (T : TangleB n 0) (x y : Fin n → ℝ → ℝ) : Prop :=
  ∀ i t, T.arc i t = (x i t, y i t, t)

namespace IsGraphOf

variable {T : TangleB n 0} {x y : Fin n → ℝ → ℝ}

/-- The first coordinate functions of a tangle of graphs are smooth. -/
theorem contDiff_x (h : T.IsGraphOf x y) (i : Fin n) : ContDiff ℝ ∞ (x i) := by
  have e : x i = fun t => (T.arc i t).1 := by
    funext t
    rw [h i t]
  rw [e]
  exact contDiff_fst.comp (T.arc_contDiff i)

/-- The second coordinate functions of a tangle of graphs are smooth. -/
theorem contDiff_y (h : T.IsGraphOf x y) (i : Fin n) : ContDiff ℝ ∞ (y i) := by
  have e : y i = fun t => (T.arc i t).2.1 := by
    funext t
    rw [h i t]
  rw [e]
  exact contDiff_fst.comp (contDiff_snd.comp (T.arc_contDiff i))

/-- The velocity of an arc of a tangle of graphs. -/
theorem deriv_arc (h : T.IsGraphOf x y) (i : Fin n) (t : ℝ) :
    deriv (T.arc i) t = (deriv (x i) t, deriv (y i) t, 1) := by
  have e : T.arc i = fun t => (x i t, y i t, t) := funext (h i)
  have hx : HasDerivAt (x i) (deriv (x i) t) t :=
    ((h.contDiff_x i).differentiable (by simp)).differentiableAt.hasDerivAt
  have hy : HasDerivAt (y i) (deriv (y i) t) t :=
    ((h.contDiff_y i).differentiable (by simp)).differentiableAt.hasDerivAt
  rw [e]
  exact (hx.prodMk (hy.prodMk (hasDerivAt_id' t))).deriv

/-- The points of a tangle of graphs. -/
theorem mem_carrier (h : T.IsGraphOf x y) {p : ℝ × ℝ × ℝ} :
    p ∈ T.carrier ↔ ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, p = (x i t, y i t, t) := by
  constructor
  · rintro (hp | hp)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      obtain ⟨t, ht, rfl⟩ := hi
      exact ⟨i, t, ht, h i t⟩
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0
  · rintro ⟨i, t, ht, rfl⟩
    exact Or.inl (mem_iUnion.2 ⟨i, t, ht, h i t⟩)

/-- The point of the `i`-th arc at height `t` lies on the tangle. -/
theorem point_mem_carrier (h : T.IsGraphOf x y) (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (x i t, y i t, t) ∈ T.carrier :=
  h.mem_carrier.2 ⟨i, t, ht, rfl⟩

end IsGraphOf

/-- The tangle of height `1` in the box of width `w` whose `i`-th arc is the graph
`t ↦ (x i t, y i t, t)`: the curves `(x i, y i)` are smooth, pairwise distinct at every height of
`[0, 1]`, they stay inside the box, and they start and end in the plane `y = 0`. -/
def ofGraphs (w : ℝ) (hw : 0 < w) (x y : Fin n → ℝ → ℝ)
    (hx : ∀ i, ContDiff ℝ ∞ (x i)) (hy : ∀ i, ContDiff ℝ ∞ (y i))
    (hsep : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, x i t = x j t → y i t = y j t → i = j)
    (hbox : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < x i t ∧ x i t < w ∧ -1 < y i t ∧ y i t < 1)
    (hends : ∀ i, y i 0 = 0 ∧ y i 1 = 0) : TangleB n 0 :=
  ofStrands w 1 hw one_pos (fun i t => (x i t, y i t, t))
    (fun i => (hx i).prodMk ((hy i).prodMk contDiff_id))
    (fun i t _ => by
      have hx' : HasDerivAt (x i) (deriv (x i) t) t :=
        ((hx i).differentiable (by simp)).differentiableAt.hasDerivAt
      have hy' : HasDerivAt (y i) (deriv (y i) t) t :=
        ((hy i).differentiable (by simp)).differentiableAt.hasDerivAt
      rw [(hx'.prodMk (hy'.prodMk (hasDerivAt_id' t))).deriv]
      intro h0
      have h1 : (1 : ℝ) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
      exact one_ne_zero h1)
    (fun i j t ht t' _ h => by
      have h3 : t = t' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      subst h3
      have h1 : x i t = x j t := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
      have h2 : y i t = y j t := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
      exact ⟨hsep i j t ht h1 h2, rfl⟩)
    (fun i t ht => by
      obtain ⟨h1, h2, h3, h4⟩ := hbox i t ⟨ht.1.le, ht.2.le⟩
      exact ⟨h1, h2, h3, h4, ht.1, ht.2⟩)
    (fun i => by
      obtain ⟨h1, h2, -, -⟩ := hbox i 0 ⟨le_rfl, zero_le_one⟩
      exact ⟨h1, h2, (hends i).1, Or.inl rfl⟩)
    (fun i => by
      obtain ⟨h1, h2, -, -⟩ := hbox i 1 ⟨zero_le_one, le_rfl⟩
      exact ⟨h1, h2, (hends i).2, Or.inr rfl⟩)

section

variable (w : ℝ) (hw : 0 < w) (x y : Fin n → ℝ → ℝ)
  (hx : ∀ i, ContDiff ℝ ∞ (x i)) (hy : ∀ i, ContDiff ℝ ∞ (y i))
  (hsep : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, x i t = x j t → y i t = y j t → i = j)
  (hbox : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < x i t ∧ x i t < w ∧ -1 < y i t ∧ y i t < 1)
  (hends : ∀ i, y i 0 = 0 ∧ y i 1 = 0)

/-- The tangle built from graphs is a tangle of graphs. -/
theorem isGraphOf_ofGraphs : (ofGraphs w hw x y hx hy hsep hbox hends).IsGraphOf x y :=
  fun _ _ => rfl

/-- The width of the tangle built from graphs. -/
@[simp] theorem ofGraphs_width : (ofGraphs w hw x y hx hy hsep hbox hends).width = w := rfl

/-- The height of the tangle built from graphs. -/
@[simp] theorem ofGraphs_height : (ofGraphs w hw x y hx hy hsep hbox hends).height = 1 := rfl

/-- The arcs of the tangle built from graphs. -/
@[simp] theorem ofGraphs_arc (i : Fin n) (t : ℝ) :
    (ofGraphs w hw x y hx hy hsep hbox hends).arc i t = (x i t, y i t, t) := rfl

end

end TangleB
