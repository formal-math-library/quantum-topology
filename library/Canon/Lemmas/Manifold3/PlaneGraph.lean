/-
Explicit arcs, loops and small graphs in the complex plane.
-/
import Canon.Manifold3.Handlebody
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Algebra.Order.Field

/-!
# Arcs, loops and small graphs in the plane and on the line

Polynomial parametrisations of arcs and loops in `ℂ`, and the two trivalent graphs with two
vertices drawn with them: the theta graph and the dumbbell graph.  They serve as test data for
embedded graphs.

## Main definitions

* `Manifold3.PlaneGraph.arc s`: the parabolic arc from `-1` to `1` of height `s`.
* `Manifold3.PlaneGraph.teardrop v r`: a loop at `v`.
* `Manifold3.PlaneGraph.vert`, `thetaEdge`, `dumbbellEnds`, `dumbbellEdge`: vertices, edges and
  incidences of the theta graph and of the dumbbell graph.
* `Manifold3.PlaneGraph.lift`: the plane placed in `ℂ × ℝ` so that the theta graph lies in the
  standard handlebody of genus two, one hole in each of its two bounded faces.
* `Manifold3.PlaneGraph.lineVert`, `foldedEdge`: a dumbbell folded onto the real line, whose
  loops are segments run through twice; on the line no closed path is injective away from its
  ends (`not_injective_of_loop_real`).
-/

namespace Manifold3.PlaneGraph

theorem continuous_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => (⟨f x, g x⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

/-- The parabolic arc from `-1` to `1` in the plane with height `s` above the middle of the
segment: `t ↦ (2 t - 1) + s (1 - (2 t - 1) ^ 2) i`.  For `s = 0` it is the segment. -/
def arc (s : ℝ) : C(unitInterval, ℂ) :=
  ⟨fun t => ⟨2 * (t : ℝ) - 1, s * (1 - (2 * (t : ℝ) - 1) ^ 2)⟩,
    continuous_mk (by fun_prop) (by fun_prop)⟩

theorem arc_re (s : ℝ) (t : unitInterval) : (arc s t).re = 2 * (t : ℝ) - 1 := rfl

theorem arc_im (s : ℝ) (t : unitInterval) :
    (arc s t).im = s * (1 - (2 * (t : ℝ) - 1) ^ 2) := rfl

theorem arc_zero (s : ℝ) : arc s 0 = -1 := by
  apply Complex.ext
  · rw [arc_re]; simp
  · rw [arc_im]; simp

theorem arc_one (s : ℝ) : arc s 1 = 1 := by
  apply Complex.ext
  · rw [arc_re]; simp; norm_num
  · rw [arc_im]; simp; norm_num

/-- Every arc is injective. -/
theorem arc_injective (s : ℝ) : Function.Injective (arc s) := by
  intro t t' h
  have := congrArg Complex.re h
  rw [arc_re, arc_re] at this
  exact Subtype.ext (by linarith)

/-- Two arcs of different heights meet only at their common end points `-1` and `1`. -/
theorem arc_eq_arc {s s' : ℝ} (hs : s ≠ s') {t t' : unitInterval} (h : arc s t = arc s' t') :
    arc s t = -1 ∨ arc s t = 1 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [arc_re, arc_re] at hre
  rw [arc_im, arc_im] at him
  have htt : (t : ℝ) = t' := by linarith
  rw [← htt] at him
  have hx : (1 - (2 * (t : ℝ) - 1) ^ 2) = 0 := by
    have : (s - s') * (1 - (2 * (t : ℝ) - 1) ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd (sub_eq_zero.mp h1) hs
    · exact h1
  have hx' : (2 * (t : ℝ) - 1 - 1) * (2 * (t : ℝ) - 1 + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hx' with h1 | h1
  · right
    have h2 : (t : ℝ) = 1 := by linarith
    have ht : t = 1 := Subtype.ext (by rw [h2]; rfl)
    rw [ht, arc_one]
  · left
    have h2 : (t : ℝ) = 0 := by linarith
    have ht : t = 0 := Subtype.ext (by rw [h2]; rfl)
    rw [ht, arc_zero]

/-- The teardrop loop at `v` of size `r`: `t ↦ v + r t (1 - t) (1 + (2 t - 1) i)`.  It leaves
`v` at `t = 0` and returns to it at `t = 1`. -/
def teardrop (v : ℂ) (r : ℝ) : C(unitInterval, ℂ) :=
  ⟨fun t => ⟨v.re + r * ((t : ℝ) * (1 - t)), v.im + r * ((t : ℝ) * (1 - t)) * (2 * t - 1)⟩,
    continuous_mk (by fun_prop) (by fun_prop)⟩

theorem teardrop_re (v : ℂ) (r : ℝ) (t : unitInterval) :
    (teardrop v r t).re = v.re + r * ((t : ℝ) * (1 - t)) := rfl

theorem teardrop_im (v : ℂ) (r : ℝ) (t : unitInterval) :
    (teardrop v r t).im = v.im + r * ((t : ℝ) * (1 - t)) * (2 * t - 1) := rfl

theorem teardrop_zero (v : ℂ) (r : ℝ) : teardrop v r 0 = v := by
  apply Complex.ext
  · rw [teardrop_re]; simp
  · rw [teardrop_im]; simp

theorem teardrop_one (v : ℂ) (r : ℝ) : teardrop v r 1 = v := by
  apply Complex.ext
  · rw [teardrop_re]; simp
  · rw [teardrop_im]; simp

/-- A teardrop loop passes through each of its points once, except that it starts and ends at the
same point. -/
theorem teardrop_inj {v : ℂ} {r : ℝ} (hr : r ≠ 0) {s t : unitInterval}
    (h : teardrop v r s = teardrop v r t) : s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [teardrop_re, teardrop_re] at hre
  rw [teardrop_im, teardrop_im] at him
  have hu1 : (s : ℝ) * (1 - s) = (t : ℝ) * (1 - t) := by
    have : r * ((s : ℝ) * (1 - s)) = r * ((t : ℝ) * (1 - t)) := by linarith
    exact mul_left_cancel₀ hr this
  rw [hu1] at him
  by_cases hu : (t : ℝ) * (1 - t) = 0
  · have hu' : (s : ℝ) * (1 - s) = 0 := by linarith
    have hs : (s : ℝ) = 0 ∨ (s : ℝ) = 1 := by
      rcases mul_eq_zero.mp hu' with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
      rcases mul_eq_zero.mp hu with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact Or.inl (Subtype.ext (by rw [hs, ht]))
    · exact Or.inr (Or.inl ⟨Subtype.ext hs, Subtype.ext ht⟩)
    · exact Or.inr (Or.inr ⟨Subtype.ext hs, Subtype.ext ht⟩)
    · exact Or.inl (Subtype.ext (by rw [hs, ht]))
  · left
    have h2 : r * ((t : ℝ) * (1 - t)) * (2 * (s : ℝ) - 1) = r * ((t : ℝ) * (1 - t)) * (2 * t - 1) := by
      linarith
    have := mul_left_cancel₀ (mul_ne_zero hr hu) h2
    exact Subtype.ext (by linarith)

/-- A point of a teardrop loop of positive size whose real part is that of the base point is the
base point. -/
theorem teardrop_eq_of_re_eq {v : ℂ} {r : ℝ} (hr : r ≠ 0) {t : unitInterval}
    (h : (teardrop v r t).re = v.re) : teardrop v r t = v := by
  rw [teardrop_re] at h
  have hu : (t : ℝ) * (1 - t) = 0 := by
    have : r * ((t : ℝ) * (1 - t)) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hr
  apply Complex.ext
  · rw [teardrop_re, hu]; simp
  · rw [teardrop_im, hu]; simp

theorem teardrop_re_nonneg (v : ℂ) {r : ℝ} (hr : 0 ≤ r) (t : unitInterval) :
    v.re ≤ (teardrop v r t).re := by
  rw [teardrop_re]
  have := mul_nonneg hr (mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2))
  linarith

theorem teardrop_re_nonpos (v : ℂ) {r : ℝ} (hr : r ≤ 0) (t : unitInterval) :
    (teardrop v r t).re ≤ v.re := by
  rw [teardrop_re]
  have := mul_nonpos_of_nonpos_of_nonneg hr (mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2))
  linarith


/-! ### The theta graph and the dumbbell graph in the plane -/

/-- The two vertices of the theta graph and of the dumbbell graph: the points `-1` and `1`. -/
def vert : Fin 2 → ℂ := ![-1, 1]

theorem vert_zero : vert 0 = -1 := rfl

theorem vert_one : vert 1 = 1 := rfl

theorem vert_injective : Function.Injective vert := by
  have h01 : vert 0 ≠ vert 1 := by
    rw [vert_zero, vert_one]
    norm_num
  intro v w h
  fin_cases v <;> fin_cases w
  · rfl
  · exact absurd h h01
  · exact absurd h.symm h01
  · rfl

theorem mem_range_vert_of_eq {z : ℂ} (h : z = -1 ∨ z = 1) : z ∈ Set.range vert := by
  rcases h with h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩

/-- The three edges of the theta graph: the arcs from `-1` to `1` of heights `-1`, `0`, `1`. -/
def thetaEdge (e : Fin 3) : Set ℂ := Set.range (arc (((e : ℕ) : ℝ) - 1))

theorem vert_mem_thetaEdge (v : Fin 2) (e : Fin 3) : vert v ∈ thetaEdge e := by
  fin_cases v
  · exact ⟨0, arc_zero _⟩
  · exact ⟨1, arc_one _⟩

theorem thetaEdge_inter_subset {e e' : Fin 3} (h : e ≠ e') :
    thetaEdge e ∩ thetaEdge e' ⊆ Set.range vert := by
  rintro z ⟨⟨t, rfl⟩, ⟨t', ht'⟩⟩
  refine mem_range_vert_of_eq (arc_eq_arc ?_ ht'.symm)
  intro h'
  apply h
  have : ((e : ℕ) : ℝ) = ((e' : ℕ) : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective this)

/-- Each edge of the theta graph is an injective path from the vertex `-1` to the vertex `1`. -/
theorem exists_path_thetaEdge (e : Fin 3) : ∃ c : C(unitInterval, ℂ),
    Set.range c = thetaEdge e ∧ c 0 = vert 0 ∧ c 1 = vert 1 ∧
      ∀ s t, c s = c t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) :=
  ⟨arc _, rfl, arc_zero _, arc_one _, fun _ _ h => Or.inl (arc_injective _ h)⟩

/-- The circle of radius one about `2` meets the theta graph in its vertex `1` only. -/
theorem sphere_inter_thetaEdge_subset (e : Fin 3) :
    Metric.sphere (2 : ℂ) 1 ∩ thetaEdge e ⊆ Set.range vert := by
  rintro z ⟨hz, ⟨t, rfl⟩⟩
  refine mem_range_vert_of_eq (Or.inr ?_)
  have h1 : ‖arc (((e : ℕ) : ℝ) - 1) t - 2‖ = 1 := by simpa [dist_eq_norm] using hz
  have h2 := Complex.abs_re_le_norm (arc (((e : ℕ) : ℝ) - 1) t - 2)
  rw [h1, Complex.sub_re, arc_re] at h2
  have h3 : (2 : ℂ).re = 2 := rfl
  rw [h3] at h2
  have h4 := (abs_le.mp h2).1
  have h5 := t.2.2
  have h6 : (t : ℝ) = 1 := by linarith
  have ht : t = 1 := Subtype.ext (by rw [h6]; rfl)
  rw [ht, arc_one]

theorem vert_one_mem_sphere : vert 1 ∈ Metric.sphere (2 : ℂ) 1 := by
  simp [vert]
  norm_num

/-- Incidences of the dumbbell graph: at the vertex `v` the first two half-edges lie on the loop
`v` and the third on the bridge, which is the edge `2`. -/
def dumbbellEnds : Fin 2 → Fin 3 → Fin 3 := ![![0, 0, 2], ![1, 1, 2]]

/-- The edges of the dumbbell graph: a loop at `-1` to the left, a loop at `1` to the right, and
the segment between `-1` and `1`. -/
def dumbbellEdge : Fin 3 → Set ℂ :=
  ![Set.range (teardrop (-1) (-1)), Set.range (teardrop 1 1), Set.range (arc 0)]

theorem dumbbellEdge_zero : dumbbellEdge 0 = Set.range (teardrop (-1) (-1)) := rfl

theorem dumbbellEdge_one : dumbbellEdge 1 = Set.range (teardrop 1 1) := rfl

theorem dumbbellEdge_two : dumbbellEdge 2 = Set.range (arc 0) := rfl

theorem re_le_of_mem_dumbbellEdge_zero {z : ℂ} (h : z ∈ dumbbellEdge 0) : z.re ≤ -1 := by
  obtain ⟨t, rfl⟩ := h
  simpa using teardrop_re_nonpos (-1) (by norm_num : (-1 : ℝ) ≤ 0) t

theorem le_re_of_mem_dumbbellEdge_one {z : ℂ} (h : z ∈ dumbbellEdge 1) : 1 ≤ z.re := by
  obtain ⟨t, rfl⟩ := h
  simpa using teardrop_re_nonneg 1 (by norm_num : (0 : ℝ) ≤ 1) t

theorem eq_of_mem_dumbbellEdge_zero {z : ℂ} (h : z ∈ dumbbellEdge 0) (hz : -1 ≤ z.re) :
    z = -1 := by
  have h1 := re_le_of_mem_dumbbellEdge_zero h
  obtain ⟨t, rfl⟩ := h
  exact teardrop_eq_of_re_eq (by norm_num) (by simpa using le_antisymm h1 hz)

theorem eq_of_mem_dumbbellEdge_one {z : ℂ} (h : z ∈ dumbbellEdge 1) (hz : z.re ≤ 1) :
    z = 1 := by
  have h1 := le_re_of_mem_dumbbellEdge_one h
  obtain ⟨t, rfl⟩ := h
  exact teardrop_eq_of_re_eq (by norm_num) (by simpa using le_antisymm hz h1)

theorem re_mem_of_mem_dumbbellEdge_two {z : ℂ} (h : z ∈ dumbbellEdge 2) :
    -1 ≤ z.re ∧ z.re ≤ 1 := by
  obtain ⟨t, rfl⟩ := h
  rw [arc_re]
  constructor <;> linarith [t.2.1, t.2.2]

theorem dumbbellEdge_inter_subset {e e' : Fin 3} (h : e ≠ e') :
    dumbbellEdge e ∩ dumbbellEdge e' ⊆ Set.range vert := by
  rintro z ⟨hz, hz'⟩
  apply mem_range_vert_of_eq
  fin_cases e <;> fin_cases e'
  · exact absurd rfl h
  · have := re_le_of_mem_dumbbellEdge_zero hz
    have := le_re_of_mem_dumbbellEdge_one hz'
    linarith
  · exact Or.inl (eq_of_mem_dumbbellEdge_zero hz (re_mem_of_mem_dumbbellEdge_two hz').1)
  · have := re_le_of_mem_dumbbellEdge_zero hz'
    have := le_re_of_mem_dumbbellEdge_one hz
    linarith
  · exact absurd rfl h
  · exact Or.inr (eq_of_mem_dumbbellEdge_one hz (re_mem_of_mem_dumbbellEdge_two hz').2)
  · exact Or.inl (eq_of_mem_dumbbellEdge_zero hz' (re_mem_of_mem_dumbbellEdge_two hz).1)
  · exact Or.inr (eq_of_mem_dumbbellEdge_one hz' (re_mem_of_mem_dumbbellEdge_two hz).2)
  · exact absurd rfl h

theorem vert_mem_dumbbellEdge_iff (v : Fin 2) (e : Fin 3) :
    vert v ∈ dumbbellEdge e ↔ ∃ i, dumbbellEnds v i = e := by
  fin_cases v <;> fin_cases e
  · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨0, teardrop_zero _ _⟩⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have := le_re_of_mem_dumbbellEdge_one h
      simp [vert] at this
      norm_num at this
    · exfalso; revert h; decide
  · exact ⟨fun _ => ⟨2, rfl⟩, fun _ => ⟨0, arc_zero _⟩⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have := re_le_of_mem_dumbbellEdge_zero h
      simp [vert] at this
      norm_num at this
    · exfalso; revert h; decide
  · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨0, teardrop_zero _ _⟩⟩
  · exact ⟨fun _ => ⟨2, rfl⟩, fun _ => ⟨1, arc_one _⟩⟩

/-- Each loop of the dumbbell graph is a closed path at its vertex that is injective away from
its end points. -/
theorem exists_path_dumbbellEdge_loop (v : Fin 2) : ∃ c : C(unitInterval, ℂ),
    Set.range c = dumbbellEdge (Fin.castSucc v) ∧ c 0 = vert v ∧ c 1 = vert v ∧
      ∀ s t, c s = c t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  fin_cases v
  · exact ⟨teardrop (-1) (-1), rfl, teardrop_zero _ _, teardrop_one _ _,
      fun _ _ h => teardrop_inj (by norm_num) h⟩
  · exact ⟨teardrop 1 1, rfl, teardrop_zero _ _, teardrop_one _ _,
      fun _ _ h => teardrop_inj (by norm_num) h⟩

/-- The bridge of the dumbbell graph is an injective path from the vertex `-1` to the vertex
`1`. -/
theorem exists_path_dumbbellEdge_bridge : ∃ c : C(unitInterval, ℂ),
    Set.range c = dumbbellEdge 2 ∧ c 0 = vert 0 ∧ c 1 = vert 1 ∧
      ∀ s t, c s = c t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) :=
  ⟨arc 0, rfl, arc_zero _, arc_one _, fun _ _ h => Or.inl (arc_injective _ h)⟩

section FoldedDumbbell

open Set

/-- On the real line there is no closed path that is injective away from its end points: a
path from a point back to itself takes some value twice. -/
theorem not_injective_of_loop_real (c : C(unitInterval, ℝ)) (h01 : c 0 = c 1) :
    ¬ ∀ s t, c s = c t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  intro hinj
  set f : ℝ → ℝ := fun x => c (projIcc 0 1 zero_le_one x) with hf
  have hfc : Continuous f := c.continuous.comp continuous_projIcc
  have hh : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  have hh1 : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 1 := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  have hne : c ⟨1 / 2, by norm_num, by norm_num⟩ ≠ c 0 := by
    intro h
    rcases hinj _ _ h with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hh h
    · exact hh h
    · exact hh1 h
  have hf0 : f 0 = c 0 := by
    simp only [hf]
    congr 1
    exact projIcc_left zero_le_one
  have hf1 : f 1 = c 1 := by
    simp only [hf]
    congr 1
    exact projIcc_right zero_le_one
  have hfh : f (1 / 2) = c ⟨1 / 2, by norm_num, by norm_num⟩ := by
    simp only [hf]
    congr 1
    exact projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩
  set m : ℝ := (f 0 + f (1 / 2)) / 2 with hm
  have hm0 : m ≠ f 0 := by
    intro h
    apply hne
    rw [← hfh, ← hf0]
    linarith
  have hmh : m ≠ f (1 / 2) := by
    intro h
    apply hne
    rw [← hfh, ← hf0]
    linarith
  have hmem : m ∈ uIcc (f 0) (f (1 / 2)) := by
    rw [mem_uIcc]
    rcases le_total (f 0) (f (1 / 2)) with h | h
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hmem' : m ∈ uIcc (f (1 / 2)) (f 1) := by
    rw [hf1, ← h01, ← hf0, uIcc_comm]
    exact hmem
  obtain ⟨x, hx, hxm⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1 / 2) hfc.continuousOn hmem
  obtain ⟨y, hy, hym⟩ := intermediate_value_uIcc (a := (1 / 2 : ℝ)) (b := 1) hfc.continuousOn hmem'
  rw [uIcc_of_le (by norm_num)] at hx hy
  have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hy1 : y ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hy.1, hy.2⟩
  have hcx : c ⟨x, hx1⟩ = m := by
    rw [← hxm]
    simp only [hf]
    congr 1
    exact (projIcc_of_mem zero_le_one hx1).symm
  have hcy : c ⟨y, hy1⟩ = m := by
    rw [← hym]
    simp only [hf]
    congr 1
    exact (projIcc_of_mem zero_le_one hy1).symm
  rcases hinj _ _ (hcx.trans hcy.symm) with h | ⟨h, -⟩ | ⟨h, -⟩
  · have hxy : x = y := congrArg Subtype.val h
    have hxh : x = 1 / 2 := le_antisymm hx.2 (hxy ▸ hy.1)
    apply hmh
    rw [← hxm, hxh]
  · have hx0 : x = 0 := congrArg Subtype.val h
    apply hm0
    rw [← hxm, hx0]
  · have hx0 : x = 1 := congrArg Subtype.val h
    have := hx.2
    rw [hx0] at this
    norm_num at this

/-- The two vertices of the folded dumbbell on the real line. -/
def lineVert : Fin 2 → ℝ := ![0, 3]

theorem lineVert_injective : Function.Injective lineVert := by
  intro v w h
  fin_cases v <;> fin_cases w <;> simp [lineVert] at h ⊢

/-- The edges of the folded dumbbell on the real line: the segment from `-1` to `0`, the segment
from `3` to `4`, and the segment from `0` to `3` between the two vertices. -/
def foldedEdge : Fin 3 → Set ℝ := ![Icc (-1) 0, Icc 3 4, Icc 0 3]

theorem lineVert_mem_foldedEdge_iff (v : Fin 2) (e : Fin 3) :
    lineVert v ∈ foldedEdge e ↔ ∃ i, dumbbellEnds v i = e := by
  fin_cases v <;> fin_cases e
  · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by simp [lineVert, foldedEdge]⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · simp [lineVert, foldedEdge] at h
      norm_num at h
    · exfalso; revert h; decide
  · exact ⟨fun _ => ⟨2, rfl⟩, fun _ => by simp [lineVert, foldedEdge]⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · simp [lineVert, foldedEdge] at h
      norm_num at h
    · exfalso; revert h; decide
  · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by simp [lineVert, foldedEdge]; norm_num⟩
  · exact ⟨fun _ => ⟨2, rfl⟩, fun _ => by simp [lineVert, foldedEdge]⟩

theorem foldedEdge_inter_subset {e e' : Fin 3} (h : e ≠ e') :
    foldedEdge e ∩ foldedEdge e' ⊆ Set.range lineVert := by
  rintro z ⟨hz, hz'⟩
  have key : z = 0 ∨ z = 3 := by
    fin_cases e <;> fin_cases e' <;> simp [foldedEdge] at hz hz' h <;>
      first
        | exact Or.inl (le_antisymm (by linarith) (by linarith))
        | exact Or.inr (le_antisymm (by linarith) (by linarith))
  rcases key with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- Each end segment of the folded dumbbell is the image of a path that leaves its vertex and
comes back to it. -/
theorem exists_path_foldedEdge_loop (v : Fin 2) : ∃ c : C(unitInterval, ℝ),
    Set.range c = foldedEdge (Fin.castSucc v) ∧ c 0 = lineVert v ∧ c 1 = lineVert v := by
  fin_cases v
  · refine ⟨⟨fun t => |2 * (t : ℝ) - 1| - 1, by fun_prop⟩, ?_, ?_, ?_⟩
    · ext y
      simp only [ContinuousMap.coe_mk, mem_range, foldedEdge]
      constructor
      · rintro ⟨t, rfl⟩
        have h1 := t.2.1
        have h2 := t.2.2
        have h3 : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨by linarith [abs_nonneg (2 * (t : ℝ) - 1)], by linarith⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨-y / 2, by linarith, by linarith⟩, ?_⟩
        have : |2 * (-y / 2) - 1| = y + 1 := by
          rw [abs_of_nonpos (by linarith)]
          ring
        simp only [this]
        ring
    · simp [lineVert]
    · simp [lineVert]
      norm_num
  · refine ⟨⟨fun t => 4 - |2 * (t : ℝ) - 1|, by fun_prop⟩, ?_, ?_, ?_⟩
    · ext y
      simp only [ContinuousMap.coe_mk, mem_range, foldedEdge]
      constructor
      · rintro ⟨t, rfl⟩
        have h1 := t.2.1
        have h2 := t.2.2
        have h3 : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨by linarith, by linarith [abs_nonneg (2 * (t : ℝ) - 1)]⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨(y - 3) / 2, by linarith, by linarith⟩, ?_⟩
        have : |2 * ((y - 3) / 2) - 1| = 4 - y := by
          rw [abs_of_nonpos (by linarith)]
          ring
        simp only [this]
        ring
    · simp [lineVert]
      norm_num
    · simp [lineVert]
      norm_num

/-- The middle segment of the folded dumbbell is the image of a path from one vertex to the
other. -/
theorem exists_path_foldedEdge_bridge : ∃ c : C(unitInterval, ℝ),
    Set.range c = foldedEdge 2 ∧ c 0 = lineVert 0 ∧ c 1 = lineVert 1 := by
  refine ⟨⟨fun t => 3 * (t : ℝ), by fun_prop⟩, ?_, ?_, ?_⟩
  · ext y
    simp only [ContinuousMap.coe_mk, mem_range, foldedEdge]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨y / 3, by linarith, by linarith⟩, by ring⟩
  · simp [lineVert]
  · simp [lineVert]

end FoldedDumbbell

section HandlebodyTheta

open Set

/-- The plane placed at height `1 / 2` in `ℂ × ℝ`, turned by a quarter and moved so that the
two bounded faces of the theta graph come to lie around the points `0` and `1`. -/
noncomputable def lift (z : ℂ) : ℂ × ℝ := (1 / 2 - Complex.I * z, 1 / 2)

theorem isEmbedding_lift : Topology.IsEmbedding lift := by
  have hl : Function.LeftInverse (fun p : ℂ × ℝ => Complex.I * (p.1 - 1 / 2)) lift := by
    intro z
    simp only [lift]
    ring_nf
    simp
  exact hl.isEmbedding (by fun_prop) (by unfold lift; fun_prop)

theorem lift_arc_mem_handlebody {s : ℝ} (hs : s = -1 ∨ s = 0 ∨ s = 1) (t : unitInterval) :
    lift (arc s t) ∈ handlebody 2 := by
  have h0 := t.2.1
  have h1 := t.2.2
  set x : ℝ := 2 * (t : ℝ) - 1 with hx
  have hx1 : -1 ≤ x := by linarith
  have hx2 : x ≤ 1 := by linarith
  have hu : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hu1 : 1 - x ^ 2 ≤ 1 := by nlinarith
  have hre : (lift (arc s t)).1.re = 1 / 2 + s * (1 - x ^ 2) := by
    simp [lift, arc_im, hx]
  have him : (lift (arc s t)).1.im = -x := by
    simp [lift, arc_re, hx]
  have hsnd : (lift (arc s t)).2 = 1 / 2 := rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- norm at most 3
    have : ‖(lift (arc s t)).1‖ ^ 2 ≤ 3 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      rcases hs with rfl | rfl | rfl <;> nlinarith
    have h3 : ‖(lift (arc s t)).1‖ ≤ 3 := by
      nlinarith [norm_nonneg (lift (arc s t)).1]
    simpa using (by norm_num : (3 : ℝ) = (2 : ℕ) + 1) ▸ h3
  · intro k hk
    have key : (1 / 4 : ℝ) ^ 2 ≤ ‖(lift (arc s t)).1 - k‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · simp only [Nat.cast_zero, sub_zero, hre, him]
        rcases hs with rfl | rfl | rfl <;> nlinarith
      · simp only [Nat.cast_one, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          hre, him]
        rcases hs with rfl | rfl | rfl <;> nlinarith
    nlinarith [norm_nonneg ((lift (arc s t)).1 - k)]
  · rw [hsnd]
    constructor <;> norm_num

theorem lift_mem_handlebody_of_mem_thetaEdge {e : Fin 3} {z : ℂ} (hz : z ∈ thetaEdge e) :
    lift z ∈ handlebody 2 := by
  obtain ⟨t, rfl⟩ := hz
  refine lift_arc_mem_handlebody ?_ t
  fin_cases e <;> norm_num

theorem lift_vert_mem_handlebody (v : Fin 2) : lift (vert v) ∈ handlebody 2 :=
  lift_mem_handlebody_of_mem_thetaEdge (vert_mem_thetaEdge v 0)

end HandlebodyTheta

end Manifold3.PlaneGraph
