/-
The points of a simplex other than its vertices.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Topology

/-!
# A simplex without its vertices

The points of a simplex other than the vertices are those with two nonzero coordinates. They form a
connected open set, an inclusion of a face keeps them, and near a vertex they contain connected
sets.

## Main results

* `stdSimplex.ne_vertex_iff`, `stdSimplex.exists_ne_zero_pair`, `stdSimplex.map_ne_vertex`
* `stdSimplex.isPreconnected_ne_vertex`, `stdSimplex.exists_isPreconnected_subset`
-/

open Set Filter Topology

namespace stdSimplex

variable {n : ℕ} {x : stdSimplex ℝ (Fin n)}

/-- A point is a vertex exactly when the coordinate at the vertex is one. -/
theorem eq_vertex_iff {i : Fin n} : x = vertex i ↔ x i = 1 := by
  refine ⟨fun h => by simp [h], fun h => Subtype.ext (funext fun j => ?_)⟩
  rcases eq_or_ne j i with rfl | hj
  · exact h.trans (by simp)
  · have h1 := Finset.add_le_sum (fun k _ => x.2.1 k) (Finset.mem_univ i) (Finset.mem_univ j)
      hj.symm
    rw [x.2.2] at h1
    exact (le_antisymm (by linarith [show x.1 i = 1 from h]) (x.2.1 j)).trans (by simp [hj])

/-- A point of a simplex is not a vertex exactly when its coordinates are less than one. -/
theorem ne_vertex_iff : (∀ i, x ≠ vertex i) ↔ ∀ i, x i < 1 :=
  forall_congr' fun i => eq_vertex_iff.not.trans (le_one x i).lt_iff_ne.symm

/-- A point with two nonzero coordinates is not a vertex. -/
theorem ne_vertex_of_ne_zero {c d : Fin n} (hcd : c ≠ d) (hc : x c ≠ 0) (hd : x d ≠ 0) (i : Fin n) :
    x ≠ vertex i := fun e => by
  rw [e, vertex_coe] at hc hd
  exact hcd ((not_not.1 fun h => hc (Pi.single_eq_of_ne h _)).trans
    (not_not.1 fun h => hd (Pi.single_eq_of_ne h _)).symm)

/-- A point other than a vertex has two nonzero coordinates. -/
theorem exists_ne_zero_pair (hx : ∀ i, x ≠ vertex i) : ∃ c d, c ≠ d ∧ x c ≠ 0 ∧ x d ≠ 0 := by
  by_contra! hx'
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, x i ≠ 0 by rw [stdSimplex.sum_eq_one]; exact one_ne_zero)
  refine hx c (eq_vertex_iff.2 ?_)
  rw [← stdSimplex.sum_eq_one x,
    Finset.sum_eq_single c (fun d _ hd => hx' c d hd.symm hc) (by simp)]

/-- The inclusion of a face sends points other than vertices to such points. -/
theorem map_ne_vertex {m : ℕ} {f : Fin n → Fin m} (hf : Function.Injective f)
    (hx : ∀ i, x ≠ vertex i) (k : Fin m) : map f x ≠ vertex k := by
  obtain ⟨c, d, hcd, hc, hd⟩ := exists_ne_zero_pair hx
  have e (a : Fin n) : map f x (f a) = x a := by
    rw [map_coe, FunOnFinite.linearMap_apply_apply]
    simp [hf.eq_iff, Finset.filter_eq']
  exact ne_vertex_of_ne_zero (hf.ne hcd) (by rwa [e]) (by rwa [e]) k

/-- The points other than the vertices form an open set. -/
theorem isOpen_ne_vertex : IsOpen {x : stdSimplex ℝ (Fin n) | ∀ i, x ≠ vertex i} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_ne

/-- Near a vertex no other point is a vertex. -/
theorem eventually_ne_vertex (i : Fin n) :
    ∀ᶠ x in 𝓝[≠] (vertex i : stdSimplex ℝ (Fin n)), ∀ j, x ≠ vertex j :=
  eventually_all.2 fun j => by
    rcases eq_or_ne j i with rfl | h
    · exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds (vertex_injective.ne h.symm))

/-- The simplex without its vertices is connected. -/
theorem isPreconnected_ne_vertex (n : ℕ) :
    IsPreconnected {x : stdSimplex ℝ (Fin n) | ∀ i, x ≠ vertex i} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  have h : Subtype.val '' {x : stdSimplex ℝ (Fin n) | ∀ i, x ≠ vertex i} =
      stdSimplex ℝ (Fin n) ∩ ⋂ i, {y | y i < 1} := by
    ext y
    simp only [ne_vertex_iff]
    exact ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, mem_iInter.2 hx⟩,
      fun hy => ⟨⟨y, hy.1⟩, fun i => (mem_iInter.1 hy.2 i :), rfl⟩⟩
  rw [h]
  exact ((convex_stdSimplex ℝ _).inter (convex_iInter fun i =>
    convex_halfSpace_lt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 1)).isPreconnected

/-- A neighbourhood of a vertex without the vertex contains a connected one. -/
theorem exists_isPreconnected_subset {i : Fin n} {s : Set (stdSimplex ℝ (Fin n))}
    (hs : s ∈ 𝓝[≠] (vertex i : stdSimplex ℝ (Fin n))) :
    ∃ N ∈ 𝓝[≠] (vertex i : stdSimplex ℝ (Fin n)), N ⊆ s ∧ IsPreconnected N := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hs
  have hlt (x : stdSimplex ℝ (Fin n)) : x ≠ vertex i ↔ x.1 i < 1 :=
    eq_vertex_iff.not.trans (le_one x i).lt_iff_ne.symm
  refine ⟨{x | 1 - ε < x.1 i ∧ x.1 i < 1}, ?_, fun x hx => hball ⟨?_, (hlt x).2 hx.2⟩, ?_⟩
  · refine inter_mem (nhdsWithin_le_nhds ?_) ?_
    · exact (isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)).mem_nhds
        (by simp [hε])
    · filter_upwards [self_mem_nhdsWithin] with x hx using (hlt x).1 hx
  · rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hε]
    intro j
    have hxi := hx.1
    rcases eq_or_ne j i with rfl | hj
    · rw [Real.dist_eq, abs_lt]
      constructor <;> simp <;> linarith [hx.2]
    · have h1 := Finset.add_le_sum (fun k _ => x.2.1 k) (Finset.mem_univ i) (Finset.mem_univ j)
        hj.symm
      rw [x.2.2] at h1
      have h0 := x.2.1 j
      rw [Real.dist_eq, abs_lt]
      constructor <;> simp [hj] <;> linarith
  · rw [← IsInducing.subtypeVal.isPreconnected_image]
    have h : Subtype.val '' {x : stdSimplex ℝ (Fin n) | 1 - ε < x.1 i ∧ x.1 i < 1} =
        stdSimplex ℝ (Fin n) ∩ ({y | 1 - ε < y i} ∩ {y | y i < 1}) := by
      ext y
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩⟩
    rw [h]
    exact ((convex_stdSimplex ℝ _).inter
      ((convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _).inter
        (convex_halfSpace_lt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _))).isPreconnected

end stdSimplex
