import Canon.Lemmas.MilnorJoin.Principal

/-!
# Vertices of Milnor's infinite join

The vertex `1 · g` of the infinite join of a group depends continuously on `g`, the group
permutes the vertices by left translation, and the vertices are the points of one fibre of the
projection to the orbit space.

## Main statements

* `MilnorJoin.smul_vertex`: `g • (1 · h) = 1 · (g * h)`.
* `MilnorJoin.continuous_vertex`: the vertex map `G → E G` is continuous.
* `MilnorJoin.proj_eq_proj_vertex_iff`: the points over the image of a vertex are the vertices.
-/

open Function Set

namespace MilnorJoin

variable {G : Type*}

/-- The weights of the vertex `vertex g` of the infinite join are `1` at the index `0` and `0` at
the others. -/
@[simp]
theorem vertex_weight [One G] (g : G) : (vertex g).weight = Pi.single 0 1 :=
  rfl

/-- The coordinates of the vertex `vertex g` of the infinite join are `g` at the index `0` and `1`
at the others. -/
@[simp]
theorem vertex_coord [One G] (g : G) : (vertex g).coord = Pi.mulSingle 0 g :=
  rfl

/-- The weight of the vertex `vertex g` at the index `0` is `1`. -/
theorem vertex_weight_zero [One G] (g : G) : (vertex g).weight 0 = 1 := by
  simp

/-- The coordinate of the vertex `vertex g` at the index `0` is `g`. -/
theorem vertex_coord_zero [One G] (g : G) : (vertex g).coord 0 = g := by
  simp

/-- The vertex map is injective. -/
theorem vertex_injective [One G] : Injective (vertex : G → Point G) := fun g h hgh => by
  rw [← vertex_coord_zero g, hgh, vertex_coord_zero]

/-- The group permutes the vertices of the infinite join by left translation. -/
theorem smul_vertex [Group G] (g h : G) : g • vertex h = vertex (g * h) := by
  ext i
  · rfl
  · rcases eq_or_ne i 0 with rfl | hi
    · rw [smul_coord_of_ne (by simp), vertex_coord_zero, vertex_coord_zero]
    · rw [smul_coord, if_pos (by simp [Pi.single_eq_of_ne hi]), vertex_coord,
        Pi.mulSingle_eq_of_ne (M := fun _ => G) hi]

/-- A point of the infinite join whose weight at the coordinate `0` is `1` is a vertex. -/
theorem eq_vertex_of_weight_zero [One G] {x : Point G} (h : x.weight 0 = 1) :
    x = vertex (x.coord 0) := by
  have hw : ∀ i, i ≠ 0 → x.weight i = 0 := by
    intro i hi
    by_contra hne
    have h1 : x.weight 0 + x.weight i ≤ 1 := by
      have hsum := x.sum_weight
      rw [finsum_eq_sum_of_support_subset (s := x.finite_support.toFinset) _
        (by simp)] at hsum
      have hsub : ({0, i} : Finset ℕ) ⊆ x.finite_support.toFinset := by
        intro j hj
        rw [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · simp [h]
        · simpa using hne
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => x.weight_nonneg j)
      rw [Finset.sum_pair (Ne.symm hi), hsum] at this
      exact this
    have h2 := x.weight_nonneg i
    exact hne (le_antisymm (by linarith) h2)
  ext i
  · rcases eq_or_ne i 0 with rfl | hi
    · simp [h]
    · simp [hw i hi, Pi.single_eq_of_ne hi]
  · rcases eq_or_ne i 0 with rfl | hi
    · simp
    · rw [x.coord_eq_one i (hw i hi), vertex_coord, Pi.mulSingle_eq_of_ne (M := fun _ => G) hi]

/-- The points of the infinite join over the image of a vertex in the orbit space are the
vertices. -/
theorem proj_eq_proj_vertex_iff [Group G] [TopologicalSpace G] {x : Point G} (h : G) :
    proj G x = proj G (vertex h) ↔ x = vertex (x.coord 0) := by
  constructor
  · intro hx
    obtain ⟨g, rfl⟩ := proj_eq_proj_iff.1 hx
    rw [smul_vertex, vertex_coord_zero]
  · intro hx
    rw [hx]
    exact proj_eq_proj_iff.2 ⟨x.coord 0 * h⁻¹, by rw [smul_vertex, inv_mul_cancel_right]⟩

/-- The vertex `1 · g` of the infinite join depends continuously on `g`. -/
theorem continuous_vertex [One G] [TopologicalSpace G] :
    Continuous (vertex : G → Point G) := by
  refine continuous_iff.2 fun i => ⟨continuous_const, ?_⟩
  rcases eq_or_ne i 0 with rfl | hi
  · exact (continuous_id.congr fun g => (vertex_coord_zero g).symm).continuousOn
  · exact (continuous_const (y := (1 : G))).continuousOn.congr fun g _ => by
      rw [vertex_coord, Pi.mulSingle_eq_of_ne (M := fun _ => G) hi]

end MilnorJoin
