import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The cone over a finite simplicial complex

A finite simplicial complex is given here by the set `L` of its simplices, finite sets of vertices,
the empty one among them. Its cone consists of the points of `ℝ^V` with coordinates `≥ 0` whose
positive coordinates are those of a simplex, and its polyhedron is the set of the unit vectors of
the cone. For the Euclidean norm the coordinates around a vertex are then smooth functions of each
other, and this is what is used when a combinatorial manifold is given a smooth structure.

## Main definitions

* `SimplicialCone.link`: the link of a vertex.
* `SimplicialCone.cone`, `SimplicialCone.unitCone`: the cone and the set of its unit vectors.
* `SimplicialCone.IsSphereLike`: complexes homeomorphic to a sphere, as are all their links.
-/

open Set Metric

noncomputable section

namespace SimplicialCone

variable {V : Type} [DecidableEq V]

/-- The link of the vertex `v`: the simplices without `v` that span a simplex with `v`. -/
def link (v : V) (L : Set (Finset V)) : Set (Finset V) := {s | v ∉ s ∧ insert v s ∈ L}

theorem link_comm {u v : V} (h : u ≠ v) (L : Set (Finset V)) :
    link u (link v L) = link v (link u L) := by
  ext s
  simp only [link, mem_ofPred_eq, Finset.mem_insert, not_or, Finset.insert_comm u v]
  exact ⟨fun ⟨a, b, c⟩ => ⟨b.2, ⟨h, a⟩, c⟩, fun ⟨a, b, c⟩ => ⟨b.2, ⟨h.symm, a⟩, c⟩⟩

/-- The point `q` with the coordinate of `v` made zero. -/
def erase (v : V) (q : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  q - EuclideanSpace.single v (q v)

theorem erase_apply (v w : V) (q : EuclideanSpace ℝ V) :
    erase v q w = if w = v then 0 else q w := by
  rw [erase, PiLp.sub_apply, PiLp.single_apply]
  split_ifs with h
  · rw [h, sub_self]
  · rw [sub_zero]

theorem single_add_erase (v : V) (q : EuclideanSpace ℝ V) :
    EuclideanSpace.single v (q v) + erase v q = q := add_sub_cancel _ _

theorem erase_smul (v : V) (t : ℝ) (q : EuclideanSpace ℝ V) : erase v (t • q) = t • erase v q := by
  ext w
  simp only [erase_apply, PiLp.smul_apply, smul_eq_mul, mul_ite, mul_zero]

theorem erase_single_add {v : V} {c : EuclideanSpace ℝ V} (h : c v = 0) (t : ℝ) :
    erase v (EuclideanSpace.single v t + c) = c := by
  ext w
  rw [erase_apply, PiLp.add_apply, PiLp.single_apply]
  split_ifs with hw
  · rw [hw, h]
  · rw [zero_add]

theorem norm_single_add_sq [Fintype V] {v : V} {c : EuclideanSpace ℝ V} (h : c v = 0) (t : ℝ) :
    ‖EuclideanSpace.single v t + c‖ ^ 2 = t ^ 2 + ‖c‖ ^ 2 := by
  rw [@norm_add_sq_real, EuclideanSpace.inner_single_left, h]
  simp

omit [DecidableEq V] in
/-- The cone over the set `L` of simplices: the points with coordinates `≥ 0` whose positive
coordinates are those of a simplex of `L`. -/
def cone (L : Set (Finset V)) : Set (EuclideanSpace ℝ V) :=
  {q | (∀ v, 0 ≤ q v) ∧ ∃ s ∈ L, ∀ v, v ∈ s ↔ 0 < q v}

theorem erase_mem_cone {L : Set (Finset V)} {v : V} {q : EuclideanSpace ℝ V} (h : q ∈ cone L)
    (hv : 0 < q v) : erase v q ∈ cone (link v L) := by
  obtain ⟨h0, s, hs, hsq⟩ := h
  refine ⟨fun w => ?_, s.erase v, ⟨Finset.notMem_erase _ _, ?_⟩, fun w => ?_⟩
  · rw [erase_apply]
    split_ifs
    exacts [le_rfl, h0 w]
  · rwa [Finset.insert_erase ((hsq v).2 hv)]
  · rw [erase_apply, Finset.mem_erase, hsq]
    split_ifs with hw
    · simp [hw]
    · exact and_iff_right hw

theorem apply_eq_zero_of_mem_cone_link {L : Set (Finset V)} {v : V} {c : EuclideanSpace ℝ V}
    (h : c ∈ cone (link v L)) : c v = 0 := by
  obtain ⟨h0, s, hs, hsc⟩ := h
  exact ((h0 v).eq_or_lt.resolve_right fun h => hs.1 ((hsc v).2 h)).symm

theorem single_add_mem_cone {L : Set (Finset V)} {v : V} {c : EuclideanSpace ℝ V}
    (h : c ∈ cone (link v L)) : EuclideanSpace.single v 1 + c ∈ cone L := by
  have hv := apply_eq_zero_of_mem_cone_link h
  obtain ⟨h0, s, hs, hsc⟩ := h
  have key (w : V) : (EuclideanSpace.single v (1 : ℝ) + c) w = if w = v then 1 else c w := by
    rw [PiLp.add_apply, PiLp.single_apply]
    split_ifs with h
    · rw [h, hv, add_zero]
    · rw [zero_add]
  refine ⟨fun w => ?_, insert v s, hs.2, fun w => ?_⟩
  · rw [key]
    split_ifs
    exacts [zero_le_one, h0 w]
  · rw [key, Finset.mem_insert, hsc]
    split_ifs with hw
    · simp [hw]
    · exact or_iff_right hw

omit [DecidableEq V] in
theorem smul_mem_cone {L : Set (Finset V)} {q : EuclideanSpace ℝ V} (h : q ∈ cone L) {t : ℝ}
    (ht : 0 < t) : t • q ∈ cone L := by
  obtain ⟨h0, s, hs, hsq⟩ := h
  refine ⟨fun w => mul_nonneg ht.le (h0 w), s, hs, fun w => (hsq w).trans ?_⟩
  exact (mul_pos_iff_of_pos_left ht).symm

variable [Fintype V]

omit [DecidableEq V] in
/-- The unit vectors of the cone over `L`. -/
def unitCone (L : Set (Finset V)) : Set (EuclideanSpace ℝ V) := cone L ∩ sphere 0 1

/-- The set `L` of simplices is like a sphere of dimension `k - 1`: it has the empty simplex, all
links of vertices are like spheres of dimension `k - 2`, and the unit vectors of its cone are
homeomorphic to the unit sphere of `ℝᵏ`. -/
def IsSphereLike : ℕ → Set (Finset V) → Prop
  | 0, L => L = {∅}
  | k + 1, L => ∅ ∈ L ∧ (∀ v, (link v L).Nonempty → IsSphereLike k (link v L)) ∧
      Nonempty (unitCone L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)

end SimplicialCone
