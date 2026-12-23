/-
Example triangulations: a point, an interval and the boundary of a triangle, with the winding
number of loops on the boundary of a triangle.
-/
import Canon.Triangulation.Basic
import Canon.Triangulation.Simplex
import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.Covering.SimplicialUniqueness
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Small triangulated spaces

This file collects examples for tests of notions on triangulations.

* `AbstractSimplicialComplex.toTriangulationB`: every finite complex triangulates its own
  geometric realisation.
* `AbstractSimplicialComplex.hollowTriangle`: the boundary of a triangle, a triangulated circle.
* `AbstractSimplicialComplex.hollowTriangleWinding`: the winding number of loops on the boundary
  of a triangle, a homomorphism from its fundamental group to the integers that takes the value
  `1` on the loop running once around, through the vertices `0`, `1`, `2` in this order
  (`AbstractSimplicialComplex.hollowTriangleWinding_boundary`).
* `AbstractSimplicialComplex.hollowTriangleRep`: the representations of its fundamental group by
  scalar matrices, a loop of winding number `m` acting as `t ^ m`.
-/

open Set Topology unitInterval

namespace AbstractSimplicialComplex

section Generic

variable {ι : Type*} [Fintype ι] (K : AbstractSimplicialComplex ι)

/-- The straight segment between two vertices of a closed face stays in that closed face. -/
theorem segment_vertex_mem_closedFace {s : Finset ι} {v w : ι} (hv : v ∈ s) (hw : w ∈ s)
    (t : I) :
    (1 - (t : ℝ)) • (K.vertex v : ι → ℝ) + (t : ℝ) • (K.vertex w : ι → ℝ) ∈ closedFace s := by
  classical
  rw [coe_vertex, coe_vertex]
  exact convex_closedFace s (single_mem_closedFace hv) (single_mem_closedFace hw)
    (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)

/-- The straight segment between the two end points of an edge of the complex lies in the
realisation. -/
theorem segment_vertex_mem_realization [DecidableEq ι] {v w : ι} (h : {v, w} ∈ K.faces) (t : I) :
    (1 - (t : ℝ)) • (K.vertex v : ι → ℝ) + (t : ℝ) • (K.vertex w : ι → ℝ) ∈ K.stdRealization :=
  closedFace_subset_realization K h
    (K.segment_vertex_mem_closedFace (Finset.mem_insert_self v {w})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) t)

/-- A straight path run backwards is the straight path between the exchanged end points. -/
theorem linePath_symm (x y : K.stdRealization) (h h') :
    (K.linePath x y h).symm = K.linePath y x h' := by
  ext t i
  change (K.linePath x y h (σ t) : ι → ℝ) i = (K.linePath y x h' t : ι → ℝ) i
  simp only [linePath_apply, coe_symm_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Generic

/-- Every finite complex triangulates its own geometric realisation, by the identity map. -/
abbrev toTriangulationB {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    TriangulationB K.stdRealization :=
  TriangulationB.ofHomeomorph K (Homeomorph.refl _)

/-- The boundary of a triangle: the complex on three vertices whose faces are the three vertices
and the three edges. -/
def hollowTriangle : AbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht => ⟨ht, fun h => hs.2 ?_⟩⟩
    rw [h] at hts
    exact Finset.univ_subset_iff.1 hts
  singleton_mem v := ⟨Finset.singleton_nonempty v, fun h => by
    have := congrArg Finset.card h
    simp at this⟩

/-- A set of at most two of the three vertices is a face of the boundary of a triangle. -/
theorem pair_mem_hollowTriangle (v w : Fin 3) : {v, w} ∈ hollowTriangle.faces := by
  refine ⟨Finset.insert_nonempty _ _, fun h => ?_⟩
  have h1 := congrArg Finset.card h
  have h2 : ({v, w} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two
  rw [h1] at h2
  simp at h2

/-- Every point of the boundary of a triangle has a vanishing coordinate. -/
theorem exists_eq_zero_of_mem_hollowTriangle {x : Fin 3 → ℝ}
    (hx : x ∈ hollowTriangle.stdRealization) : ∃ j, x j = 0 := by
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
  by_contra hne
  push Not at hne
  exact hs.2 (Finset.eq_univ_of_forall fun j => by_contra fun hj => hne j (hxs.2 j hj))

/-- The coordinates of a point of the boundary of a triangle add up to one. -/
theorem sum_eq_one_of_mem_hollowTriangle {x : Fin 3 → ℝ} (hx : x ∈ hollowTriangle.stdRealization) :
    x 0 + x 1 + x 2 = 1 := by
  have h := (hollowTriangle.realization_subset_stdSimplex hx).2
  rw [Fin.sum_univ_three] at h
  exact h

/-- The angle of a point of the boundary of a triangle, in turns: it grows from `0` to `1 / 3`
along the edge from the vertex `0` to the vertex `1`, from `1 / 3` to `2 / 3` along the edge
from `1` to `2`, and from `2 / 3` to `1` along the edge from `2` to `0`. -/
noncomputable def hollowTriangleAngle (x : Fin 3 → ℝ) : ℝ :=
  if x 1 = 0 then (2 + x 0) / 3 else (x 1 + 2 * x 2) / 3

/-- On the two edges through the vertex `1` the angle is `(x 1 + 2 * x 2) / 3` modulo `1`. -/
theorem coe_hollowTriangleAngle_of_eq_zero {x : Fin 3 → ℝ} (hx : x ∈ hollowTriangle.stdRealization)
    (h : x 0 = 0 ∨ x 2 = 0) :
    (hollowTriangleAngle x : AddCircle (1 : ℝ)) = (((x 1 + 2 * x 2) / 3 : ℝ) : AddCircle (1 : ℝ)) := by
  have hsum := sum_eq_one_of_mem_hollowTriangle hx
  unfold hollowTriangleAngle
  split_ifs with h1
  · rcases h with h0 | h2
    · have : x 2 = 1 := by linarith
      rw [h0, h1, this]
      norm_num
    · have : x 0 = 1 := by linarith
      rw [h1, h2, this]
      have e1 : ((2 + 1) / 3 : ℝ) = 0 + 1 := by norm_num
      have e2 : ((0 + 2 * 0) / 3 : ℝ) = 0 := by norm_num
      rw [e1, e2, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  · rfl

/-- The map from the boundary of a triangle to the circle `ℝ / ℤ` given by the angle. -/
noncomputable def hollowTriangleToCircle : C(hollowTriangle.stdRealization, AddCircle (1 : ℝ)) where
  toFun x := (hollowTriangleAngle x.1 : AddCircle (1 : ℝ))
  continuous_toFun := by
    rw [← continuousOn_univ]
    have hcover : (univ : Set hollowTriangle.stdRealization) =
        {x | x.1 1 = 0} ∪ {x | x.1 0 = 0 ∨ x.1 2 = 0} := by
      ext x
      simp only [mem_univ, mem_union, mem_ofPred_eq, true_iff]
      obtain ⟨j, hj⟩ := exists_eq_zero_of_mem_hollowTriangle x.2
      fin_cases j
      · exact Or.inr (Or.inl hj)
      · exact Or.inl hj
      · exact Or.inr (Or.inr hj)
    have hc : ∀ j : Fin 3, Continuous fun x : hollowTriangle.stdRealization => x.1 j := fun j =>
      (continuous_apply j).comp continuous_subtype_val
    rw [hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq (hc 1) continuous_const)
      ((isClosed_eq (hc 0) continuous_const).union (isClosed_eq (hc 2) continuous_const))
    · have h1 : ContinuousOn (fun x : hollowTriangle.stdRealization =>
          (((2 + x.1 0) / 3 : ℝ) : AddCircle (1 : ℝ))) {x | x.1 1 = 0} :=
        ((AddCircle.continuous_mk' (1 : ℝ)).comp
          ((continuous_const.add (hc 0)).div_const 3)).continuousOn
      refine h1.congr fun x hx => ?_
      have hx' : x.1 1 = 0 := hx
      simp only [hollowTriangleAngle, if_pos hx']
    · have h2 : ContinuousOn (fun x : hollowTriangle.stdRealization =>
          (((x.1 1 + 2 * x.1 2) / 3 : ℝ) : AddCircle (1 : ℝ))) {x | x.1 0 = 0 ∨ x.1 2 = 0} :=
        ((AddCircle.continuous_mk' (1 : ℝ)).comp
          (((hc 1).add (continuous_const.mul (hc 2))).div_const 3)).continuousOn
      exact h2.congr fun x hx => coe_hollowTriangleAngle_of_eq_zero x.2 hx

/-- The straight path in the real line from `a` to `b`. -/
def realSegment (a b : ℝ) : Path a b where
  toFun t := (1 - (t : ℝ)) * a + (t : ℝ) * b
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The coordinates of the points of the straight path between two vertices. -/
theorem linePath_vertex_apply {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (v w : Fin n) (h)
    (t : I) (j : Fin n) :
    (K.linePath (K.vertex v) (K.vertex w) h t : Fin n → ℝ) j =
      (1 - (t : ℝ)) * (if j = v then 1 else 0) + (t : ℝ) * (if j = w then 1 else 0) := by
  rw [linePath_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vertex_apply]

/-- Along the edge from the vertex `0` to the vertex `1` the angle grows from `0` to `1 / 3`. -/
theorem hollowTriangleToCircle_edge_zero_one (h) (t : I) :
    hollowTriangleToCircle (hollowTriangle.linePath (hollowTriangle.vertex 0)
      (hollowTriangle.vertex 1) h t) = ((realSegment 0 (1 / 3) t : ℝ) : AddCircle (1 : ℝ)) := by
  change (hollowTriangleAngle _ : AddCircle (1 : ℝ)) = _
  rw [coe_hollowTriangleAngle_of_eq_zero (Subtype.coe_prop _)
    (Or.inr (by rw [linePath_vertex_apply]; simp))]
  rw [linePath_vertex_apply, linePath_vertex_apply]
  congr 1
  simp [realSegment]
  ring

/-- Along the edge from the vertex `1` to the vertex `2` the angle grows from `1 / 3` to
`2 / 3`. -/
theorem hollowTriangleToCircle_edge_one_two (h) (t : I) :
    hollowTriangleToCircle (hollowTriangle.linePath (hollowTriangle.vertex 1)
      (hollowTriangle.vertex 2) h t) = ((realSegment (1 / 3) (2 / 3) t : ℝ) : AddCircle (1 : ℝ)) := by
  change (hollowTriangleAngle _ : AddCircle (1 : ℝ)) = _
  rw [coe_hollowTriangleAngle_of_eq_zero (Subtype.coe_prop _)
    (Or.inl (by rw [linePath_vertex_apply]; simp))]
  rw [linePath_vertex_apply, linePath_vertex_apply]
  congr 1
  simp [realSegment]
  ring

/-- Along the edge from the vertex `2` to the vertex `0` the angle grows from `2 / 3` to `1`. -/
theorem hollowTriangleToCircle_edge_two_zero (h) (t : I) :
    hollowTriangleToCircle (hollowTriangle.linePath (hollowTriangle.vertex 2)
      (hollowTriangle.vertex 0) h t) = ((realSegment (2 / 3) 1 t : ℝ) : AddCircle (1 : ℝ)) := by
  change (hollowTriangleAngle _ : AddCircle (1 : ℝ)) = _
  have h1 : (hollowTriangle.linePath (hollowTriangle.vertex 2) (hollowTriangle.vertex 0) h t :
      Fin 3 → ℝ) 1 = 0 := by
    rw [linePath_vertex_apply]; simp
  unfold hollowTriangleAngle
  rw [if_pos h1, linePath_vertex_apply]
  congr 1
  simp [realSegment]
  ring

/-- The winding number of loops on the boundary of a triangle, based at the vertex `0`: the
homomorphism from the fundamental group to the integers induced by the angle map to the
circle. -/
noncomputable def hollowTriangleWinding :
    FundamentalGroup hollowTriangle.stdRealization (hollowTriangle.vertex 0) →* Multiplicative ℤ :=
  (AddCircle.fundamentalGroupEquiv (1 : ℝ)
      (hollowTriangleToCircle (hollowTriangle.vertex 0))).toMonoidHom.comp
    (FundamentalGroup.map hollowTriangleToCircle (hollowTriangle.vertex 0))

/-- The loop that runs once around the boundary of a triangle, from the vertex `0` along the
edges to `1`, to `2` and back to `0`, the last edge being the edge from `0` to `2` run
backwards, has winding number `1`. -/
theorem hollowTriangleWinding_boundary (h01 h12 h02) :
    hollowTriangleWinding (FundamentalGroup.fromPath
      (((Path.Homotopic.Quotient.mk (hollowTriangle.linePath (hollowTriangle.vertex 0)
          (hollowTriangle.vertex 1) h01)).trans
        (Path.Homotopic.Quotient.mk (hollowTriangle.linePath (hollowTriangle.vertex 1)
          (hollowTriangle.vertex 2) h12))).trans
        (Path.Homotopic.Quotient.mk (hollowTriangle.linePath (hollowTriangle.vertex 0)
          (hollowTriangle.vertex 2) h02)).symm)) = Multiplicative.ofAdd 1 := by
  have h20 : ∀ t : I, (1 - (t : ℝ)) • (hollowTriangle.vertex 2 : Fin 3 → ℝ) +
      (t : ℝ) • (hollowTriangle.vertex 0 : Fin 3 → ℝ) ∈ hollowTriangle.stdRealization := fun t => by
    have := h02 (σ t)
    rw [add_comm]
    simpa using this
  set L : Path (hollowTriangle.vertex 0) (hollowTriangle.vertex 0) :=
    ((hollowTriangle.linePath (hollowTriangle.vertex 0) (hollowTriangle.vertex 1) h01).trans
      (hollowTriangle.linePath (hollowTriangle.vertex 1) (hollowTriangle.vertex 2) h12)).trans
      (hollowTriangle.linePath (hollowTriangle.vertex 2) (hollowTriangle.vertex 0) h20) with hL
  have e : ((Path.Homotopic.Quotient.mk (hollowTriangle.linePath (hollowTriangle.vertex 0)
          (hollowTriangle.vertex 1) h01)).trans
        (Path.Homotopic.Quotient.mk (hollowTriangle.linePath (hollowTriangle.vertex 1)
          (hollowTriangle.vertex 2) h12))).trans
        (Path.Homotopic.Quotient.mk (hollowTriangle.linePath (hollowTriangle.vertex 0)
          (hollowTriangle.vertex 2) h02)).symm = Path.Homotopic.Quotient.mk L := by
    rw [hL, ← hollowTriangle.linePath_symm _ _ h02 h20]
    rfl
  rw [e]
  set Γ : Path (0 : ℝ) 1 :=
    ((realSegment 0 (1 / 3)).trans (realSegment (1 / 3) (2 / 3))).trans (realSegment (2 / 3) 1)
    with hΓ
  have key := (AddCircle.fundamentalGroupEquiv_apply_eq_iff (1 : ℝ)
    (L.map hollowTriangleToCircle.continuous) ⟨Γ, Γ.continuous⟩ (fun t => ?_) 1).2 (by simp)
  · exact key
  · change ((Γ t : ℝ) : AddCircle (1 : ℝ)) = hollowTriangleToCircle (L t)
    rw [hΓ, hL, Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs with ht'
      · exact (hollowTriangleToCircle_edge_zero_one h01 _).symm
      · exact (hollowTriangleToCircle_edge_one_two h12 _).symm
    · exact (hollowTriangleToCircle_edge_two_zero h20 _).symm

/-- The representation of the fundamental group of the boundary of a triangle by scalar
matrices of size `k` in which a loop of winding number `m` acts as `t ^ m`. -/
noncomputable def hollowTriangleRep {F : Type*} [Field F] (k : ℕ) (t : Fˣ) :
    FundamentalGroup hollowTriangle.stdRealization (hollowTriangle.vertex 0) →*
      Matrix.GeneralLinearGroup (Fin k) F :=
  ((Units.map (Matrix.scalar (Fin k) : F →+* Matrix (Fin k) (Fin k) F).toMonoidHom).comp
    (zpowersHom Fˣ t)).comp hollowTriangleWinding

/-- The entries of the scalar representation. -/
theorem hollowTriangleRep_apply {F : Type*} [Field F] (k : ℕ) (t : Fˣ)
    (g : FundamentalGroup hollowTriangle.stdRealization (hollowTriangle.vertex 0)) (i j : Fin k) :
    (hollowTriangleRep k t g : Matrix (Fin k) (Fin k) F) i j =
      if i = j then ((t ^ Multiplicative.toAdd (hollowTriangleWinding g) : Fˣ) : F) else 0 := by
  change (Matrix.scalar (Fin k) ((zpowersHom Fˣ t (hollowTriangleWinding g) : Fˣ) : F)) i j = _
  rw [Matrix.scalar_apply, Matrix.diagonal_apply]
  rfl

/-- The scalar representation with `t = 1` is trivial. -/
theorem hollowTriangleRep_one {F : Type*} [Field F] (k : ℕ) :
    hollowTriangleRep k (1 : Fˣ) = 1 := by
  ext g i j
  rw [hollowTriangleRep_apply]
  simp [Matrix.one_apply]

/-! ### Lifts along a spanning tree, and the simplices of the boundary of a triangle -/

/-- The class of the straight path from the vertex `0` to the vertex `v` of the boundary of a
triangle.  These classes lift the vertices to the universal covering along the spanning tree
made of the two edges at the vertex `0`. -/
noncomputable def hollowTriangleLift (v : Fin 3) :
    Path.Homotopic.Quotient (hollowTriangle.vertex 0) (hollowTriangle.vertex v) :=
  Path.Homotopic.Quotient.mk (hollowTriangle.linePath (hollowTriangle.vertex 0)
    (hollowTriangle.vertex v)
    (hollowTriangle.segment_vertex_mem_realization (pair_mem_hollowTriangle 0 v)))

/-- The class of the loop at the vertex `0` of the boundary of a triangle that runs to the
vertex `a` along the spanning tree, then along the edge from `a` to `b`, and back along the
spanning tree. -/
noncomputable def hollowTriangleEdgeClass (a b : Fin 3) :
    FundamentalGroup hollowTriangle.stdRealization (hollowTriangle.vertex 0) :=
  FundamentalGroup.fromPath
    (((hollowTriangleLift a).trans (Path.Homotopic.Quotient.mk
      (hollowTriangle.linePath (hollowTriangle.vertex a) (hollowTriangle.vertex b)
        (hollowTriangle.segment_vertex_mem_realization (pair_mem_hollowTriangle a b))))).trans
      (hollowTriangleLift b).symm)

/-- The lift of the vertex `0` is the constant class. -/
theorem hollowTriangleLift_zero :
    hollowTriangleLift 0 = Path.Homotopic.Quotient.refl (hollowTriangle.vertex 0) := by
  unfold hollowTriangleLift
  rw [linePath_self, Path.Homotopic.Quotient.mk_refl]

/-- The edges of the spanning tree, run from the vertex `0`, have trivial loop class. -/
theorem hollowTriangleEdgeClass_zero_left (b : Fin 3) : hollowTriangleEdgeClass 0 b = 1 := by
  unfold hollowTriangleEdgeClass
  rw [hollowTriangleLift_zero, Path.Homotopic.Quotient.refl_trans]
  change FundamentalGroup.fromPath ((hollowTriangleLift b).trans (hollowTriangleLift b).symm) = 1
  rw [Path.Homotopic.Quotient.trans_symm]
  rfl

/-- Reversing an edge inverts its loop class. -/
theorem hollowTriangleEdgeClass_mul_swap (a b : Fin 3) :
    hollowTriangleEdgeClass b a * hollowTriangleEdgeClass a b = 1 := by
  unfold hollowTriangleEdgeClass
  rw [FundamentalGroup.mul_def]
  have h : (Path.Homotopic.Quotient.mk (hollowTriangle.linePath (hollowTriangle.vertex a)
      (hollowTriangle.vertex b)
      (hollowTriangle.segment_vertex_mem_realization (pair_mem_hollowTriangle a b)))).trans
      (Path.Homotopic.Quotient.mk (hollowTriangle.linePath (hollowTriangle.vertex b)
        (hollowTriangle.vertex a)
        (hollowTriangle.segment_vertex_mem_realization (pair_mem_hollowTriangle b a)))) =
      Path.Homotopic.Quotient.refl _ := by
    rw [← hollowTriangle.linePath_symm _ _
      (hollowTriangle.segment_vertex_mem_realization (pair_mem_hollowTriangle a b))
      (hollowTriangle.segment_vertex_mem_realization (pair_mem_hollowTriangle b a)),
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (hollowTriangleLift b).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk _), h,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
  rfl

/-- Reversing an edge inverts its loop class. -/
theorem hollowTriangleEdgeClass_swap (a b : Fin 3) :
    hollowTriangleEdgeClass b a = (hollowTriangleEdgeClass a b)⁻¹ :=
  eq_inv_of_mul_eq_one_left (hollowTriangleEdgeClass_mul_swap a b)

/-- The edge from the vertex `1` to the vertex `2`, the one outside the spanning tree, closes up
to a loop of winding number `1`. -/
theorem hollowTriangleWinding_edgeClass_one_two :
    hollowTriangleWinding (hollowTriangleEdgeClass 1 2) = Multiplicative.ofAdd 1 :=
  hollowTriangleWinding_boundary _ _ _

/-- The edge from the vertex `2` to the vertex `1` closes up to a loop of winding number `-1`. -/
theorem hollowTriangleWinding_edgeClass_two_one :
    hollowTriangleWinding (hollowTriangleEdgeClass 2 1) = Multiplicative.ofAdd (-1) := by
  rw [hollowTriangleEdgeClass_swap 1 2, map_inv, hollowTriangleWinding_edgeClass_one_two]
  rfl

/-- Different vertices of a complex are different points of its realisation. -/
theorem vertex_injective {ι : Type*} [Fintype ι] (K : AbstractSimplicialComplex ι) :
    Function.Injective K.vertex := by
  intro v w h
  have h1 : K.vertex w ∈ K.openStarB v := by
    rw [← h]
    exact K.vertex_mem_openStar_iff.2 rfl
  exact K.vertex_mem_openStar_iff.1 h1

/-- Every point of the boundary of a triangle is joined to the vertex `0` by a path. -/
theorem joined_hollowTriangle (x : hollowTriangle.stdRealization) :
    Joined (hollowTriangle.vertex 0) x := by
  obtain ⟨i, hi⟩ := hollowTriangle.exists_mem_openStar x
  exact ⟨(hollowTriangle.linePath (hollowTriangle.vertex 0) (hollowTriangle.vertex i)
    (hollowTriangle.segment_vertex_mem_realization (pair_mem_hollowTriangle 0 i))).trans
    (hollowTriangle.linePath (hollowTriangle.vertex i) x
      (hollowTriangle.lineMap_vertex_mem_realization' hi))⟩

open Classical in
/-- A class of paths from the vertex `0` of the boundary of a triangle to each of its points:
at the vertex `v` it is the class `hollowTriangleLift v` of the straight path along the spanning
tree, elsewhere the class of some path. -/
noncomputable def hollowTriangleSection (x : hollowTriangle.stdRealization) :
    Path.Homotopic.Quotient (hollowTriangle.vertex 0) x :=
  if h : ∃ v, hollowTriangle.vertex v = x then h.choose_spec ▸ hollowTriangleLift h.choose
  else Path.Homotopic.Quotient.mk (joined_hollowTriangle x).somePath

/-- The chosen path classes at the vertices are those of the spanning tree. -/
theorem hollowTriangleSection_vertex (v : Fin 3) :
    hollowTriangleSection (hollowTriangle.vertex v) = hollowTriangleLift v := by
  have h : ∃ w, hollowTriangle.vertex w = hollowTriangle.vertex v := ⟨v, rfl⟩
  have key : ∀ (w : Fin 3) (e : hollowTriangle.vertex w = hollowTriangle.vertex v),
      e ▸ hollowTriangleLift w = hollowTriangleLift v := by
    intro w e
    obtain rfl : w = v := hollowTriangle.vertex_injective e
    rfl
  unfold hollowTriangleSection
  rw [dif_pos h]
  exact key h.choose h.choose_spec

/-- The vertex `v` of the boundary of a triangle, as a simplex of dimension `0`. -/
def hollowTriangleVertexSimplex (v : Fin 3) : hollowTriangle.toTriangulationB.Simplex 0 :=
  ⟨{v}, hollowTriangle.singleton_mem v, Finset.card_singleton v⟩

/-- The edge of the boundary of a triangle opposite to the vertex `v`, as a simplex of
dimension `1`. -/
def hollowTriangleEdgeSimplex (v : Fin 3) : hollowTriangle.toTriangulationB.Simplex 1 :=
  ⟨{v}ᶜ, ⟨by revert v; decide, by revert v; decide⟩, by revert v; decide⟩

/-- Every simplex of dimension `0` of the boundary of a triangle is exactly one vertex. -/
theorem hollowTriangleVertexSimplex_bijective : Function.Bijective hollowTriangleVertexSimplex :=
  ⟨fun v w h => by
    have h1 : ({v} : Finset (Fin 3)) = {w} := congrArg Subtype.val h
    exact Finset.singleton_injective h1, fun s => by
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 s.2.2
    exact ⟨v, Subtype.ext hv.symm⟩⟩

/-- Every simplex of dimension `1` of the boundary of a triangle is the edge opposite to exactly
one vertex. -/
theorem hollowTriangleEdgeSimplex_bijective : Function.Bijective hollowTriangleEdgeSimplex :=
  ⟨fun v w h => by
    have h1 : ({v}ᶜ : Finset (Fin 3)) = {w}ᶜ := congrArg Subtype.val h
    exact Finset.singleton_injective (compl_injective h1), fun s => by
    have hc : (s.1ᶜ : Finset (Fin 3)).card = 1 := by
      rw [Finset.card_compl, s.2.2]
      rfl
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hc
    exact ⟨v, Subtype.ext (by
      change ({v}ᶜ : Finset (Fin 3)) = s.1
      rw [← hv, compl_compl])⟩⟩

/-- The simplices of dimension `0` of the boundary of a triangle are its three vertices. -/
noncomputable def hollowTriangleVertexEquiv : hollowTriangle.toTriangulationB.Simplex 0 ≃ Fin 3 :=
  (Equiv.ofBijective hollowTriangleVertexSimplex hollowTriangleVertexSimplex_bijective).symm

/-- The simplices of dimension `1` of the boundary of a triangle are its three edges, each
opposite to a vertex. -/
noncomputable def hollowTriangleEdgeEquiv : hollowTriangle.toTriangulationB.Simplex 1 ≃ Fin 3 :=
  (Equiv.ofBijective hollowTriangleEdgeSimplex hollowTriangleEdgeSimplex_bijective).symm

/-- The boundary of a triangle has no simplices of dimension two or more. -/
instance isEmpty_hollowTriangle_simplex (n : ℕ) :
    IsEmpty (hollowTriangle.toTriangulationB.Simplex (n + 2)) :=
  ⟨fun s => s.2.1.2 (Finset.eq_univ_of_card _ (by
    have h1 : s.1.card ≤ Fintype.card (Fin 3) := Finset.card_le_univ s.1
    have h2 := s.2.2
    change s.1.card = Fintype.card (Fin 3)
    rw [Fintype.card_fin] at h1 ⊢
    omega))⟩

/-- The numbers of simplices of the boundary of a triangle, by dimension: `3, 3, 0, 0, …`. -/
abbrev hollowTriangleRank : ℕ → ℕ
  | 0 => 3
  | 1 => 3
  | _ + 2 => 0

/-- An enumeration of the simplices of the boundary of a triangle, with one coefficient index:
the vertices in their order, and the edges in the order of the opposite vertices. -/
noncomputable def hollowTriangleOrder :
    ∀ n, hollowTriangle.toTriangulationB.Simplex n × Fin 1 ≃ Fin (hollowTriangleRank n)
  | 0 => (Equiv.prodUnique _ _).trans hollowTriangleVertexEquiv
  | 1 => (Equiv.prodUnique _ _).trans hollowTriangleEdgeEquiv
  | _ + 2 => (Equiv.equivOfIsEmpty _ (Fin 0) : _ ≃ Fin 0)

/-- The `i`-th vertex in the enumeration. -/
theorem hollowTriangleOrder_zero_symm (i : Fin 3) :
    (hollowTriangleOrder 0).symm i = (hollowTriangleVertexSimplex i, 0) :=
  (Equiv.symm_apply_eq (hollowTriangleOrder 0)).2
    ((Equiv.ofBijective hollowTriangleVertexSimplex
      hollowTriangleVertexSimplex_bijective).symm_apply_apply i).symm

/-- The `j`-th edge in the enumeration. -/
theorem hollowTriangleOrder_one_symm (j : Fin 3) :
    (hollowTriangleOrder 1).symm j = (hollowTriangleEdgeSimplex j, 0) :=
  (Equiv.symm_apply_eq (hollowTriangleOrder 1)).2
    ((Equiv.ofBijective hollowTriangleEdgeSimplex
      hollowTriangleEdgeSimplex_bijective).symm_apply_apply j).symm

end AbstractSimplicialComplex

/-! ### The vertices of a simplex in increasing order -/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

/-- The vertices of a simplex, listed in increasing order, belong to it. -/
theorem Simplex.vertex_mem {T : TriangulationB X} {n : ℕ} (s : T.Simplex n) (i : Fin (n + 1)) :
    s.vertex i ∈ s.1 :=
  Finset.orderEmbOfFin_mem s.1 s.2.2 i

/-- The least vertex of a simplex is below all its vertices. -/
theorem Simplex.vertex_zero_le {T : TriangulationB X} {n : ℕ} (s : T.Simplex n)
    {x : Fin T.numVertices} (hx : x ∈ s.1) : s.vertex 0 ≤ x := by
  have h : x ∈ Set.range (s.1.orderEmbOfFin s.2.2) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  obtain ⟨i, rfl⟩ := h
  exact (s.1.orderEmbOfFin s.2.2).monotone (Fin.zero_le i)

/-- The vertex number `m` of a simplex has exactly `m` vertices of the simplex below it. -/
theorem Simplex.card_filter_lt_vertex {T : TriangulationB X} {n : ℕ} (s : T.Simplex n)
    (m : Fin (n + 1)) : (s.1.filter (· < s.vertex m)).card = m := by
  have h : s.1.filter (· < s.vertex m) =
      (Finset.univ.filter (· < m)).map (s.1.orderEmbOfFin s.2.2).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hx, hlt⟩
      have hr : x ∈ Set.range (s.1.orderEmbOfFin s.2.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      obtain ⟨i, rfl⟩ := hr
      exact ⟨i, (s.1.orderEmbOfFin s.2.2).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s.1 s.2.2 i, (s.1.orderEmbOfFin s.2.2).lt_iff_lt.2 hi⟩
  rw [h, Finset.card_map, Finset.filter_gt_eq_Iio, Fin.card_Iio]

/-- The only vertex of a simplex of dimension `0`. -/
theorem Simplex.vertex_zero_of_eq_singleton {T : TriangulationB X} (p : T.Simplex 0)
    {a : Fin T.numVertices} (hp : p.1 = {a}) : p.vertex 0 = a := by
  have h := p.vertex_mem 0
  rw [hp, Finset.mem_singleton] at h
  exact h

/-- The least vertex of an edge. -/
theorem Simplex.vertex_zero_of_eq_pair {T : TriangulationB X} {n : ℕ} (q : T.Simplex n)
    {a b : Fin T.numVertices} (hab : a < b) (hq : q.1 = {a, b}) : q.vertex 0 = a := by
  have h := q.vertex_mem 0
  have ha : q.vertex 0 ≤ a := q.vertex_zero_le (by rw [hq]; exact Finset.mem_insert_self a {b})
  rw [hq, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · exact h
  · rw [h] at ha
    exact absurd hab (not_lt.2 ha)

end TriangulationB
