/-
The boundaries of the vectors in the bases of the spine complex.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.CycleDet
import Canon.Lemmas.SpineCalculus.OneLoop.LoopTranslation
import Canon.Lemmas.SpineCalculus.OneLoop.SpineBases

/-!
# Cells of the spine

The disc at an end of an edge has its circle as boundary and the axis of an edge minus its edge
chain, so the sum of the discs at a cusp is a cycle and the axes weighted by the incidences at a
cusp bound the chain of translations there.  Totals over the cusps turn the boundaries of the
edge chains and of the chains along loops into relations between the rows of the gluing Jacobian
and the relations of the tetrahedra, by which every coordinate at a tetrahedron lifts to a
boundary.

## Main results

* `SpineCalculus.OneLoop.VertexLift.edgeBoundary_mulVec_axisFamily`: the boundaries of the axes.
* `SpineCalculus.OneLoop.VertexLift.sum_gluingJacobian_mul_cuspTotal`: the totals of the rows.
* `SpineCalculus.OneLoop.VertexLift.cornerVec_pointLift`: the lifts.
-/

noncomputable section

open Finset Equiv Matrix TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {n : ℕ}

/-- The rows of the gluing Jacobian that are kept are the rows of their edges. -/
theorem gluingJacobian_apply_of_notMem (e : T.Tet ≃ T.Edge) {r : Fin n ↪ T.Tet}
    (L : Fin n → T.CuspLoop) (z : T.Tet → ℂ) {t : T.Tet} (ht : t ∉ Set.range r) (u : T.Tet) :
    gluingJacobian T e r L z t u =
      ∑ j, (T.edgeCount (e t) u j : ℂ) * shapeRatio (z u) j := by
  simp [gluingJacobian, GluedTetrahedra.gluingMatrix, Function.extend_apply' _ _ _ ht]

/-- The other rows of the gluing Jacobian are the rows of the loops. -/
theorem gluingJacobian_apply_range (e : T.Tet ≃ T.Edge) (r : Fin n ↪ T.Tet)
    (L : Fin n → T.CuspLoop) (z : T.Tet → ℂ) (i : Fin n) (u : T.Tet) :
    gluingJacobian T e r L z (r i) u =
      ∑ j, ((L i).cornerCount u j : ℂ) * shapeRatio (z u) j := by
  simp [gluingJacobian, GluedTetrahedra.gluingMatrix, r.injective.extend_apply]

namespace VertexLift

variable (V : VertexLift T)

open Classical in
/-- The boundary of a vector at one edge is that of its cell. -/
theorem edgeBoundary_mulVec_support (e : T.Edge) {x : T.Edge × Fin 3 → ℂ}
    (hx : ∀ p, p.1 ≠ e → x p = 0) :
    V.edgeBoundary *ᵥ x = V.edgeCellBoundary e fun i => x (e, i) := by
  rw [edgeBoundary_mulVec, Fintype.sum_eq_single e fun d hd => ?_]
  rw [show (fun i => x (d, i)) = (0 : ℂ) • (0 : Fin 3 → ℂ) from
    funext fun i => by simp [hx (d, i) hd], edgeCellBoundary_smul, zero_smul]

variable {V}

/-- The boundary of the axis of an edge. -/
theorem edgeBoundary_mulVec_axisChain (h : T.IsOrientedIdeal) (e : T.Edge) :
    V.edgeBoundary *ᵥ V.axisChain e = -V.faceVec (V.edgeChain (edgeVertex e)) := by
  classical
  rw [edgeBoundary_mulVec_support V e fun p hp => by simp [axisChain, hp],
    show (fun i => V.axisChain e (e, i)) =
      V.wedgeFrame (baseWedge e) *ᵥ Pi.single (2 : Fin 3) 1 from
      funext fun i => by simp [axisChain, wedgeFrame, frameMatrix],
    edgeCellBoundary_frame_eq V h]
  simp

open Classical in
/-- The boundary of a disc is the circle of its end. -/
theorem edgeBoundary_mulVec_vertexVec_single (h : T.IsOrientedIdeal) (v : T.CuspVertex) :
    V.edgeBoundary *ᵥ V.vertexVec (Pi.single v 1) = V.faceVec (cuspCircle T ℂ v) := by
  have hne : ∀ d, d ≠ CuspVertex.edge T v →
      edgeVertex d ≠ v ∧ CuspVertex.opposite T (edgeVertex d) ≠ v := fun d hd =>
    ⟨fun e => hd (by rw [← e, edge_edgeVertex]),
      fun e => hd (by rw [← e, CuspVertex.edge_opposite, edge_edgeVertex])⟩
  rw [edgeBoundary_mulVec_support V (CuspVertex.edge T v) fun p hp => by
    simp [vertexVec, (hne p.1 hp).1, (hne p.1 hp).2]]
  rcases CuspVertex.eq_or_opposite (edge_edgeVertex (CuspVertex.edge T v)) with hv | hv
  · rw [show (fun i => V.vertexVec (Pi.single v 1) (CuspVertex.edge T v, i)) =
        V.wedgeFrame (baseWedge (CuspVertex.edge T v)) *ᵥ Pi.single (0 : Fin 3) 1 from
        funext fun i => by
          simp [vertexVec, wedgeFrame, frameMatrix, ← hv, CuspVertex.opposite_ne h v],
      edgeCellBoundary_frame_eq V h, ← hv]
    simp
  · rw [show (fun i => V.vertexVec (Pi.single v 1) (CuspVertex.edge T v, i)) =
        V.wedgeFrame (baseWedge (CuspVertex.edge T v)) *ᵥ (-Pi.single (1 : Fin 3) 1) from
        funext fun i => by
          have hne' : edgeVertex (CuspVertex.edge T v) ≠ v := fun e =>
            CuspVertex.opposite_ne h (edgeVertex (CuspVertex.edge T v)) (hv.symm.trans e.symm)
          simp [vertexVec, wedgeFrame, frameMatrix, mulVec_neg, hne', ← hv],
      edgeCellBoundary_frame_eq V h, ← hv]
    simp

open Classical in
/-- The indicator of the vertices at a cusp. -/
theorem indicator_cusp_eq_sum (k : T.Cusp) :
    (fun v => if CuspVertex.cusp T v = k then (1 : ℂ) else 0) =
      ∑ v : T.CuspVertex with CuspVertex.cusp T v = k, Pi.single v 1 := by
  funext w
  simp [Finset.sum_apply, Pi.single_apply]

open Classical in
/-- The discs at one cusp make a cycle. -/
theorem edgeBoundary_mulVec_vertexVec_cusp (h : T.IsOrientedIdeal) (k : T.Cusp) :
    V.edgeBoundary *ᵥ
      V.vertexVec (fun v => if CuspVertex.cusp T v = k then 1 else 0) = 0 := by
  rw [indicator_cusp_eq_sum, map_sum, mulVec_sum,
    sum_congr rfl fun v _ => edgeBoundary_mulVec_vertexVec_single (V := V) h v, ← map_sum,
    sum_cuspCircle_eq_zero h, map_zero]

variable (V) in
/-- The axes of the kept edges and, in the other places, their combinations by the incidences at
the cusps. -/
def axisFamily (e : T.Tet ≃ T.Edge) (c : Fin n ≃ T.Cusp) (r : Fin n ↪ T.Tet) :
    T.Tet → T.Edge × Fin 3 → ℂ :=
  Function.extend r (fun i => ∑ d, (T.cuspIncidence (c i) d : ℂ) • V.axisChain d)
    fun t => V.axisChain (e t)

variable (V) in
/-- The chains bounded by the axes. -/
def axisBounds (e : T.Tet ≃ T.Edge) (c : Fin n ≃ T.Cusp) (r : Fin n ↪ T.Tet) :
    T.Tet → FaceCorner T → ℂ :=
  Function.extend r (fun i => V.translationChain (c i))
    fun t => -V.edgeChain (edgeVertex (e t))

/-- **The boundaries of the axes**: kept ones give edge chains, the others translations. -/
theorem edgeBoundary_mulVec_axisFamily (h : T.IsOrientedIdeal) (e : T.Tet ≃ T.Edge)
    (c : Fin n ≃ T.Cusp) (r : Fin n ↪ T.Tet) (t : T.Tet) :
    V.edgeBoundary *ᵥ V.axisFamily e c r t = V.faceVec (V.axisBounds e c r t) := by
  classical
  by_cases ht : t ∈ Set.range r
  · obtain ⟨i, rfl⟩ := ht
    have hend : ∀ v, V.edgeChain (edgeVertex (CuspVertex.edge T v)) = V.edgeChain v := fun v => by
      rcases CuspVertex.eq_or_opposite (edge_edgeVertex (CuspVertex.edge T v)) with hv | hv
      · rw [← hv]
      · exact ((congrArg V.edgeChain hv).trans (edgeChain_opposite h _)).symm
    simp only [axisFamily, axisBounds, r.injective.extend_apply, mulVec_sum, mulVec_smul,
      edgeBoundary_mulVec_axisChain h, smul_neg, sum_neg_distrib]
    rw [sum_cuspIncidence_smul h (c i) fun d => V.faceVec (V.edgeChain (edgeVertex d)),
      sum_congr rfl fun v _ => congrArg V.faceVec (hend v), ← map_sum,
      sum_edgeChain_cusp h (c i), map_neg, neg_neg]
  · simp [axisFamily, axisBounds, Function.extend_apply' _ _ _ ht, edgeBoundary_mulVec_axisChain h]

variable {z : T.Tet → ℂ}

/-- The totals of an edge row. -/
theorem sum_edgeRatio_mul_cuspTotal (h : T.IsOrientedIdeal) (hV : V.HasShape z)
    (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) (d : T.Edge) (k : T.Cusp) :
    ∑ t, (∑ j, (T.edgeCount d t j : ℂ) * shapeRatio (z t) j) *
      cuspTotal k (place t (V.relation t)) = 0 := by
  have := congrArg (cuspTotal k) (cornerBoundary_edgeChain h hV hz (edgeVertex d))
  rw [cuspTotal_cornerBoundary, map_sum, edge_edgeVertex] at this
  simpa [map_smul] using this.symm

open Classical in
/-- The totals of a loop row: the translation at the cusp of the loop. -/
theorem sum_loopRatio_mul_cuspTotal (hV : V.HasShape z) (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (L : T.CuspLoop) (k : T.Cusp) :
    ∑ t, (∑ j, (L.cornerCount t j : ℂ) * shapeRatio (z t) j) *
        cuspTotal k (place t (V.relation t)) =
      if T.cuspAt (L.step 0).1 ((L.step 0).2 0) = k then V.translation L else 0 := by
  obtain ⟨w, hw, hb⟩ := cornerBoundary_axisLoopChain hV hz L
  have := congrArg (cuspTotal k) hb
  simp only [cuspTotal_cornerBoundary, map_sub, map_sum, map_smul, cuspTotal_single,
    cuspAt_step L, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  rw [eq_comm, sub_eq_zero] at this
  rw [← this, ← hw]
  split_ifs <;> simp

open Classical in
/-- **The totals of the rows**: only the row of the loop at a cusp has a total there, its
translation. -/
theorem sum_gluingJacobian_mul_cuspTotal (h : T.IsOrientedIdeal) (hV : V.HasShape z)
    (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) (e : T.Tet ≃ T.Edge) {c : Fin n ≃ T.Cusp} (r : Fin n ↪ T.Tet)
    {L : Fin n → T.CuspLoop}
    (hL : ∀ i, T.cuspAt ((L i).step 0).1 (((L i).step 0).2 0) = c i) (t : T.Tet) (j : Fin n) :
    ∑ u, gluingJacobian T e r L z t u * cuspTotal (c j) (place u (V.relation u)) =
      if t = r j then V.translation (L j) else 0 := by
  by_cases ht : t ∈ Set.range r
  · obtain ⟨i, rfl⟩ := ht
    simp only [gluingJacobian_apply_range, sum_loopRatio_mul_cuspTotal hV hz, hL]
    by_cases hij : i = j <;> simp [hij]
  · simp only [gluingJacobian_apply_of_notMem e L z ht, sum_edgeRatio_mul_cuspTotal h hV hz]
    rw [if_neg fun e => ht ⟨j, e.symm⟩]

variable (V) in
/-- The multiples of the relations that correct the lift of a coordinate to a boundary. -/
def correction (e : T.Tet ≃ T.Edge) (c : Fin n ≃ T.Cusp) (r : Fin n ↪ T.Tet)
    (L : Fin n → T.CuspLoop) (z : T.Tet → ℂ) (q : T.Tet × Fin 3) (u : T.Tet) : ℂ :=
  ∑ i, cuspTotal (c i) (place q.1 (V.lift q.1 q.2)) / V.translation (L i) *
    gluingJacobian T e r L z (r i) u

variable (V) in
/-- The lift of a coordinate at a tetrahedron that has total zero on every cusp. -/
def pointLift (e : T.Tet ≃ T.Edge) (c : Fin n ≃ T.Cusp) (r : Fin n ↪ T.Tet)
    (L : Fin n → T.CuspLoop) (z : T.Tet → ℂ) (q : T.Tet × Fin 3) : T.Tet × Fin 4 → ℂ :=
  place q.1 (V.lift q.1 q.2) - ∑ u, V.correction e c r L z q u • place u (V.relation u)

/-- The lifts have total zero on every cusp. -/
theorem cuspTotal_pointLift (h : T.IsOrientedIdeal) (hV : V.HasShape z)
    (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) (e : T.Tet ≃ T.Edge) {c : Fin n ≃ T.Cusp} (r : Fin n ↪ T.Tet)
    {L : Fin n → T.CuspLoop}
    (hL : ∀ i, T.cuspAt ((L i).step 0).1 (((L i).step 0).2 0) = c i)
    (hτ : ∀ i, V.translation (L i) ≠ 0) (q : T.Tet × Fin 3) (k : T.Cusp) :
    cuspTotal k (V.pointLift e c r L z q) = 0 := by
  classical
  obtain ⟨j, rfl⟩ := c.surjective k
  simp only [pointLift, map_sub, map_sum, map_smul, smul_eq_mul, correction, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, sum_gluingJacobian_mul_cuspTotal h hV hz e r hL, r.injective.eq_iff,
    mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, div_mul_cancel₀ _ (hτ j), sub_self]

open Classical in
/-- **The lifts**: each goes to its coordinate. -/
theorem cornerVec_pointLift (e : T.Tet ≃ T.Edge) (c : Fin n ≃ T.Cusp) (r : Fin n ↪ T.Tet)
    (L : Fin n → T.CuspLoop) (z : T.Tet → ℂ) (q : T.Tet × Fin 3) :
    V.cornerVec (V.pointLift e c r L z q) = Pi.single q 1 := by
  have hrel : ∀ u, V.cornerVec (place u (V.relation u)) = 0 := fun u => by
    rw [cornerVec_place, sum_relation_smul_nullVec]
    ext p
    simp [placeVec]
  simp only [pointLift, map_sub, map_sum, map_smul, hrel, smul_zero, sum_const_zero, sub_zero,
    cornerVec_place, sum_lift_smul_nullVec]
  ext ⟨t, i⟩
  obtain ⟨t', j⟩ := q
  by_cases ht : t = t'
  · subst ht
    simp [placeVec, Pi.single_apply]
  · simp [placeVec, ht]

end VertexLift

end SpineCalculus.OneLoop

end
