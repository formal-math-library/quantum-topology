/-
The spine complex of a developed ideal triangulation with coefficients in `sl(2, ℂ)`.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.EdgeChains
import Canon.Lemmas.Torsion.MatrixComplex

/-!
# The spine complex

The cells dual to the tetrahedra, faces and edges of an ideal triangulation form a spine.  A lift
of the vertices twists its chains by the adjoint representation: a face carries the vectors at its
first side to its second by its matrix, and an edge has its vectors at a chosen wedge, carried
around it with constant coordinates in the frames of the null vectors and the axis of the edge.
The dual cells of the cusps map into it by tensoring every cell with the null vector of its vertex.

## Main definitions

* `SpineCalculus.OneLoop.VertexLift.spineMatrix`, `spineComplex`: the complex.
* `SpineCalculus.OneLoop.VertexLift.cornerVec`, `faceVec`, `vertexVec`: the map from the cusps.

## Main results

* `SpineCalculus.OneLoop.VertexLift.edgeBoundary_mulVec`: the boundary by the edge cells.
* `SpineCalculus.OneLoop.VertexLift.faceBoundary_mulVec_faceVec`: the cusps map by a chain map.
-/

noncomputable section

open Finset Equiv Matrix TuraevViro TuraevViro.GluedTetrahedra
open scoped MatrixGroups

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The indices of the chains of the spine with three coordinates: tetrahedra, faces, edges. -/
def SpineIndex : ℕ → Type
  | 0 => T.Tet × Fin 3
  | 1 => T.Face × Fin 3
  | 2 => T.Edge × Fin 3
  | _ + 3 => Empty

noncomputable instance : ∀ n, Fintype (SpineIndex T n)
  | 0 => inferInstanceAs (Fintype (T.Tet × Fin 3))
  | 1 => inferInstanceAs (Fintype (T.Face × Fin 3))
  | 2 => inferInstanceAs (Fintype (T.Edge × Fin 3))
  | _ + 3 => inferInstanceAs (Fintype Empty)

noncomputable instance (n : ℕ) : DecidableEq (SpineIndex T n) :=
  Classical.decEq _

variable {T}

/-- The frame of a wedge: the null vectors of the ends of its edge and the axis. -/
def frameMatrix (u v : Fin 2 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (Matrix.of ![nullVec u, nullVec v, axisVec u v])ᵀ

/-- A combination of the vectors of a frame. -/
theorem frameMatrix_mulVec (u v : Fin 2 → ℂ) (c : Fin 3 → ℂ) :
    frameMatrix u v *ᵥ c = c 0 • nullVec u + c 1 • nullVec v + c 2 • axisVec u v := by
  ext i
  simp [frameMatrix, mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

/-- The determinant of a frame. -/
theorem det_frameMatrix {u v : Fin 2 → ℂ} (h : brk u v ≠ 0) :
    (frameMatrix u v).det = -brk u v ^ 2 := by
  rw [frameMatrix, det_transpose, det_nullVec_axisVec u v h]

/-- Frames do not see the signs of the lifts and are equivariant. -/
theorem adjointMatrixHom_mul_frameMatrix (g : SL(2, ℂ)) {u v u' v' : Fin 2 → ℂ}
    (hu : u' = (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u ∨ u' = -((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u))
    (hv : v' = (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∨ v' = -((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v)) :
    Hyperbolic.adjointMatrixHom g * frameMatrix u v = frameMatrix u' v' := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, frameMatrix_mulVec, frameMatrix_mulVec]
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp [mulVec_add, mulVec_smul, adjointMatrixHom_mulVec_nullVec,
      adjointMatrixHom_mulVec_axisVec]

/-- The wedge at which the cell of an edge has its coordinates. -/
def baseWedge (e : T.Edge) : T.Wedge :=
  Function.surjInv (f := fun s : T.Wedge => CuspVertex.edge T (T.vertexAt (Wedge.corner T s)))
    (CuspVertex.edge_surjective.comp
      (Quot.mk_surjective.comp (Wedge.corner_bijective T).2)) e

/-- The end of an edge at the start of its base wedge. -/
def edgeVertex (e : T.Edge) : T.CuspVertex :=
  T.vertexAt (Wedge.corner T (baseWedge e))

/-- The chosen end lies on its edge. -/
theorem edge_edgeVertex (e : T.Edge) : CuspVertex.edge T (edgeVertex e) = e :=
  Function.surjInv_eq
    (f := fun s : T.Wedge => CuspVertex.edge T (T.vertexAt (Wedge.corner T s))) _ e

/-- A vector at one tetrahedron. -/
def placeVec (t : T.Tet) (x : Fin 3 → ℂ) : T.Tet × Fin 3 → ℂ :=
  open Classical in fun p => if p.1 = t then x p.2 else 0

namespace VertexLift

variable (V : VertexLift T)

open Classical in
/-- The boundary from faces to tetrahedra. -/
def faceBoundary : Matrix (T.Tet × Fin 3) (T.Face × Fin 3) ℂ :=
  Matrix.of fun p q =>
    (if p.1 = (T.side (q.1, true)).1 then Hyperbolic.adjointMatrixHom (V.mat q.1) p.2 q.2 else 0) -
      if p.1 = (T.side (q.1, false)).1 ∧ p.2 = q.2 then 1 else 0

open Classical in
/-- A vector at the side of `t` opposite to `b` crossing out, in the coordinates of the first side
of its face. -/
def crossVec (t : T.Tet) (b : Fin 4) (x : Fin 3 → ℂ) : T.Face × Fin 3 → ℂ := fun q =>
  if T.side (q.1, false) = (t, b) then x q.2
  else if T.side (q.1, true) = (t, b) then
    -(Hyperbolic.adjointMatrixHom (V.sideMat t b) *ᵥ x) q.2
  else 0

/-- The frame at a wedge. -/
def wedgeFrame (s : T.Wedge) : Matrix (Fin 3) (Fin 3) ℂ :=
  frameMatrix (V.vec s.1 (s.2.1 0)) (V.vec s.1 (s.2.1 1))

open Classical in
/-- The boundary of the cell of an edge with a vector at its base wedge. -/
def edgeCellBoundary (e : T.Edge) (x : Fin 3 → ℂ) : T.Face × Fin 3 → ℂ :=
  ∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = edgeVertex e,
    V.crossVec s.1 (s.2.1 2) (V.wedgeFrame s *ᵥ ((V.wedgeFrame (baseWedge e))⁻¹ *ᵥ x))

/-- The boundary from edges to faces. -/
def edgeBoundary : Matrix (T.Face × Fin 3) (T.Edge × Fin 3) ℂ :=
  Matrix.of fun q p => V.edgeCellBoundary p.1 (Pi.single p.2 1) q

/-- The matrices of the spine complex. -/
def spineMatrix : ∀ n, Matrix (SpineIndex T n) (SpineIndex T (n + 1)) ℂ
  | 0 => V.faceBoundary
  | 1 => V.edgeBoundary
  | _ + 2 => 0

/-- The face boundary on vectors. -/
theorem faceBoundary_mulVec (x : T.Face × Fin 3 → ℂ) :
    V.faceBoundary *ᵥ x = ∑ f,
      (placeVec (T.side (f, true)).1
          (Hyperbolic.adjointMatrixHom (V.mat f) *ᵥ fun i => x (f, i)) -
        placeVec (T.side (f, false)).1 fun i => x (f, i)) := by
  classical
  ext ⟨t, i⟩
  simp only [faceBoundary, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, placeVec,
    Finset.sum_apply, Pi.sub_apply]
  refine sum_congr rfl fun f _ => ?_
  simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, one_mul]
  congr 1
  · split_ifs <;> simp
  · by_cases h : t = (T.side (f, false)).1 <;> simp [h]

/-- The boundary of a crossing vector. -/
theorem faceBoundary_mulVec_crossVec (t : T.Tet) (b : Fin 4) (x : Fin 3 → ℂ) :
    V.faceBoundary *ᵥ V.crossVec t b x =
      placeVec (T.neighbourSide t b).1 (Hyperbolic.adjointMatrixHom (V.sideMat t b) *ᵥ x) -
        placeVec t x := by
  classical
  obtain ⟨f, i, h⟩ := T.exists_side_eq (t, b)
  have hz : ∀ t, placeVec (T := T) t (0 : Fin 3 → ℂ) = 0 := fun t => by ext p; simp [placeVec]
  rw [faceBoundary_mulVec, Fintype.sum_eq_single f fun f' hf => ?_]
  · obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [h]
    cases i
    · simp [crossVec, T.neighbourSide_side_false, V.sideMat_side_false]
    · have hne : T.side (f, false) ≠ T.side (f, true) := T.side.injective.ne (by simp)
      have hinv : Hyperbolic.adjointMatrixHom (V.mat f) *
          Hyperbolic.adjointMatrixHom (V.mat f)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      have hv : (fun i => V.crossVec (T.side (f, true)).1 (T.side (f, true)).2 x (f, i)) =
          -(Hyperbolic.adjointMatrixHom (V.mat f)⁻¹ *ᵥ x) := by
        funext i
        simp [crossVec, hne, V.sideMat_side_true]
      have hneg : ∀ (t : T.Tet) (y : Fin 3 → ℂ), placeVec t (-y) = -placeVec t y := fun t y => by
        ext p
        simp only [placeVec, Pi.neg_apply]
        split_ifs <;> simp
      rw [hv, mulVec_neg, mulVec_mulVec, hinv, one_mulVec, hneg, hneg, V.sideMat_side_true,
        T.neighbourSide_side_true, neg_sub_neg]
  · have h1 : T.side (f', false) ≠ (t, b) := fun e =>
      hf (congrArg Prod.fst (T.side.injective (e.trans h.symm)))
    have h2 : T.side (f', true) ≠ (t, b) := fun e =>
      hf (congrArg Prod.fst (T.side.injective (e.trans h.symm)))
    have : (fun i => V.crossVec t b x (f', i)) = 0 := funext fun i => by simp [crossVec, h1, h2]
    simp only [this, mulVec_zero, hz, sub_zero]

/-- The frame is carried to the frame of the next wedge. -/
theorem wedgeFrame_nextWedge (h : T.IsOrientedIdeal) (s : T.Wedge) :
    Hyperbolic.adjointMatrixHom (V.sideMat s.1 (s.2.1 2)) * V.wedgeFrame s =
      V.wedgeFrame (nextWedge h s) := by
  obtain ⟨e0, e1, -, -⟩ := nextWedge_apply h s
  rw [wedgeFrame, wedgeFrame, e0, e1]
  exact adjointMatrixHom_mul_frameMatrix _
    (V.sideMat_vec (t := s.1) (s.2.1.injective.ne (by decide : (0 : Fin 4) ≠ 2)))
    (V.sideMat_vec (t := s.1) (s.2.1.injective.ne (by decide : (1 : Fin 4) ≠ 2)))

/-- The boundaries compose to zero. -/
theorem faceBoundary_mulVec_edgeCellBoundary (h : T.IsOrientedIdeal) (e : T.Edge)
    (x : Fin 3 → ℂ) : V.faceBoundary *ᵥ V.edgeCellBoundary e x = 0 := by
  classical
  set c := (V.wedgeFrame (baseWedge e))⁻¹ *ᵥ x with hc
  have step (s : T.Wedge) : V.faceBoundary *ᵥ V.crossVec s.1 (s.2.1 2) (V.wedgeFrame s *ᵥ c) =
      placeVec (nextWedge h s).1 (V.wedgeFrame (nextWedge h s) *ᵥ c) -
        placeVec s.1 (V.wedgeFrame s *ᵥ c) := by
    rw [faceBoundary_mulVec_crossVec, mulVec_mulVec, V.wedgeFrame_nextWedge h]
    rfl
  simp only [edgeCellBoundary, ← hc, mulVec_sum, step, sum_sub_distrib]
  rw [sum_nextWedge h (edgeVertex e) fun s => placeVec s.1 (V.wedgeFrame s *ᵥ c), sub_self]

/-- The spine matrices form a complex. -/
theorem spineMatrix_mul (h : T.IsOrientedIdeal) :
    ∀ n, V.spineMatrix n * V.spineMatrix (n + 1) = 0
  | 0 => by
    show V.faceBoundary * V.edgeBoundary = 0
    ext p q
    exact congrFun (V.faceBoundary_mulVec_edgeCellBoundary h q.1 (Pi.single q.2 1)) p
  | n + 1 => by
    show V.spineMatrix (n + 1) * (0 : Matrix _ _ ℂ) = 0
    rw [Matrix.mul_zero]

/-- The spine complex of the lift. -/
def spineComplex (h : T.IsOrientedIdeal) : ChainComplex (ModuleCat ℂ) ℕ :=
  Torsion.matrixComplex V.spineMatrix (V.spineMatrix_mul h)

/-- Crossing vectors are linear. -/
theorem crossVec_sum {ι : Type*} (s : Finset ι) (t : T.Tet) (b : Fin 4) (x : ι → Fin 3 → ℂ) :
    V.crossVec t b (∑ i ∈ s, x i) = ∑ i ∈ s, V.crossVec t b (x i) := by
  classical
  ext q
  simp only [crossVec, mulVec_sum, Finset.sum_apply]
  split_ifs <;> simp

/-- Crossing vectors commute with multiples. -/
theorem crossVec_smul (r : ℂ) (t : T.Tet) (b : Fin 4) (x : Fin 3 → ℂ) :
    V.crossVec t b (r • x) = r • V.crossVec t b x := by
  classical
  ext q
  simp only [crossVec, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The edge cell boundary is linear. -/
theorem edgeCellBoundary_sum {ι : Type*} (s : Finset ι) (e : T.Edge) (x : ι → Fin 3 → ℂ) :
    V.edgeCellBoundary e (∑ i ∈ s, x i) = ∑ i ∈ s, V.edgeCellBoundary e (x i) := by
  classical
  simp only [edgeCellBoundary, mulVec_sum, crossVec_sum]
  rw [sum_comm]

/-- The edge cell boundary commutes with multiples. -/
theorem edgeCellBoundary_smul (r : ℂ) (e : T.Edge) (x : Fin 3 → ℂ) :
    V.edgeCellBoundary e (r • x) = r • V.edgeCellBoundary e x := by
  classical
  simp only [edgeCellBoundary, mulVec_smul, crossVec_smul, Finset.smul_sum]

/-- The edge boundary on vectors: the sum of the boundaries of the cells. -/
theorem edgeBoundary_mulVec (x : T.Edge × Fin 3 → ℂ) :
    V.edgeBoundary *ᵥ x = ∑ e, V.edgeCellBoundary e fun i => x (e, i) := by
  classical
  ext q
  have hx (e : T.Edge) : (fun i => x (e, i)) = ∑ i, x (e, i) • (Pi.single i (1 : ℂ)) :=
    pi_eq_sum_univ' _
  simp only [edgeBoundary, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
    Finset.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  rw [hx e, edgeCellBoundary_sum]
  simp [edgeCellBoundary_smul, Finset.sum_apply, mul_comm]

/-- The boundary of the cell of an edge with coordinates in the frames. -/
theorem edgeCellBoundary_frame (e : T.Edge) (c : Fin 3 → ℂ) :
    V.edgeCellBoundary e (V.wedgeFrame (baseWedge e) *ᵥ c) =
      open Classical in ∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = edgeVertex e,
        V.crossVec s.1 (s.2.1 2) (V.wedgeFrame s *ᵥ c) := by
  have hdet : IsUnit (V.wedgeFrame (baseWedge e)).det := by
    rw [wedgeFrame, det_frameMatrix (V.brk_ne_zero _ _ _
        ((baseWedge e).2.1.injective.ne (by decide)))]
    exact isUnit_iff_ne_zero.2 (neg_ne_zero.2 (pow_ne_zero 2
      (V.brk_ne_zero _ _ _ ((baseWedge e).2.1.injective.ne (by decide)))))
  classical
  simp only [edgeCellBoundary, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.mul_one]

/-- The map from the cusps at the tetrahedra: a point goes to the null vector of its
vertex. -/
def cornerVec : (T.Tet × Fin 4 → ℂ) →ₗ[ℂ] T.Tet × Fin 3 → ℂ where
  toFun φ p := (∑ a, φ (p.1, a) • nullVec (V.vec p.1 a)) p.2
  map_add' φ ψ := funext fun p => by simp [add_smul, sum_add_distrib]
  map_smul' r φ := funext fun p => by
    simp [Finset.sum_apply, Finset.mul_sum, mul_assoc]

open Classical in
/-- The map from the cusps at the faces: a segment goes to the null vector of its vertex at the
first side. -/
def faceVec : (FaceCorner T → ℂ) →ₗ[ℂ] T.Face × Fin 3 → ℂ where
  toFun φ p := (∑ a, (if h : a ≠ (T.side (p.1, false)).2 then φ ⟨(p.1, a), h⟩ else 0) •
    nullVec (V.vec (T.side (p.1, false)).1 a)) p.2
  map_add' φ ψ := funext fun p => by
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by split_ifs <;> ring
  map_smul' r φ := funext fun p => by
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact sum_congr rfl fun a _ => by split_ifs <;> ring

/-- The map from the cusps at the edges: the disc at an end goes to the null vector of that end,
negated at the far end of the base wedge. -/
def vertexVec : (T.CuspVertex → ℂ) →ₗ[ℂ] T.Edge × Fin 3 → ℂ where
  toFun φ p :=
    (φ (edgeVertex p.1) •
        nullVec (V.vec (baseWedge p.1).1 ((baseWedge p.1).2.1 0)) -
      φ (CuspVertex.opposite T (edgeVertex p.1)) •
        nullVec (V.vec (baseWedge p.1).1 ((baseWedge p.1).2.1 1))) p.2
  map_add' φ ψ := funext fun p => by simp; ring
  map_smul' r φ := funext fun p => by simp; ring

open Classical in
/-- A crossing with coefficients goes to the crossing of the combined null vectors. -/
theorem faceVec_crossChain (t : T.Tet) (b : Fin 4) {c : Fin 4 → ℂ} (hc : c b = 0) :
    V.faceVec (crossChain t b c) = V.crossVec t b (∑ a, c a • nullVec (V.vec t a)) := by
  rw [crossChain, map_sum, crossVec_sum]
  refine sum_congr rfl fun a _ => ?_
  rcases eq_or_ne a b with rfl | hab
  · simp only [hc, zero_smul, map_zero]
    exact (funext fun q => by simp [crossVec]).symm
  rw [map_smul, crossVec_smul]
  congr 1
  obtain ⟨f, i, h⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [h]
  cases i
  · ext ⟨g, j⟩
    rw [crossOut_side_false f hab]
    by_cases hg : g = f
    · subst hg
      simp [faceVec, crossVec, Finset.sum_apply, Pi.single_apply, dite_eq_ite]
      rw [Fintype.sum_eq_single a fun y hy => by simp [hy]]
      simp [hab]
    · simp [faceVec, crossVec, Finset.sum_apply, hg]
  · have ha' : (T.perm f).symm a ≠ (T.side (f, false)).2 := fun e =>
      hab (by rw [← T.perm_apex, ← e, Equiv.apply_symm_apply])
    have hadj : Hyperbolic.adjointMatrixHom (V.sideMat (T.side (f, true)).1 (T.side (f, true)).2) *ᵥ
        nullVec (V.vec (T.side (f, true)).1 a) =
        nullVec (V.vec (T.side (f, false)).1 ((T.perm f).symm a)) := by
      rw [adjointMatrixHom_mulVec_nullVec]
      have := V.sideMat_vec (t := (T.side (f, true)).1) hab
      rw [T.neighbourSide_side_true, T.gluingPerm_side_true] at this
      rcases this with e | e <;> rw [e]
      rw [nullVec_neg]
    ext ⟨g, j⟩
    conv_lhs => rw [← Equiv.apply_symm_apply (T.perm f) a, crossOut_side_true f ha', map_neg]
    by_cases hg : g = f
    · subst hg
      have hne : T.side (g, false) ≠ T.side (g, true) := T.side.injective.ne (by simp)
      simp [faceVec, crossVec, Finset.sum_apply, Pi.single_apply, hne, hadj, dite_eq_ite]
      rw [Fintype.sum_eq_single ((T.perm g).symm a) fun y hy => by simp [hy]]
      simp [ha']
    · simp [faceVec, crossVec, Finset.sum_apply, Pi.single_apply, hg]

/-- Coefficients placed at one tetrahedron go to the combined null vector there. -/
theorem cornerVec_place (t : T.Tet) (c : Fin 4 → ℂ) :
    V.cornerVec (place t c) = placeVec t (∑ i, c i • nullVec (V.vec t i)) := by
  classical
  ext ⟨u, j⟩
  by_cases hu : u = t
  · subst hu
    simp [cornerVec, placeVec, place_apply]
  · simp [cornerVec, placeVec, place_apply, hu]

/-- The face boundary on the cusp chains. -/
theorem faceBoundary_mulVec_faceVec (φ : FaceCorner T → ℂ) :
    V.faceBoundary *ᵥ V.faceVec φ = V.cornerVec (cornerBoundary T ℂ φ) := by
  classical
  suffices h : (Matrix.mulVecLin V.faceBoundary).comp V.faceVec =
      V.cornerVec.comp (cornerBoundary T ℂ) from LinearMap.congr_fun h φ
  refine LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_
  obtain ⟨⟨f, a⟩, ha⟩ := x
  show V.faceBoundary *ᵥ V.faceVec (Pi.single ⟨(f, a), ha⟩ 1) =
    V.cornerVec (cornerBoundary T ℂ (Pi.single ⟨(f, a), ha⟩ 1))
  have hc : crossChain (T.side (f, false)).1 (T.side (f, false)).2 (Pi.single a 1) =
      (Pi.single ⟨(f, a), ha⟩ 1 : FaceCorner T → ℂ) := by
    simp [crossChain, Pi.single_apply, crossOut_side_false f ha]
  rw [← hc, faceVec_crossChain _ _ _ (Pi.single_eq_of_ne (Ne.symm ha) _),
    faceBoundary_mulVec_crossVec, cornerBoundary_crossChain _ _ (Pi.single_eq_of_ne (Ne.symm ha) _),
    map_sub, cornerVec_place, cornerVec_place]
  congr 2
  rw [mulVec_sum, ← Equiv.sum_comp (T.gluingPerm (T.side (f, false)).1 (T.side (f, false)).2)
    fun i => _ • nullVec (V.vec (T.neighbourSide (T.side (f, false)).1 (T.side (f, false)).2).1 i)]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_smul, Function.comp_apply, Equiv.symm_apply_apply, adjointMatrixHom_mulVec_nullVec]
  rcases eq_or_ne i (T.side (f, false)).2 with rfl | hi
  · simp [Pi.single_eq_of_ne (Ne.symm ha)]
  · rcases V.sideMat_vec (t := (T.side (f, false)).1) hi with e | e <;> rw [e]
    rw [nullVec_neg]

open Classical in
/-- A disc at the near end has the circle of that end as boundary, one at the far end minus the
circle there, and the axis minus the edge chain. -/
theorem edgeCellBoundary_frame_eq (h : T.IsOrientedIdeal) (e : T.Edge) (c : Fin 3 → ℂ) :
    V.edgeCellBoundary e (V.wedgeFrame (baseWedge e) *ᵥ c) =
      V.faceVec (c 0 • cuspCircle T ℂ (edgeVertex e) -
        c 1 • cuspCircle T ℂ (CuspVertex.opposite T (edgeVertex e)) -
        c 2 • V.edgeChain (edgeVertex e)) := by
  have d (s : T.Wedge) := fun i j (hij : i ≠ j) => s.2.1.injective.ne hij
  have hsingle : ∀ (t : T.Tet) (b a : Fin 4),
      crossChain t b (Pi.single a 1) = crossOut T ℂ t b a := by
    intro t b a
    simp [crossChain, Pi.single_apply, ite_smul]
  have hopp : cuspCircle T ℂ (CuspVertex.opposite T (edgeVertex e)) =
      -∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = edgeVertex e,
        crossOut T ℂ s.1 (s.2.1 2) (s.2.1 1) := by
    rw [cuspCircle, ← sum_neg_distrib]
    symm
    refine Finset.sum_bij' (fun s _ => Wedge.reverse T (nextWedge h s))
      (fun s _ => Wedge.reverse T (nextWedge h s)) (fun s hs => ?_) (fun s hs => ?_)
      (fun s _ => ?_) (fun s _ => ?_) fun s _ => ?_
    · simp only [mem_filter, mem_univ, true_and] at hs ⊢
      rw [vertexAt_corner_reverse, vertexAt_corner_nextWedge, hs]
    · simp only [mem_filter, mem_univ, true_and] at hs ⊢
      rw [vertexAt_corner_reverse, vertexAt_corner_nextWedge, hs]
      obtain ⟨⟨⟨u, i, j⟩, hij⟩, hu⟩ := Quot.mk_surjective (edgeVertex e)
      rw [← hu]
      rfl
    · rw [nextWedge_reverse_nextWedge, Wedge.reverse_reverse]
    · rw [nextWedge_reverse_nextWedge, Wedge.reverse_reverse]
    · obtain ⟨e0, e1, e2, e3⟩ := nextWedge_apply h s
      obtain ⟨r0, -, r2, -⟩ := Wedge.reverse_apply (nextWedge h s)
      rw [r0, r2, e1, e3, show (Wedge.reverse T (nextWedge h s)).1 =
        (T.neighbourSide s.1 (s.2.1 2)).1 from rfl, T.gluingPerm_apply_self,
        crossOut_neighbourSide]
  rw [edgeCellBoundary_frame, hopp, cuspCircle, edgeChain]
  simp only [smul_neg, sub_neg_eq_add, Finset.smul_sum, ← sum_add_distrib, map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [map_add, map_add, map_smul, map_smul, map_smul, wedgeFrame, frameMatrix_mulVec,
    ← hsingle, ← hsingle,
    V.faceVec_crossChain _ _ (Pi.single_eq_of_ne (d s 2 0 (by decide)) _),
    V.faceVec_crossChain _ _ (Pi.single_eq_of_ne (d s 2 1 (by decide)) _),
    V.faceVec_crossChain _ _ (V.axisCoeff_apply_of_ne _ (d s 2 0 (by decide))
      (d s 2 1 (by decide)) (d s 2 3 (by decide))),
    V.sum_axisCoeff_smul_nullVec (d s 0 1 (by decide)) (d s 0 3 (by decide)) (d s 1 3 (by decide))]
  have hadd : ∀ t b x y, V.crossVec t b (x + y) = V.crossVec t b x + V.crossVec t b y :=
    fun t b x y => by simpa using V.crossVec_sum (univ : Finset (Fin 2)) t b ![x, y]
  simp [hadd, crossVec_smul, Pi.single_apply, ite_smul]

end VertexLift

end SpineCalculus.OneLoop

end
