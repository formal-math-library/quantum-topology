/-
Oriented planes with a complex frame.
-/
import Canon.Lemmas.Manifold.P1Structure
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GramSchmidt
import Canon.Lemmas.TangleGeneral.Turn.IndependentLoops
import Canon.Lemmas.Topology.OrientedPlane
import Canon.Topology.UniversalOrientedBundle
import Mathlib.Topology.Instances.Matrix

/-!
# Oriented planes with a complex frame

The points of the space `FramedPlane` are the oriented three-dimensional subspaces `W` of `ℝ^∞` with
a real-linear map `L : W → ℂ³` that sends the positive bases of `W` to complex bases of positive
real determinant.  Its topology is the finest one for which the plane spanned by an orthonormal
frame of `ℝ^q`, with the map that has a given matrix in this frame, depends continuously on the
frame and the matrix.

## Main definitions

* `Manifold.P1Fibre.FramedPlane`: the space.
* `Manifold.P1Fibre.framed`: the point given by independent vectors and a matrix.

## Main results

* `Manifold.P1Fibre.framed_eq_framed_iff`: when two frames with matrices give the same point.
* `Manifold.P1Fibre.continuous_framed`: the point depends continuously on them.
* `Manifold.P1Fibre.continuous_plane`: the oriented plane depends continuously on the point.
-/

open Module TopCat InnerProductSpace Topology

noncomputable section

namespace Manifold.P1Fibre

/-- The set of the complex matrices of positive real determinant. -/
def positiveMatrices : Set (Matrix (Fin 3) (Fin 3) ℂ) :=
  {A | P1Lift.HasPosDet A}

/-- The subspace of `ℝ^∞` beneath an oriented plane. -/
def subspace (W : infiniteOrientedGrassmannian 3) : Submodule ℝ (ℕ →₀ ℝ) :=
  W.1.1

/-- The orientation of an oriented plane. -/
def orientation (W : infiniteOrientedGrassmannian 3) : _root_.Orientation ℝ (subspace W) (Fin 3) :=
  W.2.1

/-- The oriented planes of `ℝ^∞` with a real-linear map to `ℂ³` of positive determinant. -/
structure FramedPlane where
  /-- The oriented plane. -/
  plane : infiniteOrientedGrassmannian 3
  /-- The real-linear map. -/
  map : subspace plane →ₗ[ℝ] (Fin 3 → ℂ)
  /-- A positive basis goes to a complex basis of positive real determinant. -/
  det_mem : ∀ b : Basis (Fin 3) ℝ (subspace plane),
    b.orientation (M := subspace plane) = orientation plane →
      (Matrix.of fun i j => map (b j) i) ∈ positiveMatrices

/-- Two oriented planes with maps are equal exactly when the planes are and the maps agree. -/
theorem FramedPlane.eq_iff {x y : FramedPlane} : x = y ↔ x.plane = y.plane ∧
    ∀ v (hv : v ∈ subspace x.plane) (hv' : v ∈ subspace y.plane),
      x.map ⟨v, hv⟩ = y.map ⟨v, hv'⟩ := by
  refine ⟨fun h => h ▸ ⟨rfl, fun _ _ _ => rfl⟩, fun ⟨h, hL⟩ => ?_⟩
  obtain ⟨W, L, _⟩ := x
  obtain ⟨W', L', _⟩ := y
  obtain rfl : W = W' := h
  congr 1
  exact LinearMap.ext fun v => hL v.1 v.2 v.2

variable {w w' : Fin 3 → (ℕ →₀ ℝ)} {A A' : Matrix (Fin 3) (Fin 3) ℂ}

/-- A matrix of positive determinant is invertible. -/
theorem det_ne_zero (hA : A ∈ positiveMatrices) : A.det ≠ 0 := by
  obtain ⟨r, hr, h⟩ := hA
  rw [h]
  exact Complex.ofReal_ne_zero.2 hr.ne'

/-- The product with a real matrix of positive determinant has positive determinant. -/
theorem mul_map_mem (hA : A ∈ positiveMatrices) {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : 0 < g.det) :
    A * g.map (↑) ∈ positiveMatrices := by
  obtain ⟨r, hr, h⟩ := hA
  refine ⟨r * g.det, mul_pos hr hg, ?_⟩
  have := (Complex.ofRealHom.map_det g).symm
  rw [Matrix.det_mul, h, Complex.ofReal_mul]
  exact congrArg _ this

/-- The product with the inverse of such a matrix has positive determinant. -/
theorem mul_map_inv_mem (hA : A ∈ positiveMatrices) {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : 0 < g.det) : A * g⁻¹.map (↑) ∈ positiveMatrices :=
  mul_map_mem hA (by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 hg)

/-- The oriented plane of a subspace with a basis. -/
def planeOf {n : ℕ} {W : Submodule ℝ (ℕ →₀ ℝ)} (b : Basis (Fin n) ℝ W) :
    infiniteOrientedGrassmannian n :=
  ⟨⟨W, (rank_eq_card_basis b).trans (by rw [Fintype.card_fin])⟩, ⟨b.orientation (M := W), b, rfl⟩⟩

/-- Two bases give the same oriented plane exactly when a matrix of positive determinant changes one
into the other. -/
theorem planeOf_eq_iff {W W' : Submodule ℝ (ℕ →₀ ℝ)} {b : Basis (Fin 3) ℝ W}
    {b' : Basis (Fin 3) ℝ W'} : planeOf b = planeOf b' ↔
      ∃ g : Matrix (Fin 3) (Fin 3) ℝ, 0 < g.det ∧
        ∀ j, (b' j : ℕ →₀ ℝ) = ∑ i, g i j • (b i : ℕ →₀ ℝ) := by
  constructor
  · intro h
    obtain rfl : W = W' := congrArg subspace h
    exact (Basis.orientation_eq_iff_exists_matrix b b').1
      (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
  · rintro ⟨g, hg, h⟩
    have hle : W' ≤ W := by
      intro v hv
      have hs : ∑ j, b'.repr ⟨v, hv⟩ j • (b' j : ℕ →₀ ℝ) = v := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using
          congrArg Subtype.val (b'.sum_repr ⟨v, hv⟩)
      rw [← hs]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      rw [h]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2
    have := Module.Finite.of_basis b
    obtain rfl : W' = W := Submodule.eq_of_le_of_finrank_eq hle (by
      rw [finrank_eq_card_basis b, finrank_eq_card_basis b'])
    exact congrArg (Sigma.mk _) (Subtype.ext
      ((Basis.orientation_eq_iff_exists_matrix b b').2 ⟨g, hg, h⟩))

/-- The oriented plane with the independent vectors `w` as a positive basis. -/
def orientedSpan (w : Fin 3 → (ℕ →₀ ℝ)) (hw : LinearIndependent ℝ w) :
    infiniteOrientedGrassmannian 3 :=
  planeOf (Basis.span hw)

/-- The vectors `w` as a basis of the oriented plane that they span. -/
def spanBasis (hw : LinearIndependent ℝ w) : Basis (Fin 3) ℝ (subspace (orientedSpan w hw)) :=
  Basis.span hw

theorem coe_spanBasis (hw : LinearIndependent ℝ w) (i : Fin 3) :
    (spanBasis hw i : ℕ →₀ ℝ) = w i :=
  congrArg Subtype.val (Basis.span_apply hw i)

/-- The linear map with the columns of `A` as the images of the vectors `w`. -/
def frameMap (hw : LinearIndependent ℝ w) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    subspace (orientedSpan w hw) →ₗ[ℝ] (Fin 3 → ℂ) :=
  (spanBasis hw).constr ℝ A.col

theorem frameMap_spanBasis (hw : LinearIndependent ℝ w) (A : Matrix (Fin 3) (Fin 3) ℂ)
    (j : Fin 3) : frameMap hw A (spanBasis hw j) = A.col j :=
  (spanBasis hw).constr_basis ℝ _ j

/-- The images of other vectors of the plane are the columns of a product. -/
theorem of_frameMap (hw : LinearIndependent ℝ w) {b : Fin 3 → subspace (orientedSpan w hw)}
    {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : ∀ j, (b j : ℕ →₀ ℝ) = ∑ i, g i j • w i) :
    (Matrix.of fun i j => frameMap hw A (b j) i) = A * g.map (↑) := by
  have hb : ∀ j, b j = ∑ i, g i j • spanBasis hw i := fun j => Subtype.ext (by
    rw [hg, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul, coe_spanBasis])
  ext i j
  rw [Matrix.of_apply, hb, map_sum, Finset.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, frameMap_spanBasis]
  simp [mul_comm]

/-- The map with a matrix of positive determinant has positive determinant on positive bases. -/
theorem of_frameMap_mem (hw : LinearIndependent ℝ w) (hA : A ∈ positiveMatrices)
    {b : Basis (Fin 3) ℝ (subspace (orientedSpan w hw))}
    (hb : b.orientation (M := subspace (orientedSpan w hw)) = orientation (orientedSpan w hw)) :
    (Matrix.of fun i j => frameMap hw A (b j) i) ∈ positiveMatrices := by
  obtain ⟨g, hg, h⟩ := (Basis.orientation_eq_iff_exists_matrix (spanBasis hw) b).1 hb.symm
  rw [of_frameMap hw (g := g) fun j => by simpa only [coe_spanBasis] using h j]
  exact mul_map_mem hA hg

/-- The oriented plane with the independent vectors `w` as a positive basis, and the map which has
the matrix `A` in it. -/
def framed (w : Fin 3 → (ℕ →₀ ℝ)) (hw : LinearIndependent ℝ w) (A : positiveMatrices) :
    FramedPlane :=
  ⟨orientedSpan w hw, frameMap hw A.1, fun _ hb => of_frameMap_mem hw A.2 hb⟩

/-- Two frames with matrices give the same point exactly when a real matrix of positive determinant
changes one into the other. -/
theorem framed_eq_framed_iff {hw : LinearIndependent ℝ w} {hw' : LinearIndependent ℝ w'}
    {A A' : positiveMatrices} :
    framed w hw A = framed w' hw' A' ↔ ∃ g : Matrix (Fin 3) (Fin 3) ℝ, 0 < g.det ∧
      (∀ j, w' j = ∑ i, g i j • w i) ∧ A'.1 = A.1 * g.map (↑) := by
  constructor
  · intro h
    have hp : orientedSpan w hw = orientedSpan w' hw' := congrArg FramedPlane.plane h
    have ho : ∃ g : Matrix (Fin 3) (Fin 3) ℝ, 0 < g.det ∧
        ∀ j, w' j = ∑ i, g i j • w i := by
      simpa only [Basis.span_apply] using planeOf_eq_iff.1 hp
    obtain ⟨g, hg, hj⟩ := ho
    refine ⟨g, hg, hj, ?_⟩
    have h2 := (FramedPlane.eq_iff.1 h).2
    have hm : ∀ j, w' j ∈ subspace (orientedSpan w hw) := fun j => by
      rw [hp]
      exact Submodule.subset_span (Set.mem_range_self j)
    rw [← of_frameMap hw (A := A.1) (b := fun j => ⟨w' j, hm j⟩) hj]
    ext i j
    have h3 := h2 (w' j) (hm j) (Submodule.subset_span (Set.mem_range_self j))
    have h4 := frameMap_spanBasis hw' A'.1 j
    rw [show spanBasis hw' j = ⟨w' j, Submodule.subset_span (Set.mem_range_self j)⟩ from
      Subtype.ext (coe_spanBasis hw' j)] at h4
    exact (congrFun (h3.trans h4) i).symm
  · rintro ⟨g, hg, h, hA⟩
    have hp : orientedSpan w hw = orientedSpan w' hw' :=
      planeOf_eq_iff.2 ⟨g, hg, by simpa only [Basis.span_apply] using h⟩
    refine FramedPlane.eq_iff.2 ⟨hp, fun v hv hv' => ?_⟩
    obtain ⟨c, rfl⟩ : ∃ c : Fin 3 → ℝ, v = ∑ j, c j • w' j := by
      refine ⟨fun j => (spanBasis hw').repr ⟨v, hv'⟩ j, ?_⟩
      simpa only [Submodule.coe_sum, Submodule.coe_smul, coe_spanBasis] using
        (congrArg Subtype.val ((spanBasis hw').sum_repr ⟨v, hv'⟩)).symm
    have hm : ∀ j, w' j ∈ subspace (orientedSpan w hw) := fun j => by
      rw [hp]
      exact Submodule.subset_span (Set.mem_range_self j)
    have h1 := of_frameMap hw (A := A.1) (b := fun j => ⟨w' j, hm j⟩) h
    have h2 : (⟨∑ j, c j • w' j, hv⟩ : subspace (orientedSpan w hw)) =
        ∑ j, c j • ⟨w' j, hm j⟩ := Subtype.ext (by simp)
    have h3 : (⟨∑ j, c j • w' j, hv'⟩ : subspace (orientedSpan w' hw')) =
        ∑ j, c j • spanBasis hw' j := Subtype.ext (by simp [coe_spanBasis])
    change frameMap hw A.1 ⟨∑ j, c j • w' j, hv⟩ = frameMap hw' A'.1 ⟨∑ j, c j • w' j, hv'⟩
    rw [h2, h3, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, frameMap_spanBasis, hA, ← h1]
    rfl

/-- Independent vectors of `ℝ^q` are independent in `ℝ^∞`. -/
theorem independent_finiteCoordinates {q : ℕ} {v : Fin 3 → EuclideanSpace ℝ (Fin q)}
    (hv : LinearIndependent ℝ v) : LinearIndependent ℝ fun i => finiteCoordinates q (v i) :=
  hv.map' (finiteCoordinates q) (LinearMap.ker_eq_bot.2 (finiteCoordinates_injective q))

/-- The orthonormal frames of `ℝ^q`. -/
abbrev Frames (q : ℕ) : Type :=
  {v : Fin 3 → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}

/-- The point given by an orthonormal frame of `ℝ^q` and a matrix. -/
def ofFrame (q : ℕ) (p : Frames q × positiveMatrices) : FramedPlane :=
  framed (fun i => finiteCoordinates q (p.1.1 i))
    (independent_finiteCoordinates p.1.2.linearIndependent) p.2

/-- The finest topology in which the points of orthonormal frames with matrices depend continuously
on them. -/
instance : TopologicalSpace FramedPlane :=
  ⨆ q, TopologicalSpace.coinduced (ofFrame q) instTopologicalSpaceProd

/-- A map on the oriented planes with maps is continuous exactly when it is on frames. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : FramedPlane → Z} :
    Continuous f ↔ ∀ q, Continuous fun p => f (ofFrame q p) := by
  rw [continuous_iSup_dom]
  exact forall_congr' fun q => continuous_coinduced_dom

theorem continuous_ofFrame (q : ℕ) : Continuous (ofFrame q) :=
  continuous_iff.1 continuous_id q

/-- The oriented plane depends continuously on the oriented plane with its map. -/
theorem continuous_plane : Continuous FramedPlane.plane :=
  continuous_iff.2 fun q => by
    have h : @Continuous _ _ instTopologicalSpaceSubtype (infiniteOrientedGrassmannian 3).str
        (infiniteOrientedGrassmannianSpan (n := 3) (q := q)) :=
      continuous_iSup_rng (i := q) continuous_coinduced_rng
    exact h.comp continuous_fst

/-- Independent vectors are combinations of their Gram–Schmidt frame with a matrix of positive
determinant. -/
theorem det_inner_pos {q : ℕ} {v : Fin 3 → EuclideanSpace ℝ (Fin q)}
    (hv : LinearIndependent ℝ v) :
    0 < (Matrix.of fun i j => inner ℝ (gramSchmidtNormed ℝ v i) (v j)).det ∧
      ∀ j, v j = ∑ i, inner ℝ (gramSchmidtNormed ℝ v i) (v j) • gramSchmidtNormed ℝ v i := by
  constructor
  · have h : (Matrix.of fun i j => inner ℝ (gramSchmidtNormed ℝ v i) (v j)).IsUpperTriangular :=
      fun i j hij => TangleGeneral.InjectiveMaps.inner_gramSchmidtNormed_of_lt v hij
    rw [Matrix.det_of_isUpperTriangular h]
    exact Finset.prod_pos fun i _ => TangleGeneral.InjectiveMaps.inner_gramSchmidtNormed_self_pos
      hv i
  · intro j
    have hmem : v j ∈ Submodule.span ℝ (Set.range (gramSchmidtNormed ℝ v)) := by
      rw [span_gramSchmidtNormed_range, span_gramSchmidt]
      exact Submodule.subset_span (Set.mem_range_self j)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
    simp only [← hc, (gramSchmidtNormed_orthonormal hv).inner_right_fintype]

/-- The Gram–Schmidt frame of independent vectors with the matrix that it has in place of `A`. -/
def orthonormalized {q : ℕ} {v : Fin 3 → EuclideanSpace ℝ (Fin q)} (hv : LinearIndependent ℝ v)
    (A : positiveMatrices) : Frames q × positiveMatrices :=
  (⟨gramSchmidtNormed ℝ v, gramSchmidtNormed_orthonormal hv⟩,
    ⟨_, mul_map_inv_mem A.2 (det_inner_pos hv).1⟩)

/-- It gives the same point. -/
theorem ofFrame_orthonormalized {q : ℕ} {v : Fin 3 → EuclideanSpace ℝ (Fin q)}
    (hv : LinearIndependent ℝ v) (A : positiveMatrices) : ofFrame q (orthonormalized hv A) =
      framed (fun i => finiteCoordinates q (v i)) (independent_finiteCoordinates hv) A := by
  obtain ⟨hdet, hj⟩ := det_inner_pos hv
  refine framed_eq_framed_iff.2 ⟨_, hdet, fun j => ?_, ?_⟩
  · have h := congrArg (finiteCoordinates q) (hj j)
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h
  · set g : Matrix (Fin 3) (Fin 3) ℝ := .of fun i j => inner ℝ (gramSchmidtNormed ℝ v i) (v j)
    have h : (g⁻¹.map (↑) * g.map (↑) : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
      have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M.map Complex.ofRealHom)
        (Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.2 hdet.ne'))
      simp only [Matrix.map_mul] at h
      exact h.trans (Matrix.map_one _ (map_zero _) (map_one _))
    change A.1 = A.1 * g⁻¹.map (↑) * g.map (↑)
    rw [Matrix.mul_assoc, h, mul_one]

/-- **The point of a frame with a matrix depends continuously on them**, also for frames which are
not orthonormal. -/
theorem continuous_framed {T : Type*} [TopologicalSpace T] {q : ℕ}
    {v : T → Fin 3 → EuclideanSpace ℝ (Fin q)} (hv : Continuous v)
    (hi : ∀ t, LinearIndependent ℝ (v t)) {A : T → positiveMatrices} (hA : Continuous A) :
    Continuous fun t => framed (fun i => finiteCoordinates q (v t i))
      (independent_finiteCoordinates (hi t)) (A t) := by
  have hu : ∀ i, Continuous fun t => gramSchmidtNormed ℝ (v t) i :=
    WebsterWilliamson.continuous_gramSchmidtNormed hv hi
  let g : T → Matrix (Fin 3) (Fin 3) ℝ := fun t =>
    .of fun i j => inner ℝ (gramSchmidtNormed ℝ (v t) i) (v t j)
  have hg : Continuous g := continuous_matrix fun i j =>
    (hu i).inner ((continuous_apply j).comp hv)
  have hg' : Continuous fun t => (g t)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hg.matrix_det.inv₀ fun t => (det_inner_pos (hi t)).1.ne').smul hg.matrix_adjugate
  have hc : Continuous fun t => orthonormalized (hi t) (A t) :=
    ((continuous_pi hu).subtype_mk _).prodMk (((continuous_subtype_val.comp hA).mul
      (hg'.matrix_map Complex.continuous_ofReal)).subtype_mk _)
  exact ((continuous_ofFrame q).comp hc).congr fun t => ofFrame_orthonormalized (hi t) (A t)

end Manifold.P1Fibre
