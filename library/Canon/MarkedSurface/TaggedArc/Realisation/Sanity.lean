/-
Tests of realisations and signed adjacency matrices.
-/
import Canon.MarkedSurface.TaggedArc.Realisation
import Canon.MarkedSurface.TaggedArc.Witnesses.Pentagon
import Canon.MarkedSurface.TaggedArc.Witnesses.Digon
import Canon.MarkedSurface.TaggedArc.Witnesses.Folded
import Canon.MarkedSurface.TaggedArc.Witnesses.Annulus
import Canon.Lemmas.FareySet.SignedAdjacencyCorners
import Canon.Lemmas.MarkedSurface.TaggedArc.RealisationUnique
import Canon.Lemmas.MarkedSurface.TaggedArc.TestTriangles
import Canon.Lemmas.Surface.IdealTriangulation.SkewAdjacency
import Canon.Lemmas.Topology.LocalDegree
import Mathlib.Tactic

/-!
# Tests of realisations

The cut pentagon has the matrix with rows `(0, 1)` and `(-1, 0)` and no folded label, the disc
cut by a radius has a folded label and the matrix `0`; a matrix of labelled arcs is
skew-symmetric with entries between `-2` and `2`, a folded arc has the row of the loop around
it; on a compact connected surface there is at most one matrix, and realised arcs are an ideal
triangulation, so one diagonal of the pentagon is not realised; the loop of the cut once-punctured
digon is not folded; the annulus with one marked point on each circle has an entry `2`;
infinitely many labels have none; of a triangle and its mirror image at most
one is positive.
-/

namespace MarkedSurface.RealisationSanity

noncomputable section

open Set Metric Manifold Module Surface TestTriangles
open scoped Manifold Topology

/-- The entries of the matrix of a realisation through the sides of its triangles. -/
theorem matrix_apply {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
    [DecidableEq ι] {T : ι → Arc (𝓡∂ 2) M} (R : Realisation o T) (i j : ι) :
    R.matrix i j = -∑ e ∈ enclosingEdges R.triangulation.side (Sum.inl i),
      ∑ e' ∈ enclosingEdges R.triangulation.side (Sum.inl j),
        Surface.skewAdjacency R.triangulation.side e e' :=
  rfl

/-- The cut pentagon: its matrix and that no label is folded. -/
theorem pentagon_matrix : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (hf : R.faceCount = 3) (hb : R.segmentCount = 5),
      (∀ f k, R.triangulation.side f k =
        Sum.map id (Fin.cast hb.symm) (pentagonSides (Fin.cast hf f) k)) ∧
      R.matrix = !![0, 1; -1, 0] ∧ ¬ R.IsFolded 0 ∧ ¬ R.IsFolded 1 := by
  refine ⟨ClosedBall 2, inferInstance, inferInstance, inferInstance,
    ClosedBall.orientation 2, PentagonModel.marked, PentagonModel.arcs, PentagonModel.realisation,
    rfl, rfl, fun f k => ?_, ?_, ?_, ?_⟩
  · have key : ∀ (f : Fin 3) (k : Fin 3), PentagonModel.side f k = pentagonSides f k := by decide
    refine (key f k).trans ?_
    show pentagonSides f k = Sum.map id id (pentagonSides f k)
    rw [Sum.map_id_id, id_eq]
  · ext i j
    rw [matrix_apply]
    show -∑ e ∈ enclosingEdges PentagonModel.side (Sum.inl i),
      ∑ e' ∈ enclosingEdges PentagonModel.side (Sum.inl j),
        Surface.skewAdjacency PentagonModel.side e e' = _
    fin_cases i <;> fin_cases j <;> decide
  · show ¬ (foldedCorners PentagonModel.side (Sum.inl (0 : Fin 2))).Nonempty
    decide
  · show ¬ (foldedCorners PentagonModel.side (Sum.inl (1 : Fin 2))).Nonempty
    decide

/-- The disc cut by a radius: one self-folded triangle, folded along the radius. -/
theorem folded_disc : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 1 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (hf : R.faceCount = 1) (hb : R.segmentCount = 1),
      (∀ f k, R.triangulation.side f k =
        Sum.map id (Fin.cast hb.symm) (foldedSides (Fin.cast hf f) k)) ∧
      R.IsFolded 0 ∧ R.matrix = 0 := by
  refine ⟨ClosedBall 2, inferInstance, inferInstance, inferInstance,
    ClosedBall.orientation 2, FoldedModel.marked, FoldedModel.arcs, FoldedModel.realisation,
    rfl, rfl, fun f k => ?_, ?_, ?_⟩
  · have key : ∀ (f : Fin 1) (k : Fin 3), FoldedModel.side f k = foldedSides f k := by decide
    refine (key f k).trans ?_
    show foldedSides f k = Sum.map id id (foldedSides f k)
    rw [Sum.map_id_id, id_eq]
  · show (foldedCorners FoldedModel.side (Sum.inl (0 : Fin 1))).Nonempty
    decide
  · ext i j
    rw [matrix_apply]
    show -∑ e ∈ enclosingEdges FoldedModel.side (Sum.inl i),
      ∑ e' ∈ enclosingEdges FoldedModel.side (Sum.inl j),
        Surface.skewAdjacency FoldedModel.side e e' = 0
    fin_cases i <;> fin_cases j <;> decide

/-- The matrix of a realisation is skew-symmetric. -/
theorem matrix_transpose {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
    [DecidableEq ι] {T : ι → Arc (𝓡∂ 2) M} (R : Realisation o T) :
    R.matrix.transpose = -R.matrix := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, matrix_apply, matrix_apply, neg_neg]
  refine (congrArg Neg.neg Finset.sum_comm).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [Surface.skewAdjacency_apply_eq_neg _ e e']

/-- A label that is not folded stands for itself: without self-folded triangles the matrix is
the negative of the skew-adjacency matrix of the triangles. -/
theorem matrix_apply_of_not_folded {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} [DecidableEq ι]
    {T : ι → Arc (𝓡∂ 2) M} (R : Realisation o T) {i j : ι} (hi : ¬ R.IsFolded i)
    (hj : ¬ R.IsFolded j) :
    R.matrix i j = -R.triangulation.skewAdjacency (Sum.inl i) (Sum.inl j) := by
  have hi' : ¬ (foldedCorners R.triangulation.side (Sum.inl i)).Nonempty := hi
  have hj' : ¬ (foldedCorners R.triangulation.side (Sum.inl j)).Nonempty := hj
  rw [matrix_apply, enclosingEdges, if_neg hi', Finset.sum_singleton, enclosingEdges, if_neg hj',
    Finset.sum_singleton, IdealTriangulation.skewAdjacency_eq]

/-- The matrix counts corners in the universal cover: it is the adjacency matrix of a
triangulation on the Farey set that lifts the triangles, at labels that are not folded. -/
theorem matrix_eq_adjacency {S E G C : Type*} [TopologicalSpace S] [TopologicalSpace E] [Group G]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] [CircularOrder C]
    [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {o : Manifold.Orientation (𝓡∂ 2) S}
    {M : Finset S} {ι : Type*} [DecidableEq ι] {T : ι → Arc (𝓡∂ 2) M} (R : Realisation o T)
    {p : E → {x : S // x ∉ M}} {cusp : C → Filter E}
    (L : FareySet.IdealTriangulation G p cusp (ι ⊕ Fin R.segmentCount))
    (h : FareySet.IdealTriangulation.LiesOver G L.label R.triangulation.side) {i j : ι}
    (hi : ¬ R.IsFolded i) (hj : ¬ R.IsFolded j) :
    R.matrix i j = L.adjacency (Sum.inl i) (Sum.inl j) := by
  rw [matrix_apply_of_not_folded R hi hj, IdealTriangulation.skewAdjacency_eq, h.skewAdjacency_eq,
    neg_neg]

/-- A folded arc has the same row as the loop around it, the third side of its triangle. -/
theorem matrix_row_folded {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} [DecidableEq ι]
    {T : ι → Arc (𝓡∂ 2) M} (R : Realisation o T) {i l : ι} {f : Fin R.faceCount} {k : Fin 3}
    (h0 : R.triangulation.side f k = Sum.inl i) (h1 : R.triangulation.side f (k + 1) = Sum.inl i)
    (h2 : R.triangulation.side f (k + 2) = Sum.inl l) (j : ι) :
    R.IsFolded i ∧ l ≠ i ∧ R.matrix i j = R.matrix l j := by
  have h := h0.trans h1.symm
  have hi : enclosingEdges R.triangulation.side (Sum.inl i) = {Sum.inl l} := by
    rw [← h0, R.triangulation.enclosingEdges_of_side_eq h, h2]
  have hl : enclosingEdges R.triangulation.side (Sum.inl l) = {Sum.inl l} := by
    rw [← h2]; exact R.triangulation.enclosingEdges_side_add_two h
  refine ⟨⟨(f, k), mem_foldedCorners.2 ⟨h0, h1⟩⟩, fun e => ?_, ?_⟩
  · exact R.triangulation.side_add_two_ne_of_side_eq h (by rw [h2, h0, e])
  · rw [matrix_apply, matrix_apply, hi, hl]

/-- All entries of the matrix of a realisation lie between `-2` and `2`. -/
theorem matrix_bounds {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
    [DecidableEq ι] {T : ι → Arc (𝓡∂ 2) M} (R : Realisation o T) (i j : ι) :
    -2 ≤ R.matrix i j ∧ R.matrix i j ≤ 2 := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 (R.triangulation.card_enclosingEdges (Sum.inl i))
  obtain ⟨e', he'⟩ := Finset.card_eq_one.1 (R.triangulation.card_enclosingEdges (Sum.inl j))
  rw [matrix_apply, he, he', Finset.sum_singleton, Finset.sum_singleton]
  -- an edge is the first side of at most two corners
  have key : ∀ a b : ι ⊕ Fin R.segmentCount,
      (∑ f, ∑ k : Fin 3, if R.triangulation.side f k = a ∧ R.triangulation.side f (k + 1) = b
        then (1 : ℤ) else 0) ≤ 2 := fun a b => by
    rw [← Fintype.sum_prod_type' (f := fun f k =>
      if R.triangulation.side f k = a ∧ R.triangulation.side f (k + 1) = b then (1 : ℤ) else 0),
      Finset.sum_boole]
    have h2 : (Finset.univ.filter fun p : Fin R.faceCount × Fin 3 =>
        R.triangulation.side p.1 p.2 = a ∧ R.triangulation.side p.1 (p.2 + 1) = b).card ≤ 2 := by
      by_contra hc
      obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ :=
        Finset.two_lt_card.1 (Nat.lt_of_not_le hc)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq hr
      rcases R.triangulation.side_le_two p q r (hp.1.trans hq.1.symm) (hq.1.trans hr.1.symm) with
        h | h | h
      · exact hpq h
      · exact hqr h
      · exact hpr h
    exact_mod_cast h2
  have nonneg : ∀ a b : ι ⊕ Fin R.segmentCount,
      (0 : ℤ) ≤ ∑ f, ∑ k : Fin 3, if R.triangulation.side f k = a ∧
        R.triangulation.side f (k + 1) = b then (1 : ℤ) else 0 := fun a b =>
    Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
  have hsk : Surface.skewAdjacency R.triangulation.side e e' =
      (∑ f, ∑ k : Fin 3, if R.triangulation.side f k = e ∧ R.triangulation.side f (k + 1) = e'
        then (1 : ℤ) else 0) -
      ∑ f, ∑ k : Fin 3, if R.triangulation.side f k = e' ∧ R.triangulation.side f (k + 1) = e
        then (1 : ℤ) else 0 := by
    simp only [Surface.skewAdjacency, Matrix.of_apply, Finset.sum_sub_distrib]
  rw [hsk]
  constructor <;> linarith [key e e', key e' e, nonneg e e', nonneg e' e]

/-- On a compact connected surface the matrix does not depend on the realisation: labelled arcs
have at most one signed adjacency matrix. -/
theorem isSignedAdjacencyMatrix_unique {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
    [DecidableEq ι] {T : ι → Arc (𝓡∂ 2) M} {B B' : Matrix ι ι ℤ}
    (h : IsSignedAdjacencyMatrix o T B) (h' : IsSignedAdjacencyMatrix o T B') : B = B' :=
  h.unique h'

/-- The cut pentagon has, for the standard orientation, the matrix with rows `(0, 1)`, `(-1, 0)`. -/
theorem pentagon_isSignedAdjacencyMatrix :
    IsSignedAdjacencyMatrix (ClosedBall.orientation 2) PentagonModel.arcs !![0, 1; -1, 0] := by
  refine ⟨PentagonModel.realisation, ?_⟩
  ext i j
  rw [matrix_apply]
  show -∑ e ∈ enclosingEdges PentagonModel.side (Sum.inl i),
    ∑ e' ∈ enclosingEdges PentagonModel.side (Sum.inl j),
      Surface.skewAdjacency PentagonModel.side e e' = _
  fin_cases i <;> fin_cases j <;> decide

/-- The pentagon has the skew-symmetric matrix with rows `(0, 1)` and `(-1, 0)`, and all its
matrices are skew-symmetric; so neither the identity nor the matrix with rows `(0, 1)`, `(1, 0)`,
which forgets the orientation, is one of them. -/
theorem pentagon_signedAdjacency : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M),
      IsSignedAdjacencyMatrix o T !![0, 1; -1, 0] ∧ ¬ IsSignedAdjacencyMatrix o T 1 ∧
        ¬ IsSignedAdjacencyMatrix o T !![0, 1; 1, 0] := by
  refine ⟨ClosedBall 2, inferInstance, inferInstance, inferInstance,
    ClosedBall.orientation 2, PentagonModel.marked, PentagonModel.arcs,
    pentagon_isSignedAdjacencyMatrix, ?_, ?_⟩
  · rintro ⟨R', hR'⟩
    have h := congrFun (congrFun (matrix_transpose R') 0) 0
    rw [hR'] at h
    norm_num at h
  · rintro ⟨R', hR'⟩
    have h := congrFun (congrFun (matrix_transpose R') 0) 1
    rw [hR'] at h
    norm_num at h

/-- For this orientation the pentagon has exactly one matrix, the one with rows `(0, 1)` and
`(-1, 0)`; its negative, which is the matrix for clockwise labelled triangles, is none. -/
theorem pentagon_matrix_unique : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M),
      IsSignedAdjacencyMatrix o T !![0, 1; -1, 0] ∧
        ¬ IsSignedAdjacencyMatrix o T (-!![0, 1; -1, 0]) ∧
        ∀ B B', IsSignedAdjacencyMatrix o T B → IsSignedAdjacencyMatrix o T B' → B = B' := by
  have h := pentagon_isSignedAdjacencyMatrix
  refine ⟨ClosedBall 2, inferInstance, inferInstance, inferInstance,
    ClosedBall.orientation 2, PentagonModel.marked, PentagonModel.arcs, h, fun h' => ?_,
    fun B B' => isSignedAdjacencyMatrix_unique⟩
  exact absurd (congrFun (congrFun (h.unique h') 0) 1) (by simp)

/-- The annulus with one marked point on each circle: in both triangles the arc `1` follows the
arc `0` counterclockwise, so the entry at `(0, 1)` is `-2`, the sum of the two triangles, and the
entry at `(1, 0)` is `2`. -/
theorem annulus_matrix : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (hf : R.faceCount = 2) (hb : R.segmentCount = 2),
      (∀ f k, R.triangulation.side f k = Sum.map id (Fin.cast hb.symm)
        ((![![Sum.inr 0, Sum.inl 0, Sum.inl 1], ![Sum.inl 1, Sum.inr 1, Sum.inl 0]] :
          Fin 2 → Fin 3 → Fin 2 ⊕ Fin 2) (Fin.cast hf f) k)) ∧
      R.matrix = !![0, -2; 2, 0] := by
  refine ⟨Surface.CutExamples.Annulus, inferInstance, inferInstance, inferInstance,
    Skein.AnnulusTriangles.orientation, AnnulusModel.marked, AnnulusModel.arcs,
    AnnulusModel.realisation, rfl, rfl, fun f k => ?_, ?_⟩
  · have key : ∀ (f : Fin 2) (k : Fin 3), AnnulusModel.side f k = Sum.map id id
        ((![![Sum.inr 0, Sum.inl 0, Sum.inl 1], ![Sum.inl 1, Sum.inr 1, Sum.inl 0]] :
          Fin 2 → Fin 3 → Fin 2 ⊕ Fin 2) f k) := by
      simp only [Sum.map_id_id, id_eq]
      exact fun _ _ => rfl
    exact key f k
  · ext i j
    rw [matrix_apply]
    show -∑ e ∈ enclosingEdges AnnulusModel.side (Sum.inl i),
      ∑ e' ∈ enclosingEdges AnnulusModel.side (Sum.inl j),
        Surface.skewAdjacency AnnulusModel.side e e' = _
    fin_cases i <;> fin_cases j <;> decide

/-- The annulus with one marked point on each of its two boundary circles, a compact connected
surface: `B(T)` of its two arcs has the entries `2` and `-2`, and neither the matrix with `1` in
their place nor the negative is a matrix of these arcs. -/
theorem annulus_signedAdjacency : ∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S)
    (_ : ConnectedSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
    (_ : IsManifold (𝓡∂ 2) 1 S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M),
      (∀ x ∈ M, x ∈ (𝓡∂ 2).boundary S) ∧ M.card = 2 ∧
      IsSignedAdjacencyMatrix o T !![0, -2; 2, 0] ∧
        ¬ IsSignedAdjacencyMatrix o T !![0, -1; 1, 0] ∧
        ¬ IsSignedAdjacencyMatrix o T !![0, 2; -2, 0] := by
  have : ConnectedSpace Surface.CutExamples.Annulus := by
    have hconv : IsPreconnected Skein.AnnulusTriangles.strip :=
      ((convex_Icc (0 : ℝ) 1).linear_preimage
        ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)).isPreconnected
    refine { toPreconnectedSpace := ⟨?_⟩,
             toNonempty := ⟨Skein.AnnulusTriangles.lowMark⟩ }
    have hsur : Skein.AnnulusTriangles.point '' Skein.AnnulusTriangles.strip = univ := by
      refine eq_univ_of_forall fun y => ?_
      obtain ⟨q, -, hq, rfl⟩ := Skein.AnnulusTriangles.exists_point_eq y
      exact ⟨q, hq, rfl⟩
    exact hsur ▸ hconv.image _ Skein.AnnulusTriangles.contMDiffOn_point.continuousOn
  have h : IsSignedAdjacencyMatrix Skein.AnnulusTriangles.orientation AnnulusModel.arcs
      !![0, -2; 2, 0] := by
    refine ⟨AnnulusModel.realisation, ?_⟩
    ext i j
    rw [matrix_apply]
    show -∑ e ∈ enclosingEdges AnnulusModel.side (Sum.inl i),
      ∑ e' ∈ enclosingEdges AnnulusModel.side (Sum.inl j),
        Surface.skewAdjacency AnnulusModel.side e e' = _
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨Surface.CutExamples.Annulus, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Skein.AnnulusTriangles.orientation, AnnulusModel.marked, AnnulusModel.arcs,
    fun x hx => ?_, ?_, h, fun h' => ?_, fun h' => ?_⟩
  · refine Skein.AnnulusTriangles.compl_opens_subset_boundary ?_
    rw [Skein.AnnulusTriangles.compl_opens, ← AnnulusModel.coe_marked]
    exact hx
  · classical
    simp [AnnulusModel.marked, Skein.AnnulusTriangles.lowMark_ne_highMark]
  · exact absurd (congrFun (congrFun (h.unique h') 0) 1) (by simp)
  · exact absurd (congrFun (congrFun (h.unique h') 0) 1) (by simp)

/-- The arcs of a realisation on a connected compact surface are an ideal triangulation: they are
distinct, pairwise compatible and maximal. -/
theorem realisation_isIdealTriangulation {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
    {T : ι → Arc (𝓡∂ 2) M} (R : Realisation o T) :
    Function.Injective T ∧ IsIdealTriangulation (range T) :=
  R.isIdealTriangulation

/-- The two diagonals of the pentagon cut out triangles and neither of them alone does. -/
theorem pentagon_diagonal_not_realised : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M),
      Nonempty (Realisation o T) ∧ ∀ i, ¬ Nonempty (Realisation o fun _ : Fin 1 => T i) := by
  refine ⟨ClosedBall 2, inferInstance, inferInstance, inferInstance,
    ClosedBall.orientation 2, PentagonModel.marked, PentagonModel.arcs,
    ⟨PentagonModel.realisation⟩, fun i ⟨R⟩ => ?_⟩
  obtain ⟨hinj, hpair, -⟩ := realisation_isIdealTriangulation PentagonModel.realisation
  obtain ⟨-, -, hmax⟩ := realisation_isIdealTriangulation R
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i := exists_ne i
  obtain ⟨_, hk⟩ := hmax (PentagonModel.arcs j) (by
    rintro _ ⟨_, rfl⟩
    exact hpair (mem_range_self j) (mem_range_self i) fun e => hj (hinj e))
  exact hj (hinj hk.symm)

/-- In the once-punctured digon cut by an arc and the loop around it, the arc is folded and the
loop is not, and the matrix is `0`. -/
theorem digon_loop_not_folded : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (hf : R.faceCount = 2) (hb : R.segmentCount = 2),
      (∀ f k, R.triangulation.side f k =
        Sum.map id (Fin.cast hb.symm) (digonSides (Fin.cast hf f) k)) ∧
      R.IsFolded 0 ∧ ¬ R.IsFolded 1 ∧ R.matrix = 0 := by
  refine ⟨ClosedBall 2, inferInstance, inferInstance, inferInstance,
    ClosedBall.orientation 2, DigonModel.marked, DigonModel.arcs, DigonModel.realisation,
    rfl, rfl, fun f k => ?_, ?_, ?_, ?_⟩
  · have key : ∀ (f : Fin 2) (k : Fin 3), DigonModel.side f k = digonSides f k := by decide
    refine (key f k).trans ?_
    show digonSides f k = Sum.map id id (digonSides f k)
    rw [Sum.map_id_id, id_eq]
  · show (foldedCorners DigonModel.side (Sum.inl (0 : Fin 2))).Nonempty
    decide
  · show ¬ (foldedCorners DigonModel.side (Sum.inl (1 : Fin 2))).Nonempty
    decide
  · ext i j
    rw [matrix_apply]
    show -∑ e ∈ enclosingEdges DigonModel.side (Sum.inl i),
      ∑ e' ∈ enclosingEdges DigonModel.side (Sum.inl j),
        Surface.skewAdjacency DigonModel.side e e' = 0
    fin_cases i <;> fin_cases j <;> decide

/-- The middle of the bottom side of the square goes to the point of the disc at `-45°`. -/
theorem toDisc_middle : (Surface.MarkedSquare.toDisc PentagonModel.middle).val 0 = √2 / 2 ∧
    (Surface.MarkedSquare.toDisc PentagonModel.middle).val 1 = -(√2 / 2) := by
  have h : (√2 / 2) * √(1 / 2) = 1 / 2 := by
    rw [div_mul_eq_mul_div, ← Real.sqrt_mul (by norm_num)]
    norm_num
  have hne : √(1 / 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  constructor <;>
    simp only [Surface.MarkedSquare.toDisc_val_zero, Surface.MarkedSquare.toDisc_val_one,
      DiscSquare.discX, DiscSquare.discY, DiscSquare.den, Surface.MarkedSquare.sqA,
      Surface.MarkedSquare.sqB, PentagonModel.middle] <;>
    norm_num <;> field_simp at h ⊢

/-- **The sign convention.** In the disc with its standard orientation and five marked points on
the circle, the arcs `0` and `1` from the point at `-45°` to `(0, 1)` and to `(-1, 0)` have the
matrix with rows `(0, 1)`, `(-1, 0)`: clockwise, `1` follows `0` in the middle triangle. -/
theorem pentagon_standard_orientation : ∃ (M : Finset (ClosedBall 2))
    (T : Fin 2 → Arc (𝓡∂ 2) M),
      (fun y : ClosedBall 2 => (y.val 0, y.val 1)) '' (M : Set (ClosedBall 2)) =
        {(√2 / 2, -(√2 / 2)), (0, -1), (1, 0), (0, 1), (-1, 0)} ∧
      (fun y : ClosedBall 2 => (y.val 0, y.val 1)) '' (T 0).ends =
        {(√2 / 2, -(√2 / 2)), (0, 1)} ∧
      (fun y : ClosedBall 2 => (y.val 0, y.val 1)) '' (T 1).ends =
        {(√2 / 2, -(√2 / 2)), (-1, 0)} ∧
      IsSignedAdjacencyMatrix (ClosedBall.orientation 2) T !![0, 1; -1, 0] ∧
      ¬ IsSignedAdjacencyMatrix (ClosedBall.orientation 2) T !![0, -1; 1, 0] := by
  classical
  obtain ⟨m0, m1⟩ := toDisc_middle
  have hsq : (fun y : ClosedBall 2 => (y.val 0, y.val 1)) '' (SquareModel.marked : Set _) =
      {(0, -1), (1, 0), (0, 1), (-1, 0)} := by
    simp [SquareModel.marked, image_insert_eq, SquareModel.south, SquareModel.east,
      SquareModel.north, SquareModel.west]
  have hends : ∀ i, (PentagonModel.arcs i).ends =
      {Surface.MarkedSquare.toDisc (PentagonModel.segmentPath i 0),
        Surface.MarkedSquare.toDisc (PentagonModel.segmentPath i 1)} := fun i => by
    show PentagonModel.chord i ∩ ↑PentagonModel.marked = _
    ext y
    constructor
    · rintro ⟨⟨t, rfl⟩, hm⟩
      rw [Finset.mem_coe, PentagonModel.toDisc_mem_marked_iff, PentagonModel.mem_vertices_iff] at hm
      have ht : t = 0 ∨ t = 1 := by
        rcases hm with ⟨-, h | h⟩ | ⟨-, h⟩
        exacts [Or.inl (Subtype.ext h), Or.inr (Subtype.ext h), Or.inl (Subtype.ext h)]
      rcases ht with rfl | rfl <;> simp
    · rintro (rfl | rfl) <;> refine ⟨⟨_, rfl⟩, ?_⟩ <;>
        rw [Finset.mem_coe, PentagonModel.toDisc_mem_marked_iff, PentagonModel.mem_vertices_iff] <;>
        rcases PentagonModel.slope_cases i with h | h <;>
        norm_num [PentagonModel.segmentPath, h]
  have hmid : ∀ i, PentagonModel.segmentPath i 0 = PentagonModel.middle := fun i =>
    Prod.ext (Subtype.ext (by simp [PentagonModel.segmentPath, PentagonModel.middle])) rfl
  have hcor : ∀ q : PentagonModel.Sq, ∀ a b : ℝ, (Surface.MarkedSquare.sqA q = a) →
      (Surface.MarkedSquare.sqB q = b) → DiscSquare.den a b = 1 →
      ((Surface.MarkedSquare.toDisc q).val 0, (Surface.MarkedSquare.toDisc q).val 1) = (a, b) :=
    fun q a b ha hb hd => by
      simp [Surface.MarkedSquare.toDisc_val_zero, Surface.MarkedSquare.toDisc_val_one,
        DiscSquare.discX, DiscSquare.discY, ha, hb, hd]
  refine ⟨PentagonModel.marked, PentagonModel.arcs, ?_, ?_, ?_,
    pentagon_isSignedAdjacencyMatrix, fun h => ?_⟩
  · rw [PentagonModel.marked, Finset.coe_insert, image_insert_eq, hsq, m0, m1]
  · rw [hends, image_pair, hmid, hcor (PentagonModel.segmentPath 0 1) 0 1]
    · simp [m0, m1]
    all_goals norm_num [DiscSquare.den, Surface.MarkedSquare.sqA, Surface.MarkedSquare.sqB,
      PentagonModel.segmentPath, PentagonModel.slope]
  · rw [hends, image_pair, hmid, hcor (PentagonModel.segmentPath 1 1) (-1) 0]
    · simp [m0, m1]
    all_goals norm_num [DiscSquare.den, Surface.MarkedSquare.sqA, Surface.MarkedSquare.sqB,
      PentagonModel.segmentPath, PentagonModel.slope]
  · exact absurd
      (congrFun (congrFun (isSignedAdjacencyMatrix_unique pentagon_isSignedAdjacencyMatrix h) 0) 1)
      (by simp)

/-- Infinitely many labels cut out no triangles, so they have no matrix. -/
theorem infinite_labels : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : ℕ → Arc (𝓡∂ 2) M),
      ¬ IsSignedAdjacencyMatrix o T 0 := by
  refine ⟨ClosedBall 2, inferInstance, inferInstance, inferInstance,
    ClosedBall.orientation 2, PentagonModel.marked, fun _ => PentagonModel.arcs 0, ?_⟩
  rintro ⟨R, -⟩
  have : Finite (ℕ ⊕ Fin R.segmentCount) :=
    Finite.of_surjective (fun p : Fin R.faceCount × Fin 3 => R.triangulation.side p.1 p.2)
      fun e => by
        obtain ⟨f, k, h⟩ := R.triangulation.side_surjective e
        exact ⟨(f, k), h⟩
  exact not_finite_iff_infinite.2 inferInstance (Finite.of_injective
    (Sum.inl : ℕ → ℕ ⊕ Fin R.segmentCount) Sum.inl_injective)

/-- The closed edge of a label of a realisation has the ends of its arc as marked points. -/
theorem edge_ends : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (_ : Realisation o T), (T 0).ends ≠ (T 1).ends ∧
      ∀ (T' : Fin 2 → Arc (𝓡∂ 2) M) (R' : Realisation o T') (i : Fin 2),
        (T' i).ends = closure (Subtype.val '' R'.triangulation.edgeSet (Sum.inl i)) ∩ ↑M := by
  refine ⟨ClosedBall 2, inferInstance, inferInstance, inferInstance,
    ClosedBall.orientation 2, PentagonModel.marked, PentagonModel.arcs, PentagonModel.realisation,
    ?_, fun T' R' i => ?_⟩
  · intro he
    have h1 : Surface.MarkedSquare.toDisc (PentagonModel.segmentPath 0 1) ∈
        (PentagonModel.arcs 0).ends := by
      refine ⟨⟨1, rfl⟩, ?_⟩
      rw [Finset.mem_coe, PentagonModel.toDisc_mem_marked_iff, PentagonModel.mem_vertices_iff]
      simp [PentagonModel.segmentPath, PentagonModel.slope]
      norm_num
    rw [he] at h1
    obtain ⟨⟨t, ht⟩, -⟩ := h1
    have := congrArg (fun q : PentagonModel.Sq => ((q.1 : ℝ), (q.2 : ℝ)))
      (Surface.MarkedSquare.squareHomeomorph.injective ht)
    simp [PentagonModel.segmentPath, PentagonModel.slope] at this
    obtain ⟨e1, e2⟩ := this
    rw [e2] at e1
    norm_num at e1
  · obtain ⟨hC, e⟩ := R'.isRepresentative i
    rw [← e]
    rfl

/-- The centre of the plane triangle. -/
def centre : EuclideanSpace ℝ (Fin 2) := !₂[1 / 3, 1 / 3]

/-- An affine map of positive or negative determinant, read in a basis change. -/
theorem det_pos_of_preserving {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hg : IsOrientationPreservingAt g x) (hd : HasFDerivAt g L x) (hL : L.det ≠ 0) :
    0 < L.det :=
  hL.lt_or_gt.resolve_left fun h => not_isOrientationPreservingAt_of_hasFDerivAt hd h hg

/-- Of a triangle and its mirror image at most one is positive. -/
theorem mirror_not_positive (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) :
    ¬ (IsPositiveFaceMap o shiftFace ∧ IsPositiveFaceMap o mirrorFace) := by
  rintro ⟨h1, h2⟩
  have hpos : ∀ i, 0 < planeToTriangle centre i := fun i => by
    fin_cases i <;> simp [planeToTriangle, centre]; norm_num
  have hp := DiscModel.mem_idealTriangle_of_pos hpos
  obtain ⟨A, g, hA, hg, hgP⟩ := h1 centre hp hpos
  obtain ⟨A', g', hA', hg', hgP'⟩ := h2 centre hp hpos
  have hbase : mirrorFace ⟨planeToTriangle centre, hp⟩ =
      shiftFace ⟨planeToTriangle centre, hp⟩ := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [mirrorFace, shiftFace, planeToTriangle, centre]
  rw [hbase] at hA'
  let A₀ := A.symm.toContinuousLinearEquiv
  let A₁ := A'.symm.toContinuousLinearEquiv
  let R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv
  have hev := DiscModel.eventually_pos hpos
  have hd : HasFDerivAt g (A₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      centre := by
    have h : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => A₀ (q + !₂[1, 0]))
        (A₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) centre := by
      exact A₀.hasFDerivAt.comp centre ((hasFDerivAt_id centre).add_const !₂[(1 : ℝ), 0])
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hg, hev] with q hq hqp
    rw [hq (DiscModel.mem_idealTriangle_of_pos hqp)]
    show A.symm _ = A.symm _
    congr 1
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [shiftFace, planeToTriangle, extChartAt, chartAt_self_eq,
      modelWithCornersEuclideanHalfSpace]
  have hd' : HasFDerivAt g'
      ((A₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp R) centre := by
    have h : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => A₁ (R q + !₂[1, 0]))
        ((A₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp R) centre :=
      A₁.hasFDerivAt.comp centre (R.hasFDerivAt.add_const !₂[(1 : ℝ), 0])
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hg', hev] with q hq hqp
    rw [hq (DiscModel.mem_idealTriangle_of_pos hqp)]
    show A'.symm _ = A'.symm _
    congr 1
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [mirrorFace, R, planeToTriangle, extChartAt, chartAt_self_eq,
      modelWithCornersEuclideanHalfSpace, LinearIsometryEquiv.piLpCongrLeft_apply]
  have hR : R.det = -1 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    show LinearMap.det (R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = -1
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, b, R]
  have hA0 : LinearMap.det (A.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    (LinearEquiv.isUnit_det' A.symm).ne_zero
  have hA1 :
      LinearMap.det (A'.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    (LinearEquiv.isUnit_det' A'.symm).ne_zero
  have hdetc : ((A₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp R).det =
      -LinearMap.det (A'.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    show LinearMap.det ((A'.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      (R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) = _
    rw [LinearMap.det_comp, show LinearMap.det
      (R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = -1 from hR]
    ring
  have p1 : 0 < LinearMap.det (A.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    det_pos_of_preserving hgP hd hA0
  have p2 := det_pos_of_preserving hgP' hd' (by rw [hdetc]; exact neg_ne_zero.2 hA1)
  rw [hdetc] at p2
  have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) =
      finrank ℝ (EuclideanSpace ℝ (Fin 2)) := Fintype.card_fin _
  let x := (Manifold.Orientation.euclidean 2).toFun centre
  have hback : ∀ y : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))),
      _root_.Orientation.map _ A'.symm (_root_.Orientation.map _ A' y) = y := fun y => by
    rw [← _root_.Orientation.map_symm]; exact Equiv.symm_apply_apply _ _
  have htr : ∀ y : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))),
      _root_.Orientation.map _ (A.trans A'.symm) y =
        _root_.Orientation.map _ A'.symm (_root_.Orientation.map _ A y) :=
    fun y => by induction y using Module.Ray.ind with | _ v hv => rfl
  have hmap : _root_.Orientation.map _ (A.trans A'.symm) x = x :=
    (htr x).trans ((congrArg (_root_.Orientation.map _ A'.symm) (hA.trans hA'.symm)).trans
      (hback x))
  have h3 : 0 < LinearMap.det ((A.trans A'.symm : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (_root_.Orientation.map_eq_iff_det_pos _ _ hcard).1 hmap
  rw [LinearEquiv.coe_trans, LinearMap.det_comp] at h3
  have h4 : LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) *
      LinearMap.det (A.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 := by
    rw [← LinearMap.det_comp, ← LinearEquiv.coe_trans, A.symm_trans_self]
    exact LinearMap.det_id
  nlinarith

/-- The faces of the cut pentagon are positive. -/
theorem pentagon_positive (f : Fin 3) : IsPositiveFaceMap (ClosedBall.orientation 2)
    fun x => (PentagonModel.triangulation.faceMap f x).1 :=
  PentagonModel.positive f

end

end MarkedSurface.RealisationSanity
