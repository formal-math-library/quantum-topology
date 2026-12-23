/-
Signed volumes for the orientation of a complex in `ℝⁿ`, for the tests of positive cubes.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.EuclideanOrientation
import Canon.Lemmas.Topology.PiecewiseLinear.SegmentManifold
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Signed volumes in `ℝⁿ`

* `Geometry.SimplicialComplex.rowsDet_combination`: barycentric coordinates multiply determinants.
* `Geometry.SimplicialComplex.rowsDet_homothety`: the effect of `p ↦ x + r • p`.
* `Geometry.SimplicialComplex.centredSegment`: the segment `[-1, 1]` in `ℝ¹` with its ends.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open Set Matrix

variable {n : ℕ}

/-- Points given by barycentric coordinates `M` in `u` have determinant `det M` times that of
`u`. -/
theorem rowsDet_combination (u q : Fin (n + 1) → Fin n → ℝ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (h1 : ∀ i, ∑ j, M i j = 1)
    (hq : ∀ i, q i = ∑ j, M i j • u j) : rowsDet q = M.det * rowsDet u := by
  rw [rowsDet, rowsDet, ← Matrix.det_mul]
  congr 1
  ext i j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Matrix.mul_apply, h1]
  · simp [Matrix.mul_apply, hq, Finset.sum_apply]

/-- A homothety with translation multiplies determinants by `r ^ n`. -/
theorem rowsDet_homothety (x : Fin n → ℝ) (r : ℝ) (p : Fin (n + 1) → Fin n → ℝ) :
    rowsDet (fun i => x + r • p i) = r ^ n * rowsDet p := by
  let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of (Fin.cons (Fin.cons 1 x)
    fun k => Fin.cons 0 (Pi.single k r))
  have hT : T.det = r ^ n := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [T, Fin.prod_univ_succ]
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j <;> intro hij
      · simp at hij
      · simp at hij
      · simp [T]
      · have : l ≠ k := fun h => (lt_irrefl k.succ) (h ▸ hij)
        simp [T, this]
  rw [rowsDet, rowsDet, ← hT, mul_comm, ← Matrix.det_mul]
  congr 1
  ext i j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Matrix.mul_apply, T, Fin.sum_univ_succ]
  · simp [Matrix.mul_apply, T, Fin.sum_univ_succ, Pi.single_apply, mul_comm]

/-- The two ends of the segment `[-1, 1]` of `ℝ¹`. -/
def segmentEnds : Fin 2 → Fin 1 → ℝ :=
  ![-1, 1]

theorem segmentEnds_ne : segmentEnds 0 ≠ segmentEnds 1 := fun h => by
  have := congrFun h 0
  simp [segmentEnds] at this
  linarith

/-- The segment `[-1, 1]` in `ℝ¹` as a complex. -/
def centredSegment : SimplicialComplex ℝ (Fin 1 → ℝ) :=
  edgeComplex (segmentEnds 0) (segmentEnds 1) segmentEnds_ne

theorem isOrderedFace_segmentEnds : centredSegment.IsOrderedFace segmentEnds :=
  ⟨fun i j h => by fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd h segmentEnds_ne | exact absurd h.symm segmentEnds_ne,
    Finset.univ_nonempty.image _, fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      fin_cases i <;> simp⟩

theorem rowsDet_segmentEnds : rowsDet segmentEnds = 2 := by
  simp [rowsDet, segmentEnds, Matrix.det_fin_two]
  norm_num

theorem toFun_segmentEnds : (euclideanOrientation centredSegment).toFun segmentEnds = 1 := by
  have h := euclideanOrientation_apply isOrderedFace_segmentEnds
  rcases (euclideanOrientation centredSegment).toFun_eq_one_or _ isOrderedFace_segmentEnds with h' | h'
  · exact h'
  · rw [h', rowsDet_segmentEnds] at h
    norm_num at h

theorem segment_subset_centredSegment {p : Fin 1 → ℝ} (hp : p ∈ Icc (-1) 1) :
    p ∈ centredSegment.space := by
  rw [centredSegment, space_edgeComplex]
  have h1 : -1 ≤ p 0 := hp.1 0
  have h2 : p 0 ≤ 1 := hp.2 0
  refine ⟨(1 - p 0) / 2, (1 + p 0) / 2, by linarith, by linarith, by ring, ?_⟩
  funext i
  rw [Fin.eq_zero i]
  simp [segmentEnds]
  ring

theorem finite_faces_centredSegment : centredSegment.faces.Finite :=
  (({segmentEnds 0, segmentEnds 1} : Finset (Fin 1 → ℝ)).powerset.finite_toSet).subset
    fun _ hs => Finset.mem_powerset.2 hs.2

/-- The identity of a finite complex. -/
noncomputable def idEquiv {n : ℕ} (K : SimplicialComplex ℝ (Fin n → ℝ)) (hK : K.faces.Finite) :
    PLEquiv K K where
  toEquiv := Equiv.refl _
  isPLMap_toFun := ⟨hK, K, hK, rfl, fun _ _ => ⟨AffineMap.id ℝ _, fun _ _ => rfl⟩⟩
  isPLMap_invFun := ⟨hK, K, hK, rfl, fun _ _ => ⟨AffineMap.id ℝ _, fun _ _ => rfl⟩⟩

/-- Points of the segment with their barycentric coordinates. -/
theorem mem_Icc_of_combination {q : Fin 1 → ℝ} {u : Fin 2 → Fin 1 → ℝ}
    (hu : centredSegment.IsOrderedFace u) (w : Fin 2 → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (hq : q = ∑ j, w j • u j) : q 0 ∈ Icc (-1 : ℝ) 1 := by
  have hmem : ∀ j, u j = segmentEnds 0 ∨ u j = segmentEnds 1 := fun j => by
    simpa using hu.2.2 (Finset.mem_image_of_mem u (Finset.mem_univ j))
  have hb : ∀ j, u j 0 ∈ Icc (-1 : ℝ) 1 := fun j => by
    rcases hmem j with h | h <;> rw [h] <;> simp [segmentEnds]
  rw [hq, Finset.sum_apply]
  exact (convex_Icc (-1 : ℝ) 1).sum_mem (fun j _ => hw j) hw1 fun j _ => hb j

end Geometry.SimplicialComplex
