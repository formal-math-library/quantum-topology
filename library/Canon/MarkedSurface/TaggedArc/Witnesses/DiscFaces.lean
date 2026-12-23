/-
Positively oriented triangles in the closed disc.
-/
import Canon.MarkedSurface.TaggedArc.Realisation
import Canon.Lemmas.Surface.PositiveFaceMap
import Canon.Lemmas.Skein.PlaneDiscs
import Canon.Lemmas.Surface.DiscSquare
import Canon.Surface.IdealTriangulation.Witnesses.Disc

/-!
# Positively oriented triangles in the closed disc

A map of the ideal triangle to the closed disc is positively oriented for the standard
orientation as soon as, read in the plane, it is given on the open triangle by a `C¹` map whose
derivative has positive determinant there.
-/

open Set Manifold Module Surface
open scoped Manifold Topology ContDiff

noncomputable section

namespace MarkedSurface.DiscModel

/-- The open plane triangle lies in the ideal triangle. -/
theorem mem_idealTriangle_of_pos {q : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ i, 0 < planeToTriangle q i) : planeToTriangle q ∈ idealTriangle := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [planeToTriangle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at h0 h1 h2
  refine mem_idealTriangle_iff.2 ⟨fun i => (h i).le, ?_, fun i => ?_⟩
  · simp [planeToTriangle]
    ring
  · fin_cases i <;> simp [planeToTriangle] <;> intro h' <;> linarith

/-- The open plane triangle is open. -/
theorem eventually_pos {p : EuclideanSpace ℝ (Fin 2)} (h : ∀ i, 0 < planeToTriangle p i) :
    ∀ᶠ q in 𝓝 p, ∀ i, 0 < planeToTriangle q i := by
  have hc : Continuous planeToTriangle := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [planeToTriangle] <;> fun_prop
  exact Filter.eventually_all.2 fun i =>
    ((continuous_apply i).comp hc).continuousAt.eventually (lt_mem_nhds (h i))

/-- A map of the ideal triangle to the closed disc which, read in the plane, is given on the open
triangle by a `C¹` map with derivative of positive determinant is positively oriented. -/
theorem isPositiveFaceMap_of_val {φ : idealTriangle → ClosedBall 2}
    (P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hP : ∀ p, (∀ i, 0 < planeToTriangle p i) → ContDiffAt ℝ 1 P p ∧
      0 < LinearMap.det (fderiv ℝ P p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hφ : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
      (∀ i, 0 < planeToTriangle p i) → (φ ⟨_, hp⟩).val = P p) :
    IsPositiveFaceMap (ClosedBall.orientation 2) φ := by
  classical
  refine isPositiveFaceMap_of_preservesAt _ fun p hp hpos => ?_
  let f : EuclideanSpace ℝ (Fin 2) → ClosedBall 2 := fun q =>
    if h : planeToTriangle q ∈ idealTriangle then φ ⟨_, h⟩ else φ ⟨_, hp⟩
  have hfP : ∀ q, (∀ i, 0 < planeToTriangle q i) → (f q).val = P q := fun q hq => by
    simp only [f, dif_pos (mem_idealTriangle_of_pos hq), hφ q _ hq]
  have hval : ∀ q, (∀ i, 0 < planeToTriangle q i) → ClosedBall.val ∘ f =ᶠ[𝓝 q] P := fun q hq =>
    (eventually_pos hq).mono hfP
  have hsmooth : ∀ q, (∀ i, 0 < planeToTriangle q i) → ContMDiffAt (𝓡 2) (𝓡∂ 2) 1 f q := by
    intro q hq
    have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 (fun x => (f x).val) q :=
      (hP q hq).1.contMDiffAt.congr_of_eventuallyEq (hval q hq)
    exact ClosedBall.contMDiffWithinAt_of_val (m := 1) h1
  have hd := (hsmooth p hpos).mdifferentiableAt one_ne_zero
  refine ⟨f, hd, (eventually_pos hpos).mono fun q hq => (hsmooth q hq).continuousAt, ?_,
    Filter.Eventually.of_forall fun q hq => by simp only [f, dif_pos hq]⟩
  refine Manifold.Orientation.PreservesAt.of_comp_left (ClosedBall.preserves_val (f p)) ?_
    ((ClosedBall.contMDiff_val (f p)).mdifferentiableAt (by simp)) hd
  exact ((PlaneDiscs.euclidean_preservesAt_iff P p).2 (hP p hpos).2).congr_of_eventuallyEq
    (hval p hpos).symm

end MarkedSurface.DiscModel

namespace MarkedSurface.DiscModel

open DiscSquare in
/-- A map of the ideal triangle to the closed disc which on the open triangle is the map from the
square to the disc read in an affine chart of positive determinant, whose values stay inside the
square, is positively oriented. -/
theorem isPositiveFaceMap_of_planeMap {φ : idealTriangle → ClosedBall 2} {cA cB : ℝ × ℝ × ℝ}
    (hΔ : 0 < cA.2.1 * cB.2.2 - cA.2.2 * cB.2.1)
    (hin : ∀ p, (∀ i, 0 < planeToTriangle p i) →
      (aff cA p + aff cB p) ^ 2 < 1 ∧ (aff cA p - aff cB p) ^ 2 < 1)
    (hφ : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
      (∀ i, 0 < planeToTriangle p i) → (φ ⟨_, hp⟩).val = planeMap cA cB p) :
    IsPositiveFaceMap (ClosedBall.orientation 2) φ := by
  refine isPositiveFaceMap_of_val (planeMap cA cB) (fun p hp => ?_) hφ
  obtain ⟨h1, h2⟩ := hin p hp
  refine ⟨(contDiffAt_planeMap (den_pos h1.le h2.le)).of_le (by simp), ?_⟩
  have h := det_fderiv_planeMap_pos (cA := cA) (cB := cB) hΔ h1.le h2.le fun h => h1.ne h.1
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have h' : b.det (⇑(fderiv ℝ (planeMap cA cB) p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ b) =
      LinearMap.det (fderiv ℝ (planeMap cA cB) p :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    rw [b.det_comp, b.det_self, mul_one]
  rw [← h']
  simpa [b, Function.comp_def] using h

end MarkedSurface.DiscModel
