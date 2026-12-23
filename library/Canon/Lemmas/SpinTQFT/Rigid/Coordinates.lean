/-
The coordinates of one frame in another at the same point.
-/
import Canon.Lemmas.Manifold.SpinTorsor
import Canon.Lemmas.Matrix.DetPosMul
import Mathlib.Topology.Instances.Matrix

/-!
# The coordinates of one frame in another

Two positive frames at one point differ by exactly one matrix of positive determinant, the
coordinates of the second in the first, and the matrix depends continuously on the pair: near a
point it is the quotient of the coordinates of the two frames in the chart there.

## Main definitions

* `Manifold.OrientedFrameBundle.coordinates`: the matrix of a pair of frames at one point.

## Main results

* `Manifold.OrientedFrameBundle.frameOfMatrix_mul`, `frameOfMatrix_injective`
* `Manifold.OrientedFrameBundle.continuous_coordinates`
-/

open scoped Manifold Topology
open Module

noncomputable section

namespace Manifold.OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- Changing by `A` and then by `B` is changing by `A * B`. -/
theorem frameOfMatrix_mul (p : OrientedFrameBundle o)
    (A B : ↥(Matrix.DetPos (Fin (finrank ℝ E)))) :
    frameOfMatrix p (A * B) = frameOfMatrix (frameOfMatrix p A) B := by
  refine eq_of_forall_vec_eq _ _ rfl fun i => ?_
  show (∑ k, (A * B).1 k i • (vec p k : E)) =
    ∑ j, B.1 j i • ∑ k, A.1 k j • (vec p k : E)
  simp only [Matrix.DetPos.coe_mul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

/-- The matrix is determined by the changed frame. -/
theorem frameOfMatrix_injective (p : OrientedFrameBundle o) :
    Function.Injective (frameOfMatrix p) := by
  intro A B h
  obtain ⟨b, -, hv⟩ := p.2
  have hvec : ∀ j, vec p j = b j := fun j => by
    change (p.1.2 j).2 = b j
    rw [hv j]
  refine Subtype.ext (Matrix.ext fun j i => ?_)
  have h1 := congrArg (fun q : OrientedFrameBundle o => ((q.1.2 i).2 : E)) h
  change (∑ k, A.1 k i • vec p k : E) = ∑ k, B.1 k i • vec p k at h1
  simp only [hvec] at h1
  have h2 := congrArg (fun u : TangentSpace I p.1.1 => b.repr u j) h1
  change b.repr (∑ k, A.1 k i • b k) j = b.repr (∑ k, B.1 k i • b k) j at h2
  rwa [b.repr_sum_self, b.repr_sum_self] at h2

/-- A frame at the point of another is a change of it. -/
theorem exists_frameOfMatrix_eq (p q : OrientedFrameBundle o) (h : proj p = proj q) :
    ∃ A, frameOfMatrix p A = q := by
  obtain ⟨b, c, hbc, hb, hc⟩ := exists_bases_of_proj_eq p q h
  refine ⟨⟨b.toMatrix c, ?_⟩, eq_of_forall_vec_eq _ _ h fun i => ?_⟩
  · show 0 < (b.toMatrix c).det
    rw [← Basis.det_apply]
    exact (Basis.orientation_eq_iff_det_pos b c).1 hbc
  · rw [vec_frameOfMatrix]
    simp only [← hb]
    exact (b.sum_repr (c i)).trans (hc i)

/-- The matrix of the second of two frames at one point in the first. -/
def coordinates (z : {z : OrientedFrameBundle o × OrientedFrameBundle o // proj z.1 = proj z.2}) :
    ↥(Matrix.DetPos (Fin (finrank ℝ E))) :=
  (exists_frameOfMatrix_eq z.1.1 z.1.2 z.2).choose

/-- The matrix carries the first frame to the second. -/
theorem frameOfMatrix_coordinates
    (z : {z : OrientedFrameBundle o × OrientedFrameBundle o // proj z.1 = proj z.2}) :
    frameOfMatrix z.1.1 (coordinates z) = z.1.2 :=
  (exists_frameOfMatrix_eq z.1.1 z.1.2 z.2).choose_spec

/-- The matrix of a changed frame is the matrix of the change. -/
theorem coordinates_eq_of_frameOfMatrix_eq
    {z : {z : OrientedFrameBundle o × OrientedFrameBundle o // proj z.1 = proj z.2}}
    {A : ↥(Matrix.DetPos (Fin (finrank ℝ E)))} (h : frameOfMatrix z.1.1 A = z.1.2) :
    coordinates z = A :=
  frameOfMatrix_injective _ ((frameOfMatrix_coordinates z).trans h.symm)

variable [FiniteDimensional ℝ E]

/-- The coordinates of the vectors of a frame in the chart at `x₀`, as a matrix. -/
def chartMatrix (x₀ : M) (q : OrientedFrameBundle o) :
    Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
  Matrix.of fun j i =>
    (Module.finBasis ℝ E).equivFun (trivializationAt E (TangentSpace I) x₀ (q.1.2 i)).2 j

/-- The coordinates in the chart depend continuously on the frame, near the point. -/
theorem continuousOn_chartMatrix (x₀ : M) :
    ContinuousOn (chartMatrix (o := o) x₀)
      {q | proj q ∈ (trivializationAt E (TangentSpace I) x₀).baseSet} := by
  refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun i => ?_
  have h1 : Continuous fun q : OrientedFrameBundle o => q.1.2 i :=
    (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
  have h2 := continuous_snd.comp_continuousOn
    ((trivializationAt E (TangentSpace I) x₀).continuousOn.comp h1.continuousOn
      (s := {q | proj q ∈ (trivializationAt E (TangentSpace I) x₀).baseSet}) fun q hq => by
        rw [Bundle.Trivialization.mem_source, ← totalSpaceMk_vec q i]
        exact hq)
  exact ((continuous_apply j).comp (LinearMap.continuous_of_finiteDimensional
    (Module.finBasis ℝ E).equivFun.toLinearMap)).comp_continuousOn h2

/-- A change of a frame multiplies its coordinates in the chart on the right. -/
theorem chartMatrix_frameOfMatrix {x₀ : M} (p : OrientedFrameBundle o)
    (hp : proj p ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (A : ↥(Matrix.DetPos (Fin (finrank ℝ E)))) :
    chartMatrix x₀ (frameOfMatrix p A) = chartMatrix x₀ p * A.1 := by
  ext j i
  rw [Matrix.mul_apply]
  let e := trivializationAt E (TangentSpace I) x₀
  show (Module.finBasis ℝ E).equivFun (e ⟨p.1.1, ∑ k, A.1 k i • vec p k⟩).2 j =
    ∑ k, (Module.finBasis ℝ E).equivFun (e (p.1.2 k)).2 j * A.1 k i
  have hk : ∀ k, p.1.2 k = ⟨p.1.1, vec p k⟩ := fun k => (totalSpaceMk_vec _ k).symm
  simp only [hk]
  have hlin : ∀ v : TangentSpace I p.1.1, (e ⟨p.1.1, v⟩).2 = e.linearMapAt ℝ p.1.1 v := fun v => by
    rw [Bundle.Trivialization.linearMapAt_apply, if_pos (show p.1.1 ∈ e.baseSet from hp)]
  simp only [hlin, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The coordinates of a frame in the chart are invertible. -/
theorem isUnit_det_chartMatrix {x₀ : M} (p : OrientedFrameBundle o)
    (hp : proj p ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    IsUnit (chartMatrix x₀ p).det := by
  obtain ⟨b, -, hv⟩ := p.2
  have h1 : chartMatrix x₀ p = (Module.finBasis ℝ E).toMatrix
      (b.map ((trivializationAt E (TangentSpace I) x₀).linearEquivAt ℝ p.1.1 hp)) := by
    ext j i
    show (Module.finBasis ℝ E).equivFun (trivializationAt E (TangentSpace I) x₀ (p.1.2 i)).2 j = _
    rw [hv i]
    rfl
  rw [h1]
  exact Module.Basis.isUnit_det (Module.finBasis ℝ E) _

/-- The matrix depends continuously on the pair. -/
theorem continuous_coordinates : Continuous (coordinates (o := o)) := by
  refine Continuous.subtype_mk (f := fun z => (coordinates z).1) ?_ fun z => (coordinates z).2
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  let x₀ := proj z₀.1.1
  let S : Set {z : OrientedFrameBundle o × OrientedFrameBundle o // proj z.1 = proj z.2} :=
    {z | proj z.1.1 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet}
  have hSo : IsOpen S := (trivializationAt E (TangentSpace I) x₀).open_baseSet.preimage
    (proj.continuous.comp (continuous_fst.comp continuous_subtype_val))
  have hz₀ : z₀ ∈ S := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hL₁ : ContinuousOn (fun z => chartMatrix x₀ z.1.1) S :=
    (continuousOn_chartMatrix x₀).comp (continuous_fst.comp continuous_subtype_val).continuousOn
      fun _ hz => hz
  have hL₂ : ContinuousOn (fun z => chartMatrix x₀ z.1.2) S :=
    (continuousOn_chartMatrix x₀).comp (continuous_snd.comp continuous_subtype_val).continuousOn
      fun z hz => show proj z.1.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet from
        z.2 ▸ hz
  have hu : (chartMatrix x₀ z₀.1.1).det ≠ 0 :=
    (isUnit_det_chartMatrix (x₀ := x₀) z₀.1.1 hz₀).ne_zero
  have hi : ContinuousAt Ring.inverse (chartMatrix x₀ z₀.1.1).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hu
  have h₁ : ContinuousAt (fun z => (chartMatrix x₀ z.1.1)⁻¹) z₀ :=
    (continuousAt_matrix_inv (chartMatrix x₀ z₀.1.1) hi).tendsto.comp
      (hL₁.continuousAt (hSo.mem_nhds hz₀))
  refine (h₁.mul (hL₂.continuousAt (hSo.mem_nhds hz₀))).congr ?_
  filter_upwards [hSo.mem_nhds hz₀] with z hz
  have h := chartMatrix_frameOfMatrix (x₀ := x₀) z.1.1 hz (coordinates z)
  rw [frameOfMatrix_coordinates z] at h
  show (chartMatrix x₀ z.1.1)⁻¹ * chartMatrix x₀ z.1.2 = (coordinates z).1
  rw [h, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_det_chartMatrix (x₀ := x₀) z.1.1 hz), Matrix.one_mul]

end Manifold.OrientedFrameBundle

end
