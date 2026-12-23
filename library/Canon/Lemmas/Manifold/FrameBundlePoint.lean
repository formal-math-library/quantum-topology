/-
Points of an oriented manifold that carry a positively oriented frame.
-/
import Canon.Manifold.FrameBundle

/-!
# Positively oriented frames at a point

On an oriented manifold of positive finite dimension every point carries a positively oriented
frame: a basis of the tangent space, with one vector replaced by its opposite if needed.  In
dimension zero a point carries the empty frame exactly when it is positively oriented.

## Main results

* `Manifold.OrientedFrameBundle.totalSpaceMk_vec`: each entry of a frame is the pair of the base
  point of the frame and the corresponding vector.
* `Manifold.OrientedFrameBundle.exists_proj_eq`: in positive dimension the projection of the
  oriented frame bundle is surjective.
* `Manifold.OrientedFrameBundle.exists_bases_of_proj_eq`: the vectors of two frames at the same
  point are two bases of one tangent space with the same orientation.
* `Manifold.OrientedFrameBundle.isOrientedFrame_sum_smul`: a matrix of positive determinant
  carries a positively oriented basis to a positively oriented frame.
-/

open scoped Manifold
open Module

namespace Manifold

namespace OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Each entry of a frame is the pair of the base point of the frame and the corresponding
vector of the frame. -/
theorem totalSpaceMk_vec {o : Orientation I M} (p : OrientedFrameBundle o)
    (i : Fin (finrank ℝ E)) : (⟨p.1.1, vec p i⟩ : TangentBundle I M) = p.1.2 i := by
  obtain ⟨b, -, hv⟩ := p.2
  change (⟨p.1.1, (p.1.2 i).2⟩ : TangentBundle I M) = p.1.2 i
  rw [hv i]

/-- On an oriented manifold of positive finite dimension every point carries a positively
oriented frame. -/
theorem exists_proj_eq (o : Orientation I M) (hE : 0 < finrank ℝ E) (x : M) :
    ∃ p : OrientedFrameBundle o, p.1.1 = x := by
  have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, hE⟩⟩
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos hE
  let b₀ : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := Module.finBasis ℝ E
  exact ⟨⟨(x, fun i => ⟨x, b₀.adjustToOrientation (o.toFun x) i⟩),
    b₀.adjustToOrientation (o.toFun x), Basis.orientation_adjustToOrientation _ _,
    fun _ => rfl⟩, rfl⟩

/-- The vectors of two frames `p`, `q` at the same point form two bases of the tangent space at
the base point of `p` with the same orientation. -/
theorem exists_bases_of_proj_eq {o : Orientation I M} (p q : OrientedFrameBundle o)
    (h : proj p = proj q) :
    ∃ b c : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I p.1.1),
      b.orientation = c.orientation ∧ (∀ i, b i = vec p i) ∧ ∀ i, (c i : E) = vec q i := by
  obtain ⟨b, hb, hv⟩ := p.2
  obtain ⟨⟨⟨y, w⟩, c, hc, hw⟩, rfl⟩ : ∃ q' : OrientedFrameBundle o, q' = q := ⟨q, rfl⟩
  have hy : y = p.1.1 := h.symm
  subst hy
  refine ⟨b, c, hb.trans hc.symm, fun i => ?_, fun i =>
    congrArg (fun t : TangentBundle I M => (t.2 : E)) (hw i).symm⟩
  change b i = (p.1.2 i).2
  rw [hv i]

/-- A basis with the orientation that `o` gives at `x`, transformed by a matrix `A` of positive
determinant into the vectors `∑ j, A j i • b j`, is a positively oriented frame at `x`. -/
theorem isOrientedFrame_sum_smul {o : Orientation I M} {x : M}
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (hb : b.orientation = o.toFun x)
    {A : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ} (hA : 0 < A.det) :
    IsOrientedFrame o (x, fun i => ⟨x, ∑ j, A j i • b j⟩) := by
  have hdet : b.det (fun i => ∑ j, A j i • b j) = A.det := by
    rw [Basis.det_apply]
    congr 1
    ext j i
    rw [Basis.toMatrix_apply, map_sum, Finset.sum_apply']
    simp [Finsupp.single_apply]
  have hunit : IsUnit (b.det fun i => ∑ j, A j i • b j) := by
    rw [hdet]
    exact isUnit_iff_ne_zero.2 hA.ne'
  obtain ⟨hli, hsp⟩ := (b.is_basis_iff_det).2 hunit
  let c : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := Basis.mk hli hsp.ge
  have hc : ∀ i, c i = ∑ j, A j i • b j := fun i => by
    rw [Basis.coe_mk]
  refine ⟨c, ?_, fun i => by rw [hc i]⟩
  rw [← hb]
  refine ((Basis.orientation_eq_iff_det_pos b c).2 ?_).symm
  have h1 : (⇑c : Fin (finrank ℝ E) → TangentSpace I x) = fun i => ∑ j, A j i • b j :=
    funext hc
  rw [h1, hdet]
  exact hA

end OrientedFrameBundle

end Manifold
