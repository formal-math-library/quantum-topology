/-
Two forms of the boundary orientation, outward vector first.
-/
import Canon.Lemmas.SharedLemmasB.OutwardVectors
import Canon.Manifold.OrientedBoundary
import Canon.Topology.ThreeManifold.NonSemisimple.DecoratedSurface

/-!
# Boundary orientations

An orientation of a manifold with boundary orients the boundary with the outward vector first.  The
library says so for orientations of any model, and a second time for manifolds modelled on
`ℝⁿ × [0, ∞)` with orientations given by frames.  For an embedding onto the boundary the two are the
same condition.  That the standard orientation of the sphere is the one of the boundary of the ball
in the first sense is `Manifold.ClosedBall.isBoundary_sphereInclusion`.

## Main results

* `SharedLemmasB.OutwardVectors.isOutwardPointing_iff`: outward vectors in the two senses.
* `SharedLemmasB.OutwardVectors.isBoundary_iff_isBoundaryOrientationOutwardFirst`: the agreement.
-/

open Set Filter Topology Module
open scoped Manifold

noncomputable section

namespace SharedLemmasB.OutwardVectors

/-- The two conditions on the opposite ray are the same. -/
theorem isOutwardPointing_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {x : M} (w : TangentSpace I x) :
    Manifold.IsOutwardPointing I x w ↔
      x ∈ I.boundary M ∧ SmoothEulerStructure.IsOutward I x w := by
  refine and_congr_right fun _ => Iff.trans ?_ (nhdsGT_basis (0 : ℝ)).eventually_iff.symm
  exact exists_congr fun ε => and_congr_right fun _ =>
    ⟨fun h t ht => h t ht.1 ht.2, fun h t h0 ht => h ⟨h0, ht⟩⟩

section

variable {n : ℕ} {W Y : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 n).prod (𝓡∂ 1)) 1 W] [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) 1 Y]

/-- The dimension of the model of bordisms. -/
theorem finrank_model (n : ℕ) :
    finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) = n + 1 := by
  rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

omit [IsManifold ((𝓡 n).prod (𝓡∂ 1)) 1 W] in
/-- At a boundary point outward vectors have negative last coordinate. -/
theorem isOutwardPointing_iff_neg {x : W} (hx : x ∈ ((𝓡 n).prod (𝓡∂ 1)).boundary W)
    (w : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) x) :
    Manifold.IsOutwardPointing ((𝓡 n).prod (𝓡∂ 1)) x w ↔ WithLp.ofLp (Prod.snd w) 0 < 0 :=
  (isOutwardPointing_iff w).trans
    ((and_iff_right hx).trans (isOutward_iff_neg (range_prod_halfLine n) hx w).1)

/-- Renumbering a basis renumbers the orientation that it defines. -/
theorem orientation_reindex_eq_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {k m : ℕ} (h : k = m)
    (b : Basis (Fin m) ℝ V) (o : Orientation ℝ V (Fin k)) :
    (b.reindex (finCongr h.symm)).orientation = o ↔
      b.orientation = Orientation.reindex ℝ V (finCongr h) o := by
  subst h
  simp [finCongr_refl, Orientation.reindex_refl]

/-- **The two forms agree.**  Let the frames of `W` and the boundary orientations of `Y` be counted
as the orientations `oW` and `oM` say.  For an embedding of `Y` onto the boundary of `W` the
manifold `Y` is the oriented boundary in one sense exactly when it is so in the other. -/
theorem isBoundary_iff_isBoundaryOrientationOutwardFirst (oM : Manifold.Orientation (𝓡 n) Y)
    (oW : Manifold.Orientation ((𝓡 n).prod (𝓡∂ 1)) W)
    (o : TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) W (n + 1))
    (ho : ∀ x, o.toFun x = Orientation.reindex ℝ _ (finCongr (finrank_model n)) (oW.toFun x))
    {j : Y → W} (hj : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) 1 j) (he : IsEmbedding j)
    (hr : range j = ((𝓡 n).prod (𝓡∂ 1)).boundary W)
    (hi : ∀ y, Function.Injective (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) j y)) :
    oM.IsBoundary j oW ↔ o.IsBoundaryOrientationOutwardFirst j fun y =>
      Orientation.reindex ℝ _ (finCongr finrank_euclideanSpace_fin) (oM.toFun y) := by
  have hy : ∀ y, j y ∈ ((𝓡 n).prod (𝓡∂ 1)).boundary W := fun y => hr.subset (mem_range_self y)
  constructor
  · rintro ⟨-, -, -, -, h, hb⟩
    refine ⟨fun y => ⟨hy y, (hj y).mdifferentiableAt one_ne_zero, hi y⟩, fun y c e hce hc0 => ?_⟩
    have := hb y (e.reindex (finCongr finrank_euclideanSpace_fin.symm))
      (c.reindex (finCongr (finrank_model n).symm)) ?_ fun i => ?_
    · rw [ho, ← orientation_reindex_eq_iff (finrank_model n), ← this,
        orientation_reindex_eq_iff finrank_euclideanSpace_fin]
    · rw [Basis.reindex_apply]
      exact (isOutwardPointing_iff_neg (hy y) _).2 hc0
    · rw [Basis.reindex_apply, Basis.reindex_apply]
      exact hce (finCongr finrank_euclideanSpace_fin i)
  · rintro ⟨-, hb⟩
    refine ⟨hj, he, hr, hi, by rw [finrank_model, finrank_euclideanSpace_fin],
      fun y e c hc0 hce => ?_⟩
    have := hb y (c.reindex (finCongr (finrank_model n)))
      (e.reindex (finCongr finrank_euclideanSpace_fin)) (fun i => ?_) ?_
    · rw [ho, ← orientation_reindex_eq_iff (finrank_model n),
        ← orientation_reindex_eq_iff finrank_euclideanSpace_fin] at this
      convert this.symm using 3 <;> exact Basis.eq_of_apply_eq fun i => by simp
    · rw [Basis.reindex_apply, Basis.reindex_apply]
      exact hce (finCongr finrank_euclideanSpace_fin.symm i)
    · rw [Basis.reindex_apply]
      exact (isOutwardPointing_iff_neg (hy y) _).1 hc0

end

end SharedLemmasB.OutwardVectors
