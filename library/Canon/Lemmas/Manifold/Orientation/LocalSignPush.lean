/-
The local sign of a map followed by an orientation-preserving map.
-/
import Canon.Manifold.OrientedHomeomorphic
import Canon.Lemmas.Manifold.Orientation.HomeomorphChart
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.Orientation.LocalSign
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Pushing local signs forward

A map into an oriented manifold keeps its local sign when it is followed by a homeomorphism which
preserves orientation, or by a map whose differential preserves orientation.  No smoothness of the
homeomorphism is asked, and the manifolds may have boundary.

## Main results

* `Manifold.Orientation.HasLocalSign.comp_homeomorphPreserves`.
* `Manifold.Orientation.HasLocalSign.comp_differentiable`.
-/

open scoped Manifold Topology
open Module Filter Set

noncomputable section

namespace Manifold.Orientation

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' 1 M'] {o : Orientation I M} {o' : Orientation I' M'}
  {f : EuclideanSpace ℝ (Fin n) → M} {y : EuclideanSpace ℝ (Fin n)} {s : ℤ}

/-- Orientations are carried along a composite. -/
private theorem map_trans_eq' {w u v : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))}
    {A B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : _root_.Orientation.map _ A w = u) (hB : _root_.Orientation.map _ B u = v) :
    _root_.Orientation.map _ (A.trans B) w = v := by
  rw [Orientation.map_trans_apply, hA, hB]

/-- A linear automorphism carries reversed orientations to reversed orientations. -/
private theorem map_neg_eq {u v : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))}
    {B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hB : _root_.Orientation.map _ B u = v) : _root_.Orientation.map _ B (-u) = -v := by
  rw [_root_.Orientation.map_neg, hB]

/-- A map followed by one which, in the charts, has local degree one relative to a linear map
carrying the one orientation to the other keeps its local sign. -/
theorem HasLocalSign.comp_of_chart {φ : M → M'} (hf : ContinuousAt f y)
    (B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hB : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) B
      (o.toFun (f y)) = o'.toFun (φ (f y)))
    (hφ : IsOrientationPreservingAt (fun w => B.symm (writtenInExtChartAt I I' (f y) φ w))
      (extChartAt I (f y) (f y)))
    (h : o.HasLocalSign f y s) : o'.HasLocalSign (φ ∘ f) y s := by
  obtain ⟨A, hA, hop⟩ := h
  refine ⟨A.trans B, ?_, ?_⟩
  · rcases hA with ⟨hs, e⟩ | ⟨hs, e⟩
    · exact Or.inl ⟨hs, map_trans_eq' e hB⟩
    · exact Or.inr ⟨hs, map_trans_eq' e (map_neg_eq hB)⟩
  · let Λ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      A.symm.toContinuousLinearEquiv
    refine (IsOrientationPreservingAt.comp (g := fun z => A.symm (extChartAt I (f y) (f z)))
      (hφ.conj Λ) hop).congr ?_
    filter_upwards [hf.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (f y))] with z hz
    simp only [Function.comp_apply, writtenInExtChartAt, Λ, LinearEquiv.coe_toContinuousLinearEquiv',
      LinearEquiv.coe_toContinuousLinearEquiv_symm', LinearEquiv.symm_symm, LinearEquiv.trans_symm,
      LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, (extChartAt I (f y)).left_inv hz]

/-- A map followed by a homeomorphism which preserves orientation keeps its local sign. -/
theorem HasLocalSign.comp_homeomorphPreserves {h : M ≃ₜ M'} (hf : ContinuousAt f y)
    (hx : I.IsInteriorPoint (f y)) (hh : o.HomeomorphPreserves o' h)
    (hs : o.HasLocalSign f y s) : o'.HasLocalSign (h ∘ f) y s := by
  obtain ⟨A, U, G, hAo, hU, hG, hv⟩ := homeomorphPreserves_iff_forall_exists_chart.1 hh (f y) hx
  let B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := A
  refine hs.comp_of_chart hf B
    ((Orientation.reindex_finCongr_self _ _).symm.trans hAo) ?_
  set p := extChartAt I (f y) (f y)
  set q := extChartAt I' (h (f y)) (h (f y)) with hq
  have hp : writtenInExtChartAt I I' (f y) h p = q := by simp [writtenInExtChartAt, p, q]
  let Bc : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap B.symm.toLinearMap
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine isOrientationPreservingAt_of_homotopy ?_ hε (fun t z => Bc (G (z, t) - q)) ?_ ?_ ?_ ?_
  · refine Bc.continuous.continuousAt.comp (f := writtenInExtChartAt I I' (f y) h) ?_
    refine ((hG.comp (continuousOn_id.prodMk continuousOn_const)
      fun v hv' => ⟨hv', left_mem_Icc.2 zero_le_one⟩).continuousAt hU).congr ?_
    filter_upwards [hU] with z hz using (hv z hz).1
  · refine Bc.continuous.comp_continuousOn (ContinuousOn.sub ?_ continuousOn_const)
    exact hG.comp (continuousOn_snd.prodMk continuousOn_fst) fun z hz => ⟨hball hz.2.1, hz.1⟩
  · intro z hz
    show Bc (G (z, 0) - q) =
      Bc (writtenInExtChartAt I I' (f y) h z) - Bc (writtenInExtChartAt I I' (f y) h p)
    rw [(hv z (hball hz.1)).1, hp, map_sub]
    rfl
  · intro z hz
    show Bc (G (z, 1) - q) = z - p
    rw [(hv z (hball hz.1)).2.1]
    exact B.symm_apply_apply _
  · intro t ht z hz h0
    refine hz.2 (((hv z (hball hz.1)).2.2 t ht).1 (sub_eq_zero.1 ?_))
    exact (B.symm.map_eq_zero_iff).1 h0

/-- A map followed by one with orientation-preserving differential keeps its local sign. -/
theorem HasLocalSign.comp_differentiable {φ : M → M'} (hf : ContinuousAt f y)
    (hx : I.IsInteriorPoint (f y)) (hd : MDifferentiableAt I I' φ (f y))
    (hc : ∀ᶠ w in 𝓝 (extChartAt I (f y) (f y)),
      ContinuousAt (writtenInExtChartAt I I' (f y) φ) w)
    (hφ : o.PreservesAt o' φ (f y)) (hs : o.HasLocalSign f y s) :
    o'.HasLocalSign (φ ∘ f) y s := by
  obtain ⟨A, hA, hAo⟩ := hφ
  let B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := A
  refine hs.comp_of_chart hf B ((Orientation.reindex_finCongr_self _ _).symm.trans hAo) ?_
  let B' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap B.symm.toLinearMap
  refine isOrientationPreservingAt_of_hasFDerivAt_id (g := B' ∘ writtenInExtChartAt I I' (f y) φ)
    ((B'.hasFDerivAt.comp _ (hd.hasMFDerivAt.2.hasFDerivAt
      (range_mem_nhds_isInteriorPoint hx))).congr_fderiv (ContinuousLinearMap.ext fun v => ?_))
    (hc.mono fun w hw => B'.continuous.continuousAt.comp hw)
  show B.symm (mfderiv I I' φ (f y) v) = v
  rw [← hA v]
  exact B.symm_apply_apply v

end Manifold.Orientation

end
