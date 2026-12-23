/-
The sign of a topological chart which is an oriented parametrisation near a point.
-/
import Canon.Lemmas.Manifold.ChartSign
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Triangulation.PositiveOrdering

/-!
# The sign of a chart at a regular point

Let a topological chart of an oriented manifold agree near a point with an orientation-preserving
parametrisation after an affine change of coordinates.  Its sign there, for the standard
orientation of space, is the sign of the determinant of the linear part of the change.  As the
sign of a chart is constant on connected sets, this compares the orientations that a map glued
from two such parametrisations has on its two sides.

## Main results

* `ShortProofs.TuraevViroExtended.hasFDerivAt_of_preserves`
* `ShortProofs.TuraevViroExtended.chartRep_of_preserves`
-/

open Set Filter Module TopologicalSpace AlgebraicTopology
open scoped Manifold Topology

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- An orientation-preserving map from an open set of space has in the preferred chart at the
image of a point an invertible derivative there, which carries the standard orientation to the
given one. -/
theorem hasFDerivAt_of_preserves [NeZero n] {o : Manifold.Orientation I M}
    {U : Opens (EuclideanSpace ℝ (Fin n))} {F : U → M}
    (hF : ((Manifold.Orientation.euclidean n).restrictOpens U).Preserves o F) (t : U) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E,
      _root_.Orientation.reindex ℝ E (finCongr A.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
          (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n))
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
            (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation)) = o.toFun (F t) ∧
      ∀ f : EuclideanSpace ℝ (Fin n) → M, (∀ u : U, f u = F u) →
        HasFDerivAt (fun c => extChartAt I (F t) (f c))
          ((A.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E) :
            EuclideanSpace ℝ (Fin n) →L[ℝ] E) (t : EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨A, hA, hAo⟩ := hF t
  have hFd : MDifferentiableAt (𝓡 n) I F t := by
    by_contra hnd
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
    exact hv (A.injective ((hA v).trans ((DFunLike.congr_fun
      (mfderiv_zero_of_not_mdifferentiableAt hnd) v).trans (map_zero A).symm)))
  let A' : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E := A
  refine ⟨A', hAo, fun f hf => ?_⟩
  have hL' : ((A'.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] E) = mfderiv (𝓡 n) I F t :=
    ContinuousLinearMap.ext hA
  have hx : extChartAt (𝓡 n) t t = (t : EuclideanSpace ℝ (Fin n)) := rfl
  have h : HasFDerivAt (writtenInExtChartAt (𝓡 n) I t F)
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] E from mfderiv (𝓡 n) I F t)
      (t : EuclideanSpace ℝ (Fin n)) :=
    hx ▸ hFd.hasMFDerivAt.2.hasFDerivAt (by rw [ModelWithCorners.range_eq_univ]; exact univ_mem)
  rw [hL']
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [U.isOpen.mem_nhds t.2,
    Manifold.extChartAt_opens_symm_eventuallyEq (I := 𝓡 n) U t] with c hc hsym
  have hsymm : ((extChartAt (𝓡 n) t).symm c : EuclideanSpace ℝ (Fin n)) = c := by
    rw [hsym]
    rfl
  simp only [writtenInExtChartAt, Function.comp_apply]
  exact congrArg (extChartAt I (F t)) ((congrArg f hsymm.symm).trans (hf _))

omit [FiniteDimensional ℝ E] in
/-- **The sign of a chart which is, near a point, an oriented parametrisation after an affine
change of coordinates** is the sign of the determinant of the linear part. -/
theorem chartRep_of_preserves [NeZero n] (hn : finrank ℝ E = n) {o : Manifold.Orientation I M}
    {D : Set (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → M}
    (hg : ContinuousOn g D) {q : EuclideanSpace ℝ (Fin n)} (hD : D ∈ 𝓝 q) (hinj : InjOn g D)
    (hint : I.IsInteriorPoint (g q)) {U : Opens (EuclideanSpace ℝ (Fin n))} {F : U → M}
    (hF : ((Manifold.Orientation.euclidean n).restrictOpens U).Preserves o F)
    (σ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (ht : σ q + v ∈ U)
    (hgF : ∀ᶠ u in 𝓝 q, ∀ hu : σ u + v ∈ U, g u = F ⟨σ u + v, hu⟩) :
    Manifold.ChartRep o hg q (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation
      (if 0 < LinearMap.det (σ.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) then 1
        else -1) := by
  classical
  set t : U := ⟨σ q + v, ht⟩
  obtain ⟨A, hAo, hAd⟩ := hasFDerivAt_of_preserves hF t
  have hgt : g q = F t := hgF.self_of_nhds ht
  -- the parametrisation, extended to space
  let f : EuclideanSpace ℝ (Fin n) → M := fun c => if hc : c ∈ U then F ⟨c, hc⟩ else F t
  have hL : HasFDerivAt (fun u => extChartAt I (g q) (g u))
      ((σ.trans A.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] E) q := by
    have h := HasFDerivAt.comp q (hAd f fun u => dif_pos u.2) (σ.hasFDerivAt.add_const v)
    refine h.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun u => σ u + v) q := (σ.continuous.add continuous_const).continuousAt
    filter_upwards [hgF, hc.preimage_mem_nhds (U.isOpen.mem_nhds ht)] with u hu hmem
    rw [hu hmem, hgt]
    have hm : σ u + v ∈ U := hmem
    have hf : f (σ u + v) = F ⟨σ u + v, hm⟩ := dif_pos hm
    exact congrArg (extChartAt I (F t)) hf.symm
  -- a small simplex around the point
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hD
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : stdSimplex ℝ (Fin (n + 1)), ∀ i, 0 < t₀ i :=
    ⟨⟨fun _ => (n + 1 : ℝ)⁻¹, fun _ => by positivity,
      by simp [mul_inv_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)]⟩, fun _ => by
      show (0 : ℝ) < (n + 1 : ℝ)⁻¹
      positivity⟩
  set e : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  obtain ⟨w, hwω, hsub⟩ := exists_basis_simplexAround_subset_ball (by simp)
    (NeZero.ne n) q e.orientation hr t₀
  refine ⟨_, fun τ => hball (hsub τ), t₀, w, ht₀,
    sum_smul_simplexAround q w (stdSimplex.sum_eq_one t₀),
    fun i => (simplexAround_succ_sub q w t₀ i).symm, hwω, ?_⟩
  let b : Basis (Fin (finrank ℝ E)) ℝ E :=
    ((w.map σ.toLinearEquiv).map A).reindex (finCongr hn.symm)
  refine Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq hn hg hD rfl hint
    (fun c hc he => hinj hc (mem_of_mem_nhds hD) he) (σ.trans A.toContinuousLinearEquiv) hL _ _
    t₀ ht₀ (sum_smul_simplexAround q w (stdSimplex.sum_eq_one t₀)) b (fun i k hk => ?_) _ ?_
  · obtain rfl : k = (finCongr hn i).succ := Fin.ext (by simpa using hk)
    rw [simplexAround_succ_sub]
    have hb : b (i : Fin (finrank ℝ E)) = A (σ (w (finCongr hn i))) := by
      simp only [b, Basis.reindex_apply, Basis.map_apply]
      rfl
    exact hb
  -- the orientation of the frame
  let X : Basis (Fin (finrank ℝ E)) ℝ E := (e.map A).reindex (finCongr hn.symm)
  have hoE : X.orientation = o.toFun (g q) := by
    rw [hgt]
    refine Eq.trans ?_ hAo
    rw [← Basis.orientation_reindex, ← Basis.orientation_map, ← Basis.orientation_reindex]
    congr 1
    exact Basis.eq_of_apply_eq fun i => by simp [X, e]
  have hdet : X.det b =
      LinearMap.det (σ.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) * e.det w := by
    rw [← Basis.det_comp]
    simp only [X, b, Basis.det_reindex, Basis.det_map, Function.comp_def, Basis.reindex_apply,
      Basis.map_apply, Equiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  have hw : 0 < e.det w := (e.orientation_eq_iff_det_pos w).1 hwω.symm
  split_ifs with hpos
  · refine Or.inl ⟨Eq.trans ?_ hoE, rfl⟩
    exact ((X.orientation_eq_iff_det_pos b).2 (hdet.symm ▸ mul_pos hpos hw)).symm
  · refine Or.inr ⟨Eq.trans ?_ (congrArg Neg.neg hoE), rfl⟩
    rcases b.orientation_eq_or_eq_neg X.orientation with h | h
    · have := (X.orientation_eq_iff_det_pos b).1 h
      rw [hdet] at this
      exact absurd this (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hpos) hw.le))
    · rw [h]
      exact (neg_neg b.orientation).symm

end ShortProofs.TuraevViroExtended

end
