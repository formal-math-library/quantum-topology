import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt

/-!
# Orientation along charts of the interior

A map of a manifold with boundary that preserves orientation in the topological sense preserves
it at each point after composition with a smooth chart of the interior that preserves it.

## Main results

* `Canon.IsTopologicallyOrientationPreserving.at_comp`: the composite at a point.
-/

noncomputable section

open Filter Set Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) 1 X] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) 1 N]
  {o₀ : ManifoldOrientation (𝓡 n) X} {o : ManifoldOrientation J M}
  {o' : ManifoldOrientation (𝓡 n) N}

/-- An injective orientation-preserving map composed with an orientation-preserving differentiable
map into the interior preserves orientation at each point. -/
theorem IsTopologicallyOrientationPreserving.at_comp {f : M → N} {ι : X → M}
    (hf : IsTopologicallyOrientationPreserving o o' f) (hi : Injective f)
    (hιd : MDifferentiable (𝓡 n) J ι) (hι : IsOrientationPreserving o₀ o ι) {x : X}
    (hx : J.IsInteriorPoint (ι x)) :
    IsTopologicallyOrientationPreservingAt o₀ o' (f ∘ ι) x := by
  obtain ⟨A, hA, hAd⟩ := hf.2 (ι x) hx
  let B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective (differential (𝓡 n) J ι x).toLinearMap
      (hι x).bijective).toContinuousLinearEquiv
  have hB : PreservesOrientation B.toLinearEquiv.toLinearMap (o₀.orient x) (o.orient (ι x)) :=
    hι x
  refine ⟨B.trans A, hB.comp hA, ?_⟩
  set c := extChartAt (𝓡 n) x
  set e := extChartAt J (ι x)
  set d := extChartAt (𝓡 n) ((f ∘ ι) x)
  set p := c x
  set G := fun w => A.symm (d (f (e.symm w)))
  set F := fun v => B.symm (e (ι (c.symm v)))
  have hF : HasFDerivAt F ((B.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
      (differential (𝓡 n) J ι x)) p := by
    have h := (hιd x).hasMFDerivAt.2
    rw [show range (𝓡 n) = univ from range_id] at h
    have h' : HasFDerivAt (writtenInExtChartAt (𝓡 n) J x ι) (differential (𝓡 n) J ι x) p :=
      hasFDerivWithinAt_univ.1 h
    exact B.symm.hasFDerivAt.comp _ h'
  have hs : ∀ᶠ v in 𝓝 p, ι (c.symm v) ∈ e.source :=
    ((hιd.continuous.continuousAt).comp (continuousAt_extChartAt_symm x)).preimage_mem_nhds
      ((isOpen_extChartAt_source (ι x)).mem_nhds (by
        rw [comp_apply, extChartAt_to_inv]; exact mem_extChartAt_source _))
  have hFc : ∀ᶠ v in 𝓝 p, ContinuousAt F v := by
    filter_upwards [(isOpen_extChartAt_target x).eventually_mem (mem_extChartAt_target x), hs]
      with v hv hv'
    exact B.symm.continuous.continuousAt.comp (ContinuousAt.comp (g := e) (f := ι ∘ c.symm)
      (continuousAt_extChartAt' hv')
      (hιd.continuous.continuousAt.comp (continuousAt_extChartAt_symm'' hv)))
  have hFd : IsOrientationPreservingAt F p := by
    refine (isOrientationPreservingAt_iff_det_pos (L := ContinuousLinearEquiv.refl ℝ _) ?_ hFc).2
      (by simp [ContinuousLinearMap.det])
    have he : ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
        (B.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
          (differential (𝓡 n) J ι x) :=
      ContinuousLinearMap.ext fun v => (B.symm_apply_apply v).symm
    exact he ▸ hF
  set q := e (ι x)
  have hnear : ∀ᶠ w in 𝓝 q, w ∈ interior e.target ∧ f (e.symm w) ∈ d.source := by
    have hq : q ∈ interior e.target := J.isInteriorPoint_iff.1 hx
    refine (isOpen_interior.eventually_mem hq).and ?_
    refine (hf.1.continuousAt.comp (continuousAt_extChartAt_symm (ι x))).preimage_mem_nhds
      ((isOpen_extChartAt_source _).mem_nhds ?_)
    simp
  have hGc : ∀ᶠ w in 𝓝 q, ContinuousAt G w := by
    filter_upwards [hnear] with w hw
    refine A.symm.continuous.continuousAt.comp (ContinuousAt.comp (g := d) (f := f ∘ e.symm)
      (continuousAt_extChartAt' hw.2) (hf.1.continuousAt.comp ?_))
    exact (continuousOn_extChartAt_symm (ι x)).continuousAt (mem_interior_iff_mem_nhds.1 hw.1)
  have hGne : ∀ᶠ w in 𝓝[≠] q, G w ≠ G q := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnear, self_mem_nhdsWithin] with w hw hne h
    refine hne (e.symm.injOn (interior_subset hw.1) (mem_extChartAt_target (ι x))
      (hi (d.injOn hw.2 ?_ (A.symm.injective h))))
    rw [extChartAt_to_inv]
    exact mem_extChartAt_source _
  have hp : B (F p) = q := by simp [F, p, c, q, e]
  have h := IsOrientationPreservingAt.comp_corrected B hp hFd hF.continuousAt hAd hGc hGne
  rw [isOrientationPreservingAt_iff] at h ⊢
  refine h.congr ?_
  filter_upwards [hs] with v hv
  simp [F, e.left_inv hv, d]

end Canon

end
