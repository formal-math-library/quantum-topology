import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc

/-!
# Maps of the closed half plane into the disc

A map of the half plane into the disc which is given in the plane by a smooth map of the whole
plane is smooth, with the differential of that map read in the charts of the disc.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.SmoothDisc

variable {f : EuclideanHalfSpace 2 → SmoothDisc}
  {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

lemma extChartAt_comp_halfPlane (hP : Continuous P) (hf : ∀ w, (f w).val = P w.1)
    (w : EuclideanHalfSpace 2) :
    extChartAt (𝓡∂ 2) (f w) ∘ f ∘ (extChartAt (𝓡∂ 2) w).symm =ᶠ[𝓝[range (𝓡∂ 2)] w.1]
      chartFun (chartIndex (f w)) ∘ P := by
  have hm : P w.1 ∈ chartDomain (chartIndex (f w)) := hf w ▸ mem_chartDomain_chartIndex (f w)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (((isOpen_chartDomain _).preimage hP).mem_nhds hm),
    self_mem_nhdsWithin] with u hu hu'
  rw [range_modelWithCornersEuclideanHalfSpace] at hu'
  have h0 : 0 ≤ u 0 := hu'
  have e : ((extChartAt (𝓡∂ 2) w).symm u).1 = u := by
    simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps]
    exact plane_ext (by simp [modelWithCornersEuclideanHalfSpace, max_eq_left h0])
      (by simp [modelWithCornersEuclideanHalfSpace])
  have hv := hf ((extChartAt (𝓡∂ 2) w).symm u)
  rw [e] at hv
  exact (coe_extChartAt (hv.symm ▸ hu)).trans (congrArg _ hv)

lemma contMDiff_halfPlane (hP : ContDiff ℝ ∞ P) (hf : ∀ w, (f w).val = P w.1) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f := fun w => by
  refine contMDiffAt_iff.2 ⟨?_, ?_⟩
  · refine isEmbedding_val.continuous_iff.2 ?_ |>.continuousAt
    rw [show val ∘ f = fun w => P w.1 from funext hf]
    exact hP.continuous.comp continuous_subtype_val
  · have hx : extChartAt (𝓡∂ 2) w w = w.1 := by
      simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps]
      rfl
    have h := contDiffAt_chartFun (n := ∞) (mem_chartDomain_chartIndex (f w))
    rw [hf w] at h
    rw [hx]
    exact (h.comp _ hP.contDiffAt).contDiffWithinAt.congr_of_eventuallyEq
      (extChartAt_comp_halfPlane hP.continuous hf w)
      ((extChartAt_comp_halfPlane hP.continuous hf w).self_of_nhdsWithin ⟨w, rfl⟩)

lemma differential_halfPlane (hP : ContDiff ℝ ∞ P) (hf : ∀ w, (f w).val = P w.1)
    (w : EuclideanHalfSpace 2) (u : EuclideanSpace ℝ (Fin 2)) :
    differential (𝓡∂ 2) (𝓡∂ 2) f w u = chartJac (f w) (fderiv ℝ P w.1 u) := by
  have hx : extChartAt (𝓡∂ 2) w w = w.1 := by
    simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps]
    rfl
  have hd : DifferentiableAt ℝ (chartFun (chartIndex (f w))) (P w.1) := by
    have h := (hasUnitJacobian_chartFun (mem_chartDomain_chartIndex (f w))).1
    rwa [hf w] at h
  have hd' : DifferentiableAt ℝ P w.1 := hP.differentiable (by simp) _
  rw [differential, ((contMDiff_halfPlane hP hf w).mdifferentiableAt (by simp)).mfderiv, hx]
  show fderivWithin ℝ (extChartAt (𝓡∂ 2) (f w) ∘ f ∘ (extChartAt (𝓡∂ 2) w).symm) _ _ u = _
  rw [(extChartAt_comp_halfPlane hP.continuous hf w).fderivWithin_eq_of_mem ⟨w, rfl⟩,
    (hd.comp _ hd').fderivWithin ((𝓡∂ 2).uniqueDiffOn.uniqueDiffWithinAt ⟨w, rfl⟩),
    fderiv_comp _ hd hd', chartJac, hf w]
  rfl

end Canon.SmoothDisc

end
