import Canon.Models.InvarianceOfDomain.Header
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

open Set

namespace InvarianceOfDomain

/-- Invariance of domain on the real line (Hatcher 2B.3 for `n = 1`): a map `ℝ → ℝ` that is
continuous and injective on an open set `U` maps `U` to an open set. Near `x ∈ U` it is strictly
monotone or antitone on `[x - ε, x + ε] ⊆ U`, and the open interval between the images of the ends
contains `f x` and lies in `f '' [x - ε, x + ε]`. -/
theorem isOpen_image_real {U : Set ℝ} {f : ℝ → ℝ} (hU : IsOpen U) (hc : ContinuousOn f U)
    (hi : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  rw [Real.closedBall_eq_Icc] at hεU
  have hax : x - ε < x := by linarith
  have hxb : x < x + ε := by linarith
  have hab : x - ε ≤ x + ε := by linarith
  have ha : x - ε ∈ Icc (x - ε) (x + ε) := ⟨le_rfl, hab⟩
  have hb : x + ε ∈ Icc (x - ε) (x + ε) := ⟨hab, le_rfl⟩
  have hxI : x ∈ Icc (x - ε) (x + ε) := ⟨hax.le, hxb.le⟩
  have hcI := hc.mono hεU
  rcases hcI.strictMonoOn_of_injOn_Icc' hab (hi.mono hεU) with hm | hm
  · refine Filter.mem_of_superset (Ioo_mem_nhds (hm ha hxI hax) (hm hxI hb hxb)) ?_
    exact Ioo_subset_Icc_self.trans ((intermediate_value_Icc hab hcI).trans (image_mono hεU))
  · refine Filter.mem_of_superset (Ioo_mem_nhds (hm hxI hb hxb) (hm ha hxI hax)) ?_
    exact Ioo_subset_Icc_self.trans ((intermediate_value_Icc' hab hcI).trans (image_mono hεU))

/-- Invariance of domain in dimension `0`: a real normed space of dimension `0` is a point, so
every image in it is open. -/
theorem invarianceOfDomainIn_zero : InvarianceOfDomainIn 0 := by
  intro E F _ _ _ _ _ _ _ hF U f _ _ _
  rcases (f '' U).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · exact h ▸ isOpen_empty
  · have h0 := finrank_zero_iff_forall_zero.1 hF
    have hS : f '' U = univ := eq_univ_of_forall fun z => (h0 z).trans (h0 y).symm ▸ hy
    rw [hS]
    exact isOpen_univ

/-- Invariance of domain in dimension `1` (Hatcher 2B.3 for `n = 1`): transport to the real line
by linear homeomorphisms `E ≃L[ℝ] ℝ` and `F ≃L[ℝ] ℝ`, then apply `isOpen_image_real`. -/
theorem invarianceOfDomainIn_one : InvarianceOfDomainIn 1 := by
  intro E F _ _ _ _ _ _ hE hF U f hU hc hi
  let eE : E ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (hE.trans (Module.finrank_self ℝ).symm)
  let eF : F ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (hF.trans (Module.finrank_self ℝ).symm)
  have hmaps : MapsTo eE.symm (eE '' U) U := by
    rintro _ ⟨y, hy, rfl⟩
    rwa [eE.symm_apply_apply]
  have hV : IsOpen (eE '' U) := eE.toHomeomorph.isOpenMap U hU
  have hg : IsOpen ((eF ∘ f ∘ eE.symm) '' (eE '' U)) :=
    isOpen_image_real hV
      (eF.continuous.comp_continuousOn (hc.comp eE.symm.continuous.continuousOn hmaps))
      (eF.injective.comp_injOn (hi.comp eE.symm.injective.injOn hmaps))
  have hfU : f '' U = eF.symm '' ((eF ∘ f ∘ eE.symm) '' (eE '' U)) := by
    rw [image_comp, image_comp, eE.symm_image_image, eF.symm_image_image]
  rw [hfU]
  exact eF.symm.toHomeomorph.isOpenMap _ hg

/-- Invariance of domain in dimensions `0` and `1` (Hatcher 2B.3 for `n ≤ 1`). -/
theorem invarianceOfDomainLow : InvarianceOfDomainLow :=
  ⟨invarianceOfDomainIn_zero, invarianceOfDomainIn_one⟩

end InvarianceOfDomain
