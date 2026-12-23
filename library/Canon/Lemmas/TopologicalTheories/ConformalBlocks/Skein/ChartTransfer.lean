/-
Orientation of composites with a map which is known in one chart.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.Lemmas.Topology.LocalDegreeTransport

/-!
# Composites with a map known in one chart

A map between surfaces which, read in a chart which preserves orientation, preserves orientation,
carries every map of the plane which preserves orientation there to one which does.

## Main results

* `FarTopology.ConformalBlocks.Skein.preservesOrientationAt_comp_of_chart`.
-/

open Set Filter Module Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']

omit [FiniteDimensional ℝ E] in
/-- Two linear charts of one orientation differ by a positive determinant. -/
theorem det_pos_of_reindex_map_eq {A B : ℂ ≃ₗ[ℝ] E}
    (h : _root_.Orientation.reindex ℝ E
        ((finCongr Complex.finrank_real_complex.symm).trans (finCongr A.finrank_eq))
        (_root_.Orientation.map (Fin 2) A Complex.orientation) =
      _root_.Orientation.reindex ℝ E
        ((finCongr Complex.finrank_real_complex.symm).trans (finCongr B.finrank_eq))
        (_root_.Orientation.map (Fin 2) B Complex.orientation)) :
    0 < LinearMap.det (A.trans B.symm : ℂ ≃ₗ[ℝ] ℂ).toLinearMap := by
  have h1 : _root_.Orientation.map (Fin 2) A Complex.orientation =
      _root_.Orientation.map (Fin 2) B Complex.orientation :=
    (_root_.Orientation.reindex ℝ E _).injective h
  refine (_root_.Orientation.map_eq_iff_det_pos Complex.orientation (A.trans B.symm)
    (by rw [Fintype.card_fin, Complex.finrank_real_complex])).1 ?_
  have h2 : _root_.Orientation.map (Fin 2) (A.trans B.symm) Complex.orientation =
      _root_.Orientation.map (Fin 2) B.symm
        (_root_.Orientation.map (Fin 2) A Complex.orientation) := by
    induction Complex.orientation using Module.Ray.ind with | h v hv => rfl
  rw [h2, h1, ← _root_.Orientation.map_symm]
  exact Equiv.symm_apply_apply _ _

/-- **A map known in one chart keeps orientation.** -/
theorem preservesOrientationAt_comp_of_chart {o : Manifold.Orientation I S}
    {o' : Manifold.Orientation I' S'} {f : S → S'} {χ φ : ℂ → S} {U : Set ℂ} {z w : ℂ}
    (hU : IsOpen U) (hw : w ∈ U) (hχc : ContinuousOn χ U) (hχi : InjOn χ U)
    (hχo : ∀ V ⊆ U, IsOpen V → IsOpen (χ '' V))
    (hχ : Surface.PreservesOrientationAt o χ w)
    (hf : Surface.PreservesOrientationAt o' (f ∘ χ) w)
    (hφc : ContinuousAt φ z) (hφz : φ z = χ w)
    (hφ : Surface.PreservesOrientationAt o φ z) :
    Surface.PreservesOrientationAt o' (f ∘ φ) z := by
  set ψ : ℂ → ℂ := invFunOn χ U ∘ φ with hψdef
  have hin : ∀ᶠ v in 𝓝 z, φ v ∈ χ '' U := hφc.preimage_mem_nhds
    ((hχo U Subset.rfl hU).mem_nhds (hφz ▸ mem_image_of_mem χ hw))
  have hev : ∀ᶠ v in 𝓝 z, χ (ψ v) = φ v := hin.mono fun v hv => invFunOn_eq hv
  have hψz : ψ z = w := by
    show invFunOn χ U (φ z) = w
    rw [hφz]
    exact hχi.leftInvOn_invFunOn hw
  have hψc : ContinuousAt ψ z := by
    refine ContinuousAt.comp ?_ hφc
    rw [hφz, ContinuousAt, hχi.leftInvOn_invFunOn hw]
    intro N hN
    obtain ⟨V, hVN, hV, hwV⟩ := mem_nhds_iff.1 hN
    refine mem_map.2 (mem_of_superset ((hχo _ inter_subset_right (hV.inter hU)).mem_nhds
      (mem_image_of_mem χ ⟨hwV, hw⟩)) ?_)
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_preimage, hχi.leftInvOn_invFunOn hv.2]
    exact hVN hv.1
  have hψ : IsOrientationPreservingAt ψ z := by
    have hχ' : ∃ A : ℂ ≃ₗ[ℝ] TangentSpace I (φ z),
        _root_.Orientation.reindex ℝ (TangentSpace I (φ z))
          ((finCongr Complex.finrank_real_complex.symm).trans (finCongr A.finrank_eq))
          (_root_.Orientation.map (Fin 2) A Complex.orientation) = o.toFun (φ z) ∧
        IsOrientationPreservingAt (fun v => A.symm (extChartAt I (φ z) (χ v))) w := by
      rw [hφz]
      exact hχ
    obtain ⟨A, hA, hd⟩ := hχ'
    obtain ⟨B, hB, hdφ⟩ := hφ
    let A₁ : ℂ ≃ₗ[ℝ] E := A
    let B₁ : ℂ ≃ₗ[ℝ] E := B
    let R : ℂ ≃L[ℝ] ℂ := (A₁.trans B₁.symm).toContinuousLinearEquiv
    have hR : 0 < LinearMap.det (R.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) :=
      det_pos_of_reindex_map_eq (hA.trans hB.symm)
    let g : ℂ → ℂ := fun v => A₁.symm (extChartAt I (φ z) (χ v))
    let V := U ∩ χ ⁻¹' (extChartAt I (φ z)).source
    have hV : IsOpen V := hχc.isOpen_inter_preimage hU (isOpen_extChartAt_source (φ z))
    have hgψ : IsOrientationPreservingAt (g ∘ ψ) z :=
      (isOrientationPreservingAt_linear_comp_iff R hR).1 (hdφ.congr (hev.mono fun v hv => by
        show B₁.symm (extChartAt I (φ z) (φ v)) = _
        simp [R, g, hv]))
    refine hgψ.of_comp_left (g := g) (by rw [hψz]; exact hd) hV
      (A₁.symm.toContinuousLinearEquiv.continuous.comp_continuousOn
        ((continuousOn_extChartAt (φ z)).comp (hχc.mono inter_subset_left) fun v hv => hv.2))
      (fun a ha b hb e => hχi ha.1 hb.1 ((extChartAt I (φ z)).injOn ha.2 hb.2
        (A₁.symm.injective e))) (by
        rw [hψz]
        exact ⟨hw, by rw [mem_preimage, ← hφz]; exact mem_extChartAt_source (φ z)⟩) hψc
  refine Surface.PreservesOrientationAt.congr
    (Surface.PreservesOrientationAt.comp_right (φ := f ∘ χ) (g := ψ) (by rw [hψz]; exact hf) hψ)
    (hev.mono fun v hv => congrArg f hv)

end FarTopology.ConformalBlocks.Skein

end
