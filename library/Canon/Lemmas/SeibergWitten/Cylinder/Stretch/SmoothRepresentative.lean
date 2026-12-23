import Canon.Lemmas.SeibergWitten.Generic.Regularity

/-!
# Monopoles with co-closed one-form are smooth

* `SeibergWitten.exists_contMDiff_solution_of_isMonopole`: a monopole with co-closed one-form is a
  smooth solution at every point, almost everywhere.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold MeasureTheory Filter Module

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

/-- **A monopole with co-closed one-form is a smooth solution at every point**, almost
everywhere. -/
theorem exists_contMDiff_solution_of_isMonopole (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) {c : Configuration he}
    (hc : IsMonopole he u η c)
    (hdiv : ∀ᵐ x ∂frameVolume e,
      ∑ i, (((c.1 x).2 i).2 i + frameDivergence he i x * (c.1 x).1.2 i) = 0) :
    ∃ w : M → ℍ[ℝ] × (Fin 3 → ℝ), ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w ∧
      (∀ᵐ x ∂frameVolume e, c.1 x = (w x, fun i => frameDeriv e i w x)) ∧
      ∀ x, seibergWittenAt he u η x (w x, fun i => frameDeriv e i w x) = 0 := by
  obtain ⟨w, hw, hcw⟩ := exists_contMDiff_ae_eq_of_isMonopole he hu hE hη hc hdiv
  have := isOpenPosMeasure_frameVolume he
  have hd : ∀ i, Continuous (frameDeriv e i w) := fun i =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hw).continuous
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hs := fun i => (contMDiff_spinCoeff (he := he) i).continuous
  have hb := fun i => (contMDiff_baseConnection hdir i).continuous
  have hN : Continuous fun y => imQ (direction he u y) := continuous_imQ.comp hdir.continuous
  have hsf : ∀ i j m, Continuous (structureFunction he i j m) := fun i j m =>
    (contMDiff_structureFunction he i j m).continuous
  have hn0 := hdir.continuous
  have hdn : ∀ i, Continuous (frameDeriv e i (direction he u)) := fun i =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hdir).continuous
  have hηc : ∀ i j, Continuous fun x => η x ![e i x, e j x] := fun i j => (hη i j).continuous
  have hwc := hw.continuous
  have hcont : Continuous fun x => seibergWittenAt he u η x (w x, fun i => frameDeriv e i w x) := by
    simp only [seibergWittenAt, dirac_eq_sum, clifford, spinorDeriv_eq_covariantJet, covariantJet,
      im_quadratic_eq_cliffordCLM, curvature, dotProduct, cross_apply, Fin.sum_univ_three]
    fun_prop
  have h0 : (fun x => seibergWittenAt he u η x (w x, fun i => frameDeriv e i w x)) =
      fun _ => 0 := by
    refine (hcont.ae_eq_iff_eq (frameVolume e) continuous_const).1 ?_
    filter_upwards [hc, hcw] with x h1 h2
    rw [← h2]
    exact h1
  exact ⟨w, hw, hcw, congrFun h0⟩

end SeibergWitten
