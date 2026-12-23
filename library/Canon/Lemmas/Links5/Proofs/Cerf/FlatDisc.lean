/-
Thickening a disc in a three-manifold near its centre.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Unique
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# A disc near its centre

A disc immersed in a three-manifold lies near its centre in a coordinate plane of the manifold.

## Main results

* `Links5.Cerf.exists_thickening_near`.
-/

open Set Filter Function Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.Cerf

variable {L : Type*} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L]

/-- A disc immersed at its centre in a three-manifold is near the centre the middle section of an
embedded cylinder. -/
theorem exists_thickening_near {d : ℂ → L} {N : Set ℂ} (hN : IsOpen N) (h0 : 0 ∈ N)
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ d N) (himm : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d 0))
    {O : Set L} (hO : IsOpen O) (hdO : d 0 ∈ O) :
    ∃ (δ : ℝ) (G : ℂ × ℝ → L), 0 < δ ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ G {p | ‖p.1‖ < δ ∧ |p.2| < δ} ∧
      InjOn G {p | ‖p.1‖ < δ ∧ |p.2| < δ} ∧
      (∀ p ∈ {p : ℂ × ℝ | ‖p.1‖ < δ ∧ |p.2| < δ}, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) G p)) ∧
      MapsTo G {p | ‖p.1‖ < δ ∧ |p.2| < δ} O ∧ ∀ z : ℂ, ‖z‖ < δ → z ∈ N ∧ G (z, 0) = d z := by
  set κ := chartAt (EuclideanSpace ℝ (Fin 3)) (d 0)
  have hκ : κ.MDifferentiable (𝓡 3) (𝓡 3) := mdifferentiable_of_mem_atlas (chart_mem_atlas _ _)
  have hκ0 : d 0 ∈ κ.source := mem_chart_source _ _
  have hκs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ κ κ.source := contMDiffOn_chart
  have hκt : ContMDiffOn (𝓡 3) (𝓡 3) ∞ κ.symm κ.target := contMDiffOn_chart_symm
  -- the disc in the chart
  set U : Set ℂ := N ∩ d ⁻¹' κ.source
  have hU : IsOpen U := hd.continuousOn.isOpen_inter_preimage hN κ.open_source
  have hg : ContDiffOn ℝ ∞ (κ ∘ d) U := contMDiffOn_iff_contDiffOn.1
    (hκs.comp (hd.mono inter_subset_left) fun z hz => hz.2)
  have hgi : Injective (fderiv ℝ (κ ∘ d) 0) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp (0 : ℂ) (hκ.mdifferentiableAt hκ0)
      ((hd.contMDiffAt (hN.mem_nhds h0)).mdifferentiableAt (by simp))]
    exact (hκ.mfderiv_bijective hκ0).1.comp himm
  obtain ⟨q, hq, A, Θ, V, hV, h0V, hVU, hΘ, hΘs, hΘV⟩ :=
    exists_straightening (by simp) hU ⟨h0, hκ0⟩ hg hgi
  have hrank : Module.finrank ℝ q = 1 := by
    have := A.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨v, hv⟩ : ∃ v : q, v ≠ 0 := by
    have : Nontrivial q := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    exact exists_ne 0
  -- the cylinder in the straightened chart
  set P : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := (A : ℂ × q →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
    ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod ((ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight v))
  have hP : Injective P := A.injective.comp fun x y e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext e1 (smul_left_injective ℝ hv e2)
  have hP0 : ∀ z : ℂ, P (z, 0) = A (z, 0) := fun z => by simp [P]
  have hmid : ∀ z ∈ V, P (z, 0) ∈ Θ.target ∧ Θ.symm (P (z, 0)) = κ (d z) := fun z hz => by
    obtain ⟨h1, h2⟩ := hΘV z hz
    rw [hP0, ← h2]
    exact ⟨Θ.map_source h1, Θ.left_inv h1⟩
  have hΘc : ContinuousAt Θ.symm (P 0) :=
    (hΘs.continuousOn.continuousAt (Θ.open_target.mem_nhds (hmid 0 h0V).1))
  have e0 : Θ.symm (P 0) = κ (d 0) := (hmid 0 h0V).2
  have h1 : ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), P p ∈ Θ.target :=
    P.continuous.continuousAt (Θ.open_target.mem_nhds (hmid 0 h0V).1)
  have hc : Tendsto (fun p => Θ.symm (P p)) (𝓝 (0 : ℂ × ℝ)) (𝓝 (κ (d 0))) := by
    rw [← e0]
    exact hΘc.tendsto.comp P.continuous.continuousAt
  have h2 : ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), Θ.symm (P p) ∈ κ.target :=
    hc (κ.open_target.mem_nhds (κ.map_source hκ0))
  have h3 : ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), κ.symm (Θ.symm (P p)) ∈ O := by
    have := (κ.continuousAt_symm (κ.map_source hκ0)).tendsto.comp hc
    rw [κ.left_inv hκ0] at this
    exact this (hO.mem_nhds hdO)
  have h4 : ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), p.1 ∈ V := continuous_fst.continuousAt (hV.mem_nhds h0V)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and (h3.and h4)))
  have hB : ∀ p : ℂ × ℝ, ‖p.1‖ < δ ∧ |p.2| < δ → P p ∈ Θ.target ∧ Θ.symm (P p) ∈ κ.target ∧
      κ.symm (Θ.symm (P p)) ∈ O ∧ p.1 ∈ V := fun p hp => hball (by
    rw [dist_zero_right, Prod.norm_def]
    exact max_lt hp.1 hp.2)
  have hBo : IsOpen {p : ℂ × ℝ | ‖p.1‖ < δ ∧ |p.2| < δ} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have hΘP : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (fun p => Θ.symm (P p))
      {p | ‖p.1‖ < δ ∧ |p.2| < δ} :=
    contMDiffOn_iff_contDiffOn.2 (hΘs.comp P.contDiff.contDiffOn fun p hp => (hB p hp).1)
  refine ⟨δ, fun p => κ.symm (Θ.symm (P p)), hδ, hκt.comp hΘP fun p hp => (hB p hp).2.1,
    fun p hp p' hp' e => ?_, fun p hp => ?_, fun p hp => (hB p hp).2.2.1, fun z hz => ?_⟩
  · exact hP (Θ.symm.injOn (hB p hp).1 (hB p' hp').1
      (κ.symm.injOn (hB p hp).2.1 (hB p' hp').2.1 e))
  · have hκ' : MDifferentiableAt (𝓡 3) (𝓡 3) κ.symm (Θ.symm (P p)) :=
      hκ.mdifferentiableAt_symm (hB p hp).2.1
    have hd1 := (hΘP.contMDiffAt (hBo.mem_nhds hp)).mdifferentiableAt (by simp)
    rw [show (fun p => κ.symm (Θ.symm (P p))) = κ.symm ∘ fun p => Θ.symm (P p) from rfl,
      mfderiv_comp p hκ' hd1]
    refine (hκ.symm.mfderiv_bijective (hB p hp).2.1).1.comp ?_
    rw [mfderiv_eq_fderiv]
    have hΘd : DifferentiableAt ℝ Θ.symm (P p) :=
      (hΘs.contDiffAt (Θ.open_target.mem_nhds (hB p hp).1)).differentiableAt (by simp)
    have := fderiv_comp p hΘd P.differentiableAt
    rw [show (fun p => Θ.symm (P p)) = Θ.symm ∘ P from rfl, this, P.fderiv]
    refine Injective.comp (g := fderiv ℝ Θ.symm (P p)) (f := P) ?_ hP
    refine HandleCalculus.Cerf.injective_fderiv_of_leftInverse (K := Θ) ?_ hΘd ?_
    · exact (hΘ.contDiffAt (Θ.open_source.mem_nhds
        (Θ.map_target (hB p hp).1))).differentiableAt (by simp)
    · filter_upwards [Θ.open_target.mem_nhds (hB p hp).1] with x hx using Θ.right_inv hx
  · have hzV := (hB (z, 0) ⟨hz, by simpa using hδ⟩).2.2.2
    refine ⟨(hVU hzV).1, ?_⟩
    show κ.symm (Θ.symm (P (z, 0))) = d z
    rw [(hmid z hzV).2, κ.left_inv (hVU hzV).2]

end Links5.Cerf
