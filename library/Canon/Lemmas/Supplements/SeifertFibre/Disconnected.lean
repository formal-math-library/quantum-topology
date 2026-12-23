/-
Maps of knot complements to the circle with a disconnected fibre.
-/
import Canon.Lemmas.GaugeAnalysis.KnotExterior.TubeCoordinates
import Canon.Lemmas.GaugeAnalysis.SeifertMap.Sphere
import Canon.Lemmas.Supplements.SeifertFibre.ExtraPiece

/-!
# A Seifert surface with a closed piece beside it

The map of the complement of a knot of the three-sphere to the circle that has a Seifert surface as
regular fibre can be changed off the knot so that the fibre is the surface together with a closed
piece.  So a regular fibre that meets a tube about the knot in radii need not be a Seifert surface.

## Main results

* `Supplements.SeifertFibre.exists_seifertMap_not_isConnected`
-/

open Set Filter Topology
open scoped Manifold ContDiff
open GaugeAnalysis

noncomputable section

namespace Supplements.SeifertFibre

section Congr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The angular form at a point depends on the function near the point. -/
theorem angularForm_congr {F G : M → ℂ} {x : M} (h : F =ᶠ[𝓝 x] G) :
    Manifold.angularForm I F x = Manifold.angularForm I G x := by
  ext v
  show (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (F x) * mvfderiv I F x (v 0)).im =
    (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (G x) * mvfderiv I G x (v 0)).im
  rw [h.self_of_nhds]
  exact congrArg (fun a : ℂ => (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (G x) * a).im)
    (DFunLike.congr_fun h.mfderiv_eq (v 0))

end Congr

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- **A regular fibre that is no Seifert surface**: every knot of the 3-sphere has a positive tube
and a smooth map of its complement to the circle, equal to a collapse of the angle in the tube of
radius `2`, whose fibre over `1` is regular and closed up by the knot, but not connected. -/
theorem exists_seifertMap_not_isConnected
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (T : Knot.Tube K) (δ : ℝ)
      (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ),
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧ K.carrier ⊆ F ∧ ¬ IsConnected F ∧
      0 < δ ∧ δ ≤ 1 ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ K.carrierᶜ ∧
      (∀ y ∉ K.carrier, ‖θ y‖ = 1) ∧ (∀ y ∉ K.carrier, θ y = 1 ↔ y ∈ F) ∧
      (∀ y ∉ K.carrier, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0) ∧
      ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ (T 0 (t, w)) = collapse δ (w / ‖w‖) := by
  obtain ⟨F, T, δ, θ, hT, hF, hδ, hδ1, hθ, hθn, hθF, hθd, hθT⟩ := exists_seifertMap K
  have hKF : K.carrier ⊆ F := fun y hy => (hF.2.2 y hy).mem hy
  have hKc : IsClosed K.carrier := (isCompact_carrier K).isClosed
  have hFc : IsClosed F := by
    obtain ⟨g, hg⟩ := hF.1
    have := hg.compactSpace
    exact (isCompact_iff_compactSpace.2 this).isClosed
  set D := T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) 2) with hD
  have hDc : IsClosed D := (T.isCompact_image_closedBall 0 2).isClosed
  have hKD : K.carrier ⊆ D := by
    rw [carrier_eq_range]
    rintro _ ⟨t, rfl⟩
    exact ⟨(t, 0), ⟨trivial, by simp⟩, T.core 0 t⟩
  set V := Fᶜ ∩ Dᶜ with hV
  have hVo : IsOpen V := hFc.isOpen_compl.inter hDc.isOpen_compl
  have hVK : ∀ y ∈ V, y ∉ K.carrier := fun y hy h => hy.2 (hKD h)
  let c : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun r => T 0 (0, -(r : ℂ))
  have hc : Continuous c := (T.contMDiff 0).continuous.comp
    (continuous_const.prodMk Complex.continuous_ofReal.neg)
  have hc2 : c 2 ∈ Fᶜ := by
    have h2 : ‖(-2 : ℂ)‖ = 2 := by simp
    have h0 : c 2 ∉ K.carrier := by
      rw [carrier_eq_range]
      exact T.apply_mem_compl_range 0 0 (by simp)
    have h3 := hθT 0 (-2) (by norm_num) h2.le
    intro h
    have h4 := (hθF _ h0).2 h
    simp only [c, Complex.ofReal_ofNat] at h4
    rw [h3, h2, collapse_eq_one_iff hδ hδ1 (by simp)] at h4
    norm_num at h4
  obtain ⟨ε, hε, hεc⟩ := Metric.mem_nhds_iff.1
    (hc.continuousAt.preimage_mem_nhds (hFc.isOpen_compl.mem_nhds hc2))
  have hcV : ∀ r ∈ Ioo 2 (2 + ε), c r ∈ V := by
    refine fun r hr => ⟨hεc ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2]
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, h⟩
      rw [T.disc_eq_of_apply_eq h, mem_closedBall_zero_iff, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hr.1])] at hw
      linarith [hr.1]
  obtain ⟨C, ψ, hC, hCV, hψ, hψn, hψC, ⟨z, hzV, hz⟩, hd⟩ := exists_extraPiece (I := 𝓡 3) hVo
    (isPreconnected_Ioo.image c hc.continuousOn) (image_subset_iff.2 hcV)
    (mem_image_of_mem c (⟨by linarith, by linarith⟩ : 2 + ε / 3 ∈ Ioo 2 (2 + ε)))
    (mem_image_of_mem c (⟨by linarith, by linarith⟩ : 2 + ε / 2 ∈ Ioo 2 (2 + ε)))
    (fun h => by
      have h2 := Complex.ofReal_injective (neg_injective (T.disc_eq_of_apply_eq h))
      linarith)
    (hθ.mono hVK) (fun y hy => hθn y (hVK y hy)) (fun y hy h => hy.1 ((hθF y (hVK y hy)).1 h))
  set S := C ∩ {y | θ y * ψ y = 1} with hS
  have hSF : ∀ y ∈ S, y ∉ F := fun y hy => (hCV hy.1).1
  have hzS : z ∈ S := by
    refine ⟨by_contra fun h => ?_, hz⟩
    rw [hψC z h, mul_one] at hz
    exact hzV.1 ((hθF z (hVK z hzV)).1 hz)
  have hθψ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun y => θ y * ψ y) K.carrierᶜ :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ) (n := ∞)).contMDiff.comp_contMDiffOn
      (hθ.prodMk_space hψ.contMDiffOn)
  have hSc : IsClosed S := ContinuousOn.preimage_isClosed_of_isClosed
    (hθψ.continuousOn.mono fun y hy => hVK y (hCV hy)) hC.isClosed isClosed_singleton
  refine ⟨F ∪ S, T, δ, fun y => θ y * ψ y, hT, hKF.trans subset_union_left, fun h => ?_, hδ, hδ1,
    hθψ, fun y hy => by rw [norm_mul, hθn y hy, hψn, mul_one], fun y hy => ?_,
    fun y hy (h : θ y * ψ y = 1) => ?_, fun t w hw hw2 => ?_⟩
  · obtain ⟨y, -, hyF, hyS⟩ := isPreconnected_closed_iff.1 h.isPreconnected F S hFc hSc subset_rfl
      ⟨K 0 0, Or.inl (hKF (by rw [carrier_eq_range]; exact mem_range_self 0)),
        hKF (by rw [carrier_eq_range]; exact mem_range_self 0)⟩ ⟨z, Or.inr hzS, hzS⟩
    exact hSF y hyS hyF
  · show θ y * ψ y = 1 ↔ y ∈ F ∪ S
    by_cases hyC : y ∈ C
    · exact ⟨fun h => Or.inr ⟨hyC, h⟩, fun h => (h.resolve_left (hCV hyC).1).2⟩
    · rw [hψC y hyC, mul_one, hθF y hy]
      exact ⟨Or.inl, fun h => h.resolve_right fun h => hyC h.1⟩
  · by_cases hyV : y ∈ V
    · exact hd y hyV h
    · have hyC : y ∉ C := fun h => hyV (hCV h)
      rw [hψC y hyC, mul_one] at h
      rw [angularForm_congr (G := θ)]
      · exact hθd y hy h
      · filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hyC] with x hx
        rw [hψC x hx, mul_one]
  · have h : T 0 (t, w) ∉ C := fun h => (hCV h).2 ⟨(t, w), ⟨trivial, by simpa using hw2⟩, rfl⟩
    show θ (T 0 (t, w)) * ψ (T 0 (t, w)) = _
    rw [hψC _ h, mul_one, hθT t w hw hw2]

end Supplements.SeifertFibre
