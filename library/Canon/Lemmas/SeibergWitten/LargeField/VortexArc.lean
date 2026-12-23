/-
The energy of vortices along short arcs of the flow of a field.
-/
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.SeibergWitten.LargeField.FlatCoordinates
import Canon.Lemmas.SeibergWitten.PlaneVortex.NearVortex
import Mathlib.Analysis.Real.Pi.Bounds
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Manifold.FrameCalculus
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# The energy along a short arc

Let the function `f` with the one-form `A` obey the vortex equations across a unit field, up to
terms of lower order in `ρ`. If `f` is small at a point, then it is small along the flow line
through it. So every plane across the flow line contains nearly the energy `4π` of a vortex, and the
energy near an arc is nearly at least `4π` times its length.

## Main result

* `SeibergWitten.LargeField.exists_arc_energy_le`: **the energy along a short arc.**
-/

open Complex Set Filter Topology Manifold Metric MeasureTheory Module SeibergWitten.PlaneVortex
open scoped Manifold ContDiff Matrix ENNReal

noncomputable section

namespace SeibergWitten.LargeField

section Plane

/-- The integral over a product, from those over the slices. -/
theorem mul_le_lintegral_of_slices {g : ℝ × ℂ → ℝ≥0∞} (hg : AEMeasurable g) {a b : ℝ} {m : ℝ≥0∞}
    (h : ∀ t ∈ Icc a b, m ≤ ∫⁻ z, g (t, z)) : m * ENNReal.ofReal (b - a) ≤ ∫⁻ p, g p := by
  rw [Measure.volume_eq_prod] at hg ⊢
  rw [lintegral_prod g hg, ← Real.volume_Icc, ← setLIntegral_const]
  exact (setLIntegral_mono' measurableSet_Icc h).trans (setLIntegral_le_lintegral _ _)

/-- The integral over a small disc, from that over a large one. -/
theorem ofReal_integral_le_lintegral_ball {g : ℂ → ℝ} {z : ℂ} {R ρ : ℝ} (hρ : 0 < ρ)
    (hg : IntegrableOn (fun ζ => g (z + ζ / ρ)) (ball 0 R)) :
    ENNReal.ofReal (∫ ζ in ball (0 : ℂ) R, g (z + ζ / ρ)) ≤
      ∫⁻ w in ball z (R / ρ), ENNReal.ofReal (ρ ^ 2 * g w) := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]
  refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    (ENNReal.ofReal_toReal_le.trans ?_)
  have h1 : ball z (R / ρ) = (fun ζ : ℂ => z + ζ / ρ) '' ball 0 R := by
    ext w
    constructor
    · intro hw
      refine ⟨ρ * (w - z), ?_, by simp [hρ.ne']⟩
      rw [mem_ball, dist_eq_norm, lt_div_iff₀' hρ] at hw
      rwa [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
    · rintro ⟨ζ, hζ, rfl⟩
      rw [mem_ball_zero_iff] at hζ
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div, norm_real,
        Real.norm_of_nonneg hρ.le]
      gcongr
  have h2 (ζ : ℂ) :
      HasFDerivAt (fun ζ : ℂ => z + ζ / ρ) ((ρ⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) ζ := by
    refine (((hasFDerivAt_id ζ).const_smul (ρ⁻¹ : ℝ)).const_add z).congr_of_eventuallyEq
      (.of_forall fun w => ?_)
    simp [div_eq_inv_mul]
  rw [h1, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ball
    (fun ζ _ => (h2 ζ).hasFDerivWithinAt) (fun ζ _ ζ' _ h => by simpa [hρ.ne'] using h)]
  refine le_of_eq (lintegral_congr fun ζ => ?_)
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  have h3 : ((ρ⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ).det = ρ⁻¹ ^ 2 := by
    simp [ContinuousLinearMap.det]
  rw [h3, abs_of_nonneg (by positivity), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow,
    one_mul]

end Plane

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {γ : ℝ → Y} {t : ℝ}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivative of a function along an integral curve of a field. -/
theorem hasDerivAt_comp_integralCurve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hγ : IsMIntegralCurve γ fun x => ∑ k, v x k • e k x) {f : Y → V}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f (γ t)) :
    HasDerivAt (fun t => f (γ t)) (∑ k, v (γ t) k • frameDeriv e k f (γ t)) t := by
  have h1 := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := V)
    (hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp t hf.hasMFDerivAt (hγ t)))
  refine h1.congr_deriv ?_
  have h2 : mfderiv (𝓡 3) 𝓘(ℝ, V) f (γ t) ((1 : ℝ) • ∑ k, v (γ t) k • e k (γ t)) =
      ∑ k, v (γ t) k • frameDeriv e k f (γ t) := by
    rw [one_smul, map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  exact h2

/-- The speed of an integral curve in linear coordinates of a chart. -/
theorem hasDerivAt_fst_coordinates (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hγ : IsMIntegralCurve γ fun x => ∑ k, v x k • e k x) {x₀ : Y}
    {L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ} (ht : γ t ∈ (extChartAt (𝓡 3) x₀).source) :
    HasDerivAt (fun t => (L (extChartAt (𝓡 3) x₀ (γ t))).1)
      (frameCoordinateFrame x₀ L e (L (extChartAt (𝓡 3) x₀ (γ t))) (v (γ t))).1 t := by
  set φ := extChartAt (𝓡 3) x₀
  set F : Y → ℝ := fun y => (L (φ y)).1
  have hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) F (γ t) :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ ∘L (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ)
      ).mdifferentiableAt.comp (γ t) ((contMDiffAt_extChartAt' (n := 1)
        (by rwa [← extChartAt_source (𝓡 3)])).mdifferentiableAt one_ne_zero)
  refine (hasDerivAt_comp_integralCurve hγ hF).congr_deriv ?_
  set p := L (φ (γ t))
  have hp : L.symm p ∈ φ.target := by
    rw [L.symm_apply_apply]
    exact φ.map_source ht
  have hp' : φ.symm (L.symm p) = γ t := by
    rw [L.symm_apply_apply, φ.left_inv ht]
  have h1 := fderiv_coordinates he hp (hp'.symm ▸ hF) (frameCoordinateFrame x₀ L e p (v (γ t)))
  rw [(isInvertible_frameCoordinateFrame he hp).inverse_apply_self] at h1
  have h2 : (fun z => F (φ.symm (L.symm z))) =ᶠ[𝓝 p] Prod.fst := by
    filter_upwards [((isOpen_extChartAt_target x₀).preimage L.symm.continuous).mem_nhds hp] with z
      hz
    simp only [F]
    rw [φ.right_inv hz, L.apply_symm_apply]
  rw [h2.fderiv_eq, fderiv_fst, hp'] at h1
  exact h1.symm

/-- Small functions stay small along short arcs. -/
theorem norm_sq_le_of_integralCurve {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    (hγ : IsMIntegralCurve γ fun x => ∑ k, v x k • e k x) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {f : Y → ℂ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) {A : Y → Fin 3 → ℝ} {C ρ τ : ℝ} (hC : 0 ≤ C) (hCρ : C ≤ ρ)
    (hρ : 0 < ρ) (h : ∀ s ∈ Icc 0 τ, IsVortexAt he v C ρ f A (γ s)) {s : ℝ} (hs : s ∈ Icc 0 τ) :
    ‖f (γ s)‖ ^ 2 ≤ ‖f (γ 0)‖ ^ 2 + 4 * C * s := by
  have hd (s : ℝ) := (hasDerivAt_comp_integralCurve hγ (t := s)
    (hf.mdifferentiableAt (by simp))).norm_sq
  have h1 := (convex_Icc 0 τ).image_sub_le_mul_sub_of_deriv_le (f := fun s => ‖f (γ s)‖ ^ 2)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt) (C := 4 * C) (fun s hs => by
      have h2 := h s (interior_subset hs)
      set y := γ s
      have h3 : inner ℝ (f y) (∑ k, v y k • frameDeriv e k f y) =
          inner ℝ (f y) (∑ k, (v y k + I * (v y ⨯₃ v y) k) *
            (frameDeriv e k f y - I * A y k * f y)) := by
        have h4 : ∑ k, (v y k + I * (v y ⨯₃ v y) k) * (frameDeriv e k f y - I * A y k * f y) =
            ∑ k, v y k • frameDeriv e k f y - (∑ k, v y k * A y k) • (I * f y) := by
          simp only [cross_self, Pi.zero_apply, ofReal_zero, mul_zero, add_zero, mul_sub,
            Finset.sum_sub_distrib, Finset.sum_smul, real_smul, ofReal_mul]
          congr 1
          exact Finset.sum_congr rfl fun k _ => by ring
        have h5 : inner ℝ (f y) (I * f y) = 0 := by
          rw [Complex.inner]
          simp
          ring
        rw [h4, inner_sub_right, inner_smul_right, h5, mul_zero, sub_zero]
      have h4 : ‖f y‖ ≤ 2 := by
        have h5 := h2.norm_sq_le
        have h6 : C / ρ ≤ 1 := (div_le_one hρ).2 hCρ
        nlinarith [norm_nonneg (f y)]
      rw [(hd s).deriv, h3]
      have h5 := (real_inner_le_norm (f y) _).trans (mul_le_mul h4 (h2.norm_dbar_le (v y))
        (norm_nonneg _) zero_le_two)
      have h6 := mul_le_mul_of_nonneg_left (norm_le_one_of_dotProduct_self (hv1 y)) hC
      linarith) 0 (left_mem_Icc.2 (hs.1.trans hs.2)) s hs hs.1
  linarith

/-- **The energy along a short arc** of the flow is nearly at least `4π` times its length. -/
theorem exists_arc_energy_le [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hv : Continuous v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {Θ : ℝ → Y → Y} (hΘc : Continuous fun p : ℝ × Y => Θ p.1 p.2)
    (hΘ0 : ∀ x, Θ 0 x = x) (hΘ : ∀ x, IsMIntegralCurve (fun t => Θ t x) fun x => ∑ k, v x k • e k x)
    {x₀ : Y} {N : Set Y} (hN : IsOpen N) (hxN : x₀ ∈ N) {C : ℝ} (hC : 0 ≤ C) {c : ℝ}
    (hc : c < 4 * Real.pi) :
    ∃ T > 0, ∃ V, IsOpen V ∧ x₀ ∈ V ∧ ∀ τ ∈ Ioc 0 T, ∀ p ∈ V, ∀ U : Set Y, IsOpen U →
      (∀ s ∈ Icc 0 τ, Θ s p ∈ U) → ∃ W ∈ 𝓝 p, ∃ R : ℝ, ∀ ρ ≥ R, ∀ (f : Y → ℂ) (A : Y → Fin 3 → ℝ),
        ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ A →
        (∀ y ∈ N, IsVortexAt he v C ρ f A y) → ∀ w ∈ W, ‖f w‖ ^ 2 ≤ 1 / 2 →
          ENNReal.ofReal (c * τ) ≤
            ∫⁻ y in U ∩ N, ENNReal.ofReal (ρ ^ 2 * (1 - ‖f y‖ ^ 2)) ∂frameVolume e := by
  obtain ⟨η, hη, hη1, hcη⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 / 10 ∧
      c ≤ (1 - η) * ((4 * Real.pi - 2 * η) * (1 - η)) := by
    have h1 : ContinuousAt (fun η : ℝ => (1 - η) * ((4 * Real.pi - 2 * η) * (1 - η))) 0 := by
      fun_prop
    have h2 := (h1.eventually_const_lt (u := c) (by simpa using hc)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨η, h3, h4⟩ := (h2.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 10))).exists
    exact ⟨η, h4.1, h4.2, h3.le⟩
  obtain ⟨R, ρ₀, hR, hρ₀, hE⟩ := exists_forall_le_energy (κ := 1 / 2) one_half_pos (1 + 24 * C) hη
  set δ := min η ρ₀⁻¹
  have hδ : 0 < δ := lt_min hη (inv_pos.2 hρ₀)
  have hδρ : ρ₀ ≤ δ⁻¹ := (le_inv_comm₀ hρ₀ hδ).2 (min_le_right _ _)
  obtain ⟨L, hL1, hLf⟩ := exists_flat_coordinates he hv (hv1 x₀)
  have : (volume : Measure (ℝ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨O, hO, hpO, hOt, hOv⟩ := exists_smul_map_le_frameVolume he volume hL1
    (a := ENNReal.ofReal (1 - η)) (by simpa using hη)
  set φ := extChartAt (𝓡 3) x₀
  set Λ : Y → ℝ × ℂ := fun y => L (φ y)
  set ψ : ℝ × ℂ → Y := fun p => φ.symm (L.symm p)
  have hψ (y : Y) (hy : y ∈ φ.source) : ψ (Λ y) = y := by
    simp only [ψ, Λ, L.symm_apply_apply, φ.left_inv hy]
  -- an open set of flat points
  obtain ⟨O', hO', hO'o, hpO'⟩ : ∃ O' ⊆ {p | p ∈ O ∧ IsFlatAt e v x₀ L δ p ∧ ψ p ∈ N}, IsOpen O' ∧
      Λ x₀ ∈ O' := by
    refine mem_nhds_iff.1 (Filter.inter_mem (hO.mem_nhds hpO) (Filter.inter_mem (hLf δ hδ) ?_))
    have h1 : ContinuousAt ψ (Λ x₀) := (continuousAt_extChartAt_symm'' (hOt _ hpO)).comp
      L.symm.continuous.continuousAt
    exact h1.preimage_mem_nhds (hN.mem_nhds (by rwa [hψ x₀ (mem_extChartAt_source x₀)]))
  have hψO : ContinuousOn ψ O' := (continuousOn_extChartAt_symm x₀).comp
    L.symm.continuous.continuousOn fun p hp => hOt p (hO' hp).1
  -- points which stay there for a short time
  obtain ⟨T, hT, hTC, V, hV, hxV, hTV⟩ : ∃ T > 0, 4 * C * T ≤ 1 / 8 ∧ ∃ V, IsOpen V ∧ x₀ ∈ V ∧
      ∀ s ∈ Icc 0 T, ∀ x ∈ V, Θ s x ∈ φ.source ∧ Λ (Θ s x) ∈ O' := by
    have h1 : ∀ᶠ x in 𝓝 x₀, x ∈ φ.source ∧ Λ x ∈ O' :=
      Eventually.and (extChartAt_source_mem_nhds x₀) ((L.continuous.continuousAt.comp
        (continuousAt_extChartAt x₀)).eventually (hO'o.mem_nhds hpO'))
    have h2 : ∀ᶠ q : ℝ × Y in 𝓝 (0, x₀), Θ q.1 q.2 ∈ φ.source ∧ Λ (Θ q.1 q.2) ∈ O' :=
      (hΘc.tendsto' (0, x₀) x₀ (hΘ0 x₀)).eventually h1
    obtain ⟨Z, hZ, V, hV, h3⟩ := mem_nhds_prod_iff.1 h2
    obtain ⟨ε, hε, hεZ⟩ := Metric.mem_nhds_iff.1 hZ
    obtain ⟨V', hV', hV'o, hxV'⟩ := mem_nhds_iff.1 hV
    refine ⟨min (ε / 2) (1 / (32 * (C + 1))), by positivity, ?_, V', hV'o, hxV', fun s hs x hx =>
      h3 (mk_mem_prod (hεZ ?_) (hV' hx))⟩
    · calc _ ≤ 4 * C * (1 / (32 * (C + 1))) := by gcongr; exact min_le_right _ _
        _ ≤ 4 * (C + 1) * (1 / (32 * (C + 1))) := by gcongr; linarith
        _ = _ := by field_simp; norm_num
    · rw [mem_ball_zero_iff, Real.norm_of_nonneg hs.1]
      linarith [hs.2.trans (min_le_left _ _)]
  refine ⟨T, hT, V, hV, hxV, fun τ hτ p hp U hU hpU => ?_⟩
  have hτT {s : ℝ} (hs : s ∈ Icc 0 τ) : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hτ.2⟩
  -- small balls round the arc are in the open set
  set O₁ := O' ∩ ψ ⁻¹' U
  have hO₁ : IsOpen O₁ := hψO.isOpen_inter_preimage hO'o hU
  obtain ⟨W, hW, ρ₁, hρ₁, hWO⟩ : ∃ W ∈ 𝓝 p, ∃ ρ > 0, ∀ w ∈ W, ∀ s ∈ Icc 0 τ,
      ∀ z ∈ ball (0 : ℝ × ℂ) ρ, Λ (Θ s w) + z ∈ O₁ := by
    have h1 : ∀ᶠ q : Y × (ℝ × ℂ) in 𝓝 (p, 0), ∀ s ∈ Icc 0 τ, Λ (Θ s q.1) + q.2 ∈ O₁ := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
      obtain ⟨h2, h3⟩ := hTV s (hτT hs) p hp
      have h4 : ContinuousAt (fun q : (Y × (ℝ × ℂ)) × ℝ => Θ q.2 q.1.1) ((p, 0), s) :=
        (hΘc.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).continuousAt
      have h5 : ContinuousAt (fun q : (Y × (ℝ × ℂ)) × ℝ => Λ (Θ q.2 q.1.1) + q.1.2) ((p, 0), s) :=
        ((L.continuous.continuousAt.comp (continuousAt_extChartAt' (I := 𝓡 3) h2)).comp_of_eq h4
          rfl).add (continuous_snd.comp continuous_fst).continuousAt
      refine h5.eventually (hO₁.mem_nhds ?_)
      simp only [add_zero]
      exact ⟨h3, by rw [mem_preimage, hψ _ h2]; exact hpU s hs⟩
    obtain ⟨W, hW, Z, hZ, h2⟩ := mem_nhds_prod_iff.1 h1
    obtain ⟨ρ, hρ, hρZ⟩ := Metric.mem_nhds_iff.1 hZ
    exact ⟨W, hW, ρ, hρ, fun w hw s hs z hz => h2 (mk_mem_prod hw (hρZ hz)) s hs⟩
  refine ⟨W ∩ V, inter_mem hW (hV.mem_nhds hp), max (max δ⁻¹ C) (R / ρ₁),
    fun ρ hρ f A hf hA h w hw hfw => ?_⟩
  have hρδ : δ⁻¹ ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans hρ)
  have hρC : C ≤ ρ := (le_max_right _ _).trans ((le_max_left _ _).trans hρ)
  have hρ0 : 0 < ρ := (inv_pos.2 hδ).trans_le hρδ
  have hRρ : R / ρ ≤ ρ₁ := (div_le_comm₀ hρ0 hρ₁).2 ((le_max_right _ _).trans hρ)
  set g : ℝ × ℂ → ℝ≥0∞ := O₁.indicator fun p => ENNReal.ofReal (ρ ^ 2 * (1 - ‖f (ψ p)‖ ^ 2))
  have hfψ : ContinuousOn (fun p => ρ ^ 2 * (1 - ‖f (ψ p)‖ ^ 2)) O₁ := continuousOn_const.mul
    (continuousOn_const.sub ((hf.continuous.comp_continuousOn
      (hψO.mono inter_subset_left)).norm.pow 2))
  have hg : AEMeasurable g := (aemeasurable_indicator_iff hO₁.measurableSet).2
    ((ENNReal.continuous_ofReal.comp_continuousOn hfψ).aemeasurable hO₁.measurableSet)
  have hcont : ContinuousOn (fun s => (Λ (Θ s w)).1) (Icc 0 τ) := fun s hs =>
    (hasDerivAt_fst_coordinates he (hΘ w) (hTV s (hτT hs) w hw.2).1).continuousAt.continuousWithinAt
  -- the energy of the slices
  have hslice : ∀ t ∈ Icc (Λ w).1 (Λ (Θ τ w)).1,
      ENNReal.ofReal (4 * Real.pi - 2 * η) ≤ ∫⁻ z, g (t, z) := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hτ.1.le hcont (by simpa only [hΘ0] using ht)
    set q := Λ (Θ s w)
    have hin (z : ℂ) (hz : z ∈ ball q.2 (R / ρ)) : (q.1, z) ∈ O₁ := by
      have h1 : (q.1, z) = q + (0, z - q.2) := by ext <;> simp
      rw [h1]
      refine hWO w hw.1 s hs _ ?_
      rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), ← dist_eq_norm]
      exact (mem_ball.1 hz).trans_le hRρ
    have hin' (ζ : ℂ) (hζ : ζ ∈ ball 0 R) : (q.1, q.2 + ζ / ρ) ∈ O₁ := hin _ (by
      rw [mem_ball_zero_iff] at hζ
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div, norm_real,
        Real.norm_of_nonneg hρ0.le]
      gcongr)
    have hnv := isNearVortex_slice hf hA hC hρC hδ hρδ (fun ζ hζ => (hO' (hin' ζ hζ).1).2.1)
      fun ζ hζ => h _ (hO' (hin' ζ hζ).1).2.2
    have h1 := hE δ⁻¹ hδρ 0 _ _ hnv (by
      have h2 := norm_sq_le_of_integralCurve (hΘ w) hv1 hf hC hρC hρ0 (fun s hs => h _ (by
        have h3 := hTV s (hτT hs) w hw.2
        rw [← hψ _ h3.1]
        exact (hO' h3.2).2.2)) hs
      rw [hΘ0] at h2
      have h3 : 4 * C * s ≤ 1 / 8 := by
        refine le_trans ?_ hTC
        gcongr
        exact (hτT hs).2
      have h4 : f (ψ (q.1, q.2 + 0 / ρ)) = f (Θ s w) := by
        rw [zero_div, add_zero, Prod.mk.eta, hψ _ (hTV s (hτT hs) w hw.2).1]
      change ‖f (ψ (q.1, q.2 + 0 / ρ))‖ ≤ 1 - η
      rw [h4]
      nlinarith [norm_nonneg (f (Θ s w))])
    rw [integral_const_mul] at h1
    have h2 := ofReal_integral_le_lintegral_ball (g := fun z => 1 - ‖f (ψ (q.1, z))‖ ^ 2)
      (z := q.2) (R := R) hρ0 ((hnv.integrableOn.const_mul 2).congr (.of_forall fun ζ => by
        simp only [ψ]
        ring))
    refine (ENNReal.ofReal_le_ofReal (by linarith)).trans (h2.trans ?_)
    refine (setLIntegral_mono' measurableSet_ball fun z hz => ?_).trans
      (setLIntegral_le_lintegral (ball q.2 (R / ρ)) _)
    exact (indicator_of_mem (hin z hz) fun p => ENNReal.ofReal (ρ ^ 2 * (1 - ‖f (ψ p)‖ ^ 2))).ge
  have h1 := mul_le_lintegral_of_slices hg hslice
  have h2 : (1 - η) * τ ≤ (Λ (Θ τ w)).1 - (Λ w).1 := by
    have h3 := (convex_Icc 0 τ).mul_sub_le_image_sub_of_le_deriv hcont
      (fun s hs => (hasDerivAt_fst_coordinates he (hΘ w) (hTV s (hτT (interior_subset hs)) w
        hw.2).1).differentiableAt.differentiableWithinAt) (C := 1 - η) (fun s hs => by
          have h4 := hTV s (hτT (interior_subset hs)) w hw.2
          rw [(hasDerivAt_fst_coordinates he (hΘ w) h4.1).deriv]
          have h5 := (abs_le.1 (hO' h4.2).2.1.abs_speed_sub_le).1
          change -δ ≤ (frameCoordinateFrame x₀ L e (Λ (Θ s w)) (v (ψ (Λ (Θ s w))))).1 - 1 at h5
          rw [hψ _ h4.1] at h5
          linarith [min_le_left η ρ₀⁻¹])
        0 (left_mem_Icc.2 hτ.1.le) τ (right_mem_Icc.2 hτ.1.le) hτ.1.le
    simpa only [sub_zero, hΘ0] using h3
  -- the volume
  set G : Y → ℝ≥0∞ := (U ∩ N).indicator fun y => ENNReal.ofReal (ρ ^ 2 * (1 - ‖f y‖ ^ 2))
  have hG : Measurable G := Measurable.indicator (ENNReal.measurable_ofReal.comp
    (continuous_const.mul (continuous_const.sub (hf.continuous.norm.pow 2))).measurable)
      (hU.inter hN).measurableSet
  have h3 : ∫⁻ p, g p ≤ ∫⁻ p in O, G (ψ p) := by
    rw [lintegral_indicator hO₁.measurableSet]
    refine (setLIntegral_mono' hO₁.measurableSet fun p hp => ?_).trans
      (lintegral_mono_set fun p hp => (hO' hp.1).1)
    exact (indicator_of_mem (show ψ p ∈ U ∩ N from ⟨hp.2, (hO' hp.1).2.2⟩)
      fun y => ENNReal.ofReal (ρ ^ 2 * (1 - ‖f y‖ ^ 2))).ge
  have hψm : AEMeasurable ψ (volume.restrict O) := ((continuousOn_extChartAt_symm x₀).comp
    L.symm.continuous.continuousOn hOt).aemeasurable hO.measurableSet
  have h4 : ENNReal.ofReal (1 - η) * ∫⁻ p in O, G (ψ p) ≤ ∫⁻ y, G y ∂frameVolume e := by
    rw [← lintegral_map' hG.aemeasurable hψm, ← smul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_mono' hOv le_rfl
  rw [lintegral_indicator (hU.inter hN).measurableSet] at h4
  refine le_trans ?_ h4
  have h5 : 0 ≤ 1 - η := by linarith
  have h6 : 0 ≤ 4 * Real.pi - 2 * η := by linarith [Real.pi_gt_three]
  calc _ ≤ ENNReal.ofReal ((1 - η) * ((4 * Real.pi - 2 * η) * ((1 - η) * τ))) := by
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hcη hτ.1.le).trans_eq ?_)
        ring
    _ = ENNReal.ofReal (1 - η) * (ENNReal.ofReal (4 * Real.pi - 2 * η) *
          ENNReal.ofReal ((1 - η) * τ)) := by
        rw [ENNReal.ofReal_mul h5, ENNReal.ofReal_mul h6]
    _ ≤ _ := by
        gcongr
        exact (mul_le_mul_right (ENNReal.ofReal_le_ofReal h2) _).trans (h1.trans h3)

end SeibergWitten.LargeField
