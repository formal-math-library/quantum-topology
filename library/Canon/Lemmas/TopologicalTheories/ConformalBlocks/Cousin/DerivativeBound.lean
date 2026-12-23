/-
Pointwise bounds by integrals of derivatives.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Pointwise bounds by integrals of derivatives

A holomorphic function is bounded on a closed disc by its integral over a larger one.  So on a
compact part of a connected open set of a surface the differences of the values of holomorphic
functions are bounded by any common bound of the integrals of their derivatives over the compact
parts of the charts, uniformly in the functions.  With the energy identity this bounds the
solutions of `∂̄u = σ` by the energy of `σ`, uniformly in `σ`.

## Main results

* `FarTopology.ConformalBlocks.exists_norm_le_setIntegral`: values by integrals.
* `FarTopology.ConformalBlocks.exists_norm_sub_le_setIntegral_deriv`: differences of values by
  integrals of derivatives.
-/

noncomputable section

open Complex MeasureTheory Set Filter Metric StableMappingClass.Moduli
open scoped Topology ContDiff

namespace FarTopology.ConformalBlocks

/-- The values of a holomorphic function on a closed disc are bounded by its integral over a
larger closed disc, with a constant which does not depend on the function. -/
theorem exists_norm_le_setIntegral {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
    ∃ C, 0 ≤ C ∧ ∀ (U : Set ℂ), IsOpen U → closedBall c R ⊆ U →
      ∀ g : ℂ → ℂ, DifferentiableOn ℂ g U → ∀ v ∈ closedBall c ρ,
        ‖g v‖ ≤ C * ∫ z in closedBall c R, ‖g z‖ := by
  set a : ℝ := (ρ + R) / 2
  let β : ContDiffBump c := ⟨a, R, by simp only [a]; linarith, by simp only [a]; linarith⟩
  set χ : ℂ → ℂ := fun z => (β z : ℂ) with hχ
  have hχd : ContDiff ℝ ∞ χ := ofRealCLM.contDiff.comp β.contDiff
  have hχs : tsupport χ ⊆ closedBall c R := by
    refine closure_minimal (fun w hw => ?_) isClosed_closedBall
    rw [← β.tsupport_eq]
    exact subset_tsupport _ fun h => hw (by simp [χ, h])
  have hχc : HasCompactSupport χ :=
    (isCompact_closedBall c R).of_isClosed_subset (isClosed_tsupport χ) hχs
  have hwc : Continuous (wirtingerBar χ) := (contDiff_wirtinger hχd).2.continuous
  obtain ⟨M, hM⟩ := hwc.bounded_above_of_compact_support (hasCompactSupport_wirtinger hχc).2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M / (a - ρ) / Real.pi, div_nonneg (div_nonneg hM0 (by simp only [a]; linarith))
    Real.pi_pos.le, fun U hU hsub g hg v hv => ?_⟩
  set φ : ℂ → ℂ := fun z => χ z * g z with hφ
  have hφd : ContDiff ℝ ∞ φ := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ U
    · exact hχd.contDiffAt.mul (((hg.contDiffOn hU (n := ∞)).contDiffAt
        (hU.mem_nhds hz)).restrict_scalars ℝ)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hz (hsub (hχs h))]
        with y hy
      simp [φ, image_eq_zero_of_notMem_tsupport hy]
  have hφc : HasCompactSupport φ := hχc.mul_right
  have hv' : v ∈ ball c a := closedBall_subset_ball (by simp only [a]; linarith) hv
  have hχv : χ v = 1 := by simp [χ, β.one_of_mem_closedBall (ball_subset_closedBall hv')]
  set ψ : ℂ → ℂ := fun z => φ (z + v) with hψ
  have hψd : ContDiff ℝ 1 ψ := (hφd.of_le (by simp)).comp (contDiff_id.add contDiff_const)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (Homeomorph.addRight v)
  have hkey := integral_wirtingerBar_div hψd hψc
  simp only [hψ, zero_add] at hkey
  rw [show φ v = g v by simp [φ, hχv]] at hkey
  have hder : ∀ z, wirtingerBar ψ z = wirtingerBar χ (z + v) * g (z + v) := by
    intro z
    have hshift : wirtingerBar ψ z = wirtingerBar φ (z + v) := by
      simp only [wirtingerBar, hψ, fderiv_comp_add_right]
    rw [hshift]
    by_cases hz : z + v ∈ U
    · have hgd : DifferentiableAt ℂ g (z + v) := hg.differentiableAt (hU.mem_nhds hz)
      rw [hφ, (wirtinger_mul ((hχd.differentiable (by simp)) _) (hgd.restrictScalars ℝ)).2,
        (wirtinger_of_differentiableAt hgd).2, mul_zero, add_zero]
    · have h0 : z + v ∉ tsupport χ := fun h => hz (hsub (hχs h))
      have h1 : z + v ∉ tsupport φ := fun h => h0 (tsupport_mul_subset_left h)
      rw [(wirtinger_of_notMem_tsupport h1).2, (wirtinger_of_notMem_tsupport h0).2, zero_mul]
  have hpt : ∀ z, ‖wirtingerBar ψ z / z‖ ≤
      M / (a - ρ) * (closedBall c R).indicator (fun w => ‖g w‖) (z + v) := by
    intro z
    rw [hder]
    have ha : 0 < a - ρ := by simp only [a]; linarith
    by_cases hz : wirtingerBar χ (z + v) = 0
    · simp only [hz, zero_mul, zero_div, norm_zero]
      exact mul_nonneg (div_nonneg hM0 ha.le) (indicator_nonneg (fun w _ => norm_nonneg _) _)
    have hmem : z + v ∈ tsupport χ := by
      by_contra h
      exact hz (wirtinger_of_notMem_tsupport h).2
    have hout : z + v ∉ ball c a := fun h => hz <| by
      have : χ =ᶠ[𝓝 (z + v)] fun _ => 1 := by
        filter_upwards [isOpen_ball.mem_nhds h] with w hw
        simp [χ, β.one_of_mem_closedBall (ball_subset_closedBall hw)]
      simp [(wirtinger_congr this).2,
        (wirtinger_of_differentiableAt (differentiableAt_const (1 : ℂ))).2]
    have hz' : a - ρ ≤ ‖z‖ := by
      rw [mem_ball, not_lt, dist_eq_norm] at hout
      rw [mem_closedBall, dist_eq_norm] at hv
      calc a - ρ ≤ ‖z + v - c‖ - ‖v - c‖ := by linarith
        _ ≤ ‖(z + v - c) - (v - c)‖ := norm_sub_norm_le _ _
        _ = ‖z‖ := by ring_nf
    rw [indicator_of_mem (hχs hmem), norm_div, norm_mul]
    calc ‖wirtingerBar χ (z + v)‖ * ‖g (z + v)‖ / ‖z‖
        ≤ M * ‖g (z + v)‖ / (a - ρ) := by
          gcongr
          exact hM _
      _ = M / (a - ρ) * ‖g (z + v)‖ := by ring
  have hint : Integrable ((closedBall c R).indicator fun w => ‖g w‖) :=
    (((hg.continuousOn.mono hsub).norm).integrableOn_compact (isCompact_closedBall c R)
      ).integrable_indicator measurableSet_closedBall
  have hbound : ‖∫ z, wirtingerBar ψ z / z‖ ≤
      M / (a - ρ) * ∫ z in closedBall c R, ‖g z‖ := by
    refine (norm_integral_le_of_norm_le
      (((hint.comp_add_right v)).const_mul _) (ae_of_all _ hpt)).trans_eq ?_
    rw [integral_const_mul, integral_add_right_eq_self
      ((closedBall c R).indicator fun w => ‖g w‖) v, integral_indicator measurableSet_closedBall]
  rw [hkey, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hbound
  calc ‖g v‖ = Real.pi * ‖g v‖ / Real.pi := by field_simp
    _ ≤ M / (a - ρ) * (∫ z in closedBall c R, ‖g z‖) / Real.pi := by gcongr
    _ = M / (a - ρ) / Real.pi * ∫ z in closedBall c R, ‖g z‖ := by ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A family of functions which are holomorphic on an open set `V` and whose derivatives have,
in every chart, integrals over compact sets bounded by `B` times fixed numbers `N`, differs near
a point of `V` from its value there by at most a multiple of `B`. -/
theorem exists_nhds_norm_sub_le_setIntegral_deriv {V : Set X} (hV : IsOpen V) {x : X}
    (hx : x ∈ V) {N : atlas ℂ X → Set ℂ → ℝ} (hN : ∀ e S, 0 ≤ N e S) :
    ∃ C, 0 ≤ C ∧ ∃ W ∈ 𝓝 x, ∀ g : X → ℂ,
      (∀ e : atlas ℂ X, DifferentiableOn ℂ (g ∘ e.1.symm) (e.1.target ∩ e.1.symm ⁻¹' V)) →
      ∀ B, 0 ≤ B → (∀ (e : atlas ℂ X) (S : Set ℂ), IsCompact S →
          S ⊆ e.1.target ∩ e.1.symm ⁻¹' V → ∫ z in S, ‖deriv (g ∘ e.1.symm) z‖ ≤ B * N e S) →
        ∀ y ∈ W, ‖g y - g x‖ ≤ C * B := by
  set e : atlas ℂ X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ with he
  have hxs : x ∈ e.1.source := mem_chart_source ℂ x
  have hO : IsOpen (e.1.target ∩ e.1.symm ⁻¹' V) := e.1.symm.isOpen_inter_preimage hV
  have hxO : e.1 x ∈ e.1.target ∩ e.1.symm ⁻¹' V :=
    ⟨e.1.map_source hxs, by rwa [mem_preimage, e.1.left_inv hxs]⟩
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hxO)
  obtain ⟨C, hC0, hC⟩ :=
    exists_norm_le_setIntegral (c := e.1 x) (half_pos hR) (half_lt_self hR)
  set S := closedBall (e.1 x) R
  have hN' := hN e S
  refine ⟨C * N e S * R, by positivity, e.1.source ∩ e.1 ⁻¹' ball (e.1 x) (R / 2),
    (e.1.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hxs, mem_ball_self (half_pos hR)⟩,
    fun g hg B hB hint y hy => ?_⟩
  set O := e.1.target ∩ e.1.symm ⁻¹' V
  set f : ℂ → ℂ := g ∘ e.1.symm
  have hd : ∀ v ∈ closedBall (e.1 x) (R / 2), ‖deriv f v‖ ≤ C * (B * N e S) := fun v hv =>
    (hC O hO hball (deriv f) ((hg e).deriv hO) v hv).trans
      (mul_le_mul_of_nonneg_left (hint e S (isCompact_closedBall _ _) hball) hC0)
  have hy2 : e.1 y ∈ closedBall (e.1 x) (R / 2) := ball_subset_closedBall hy.2
  have hmv := (convex_closedBall (e.1 x) (R / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (hg e).differentiableAt (hO.mem_nhds
      (hball (closedBall_subset_closedBall (half_le_self hR.le) hv))))
    hd (mem_closedBall_self (half_pos hR).le) hy2
  simp only [Function.comp_apply, e.1.left_inv hy.1, e.1.left_inv hxs] at hmv
  refine hmv.trans ?_
  rw [mem_closedBall, dist_eq_norm] at hy2
  calc C * (B * N e S) * ‖e.1 y - e.1 x‖ ≤ C * (B * N e S) * R := by
        gcongr
        linarith
    _ = _ := by ring

/-- **Values by derivatives.**  On a compact subset of a connected open set, the values of
holomorphic functions differ from that at a point of the open set by at most a multiple of a
common bound of the integrals of their derivatives, with a factor which does not depend on the
functions. -/
theorem exists_norm_sub_le_setIntegral_deriv {V : Set X} (hV : IsOpen V)
    (hVc : IsPreconnected V) {x₀ : X} (hx₀ : x₀ ∈ V) {K : Set X} (hK : IsCompact K)
    (hKV : K ⊆ V) {N : atlas ℂ X → Set ℂ → ℝ} (hN : ∀ e S, 0 ≤ N e S) :
    ∃ C, 0 ≤ C ∧ ∀ g : X → ℂ,
      (∀ e : atlas ℂ X, DifferentiableOn ℂ (g ∘ e.1.symm) (e.1.target ∩ e.1.symm ⁻¹' V)) →
      ∀ B, 0 ≤ B → (∀ (e : atlas ℂ X) (S : Set ℂ), IsCompact S →
          S ⊆ e.1.target ∩ e.1.symm ⁻¹' V → ∫ z in S, ‖deriv (g ∘ e.1.symm) z‖ ≤ B * N e S) →
        ∀ y ∈ K, ‖g y - g x₀‖ ≤ C * B := by
  set P : Set X → Prop := fun W => ∃ C, 0 ≤ C ∧ ∀ g : X → ℂ,
    (∀ e : atlas ℂ X, DifferentiableOn ℂ (g ∘ e.1.symm) (e.1.target ∩ e.1.symm ⁻¹' V)) →
      ∀ B, 0 ≤ B → (∀ (e : atlas ℂ X) (S : Set ℂ), IsCompact S →
          S ⊆ e.1.target ∩ e.1.symm ⁻¹' V → ∫ z in S, ‖deriv (g ∘ e.1.symm) z‖ ≤ B * N e S) →
        ∀ y ∈ W, ‖g y - g x₀‖ ≤ C * B with hP
  -- a bound at one point of a small set gives one on the whole of it
  have hspread : ∀ x ∈ V, ∃ W ∈ 𝓝 x, ∀ y ∈ W, P {y} → P W := by
    intro x hx
    obtain ⟨C, hC0, W, hW, hCW⟩ := exists_nhds_norm_sub_le_setIntegral_deriv hV hx hN
    refine ⟨W, hW, fun y hy ⟨D, hD0, hD⟩ =>
      ⟨C + (C + D), by positivity, fun g hg B hB hint z hz => ?_⟩⟩
    have h1 := hCW g hg B hB hint z hz
    have h2 := hCW g hg B hB hint y hy
    have h3 := hD g hg B hB hint y rfl
    calc ‖g z - g x₀‖ = ‖(g z - g x) - (g y - g x) + (g y - g x₀)‖ := by ring_nf
      _ ≤ ‖g z - g x‖ + ‖g y - g x‖ + ‖g y - g x₀‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := by linarith
  choose W hW hWP using hspread
  set T : Set X := {x | P {x}} with hT
  have hP_mono : ∀ {A B : Set X}, A ⊆ B → P B → P A := fun hAB ⟨D, hD0, hD⟩ =>
    ⟨D, hD0, fun g hg B hB hint y hy => hD g hg B hB hint y (hAB hy)⟩
  have hspread' : ∀ x (hx : x ∈ V), x ∈ T → W x hx ⊆ T := fun x hx hxT y hy =>
    hP_mono (singleton_subset_iff.2 hy) (hWP x hx x (mem_of_mem_nhds (hW x hx)) hxT)
  have hall : V ⊆ T := by
    have h0 : x₀ ∈ T := ⟨0, le_rfl, fun g _ B _ _ y hy => by
      rw [mem_singleton_iff.1 hy]; simp⟩
    refine hVc.subset_of_closure_inter_subset (u := interior T) isOpen_interior
      ⟨x₀, hx₀, mem_interior_iff_mem_nhds.2
        (mem_of_superset (hW x₀ hx₀) (hspread' x₀ hx₀ h0))⟩
      (fun x hx => ?_) |>.trans interior_subset
    obtain ⟨y, hyW, hyT⟩ := mem_closure_iff_nhds.1 hx.1 _ (hW x hx.2)
    have hxW : P (W x hx.2) := hWP x hx.2 y hyW (show y ∈ T from interior_subset hyT)
    exact mem_interior_iff_mem_nhds.2 (mem_of_superset (hW x hx.2)
      fun z hz => hP_mono (singleton_subset_iff.2 hz) hxW)
  refine hK.induction_on (p := P) ⟨0, le_rfl, fun _ _ _ _ _ y hy => hy.elim⟩
    (fun A B hAB => hP_mono hAB) (fun A A' ⟨D, hD0, hD⟩ ⟨D', hD0', hD'⟩ =>
      ⟨D + D', by positivity, fun g hg B hB hint y hy => ?_⟩)
    fun x hx => ⟨W x (hKV hx), mem_nhdsWithin_of_mem_nhds (hW x _),
      hWP x (hKV hx) x (mem_of_mem_nhds (hW x _)) (hall (hKV hx))⟩
  rcases hy with hy | hy
  · exact (hD g hg B hB hint y hy).trans (mul_le_mul_of_nonneg_right (by linarith) hB)
  · exact (hD' g hg B hB hint y hy).trans (mul_le_mul_of_nonneg_right (by linarith) hB)

end FarTopology.ConformalBlocks

end
