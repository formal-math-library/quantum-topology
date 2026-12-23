/-
Continuations behind an edge of a page with small values of the adjoint equation.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.EdgeFunctions
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneDuality
import Canon.Lemmas.SeibergWitten.DiscSurface.WallAdjoint

/-!
# The adjoint equation behind an edge

The adjoint of an operator with a wall has the same wall, so functions near an edge that are real on
the edge are continued behind the edge with a small error in the adjoint equation, too.

## Main result

* `SeibergWitten.DiscSurface.exists_dualEdgeExtension`
-/

open Complex MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

/-- **The adjoint equation behind an edge**: a function that is real on the edge goes on behind the
edge with a small value of the adjoint operator. -/
theorem exists_dualEdgeExtension {K κ ℓ C₀ : ℝ} (hK : 0 < K) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) {T' : Set ℝ}
    (hT : IsCompact T') {G : ℂ → ℂ} (hG : ContDiffOn ℝ ∞ G {z | z.re ∈ Ioo 0 ℓ})
    (hGC : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → (‖G z‖ ≤ C₀ ∧ ‖fderiv ℝ G z‖ ≤ C₀ ∧ |(G z).im| ≤ C₀ * z.re) ∧
      (G z ≠ 0 → z.re ≤ ℓ / 4 ∧ z.im ∈ T')) :
    ∃ C : ℝ, ∃ μ₀ ∈ Ioc 0 (ℓ / 8), ∀ {μ t α τ x₀ x₁ : ℝ} {B : Set ℝ} {m c : ℂ → ℝ}
      {A A' Q : ℂ → ℂ →L[ℝ] ℂ}, 0 < μ → μ ≤ μ₀ → t ∈ Icc 0 (2 * μ) →
      IsWallOperator K κ (ℓ / 2) (2 * μ) τ 1 (-1) {z | z.re < ℓ / 2} B m c A A' Q →
      IsBarrier α (2 * μ) {z | z.re < ℓ / 2} B m x₀ x₁ →
      ∃ g : ℂ → ℂ, IsPlaneTest {z | z.re ∈ Ioo (x₁ - 8 * μ) (ℓ / 2)} g ∧
        (∀ z, g z ≠ 0 → z.im ∈ T') ∧
        (∀ z : ℂ, √(2 * μ) ≤ z.re → z.re < ℓ / 2 → g z = G (z + t)) ∧ ∫ z, ‖g z‖ ^ 2 ≤ C ∧
        ∫ z in {z ∈ {z : ℂ | z.re ∈ Ioo (x₁ - 8 * μ) (ℓ / 2)} | z.re < √(2 * μ)},
          ‖planeAdjoint A A' Q g z‖ ^ 2 ≤ C * √μ := by
  obtain ⟨C, μ₀, hμ₀, h⟩ := exists_edgeExtension (K := 2 * K) (by positivity) hκ hℓ hT hG hGC
  refine ⟨2 * |C| * √μ₀ + |C| + 2 * C₀ ^ 2 * volume.real (Icc 0 (ℓ / 2) ×ℂ T'), μ₀, hμ₀, ?_⟩
  intro μ t α τ x₀ x₁ B m c A A' Q hμ hμμ₀ ht hwall hbar
  have hW : IsOpen {z : ℂ | z.re < ℓ / 2} := isOpen_Iio.preimage continuous_re
  obtain ⟨M, A₂, A₂', Q₂, hM, hM1, hwall₂, hM2, hadj⟩ :=
    hwall.exists_adjoint hW hK.le hκ (by positivity)
  obtain ⟨g, hg, hgT, hgG, hgi, hgC⟩ := h hμ hμμ₀ ht hwall₂ hbar
  set U : Set ℂ := {z | z.re ∈ Ioo (x₁ - 8 * μ) (ℓ / 2)}
  have hUW : U ⊆ {z : ℂ | z.re < ℓ / 2} := fun z hz => hz.2
  have hM0 (z : ℂ) (hz : z.re < ℓ / 2) : M z ≠ 0 := fun h => by
    have h5 := hM1 z hz
    rw [h, norm_zero] at h5
    linarith
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : ℂ → ℂ, g₁ = fun z => (M z)⁻¹ * g z := ⟨_, rfl⟩
  have hg₁g (z : ℂ) (hz : g z = 0) : g₁ z = 0 := by simp only [hg₁, hz, mul_zero]
  have hg₁U : IsPlaneTest U g₁ := by
    have h1 : tsupport g₁ ⊆ tsupport g := closure_mono fun z hz hgz => hz (hg₁g z hgz)
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, hg.hasCompactSupport.mono' (subset_closure.trans
      h1), h1.trans hg.tsupport_subset⟩
    by_cases hz : z ∈ tsupport g
    · have h2 := hUW (hg.tsupport_subset hz)
      exact hg₁ ▸ ((hM.contDiffAt (hW.mem_nhds h2)).inv (hM0 z h2)).mul hg.contDiff.contDiffAt
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hz] with x hx
      exact hg₁g x (image_eq_zero_of_notMem_tsupport hx)
  have hg0 (z : ℂ) (hz : z ∉ U) : g z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hz (hg.tsupport_subset h)
  have hg₁M : planeAdjoint A A' Q g₁ = planeOperator A₂ A₂' Q₂ g := by
    rw [hadj g₁ ⟨hg₁U.contDiff, hg₁U.hasCompactSupport, hg₁U.tsupport_subset.trans hUW⟩]
    congr 1
    funext z
    by_cases hz : z.re < ℓ / 2
    · rw [hg₁, mul_inv_cancel_left₀ (hM0 z hz)]
    · have h1 := hg0 z fun h => hz (hUW h)
      rw [hg₁g z h1, h1, mul_zero]
  have hg₁2 (z : ℂ) : ‖g₁ z‖ ^ 2 ≤ 2 * ‖g z‖ ^ 2 := by
    by_cases hz : z ∈ U
    · have h1 := hM1 z (hUW hz)
      have h2 : ‖g z‖ = ‖M z‖ * ‖g₁ z‖ := by
        rw [← norm_mul, hg₁, mul_inv_cancel_left₀ (hM0 z (hUW hz))]
      rw [h2]
      nlinarith [norm_nonneg (g₁ z), mul_le_mul h1 h1 (by norm_num) (norm_nonneg (M z)),
        sq_nonneg ‖g₁ z‖]
    · rw [hg₁g z (hg0 z hz)]
      simp
  set V : Set ℂ := {z ∈ U | z.re < √(2 * μ)}
  have hV : MeasurableSet V :=
    ((isOpen_Ioo.preimage continuous_re).inter (isOpen_Iio.preimage continuous_re)).measurableSet
  have hT' : IsCompact (Icc 0 (ℓ / 2) ×ℂ T') := isCompact_Icc.reProdIm hT
  have hC : C * √μ ≤ |C| * √μ := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg μ)
  refine ⟨g₁, hg₁U, fun z hz => hgT z fun h => hz (hg₁g z h), fun z hz hz' => ?_, ?_, ?_⟩
  · rw [← hgG z hz hz', hg₁]
    simp only [(hM2 z hz' ⟨(Real.sqrt_nonneg _).trans hz, hz'.le⟩).1, inv_one, one_mul]
  · have h1 := (hgi.integrable_indicator hV).const_mul 2
    have h2 : Integrable ((Icc 0 (ℓ / 2) ×ℂ T').indicator fun _ => 2 * C₀ ^ 2) :=
      (integrable_indicator_iff hT'.measurableSet).2
        (integrableOn_const hT'.measure_lt_top.ne)
    have h3 := integral_mono_of_nonneg (f := fun z => ‖g₁ z‖ ^ 2) (ae_of_all _ fun z => sq_nonneg _)
      (h1.add h2) (ae_of_all _ fun z => ?_)
    · rw [integral_add' h1 h2, integral_const_mul, integral_indicator hV,
        integral_indicator hT'.measurableSet, setIntegral_const, smul_eq_mul] at h3
      have h4 : |C| * √μ ≤ |C| * √μ₀ :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hμμ₀) (abs_nonneg C)
      linarith [abs_nonneg C]
    · have h4 : 0 ≤ V.indicator (fun z => ‖g z‖ ^ 2 + ‖planeOperator A₂ A₂' Q₂ g z‖ ^ 2) z :=
        indicator_nonneg (fun z _ => by positivity) z
      have h5 : 0 ≤ (Icc 0 (ℓ / 2) ×ℂ T').indicator (fun _ => 2 * C₀ ^ 2) z :=
        indicator_nonneg (fun z _ => by positivity) z
      refine (hg₁2 z).trans ?_
      simp only [Pi.add_apply]
      by_cases hz : g z = 0
      · rw [hz, norm_zero, zero_pow two_ne_zero, mul_zero]
        positivity
      have hzU : z ∈ U := by_contra fun h => hz (hg0 z h)
      rcases lt_or_ge z.re √(2 * μ) with h6 | h6
      · rw [indicator_of_mem (show z ∈ V from ⟨hzU, h6⟩)]
        linarith [sq_nonneg ‖planeOperator A₂ A₂' Q₂ g z‖]
      · have h7 : (z + t).re ∈ Ioo 0 ℓ := by
          have h7 : 0 < √(2 * μ) := by positivity
          rw [add_re, ofReal_re]
          constructor <;> linarith [ht.1, ht.2, hzU.2, hμ₀.2]
        have h8 := (hGC _ h7).1.1
        rw [← hgG z h6 hzU.2] at h8
        rw [indicator_of_mem (show z ∈ Icc 0 (ℓ / 2) ×ℂ T' from
          ⟨⟨(Real.sqrt_nonneg _).trans h6, hzU.2.le⟩, hgT z hz⟩)]
        linarith [pow_le_pow_left₀ (norm_nonneg (g z)) h8 2]
  · rw [hg₁M]
    refine (integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) hgi (ae_of_all _ fun z =>
      le_add_of_nonneg_left (sq_nonneg _))).trans ((hgC.trans hC).trans ?_)
    gcongr
    have : 0 ≤ 2 * |C| * √μ₀ := by positivity
    have : 0 ≤ 2 * C₀ ^ 2 * volume.real (Icc 0 (ℓ / 2) ×ℂ T') := by positivity
    linarith

end SeibergWitten.DiscSurface
