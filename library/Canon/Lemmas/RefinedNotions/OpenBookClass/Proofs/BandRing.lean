/-
Bands as rings.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.Sweep
import Canon.Lemmas.Surface.BandAnnulus

/-!
# Bands as rings

A band with period one in its first variable is a ring: its points are read in the polar coordinates
of the plane.

## Main definitions

* `RefinedNotions.OpenBookClass.ringPoint z`: the point of the band that belongs to `z`.

## Main results

* `RefinedNotions.OpenBookClass.contMDiffAt_ring`: the ring is smooth and immersed.
* `RefinedNotions.OpenBookClass.injOn_ring`: the ring is embedded.
-/

open Set Function Filter Topology FurtherProofs.ContactClass
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- The point `(arg z / 2 π, log (2 ‖z‖ / 3) / 2)` of the plane of a band. -/
def ringPoint (z : ℂ) : ℝ × ℝ := (z.arg / (2 * π), (Real.log ‖z‖ - Real.log (3 / 2)) / 2)

/-- The points of the ring lie in the middle of the band. -/
theorem abs_ringPoint_le {z : ℂ} (hz : z ∈ ring) : |(ringPoint z).2| < 1 := by
  obtain ⟨h1, h2⟩ := hz
  have h3 : 0 < ‖z‖ := by linarith
  have h4 : Real.log (‖z‖ / (3 / 2)) < 2 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    have := Real.add_one_lt_exp (x := 2) (by norm_num)
    linarith
  have h5 : -2 < Real.log (‖z‖ / (3 / 2)) := by
    rw [Real.lt_log_iff_exp_lt (by positivity), Real.exp_neg, inv_lt_comm₀ (by positivity)
      (by positivity)]
    have := Real.add_one_lt_exp (x := 2) (by norm_num)
    refine lt_of_le_of_lt ?_ this
    rw [inv_div, div_le_iff₀ h3]
    linarith
  rw [Real.log_div h3.ne' (by norm_num)] at h4 h5
  rw [ringPoint, abs_lt]
  constructor <;> simp only <;> linarith

/-- The core of the ring is the middle of the band. -/
theorem ringPoint_core {z : ℂ} (hz : ‖z‖ = 3 / 2) : (ringPoint z).2 = 0 := by
  rw [ringPoint, hz, sub_self, zero_div]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {τ : ℝ × ℝ → M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A point of the ring with a given angle. -/
theorem apply_ringPoint (hper : ∀ s t, τ (s + 1, t) = τ (s, t)) {z : ℂ} (hz : z ≠ 0) {s : ℝ}
    (hs : Complex.exp ((2 * π * s : ℝ) * Complex.I) * ‖z‖ = z) :
    τ (ringPoint z) = τ (s, (ringPoint z).2) := by
  refine Surface.AnnulusExtension.band_eq_of_circleExp_eq hper (Subtype.ext ?_) _
  rw [Circle.coe_exp, Circle.coe_exp, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  refine mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)) ?_
  rw [hs, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The ring is embedded. -/
theorem injOn_ring (hinj : ∀ s t s' t', |t| ≤ 1 → |t'| ≤ 1 → τ (s, t) = τ (s', t') →
    t = t' ∧ ∃ k : ℤ, s' = s + k) : InjOn (τ ∘ ringPoint) ring := fun z hz w hw he => by
  obtain ⟨h1, k, h2⟩ := hinj _ _ _ _ (abs_ringPoint_le hz).le (abs_ringPoint_le hw).le he
  have hz0 : 0 < ‖z‖ := lt_trans (by norm_num) hz.1
  have hw0 : 0 < ‖w‖ := lt_trans (by norm_num) hw.1
  have h3 : ‖z‖ = ‖w‖ := Real.log_injOn_pos hz0 hw0 (by
    have h4 : (Real.log ‖z‖ - Real.log (3 / 2)) / 2 = (Real.log ‖w‖ - Real.log (3 / 2)) / 2 := h1
    linarith)
  rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I w, h3]
  congr 1
  have h4 : w.arg = z.arg + k * (2 * π) := by
    have h5 : w.arg / (2 * π) = z.arg / (2 * π) + k := h2
    field_simp at h5
    linarith
  rw [h4]
  refine (Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩)
  push_cast
  ring

/-- The ring is smooth and immersed. -/
theorem contMDiffAt_ring (hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ τ)
    (hper : ∀ s t, τ (s + 1, t) = τ (s, t))
    (himm : ∀ s t, |t| ≤ 1 → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) τ (s, t))) {z : ℂ}
    (hz : z ∈ ring) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (τ ∘ ringPoint) z ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (τ ∘ ringPoint) z) := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) hz.1)
  let E : ℂ →L[ℝ] ℝ × ℝ := ((2 * π)⁻¹ • Complex.imCLM).prod ((2 : ℝ)⁻¹ • Complex.reCLM)
  let β : ℂ → ℝ × ℝ := fun w => ringPoint z + E (Complex.log (w / z))
  have h1 : z / z ∈ Complex.slitPlane := by
    rw [div_self hz0]
    exact Complex.one_mem_slitPlane
  have hβ : β z = ringPoint z := by
    simp only [β, div_self hz0, Complex.log_one, map_zero, add_zero]
  have he : τ ∘ ringPoint =ᶠ[𝓝 z] τ ∘ β := by
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    have h2 : (β w).2 = (ringPoint w).2 := by
      simp only [β, E, ringPoint, Prod.snd_add, ContinuousLinearMap.prod_apply,
        _root_.smul_apply, Complex.reCLM_apply, Complex.log_re, norm_div,
        Real.log_div (norm_ne_zero_iff.2 hw) (norm_ne_zero_iff.2 hz0), smul_eq_mul]
      ring
    refine (apply_ringPoint hper hw (s := (β w).1) ?_).trans (by rw [← h2]; rfl)
    have h3 : 2 * π * (β w).1 = z.arg + (w / z).arg := by
      simp only [β, E, ringPoint, Prod.fst_add, ContinuousLinearMap.prod_apply,
        _root_.smul_apply, Complex.imCLM_apply, Complex.log_im, smul_eq_mul]
      field_simp
    have h4 : ((‖w‖ : ℝ) : ℂ) = ‖z‖ * ‖w / z‖ := by
      rw [norm_div]
      push_cast
      field_simp [norm_ne_zero_iff.2 hz0]
    rw [h3, h4, Complex.ofReal_add, add_mul, Complex.exp_add, mul_mul_mul_comm,
      mul_comm _ (‖z‖ : ℂ), mul_comm _ (‖w / z‖ : ℂ), Complex.norm_mul_exp_arg_mul_I,
      Complex.norm_mul_exp_arg_mul_I, mul_div_cancel₀ _ hz0]
  have hl : HasFDerivAt β (E.comp (z⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z := by
    have h2 : HasDerivAt (fun w : ℂ => Complex.log (w / z)) z⁻¹ z := by
      have h3 := ((hasDerivAt_id z).div_const z).clog h1
      rwa [id, div_self hz0, div_one, one_div] at h3
    have h3 := h2.hasFDerivAt.restrictScalars ℝ
    refine ((E.hasFDerivAt.comp z h3).const_add (ringPoint z)).congr_fderiv ?_
    ext w <;> simp [mul_comm]
  have hc : ContDiffAt ℝ ∞ β z := contDiffAt_const.add (E.contDiff.contDiffAt.comp z
    (((Complex.contDiffAt_log h1).restrict_scalars ℝ).comp (f := fun w : ℂ => w / z) z
      (contDiffAt_id.div_const z)))
  have hτ := (hs (β z)).mdifferentiableAt (by simp)
  refine ⟨((hs _).comp z hc.contMDiffAt).congr_of_eventuallyEq he, ?_⟩
  rw [he.mfderiv_eq, (hτ.hasMFDerivAt.comp z hl.hasMFDerivAt).mfderiv]
  have h2 := himm (β z).1 (β z).2 (by
    rw [hβ]
    exact (abs_ringPoint_le hz).le)
  refine h2.comp ((injective_iff_map_eq_zero _).2 fun (w : ℂ) hw => ?_)
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (show E (z⁻¹ * w) = 0 from hw)
  have h5 : z⁻¹ * w = 0 := Complex.ext (by simpa [E] using h4) (by simpa [E] using h3)
  exact (mul_eq_zero.1 h5).resolve_left (inv_ne_zero hz0)

end RefinedNotions.OpenBookClass
