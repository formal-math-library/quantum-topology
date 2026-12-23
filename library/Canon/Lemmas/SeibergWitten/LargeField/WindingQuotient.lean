/-
Two paths of spinors with the same number of zeros in a disc.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Winding
import Canon.Lemmas.SeibergWitten.LargeField.WindingCount
import Canon.Lemmas.SeibergWitten.SpinorFlow.UnitSpinors
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.SpinorFlow.InnerNorm

/-!
# Quotients of spinors on circles

If the parts `α` of two paths of spinors have the same number of zeros in a disc, then their
quotient does not turn round the origin on its boundary.

## Main result

* `SeibergWitten.LargeField.IsWindingForm.hasLogOn_spinorInner`
-/

open Complex ContinuousLog EmbeddedContact Manifold MeasureTheory Metric FurtherProofs Set
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion Real

noncomputable section

/-- A function on a circle with a logarithm in terms of the angle. -/
theorem ContinuousLog.hasLogOn_sphere {f : ℂ → ℂ} {ψ : ℝ → ℂ} {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hψ : Continuous ψ) (h : ∀ θ : ℝ, f (w + r * exp (θ * I)) = exp (ψ θ))
    (h0 : ψ (2 * π) = ψ 0) : HasLogOn f (sphere w r) := by
  have h1 (θ : ℝ) : ψ (θ + 2 * π) = ψ θ := by
    obtain ⟨n, hn⟩ := exists_int_of_exp_eq isPreconnected_univ (φ := fun θ => ψ (θ + 2 * π))
      (ψ := ψ) (by fun_prop) hψ.continuousOn (fun θ _ => by
        rw [← h, ← h, ofReal_add, add_mul, exp_add]
        simp) (mem_univ 0)
    have h2 := hn 0 (mem_univ 0)
    rw [zero_add, h0, left_eq_add] at h2
    rw [hn θ (mem_univ θ), h2, add_zero]
  obtain ⟨G, hG⟩ := KuperbergFramed.exists_circle_of_periodic (b := fun θ => (ψ θ).re)
    (by fun_prop) fun θ => congrArg re (h1 θ)
  obtain ⟨H, hH⟩ := KuperbergFramed.exists_circle_of_periodic (b := fun θ => (ψ θ).im)
    (by fun_prop) fun θ => congrArg im (h1 θ)
  obtain ⟨g, hg, hgG⟩ := KuperbergFramed.exists_continuousOn_sphere G
  obtain ⟨k, hk, hkH⟩ := KuperbergFramed.exists_continuousOn_sphere H
  have h2 : MapsTo (fun z => (z - w) / r) (sphere w r) (sphere 0 1) := fun z hz => by
    rw [mem_sphere_zero_iff_norm, norm_div, norm_real, Real.norm_of_nonneg hr.le,
      mem_sphere_iff_norm.1 hz, div_self hr.ne']
  have h3 : ContinuousOn (fun z : ℂ => (z - w) / r) (sphere w r) := by fun_prop
  refine ⟨fun z => g ((z - w) / r) + k ((z - w) / r) * I, (continuous_ofReal.comp_continuousOn
    (hg.comp h3 h2)).add ((continuous_ofReal.comp_continuousOn (hk.comp h3 h2)).mul
      continuousOn_const), fun z hz => ?_⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨(z - w) / r, h2 hz⟩
  have hθ' : (z - w) / r = Circle.exp θ := congrArg Subtype.val hθ.symm
  beta_reduce
  rw [hθ', hgG, hkH, hG, hH, re_add_im, ← h, ← Circle.coe_exp, ← hθ',
    mul_div_cancel₀ _ (ofReal_ne_zero.2 hr.ne'), add_sub_cancel]

namespace SeibergWitten.LargeField

/-- The product of two spinors in a complex line in terms of their coordinates. -/
theorem spinorInner_eq_mul {v n : Fin 3 → ℝ} {a b q : ℍ[ℝ]} (hn : n ⬝ᵥ n = 1) (h1 : ‖q‖ = 1)
    (hq : imQ v * q = q * imQ n) (ha : imQ v * a = a * imQ n) (hb : imQ v * b = b * imQ n) :
    spinorInner n a b = spinorInner n a q * conj (spinorInner n b q) := by
  conv_lhs => rw [← spinorSMul_spinorQuotient hn hq ha h1, ← spinorSMul_spinorQuotient hn hq hb h1]
  rw [SpinorFlow.spinorInner_spinorSMul_spinorSMul hn h1, spinorInner_eq_spinorQuotient,
    spinorInner_eq_spinorQuotient]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ} {z z' : ℝ → MonopoleFloer.Field Y}
  {τ τ' : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ} {Φ : ℂ × ℂ → ℝ × Y}
  {q : ℂ × ℂ → ℍ[ℝ]} {W : Set (ℂ × ℂ)}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hz : MonopoleFloer.IsSmoothFamily z)
  (hτ : IsWindingForm he u v z τ) (hW : IsOpen W)
  (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W) (hq : ContDiffOn ℝ ∞ q W)
  (hv1 : ∀ p ∈ W, v (Φ p).2 ⬝ᵥ v (Φ p).2 = 1)
  (hq1 : ∀ p ∈ W, ‖q p‖ = 1 ∧ imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2))

include hdir hn hv hz hτ hW hΦ hq hv1 hq1

/-- The two-form of the zeros on a disc in coordinates with a unit section. -/
theorem IsWindingForm.exists_exp_eq {D : ℂ → ℂ × ℂ} (hD : ContDiff ℝ ∞ D)
    (hDW : MapsTo D (closedBall 0 1) W) (hDZ : ∀ ζ, ‖ζ‖ = 1 → Φ (D ζ) ∉ smallSet he u v z) :
    ∃ ψ : ℝ → ℂ, Continuous ψ ∧
      (∀ θ : ℝ, lineCoordinate he u v z Φ q (D (exp (θ * I))) = exp (ψ θ)) ∧
      ψ (2 * π) - ψ 0 = 2 * π * I * ∫ ζ in ball 0 1, discDensity τ (Φ ∘ D) ζ := by
  have ha : MonopoleKnot.IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_exp_eq_integral_windingForm hW
    (contDiffOn_lineCoordinate (he := he) (v := v) hdir hΦ hq hv hz)
    (contDiffOn_lineConnection (he := he) hdir hW hΦ hq ha) hD hDW fun ζ hζ => by
      have h3 := hDW (mem_closedBall_zero_iff.2 hζ.le)
      rw [lineCoordinate, spinorInner_eq_spinorQuotient]
      exact (not_lt.1 (hDZ ζ hζ)).trans_eq (congrArg (· ^ 2) (norm_spinorQuotient (hn _)
        (hq1 _ h3).2 (imQ_mul_alphaPart (hv1 _ h3) (hn _)) (hq1 _ h3).1).symm)
  refine ⟨ψ, hψ, h1, h2.trans (congrArg (fun t : ℝ => 2 * π * I * (t : ℂ))
    (setIntegral_congr_fun measurableSet_ball fun ζ hζ => ?_))⟩
  have h3 := hDW (ball_subset_closedBall hζ)
  rw [← hτ Φ _ _ hW hΦ hq hq1 _ h3]
  exact (discDensity_comp ((hΦ.contMDiffAt (hW.mem_nhds h3)).of_le (by simp))
    (hD.differentiable (by simp) ζ)).symm

/-- **Two paths with the same number of zeros in a disc**: the quotient of their parts `α` does not
turn round the origin on its boundary. -/
theorem IsWindingForm.hasLogOn_spinorInner (hz' : MonopoleFloer.IsSmoothFamily z')
    (hτ' : IsWindingForm he u v z' τ') {ζ w : ℂ} {r : ℝ} (hr : 0 < r)
    (hWw : ∀ w' ∈ closedBall w r, (ζ, w') ∈ W)
    (h : ∀ w' ∈ sphere w r, Φ (ζ, w') ∉ smallSet he u v z ∧ Φ (ζ, w') ∉ smallSet he u v z')
    (hττ : ∫ w' in ball 0 1, discDensity τ (fun w' => Φ (ζ, w + r * w')) w' =
      ∫ w' in ball 0 1, discDensity τ' (fun w' => Φ (ζ, w + r * w')) w') :
    HasLogOn (fun w' => spinorInner (direction he u (Φ (ζ, w')).2)
      (alphaPath he u v z' (Φ (ζ, w')).1 (Φ (ζ, w')).2)
      (alphaPath he u v z (Φ (ζ, w')).1 (Φ (ζ, w')).2)) (sphere w r) := by
  have hD : ContDiff ℝ ∞ fun w' : ℂ => (ζ, w + r * w') := by fun_prop
  have hDW : MapsTo (fun w' : ℂ => (ζ, w + r * w')) (closedBall 0 1) W := fun w' hw' => hWw _ (by
    rw [mem_closedBall, dist_self_add_left, norm_mul, norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hw'))
  have hDs (w' : ℂ) (hw' : ‖w'‖ = 1) : w + r * w' ∈ sphere w r := by
    rw [mem_sphere, dist_self_add_left, norm_mul, norm_real, Real.norm_of_nonneg hr.le, hw',
      mul_one]
  obtain ⟨ψ, hψ, h1, h2⟩ := hτ.exists_exp_eq hdir hn hv hz hW hΦ hq hv1 hq1 hD hDW
    fun w' hw' => (h _ (hDs w' hw')).1
  obtain ⟨χ, hχ, h3, h4⟩ := hτ'.exists_exp_eq hdir hn hv hz' hW hΦ hq hv1 hq1 hD hDW
    fun w' hw' => (h _ (hDs w' hw')).2
  refine hasLogOn_sphere (ψ := fun θ => χ θ + conj (ψ θ)) hr (by fun_prop) (fun θ => ?_) ?_
  · have h5 := hDW (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I θ).le)
    rw [exp_add, exp_conj, ← h1, ← h3]
    exact spinorInner_eq_mul (hn _) (hq1 _ h5).1 (hq1 _ h5).2 (imQ_mul_alphaPart (hv1 _ h5) (hn _))
      (imQ_mul_alphaPart (hv1 _ h5) (hn _))
  · have h5 : ∫ ζ' in ball 0 1, discDensity τ' (Φ ∘ fun w' => (ζ, w + r * w')) ζ' =
      ∫ ζ' in ball 0 1, discDensity τ (Φ ∘ fun w' => (ζ, w + r * w')) ζ' := hττ.symm
    rw [h5, ← h2] at h4
    have h6 := congrArg conj h2
    simp only [map_sub, map_mul, conj_I, conj_ofReal, Complex.conj_ofNat] at h6
    linear_combination h4 + h2 + h6

end SeibergWitten.LargeField
