import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Small tilts of an embedded closed curve

Adding a small multiple of a function times a horizontal vector to an embedded closed curve keeps
it embedded.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Real

namespace Canon

/-- The curve tilted by the horizontal vector `v` along the function `h`. -/
def tilted (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (h : ℝ → ℝ) (v : ℝ × ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  γ t + h t • !₂[v.1, v.2, 0]

/-- Small tilts of an embedded closed curve are embedded. -/
theorem eventually_embedded_tilted {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hper : Periodic γ 1) (hreg : ∀ t, deriv γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → (s : UnitAddCircle) = t) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hhper : Periodic h 1) :
    ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), (∀ s t, tilted γ h v s = tilted γ h v t → (s : UnitAddCircle) = t) ∧
      ∀ t, deriv (tilted γ h v) t ≠ 0 := by
  set H : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun x =>
    γ x.2.2 + (x.2.1 * h x.2.2) • !₂[cos (2 * π * x.1), sin (2 * π * x.1), 0] with hH
  have hd : ContDiff ℝ ∞ fun l : ℝ => (!₂[cos (2 * π * l), sin (2 * π * l), 0] :
      EuclideanSpace ℝ (Fin 3)) := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp <;> fun_prop
  have hHs : ContDiff ℝ ∞ H := (hγ.comp (contDiff_snd.comp contDiff_snd)).add
    (((contDiff_fst.comp contDiff_snd).mul (hh.comp (contDiff_snd.comp contDiff_snd))).smul
      (hd.comp contDiff_fst))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_embedded_of_separating hHs
    (γ := γ) (fun l t => by simp [hH])
    (fun l _ s _ t => by simp [hH, hper t, hhper t]) hreg
    fun l _ t t' he hne => absurd (hinj t t' he) hne)
  refine Metric.eventually_nhds_iff.2 ⟨min r 1 / 2, by positivity, fun v hv => ?_⟩
  rw [dist_zero_right] at hv
  rcases eq_or_ne v 0 with rfl | hv0
  · have : tilted γ h 0 = γ := funext fun t => by ext j; fin_cases j <;> simp [tilted]
    rw [this]
    exact ⟨hinj, hreg⟩
  set z : ℂ := ⟨v.1, v.2⟩ with hz
  have hz0 : z ≠ 0 := fun e => hv0 (Prod.ext (by simpa [hz] using congrArg Complex.re e)
    (by simpa [hz] using congrArg Complex.im e))
  have hle : ‖z‖ ≤ 2 * ‖v‖ := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    simp only [hz, Prod.norm_def, Real.norm_eq_abs]
    linarith [le_max_left |v.1| |v.2|, le_max_right |v.1| |v.2|]
  set l := Int.fract (Complex.arg z / (2 * π)) with hl
  have hangle : 2 * π * l = Complex.arg z - ⌊Complex.arg z / (2 * π)⌋ * (2 * π) := by
    rw [hl, Int.fract]
    field_simp
  have hHv : (fun t => H (l, ‖z‖, t)) = tilted γ h v := funext fun t => by
    have h₁ : ‖z‖ * cos (2 * π * l) = v.1 := by
      rw [hangle, cos_sub_int_mul_two_pi, Complex.norm_mul_cos_arg]
    have h₂ : ‖z‖ * sin (2 * π * l) = v.2 := by
      rw [hangle, sin_sub_int_mul_two_pi, Complex.norm_mul_sin_arg]
    ext j
    fin_cases j <;> simp [hH, tilted, mul_right_comm _ (h t), h₁, h₂, mul_comm (h t)]
  obtain ⟨hi, hd'⟩ := hball (y := ‖z‖)
    (by rw [dist_zero_right, norm_norm]; linarith [min_le_left r 1])
    ⟨norm_pos_iff.2 hz0, by linarith [min_le_right r 1]⟩ l
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  exact ⟨fun s t e => hi s t (by simpa [← hHv] using e), fun t => hHv ▸ hd' t⟩

end Canon

end
