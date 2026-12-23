/-
Discs on which the part `α` of a path of spinors has no zeros.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.SeibergWitten.LargeField.WindingCount
import Canon.Lemmas.Virtual.Winding

/-!
# Zeros in discs

A section without zeros of a complex line bundle over a disc does not wind along the boundary. So
the part `α` of a path of spinors has a zero in each disc on which the number of its zeros is not
zero.

## Main result

* `SeibergWitten.LargeField.IsWindingForm.exists_alphaPath_eq_zero`
-/

open Complex EmbeddedContact Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y}
  {τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ} {c : (ℂ → ℝ × Y) → ℤ}

/-- **A disc with zeros**: if the number of zeros of `α` on a disc is not zero, it has a zero
there. -/
theorem IsWindingForm.exists_alphaPath_eq_zero
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hz : MonopoleFloer.IsSmoothFamily z) (hτ : IsWindingForm he u v z τ)
    (hc : IsCountingForm (smallSet he u v z) c τ) {D : ℂ → ℝ × Y}
    (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D)
    (hDZ : ∀ ζ, ‖ζ‖ = 1 → D ζ ∉ smallSet he u v z) (h0 : c D ≠ 0) :
    ∃ ζ ∈ closedBall (0 : ℂ) 1, alphaPath he u v z (D ζ).1 (D ζ).2 = 0 := by
  by_contra! h
  obtain ⟨q, hq, hq1⟩ := exists_section_of_disc (v := fun ζ => v (D ζ).2)
    (n := fun ζ => direction he u (D ζ).2) (hv.comp (contMDiff_snd.comp hD)).contDiff
    (hdir.comp (contMDiff_snd.comp hD)).contDiff (fun ζ => hv1 _) (fun ζ => hn _) 2
  have h2 : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  obtain ⟨ψ, hψ, h3, h4⟩ := hτ.discDensity_eq hdir hn hv hz hD isOpen_ball hq (fun _ _ => hv1 _)
    hq1 hDZ h2
  let Φ : ℂ × ℂ → ℝ × Y := fun p => D p.1
  let f (ζ : ℂ) : ℂ := lineCoordinate he u v z Φ (fun p => q p.1) (ζ, 0)
  have hf : ContinuousOn f (closedBall 0 1) := by
    have h5 := contDiffOn_lineCoordinate (he := he) (v := v) (Φ := Φ) (q := fun p => q p.1)
      (W := Prod.fst ⁻¹' ball 0 2) hdir (hD.comp contDiff_fst.contMDiff).contMDiffOn
      (hq.comp contDiffOn_fst fun _ h => h) hv hz
    exact h5.continuousOn.comp (Continuous.prodMk_left (0 : ℂ)).continuousOn fun ζ hζ => h2 hζ
  obtain ⟨g, hg, h5⟩ := ContinuousLog.hasLogOn_of_isCompact_convex (isCompact_closedBall (0 : ℂ) 1)
    (convex_closedBall _ _) hf fun ζ hζ => by
      rw [← norm_ne_zero_iff, norm_lineCoordinate hn hv1 (hq1 ζ (h2 hζ)), norm_ne_zero_iff]
      exact h ζ hζ
  have h6 (θ : ℝ) : exp (θ * I) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_exp_ofReal_mul_I]
  have h7 := Virtual.eq_of_exp_eq_one (g := fun θ : ℝ => ψ θ - g (exp (θ * I)))
    (hψ.sub (hg.comp_continuous (by fun_prop) h6)) (fun θ => by
      rw [exp_sub, ← (h5 _ (h6 θ)).symm.trans (h3 θ)]
      exact div_self (exp_ne_zero _)) (2 * Real.pi) 0
  have h8 : exp ((2 * Real.pi : ℝ) * I) = exp ((0 : ℝ) * I) := by simp
  rw [h8, sub_left_inj] at h7
  rw [h7, sub_self, zero_eq_mul, or_iff_right two_pi_I_ne_zero, ofReal_eq_zero] at h4
  exact h0 (by exact_mod_cast (hc.eq_integral D hD hDZ).trans h4)

end SeibergWitten.LargeField
