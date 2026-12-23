/-
Small shifts in time of solutions near an approximate one.
-/
import Canon.Lemmas.SeibergWitten.LargeField.FrameEstimates
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockShift
import Canon.Lemmas.SeibergWitten.VortexSurface.GaugeVariation

/-!
# Setting the clock of a flow line

A flow line of the Seiberg-Witten equations that is near an approximate solution, after a change of
gauge, can be shifted a little in the time so that a clock shows the same time for both.

## Main result

* `SeibergWitten.VortexSurface.exists_shift_of_isClock`
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [T2Space Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Setting the clock**: a flow line near the pair `(A, φ)`, in the gauge given by `κ`, has a
small translate in the time for which the integral of the square of the norm against `b` is that of
`φ`. -/
theorem exists_shift_of_isClock (K : ℝ) : ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ρ ε : ℝ) (v : Y → Fin 3 → ℝ)
    (A φ : ℝ → Y → ℍ[ℝ]) (b κ : ℝ → Y → ℝ) (x : ℝ → MonopoleFloer.Field Y), 1 ≤ ρ → 0 ≤ ε →
      ε ≤ ε₀ → IsClock e K ρ φ b →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => κ p.1 p.2) →
      IsSmoothFamily x → (∀ t, timeDeriv 1 x t = -gradient he u (perturbation v 0 (ρ ^ 2)) (x t)) →
      (∀ t q, ‖φ t q‖ ≤ K * ρ ∧ ‖deriv (fun s => (x s).1 q) t‖ ≤ K * ρ ^ 2 ∧
        ‖deriv (fun s => (x s).2 q) t‖ ≤ K * ρ ^ 2 ∧
        ‖imQ ((x t).1 q) - 2 * pathGradient e κ t q - A t q‖ ≤ ε * ρ ∧
        ‖spinorSMul (direction he u q) (exp (κ t q * I)) ((x t).2 q) - φ t q‖ ≤ ε * ρ) →
      ∃ (s : ℝ) (A' φ' : ℝ → Y → ℍ[ℝ]),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A' p.1 p.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) ∧
        (∀ t q, ‖A' t q - A t q‖ ≤ C * ε * ρ ∧ ‖φ' t q - φ t q‖ ≤ C * ε * ρ ∧
          pathError he u (fun _ q => ρ ^ 2 • v q) A' φ' t q = 0) ∧
        ∫ p : ℝ × Y, b p.1 p.2 * ‖φ' p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)) =
          ∫ p : ℝ × Y, b p.1 p.2 * ‖φ p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)) ∧
        ∀ t, ((fun q => imPart (A' t q), φ' t) : MonopoleFloer.Field Y) =
          gaugeField he u (fun q => exp (κ t q * I)) (x (t + s)) := by
  obtain ⟨C, ε₀, hε₀, h1⟩ := IsClock.exists_integral_eq he K
  refine ⟨1 + 2 * (|K| * (2 * |C|)), ε₀ / 2, half_pos hε₀, fun ρ ε v A φ b κ x hρ hε hε' hb hφ hκ hx
    hflow h => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hn (q : Y) := direction_sq_add_sq_add_sq he u (hu0 q)
  have h2 (t s : ℝ) (q : Y) : ‖(x (t + s)).1 q - (x t).1 q‖ ≤ K * ρ ^ 2 * |s| ∧
      ‖(x (t + s)).2 q - (x t).2 q‖ ≤ K * ρ ^ 2 * |s| := by
    have h3 := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le (f := fun s => (x s).1 q)
      (fun t _ => IsSmoothFunctionFamily.differentiableAt (u := fun s => (x s).1) hx.1 q t)
      (fun t _ => (h t q).2.1) (Set.mem_univ t) (Set.mem_univ (t + s))
    have h4 := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le (f := fun s => (x s).2 q)
      (fun t _ => IsSmoothFunctionFamily.differentiableAt (u := fun s => (x s).2) hx.2 q t)
      (fun t _ => (h t q).2.2.1) (Set.mem_univ t) (Set.mem_univ (t + s))
    rw [add_sub_cancel_left, Real.norm_eq_abs] at h3 h4
    exact ⟨h3, h4⟩
  have h3 (t : ℝ) (q : Y) : |‖(x t).2 q‖ - ‖φ t q‖| ≤ ε * ρ := by
    have h4 := (abs_norm_sub_norm_le _ _).trans (h t q).2.2.2.2
    rwa [norm_spinorSMul (hn q) (norm_exp_ofReal_mul_I _)] at h4
  have h3' (t : ℝ) (q : Y) (s : ℝ) : |‖φ (t + s) q‖ - ‖φ t q‖| ≤ K * ρ ^ 2 * |s| + 2 * ε * ρ := by
    have h4 := abs_le.1 ((abs_norm_sub_norm_le _ _).trans (h2 t s q).2)
    have h5 := abs_le.1 (h3 t q)
    have h6 := abs_le.1 (h3 (t + s) q)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨s, hs, h4⟩ := h1 ρ (2 * ε)
    (∫ p : ℝ × Y, b p.1 p.2 * ‖φ p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e))) φ (fun t => (x t).2) b
    hρ (by positivity) (by linarith) hb hφ hx.2
    (fun t q => ⟨(h t q).1, (h3 t q).trans (by nlinarith), h3' t q⟩)
    (by rw [sub_self, abs_zero]; positivity)
  have hs' : K * ρ ^ 2 * |s| ≤ |K| * (2 * |C|) * ε * ρ := by
    have h5 : ρ * |s| ≤ 2 * |C| * ε := by
      have h6 := mul_le_mul_of_nonneg_left hs hρ0.le
      rw [mul_div_cancel₀ _ hρ0.ne'] at h6
      nlinarith [le_abs_self C]
    calc K * ρ ^ 2 * |s| ≤ |K| * ρ ^ 2 * |s| := by gcongr; exact le_abs_self K
      _ = |K| * (ρ * |s|) * ρ := by ring
      _ ≤ |K| * (2 * |C| * ε) * ρ := by gcongr
      _ = _ := by ring
  have hκ2 := contMDiff_pathGradient he hκ
  have hxs : IsSmoothFamily fun t => x (t + s) := by
    have h5 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun p : ℝ × Y => (p.1 + s, p.2) :=
      (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
    exact ⟨hx.1.comp h5, hx.2.comp h5⟩
  have hfs (t : ℝ) : timeDeriv 1 (fun t => x (t + s)) t =
      -gradient he u (fun _ => (ρ ^ 2 • v, 0)) (x (t + s)) := by
    have h5 : perturbation v 0 (ρ ^ 2) = fun _ => (ρ ^ 2 • v, 0) := funext fun x => by
      simp [perturbation]
      rfl
    rw [← h5, ← hflow, timeDeriv_one, timeDeriv_one]
    refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
    · exact deriv_comp_add_const (fun s => (x s).1 q) s t
    · exact deriv_comp_add_const (fun s => (x s).2 q) s t
  have h5 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => imQ ((x (p.1 + s)).1 p.2) := imQCLM.contMDiff.comp hxs.1
  have h6 : IsSmoothFamily fun t => gaugeField he u (fun q => exp (κ t q * I)) (x (t + s)) :=
    isSmoothFamily_gaugeField he hu hu0 hxs (G := fun t q => exp (κ t q * I))
      ((contDiff_exp.comp (ofRealCLM.contDiff.mul contDiff_const)).contMDiff.comp hκ)
      fun t q => norm_exp_ofReal_mul_I _
  have hsub (t : ℝ) (q : Y) (a b : ℍ[ℝ]) : spinorSMul (direction he u q) (exp (κ t q * I)) a -
      spinorSMul (direction he u q) (exp (κ t q * I)) b =
        spinorSMul (direction he u q) (exp (κ t q * I)) (a - b) := (sub_mul a b _).symm
  refine ⟨s, fun t q => imQ ((x (t + s)).1 q) - 2 * pathGradient e κ t q,
    fun t q => spinorSMul (direction he u q) (exp (κ t q * I)) ((x (t + s)).2 q), ?_, h6.2,
    fun t q => ⟨?_, ?_, ?_⟩, ?_, fun t => ?_⟩
  · simp only [two_mul]
    exact h5.sub (hκ2.add hκ2)
  · have h7 := norm_imQ_le_of_abs_le (w := (x (t + s)).1 q - (x t).1 q) fun k =>
      (norm_le_pi_norm _ k).trans (h2 t s q).1
    have h8 : imQ ((x (t + s)).1 q) - 2 * pathGradient e κ t q - A t q =
        imQ ((x (t + s)).1 q - (x t).1 q) +
          (imQ ((x t).1 q) - 2 * pathGradient e κ t q - A t q) := by
      rw [show imQ ((x (t + s)).1 q - (x t).1 q) = imQ ((x (t + s)).1 q) - imQ ((x t).1 q) from
        imQCLM.map_sub _ _]
      abel
    rw [h8]
    exact (norm_add_le _ _).trans (by linarith [(h t q).2.2.2.1])
  · have h7 := (norm_spinorSMul (hn q) (norm_exp_ofReal_mul_I (κ t q)) _).trans_le (h2 t s q).2
    rw [← hsub] at h7
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add h7 (h t q).2.2.2.2).trans ?_)
    have : 0 ≤ |K| * (2 * |C|) * ε * ρ := by positivity
    linarith
  · rw [pathError_gauge hu hu0 _ h5 hxs.2 hκ, pathError_eq_zero_of_flow hxs (hfs t)]
    exact congrArg (WithLp.toLp 2) (Prod.ext rfl (zero_mul _))
  · rw [← h4]
    simp only [norm_spinorSMul (hn _) (norm_exp_ofReal_mul_I _)]
  · refine Prod.ext ((gaugeField_exp_fst (IsSmoothFunctionFamily.contMDiff hκ t) _).trans
      (funext fun q => funext fun k => ?_)).symm rfl
    have h7 (a w : Fin 3 → ℝ) (r : ℝ) : imPart (imQ a - 2 * ((r : ℍ[ℝ]) + imQ w)) k =
        a k - 2 * w k := by
      rw [two_mul, two_mul]
      fin_cases k <;> simp [imPart, imQ_imI, imQ_imJ, imQ_imK]
    simp only [pathGradient_eq, h7]

end SeibergWitten.VortexSurface
