/-
Paths of pairs near a solution of the Seiberg-Witten equations, up to slow changes of gauge.
-/
import Canon.Lemmas.SeibergWitten.LargeField.FrameEstimates
import Canon.Lemmas.SeibergWitten.VortexLine.SolutionGauge
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine
import Canon.Lemmas.SeibergWitten.VortexSurface.Plane

/-!
# The phase of a path near a solution

Near an approximate solution of the Seiberg-Witten equations there is a solution. If slow changes of
gauge take a path of pairs near this solution, then a gauge transformation and a phase take it near
the approximate solution.

## Main result

* `SeibergWitten.VortexSurface.IsNearbyLine.exists_phase`
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- Curves in the circle that depend on a point have a phase. -/
private theorem exists_eq_mul_exp {γ : ℝ × Y → ℂ}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ γ) (h1 : ∀ p, ‖γ p‖ = 1) :
    ∃ l : ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => l p.1 p.2) ∧
      ∀ t q, γ (t, q) = γ (0, q) * exp (l t q * I) ∧
        |deriv (fun s => l s q) t| = ‖deriv (fun s => γ (s, q)) t‖ := by
  let c (t : ℝ) (q : Y) : ℝ := (deriv (fun s => γ (s, q)) t * conj (γ (t, q))).im
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2 :=
    imCLM.contMDiff.comp (contMDiff_bilin (.mul ℝ ℂ) (contMDiff_deriv_family
      (F := fun t q => γ (t, q)) hγ) ((conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ))
  let l (t : ℝ) (q : Y) : ℝ := t * ∫ s in (0 : ℝ)..1, c (t * s) q
  have hl (t : ℝ) (q : Y) : HasDerivAt (fun t => l t q) (c t q) t := by
    have h2 : Continuous fun s => c s q :=
      hc.continuous.comp (continuous_id.prodMk continuous_const)
    refine (intervalIntegral.integral_hasDerivAt_right (h2.intervalIntegrable 0 t)
      (h2.stronglyMeasurableAtFilter _ _) h2.continuousAt).congr_of_eventuallyEq
        (.of_forall fun t => ?_)
    simpa [l] using intervalIntegral.smul_integral_comp_mul_left (f := fun s => c s q) (a := 0)
      (b := 1) (c := t)
  have hγd (t : ℝ) (q : Y) : HasDerivAt (fun s => γ (s, q)) (γ (t, q) * (c t q * I)) t := by
    have h2 : HasDerivAt (fun s => γ (s, q)) (deriv (fun s => γ (s, q)) t) t :=
      ((hγ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
        t).hasDerivAt
    have h3 := h2.norm_sq
    simp only [h1, one_pow] at h3
    have h4 := h3.unique (hasDerivAt_const t 1)
    rw [Complex.inner, mul_eq_zero, or_iff_right two_ne_zero] at h4
    have h5 : deriv (fun s => γ (s, q)) t * conj (γ (t, q)) = c t q * I :=
      Complex.ext (by simpa using h4) (by simp [c])
    have h6 : conj (γ (t, q)) * γ (t, q) = 1 := by
      rw [conj_mul', h1, ofReal_one, one_pow]
    rwa [← h5, mul_comm, mul_assoc, h6, mul_one]
  have hE (t : ℝ) (q : Y) : γ (t, q) = γ (0, q) * exp (l t q * I) := by
    have h2 (s : ℝ) : HasDerivAt (fun s => γ (s, q) * exp (-(l s q * I))) 0 s := by
      have h3 : HasDerivAt (fun s => exp (-(l s q * I))) (exp (-(l s q * I)) * -(c s q * I)) s :=
        ((hl s q).ofReal_comp.mul_const I).neg.cexp
      exact ((hγd s q).mul h3).congr_deriv (by ring)
    have h3 := is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt) (fun s => (h2 s).deriv)
      t 0
    have h4 : l 0 q = 0 := zero_mul _
    rw [h4, ofReal_zero, zero_mul, neg_zero, exp_zero, mul_one] at h3
    rw [← h3, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  refine ⟨l, contMDiff_fst.mul (contMDiff_integral_scaled hc), fun t q => ⟨hE t q, ?_⟩⟩
  rw [(hl t q).deriv, (hγd t q).deriv, norm_mul, h1, one_mul, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_eq_abs]

variable [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **Paths near a solution** up to slow changes of gauge are near the approximate solution next to
it, up to a gauge transformation and a phase. -/
theorem IsNearbyLine.exists_phase (hu0 : ∀ x, u x ≠ 0) {v m w : ℝ → Y → Fin 3 → ℝ} {τ ρ : ℝ}
    {χ : ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {x y : ℝ → MonopoleFloer.Field Y}
    (hx : IsNearbyLine he u v m τ ρ χ w A φ V x) {ε : ℝ} {γ : ℝ × Y → ℂ}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ γ) (h : ∀ t q, ‖γ (t, q)‖ = 1 ∧
      ‖deriv (fun s => γ (s, q)) t‖ ≤ ε ∧
        let a := MonopoleFloer.gaugeField he u (fun q => γ (t, q)) (y t)
        ‖a.1 q - (x t).1 q‖ ≤ ε ∧ ‖a.2 q - (x t).2 q‖ ≤ ε) :
    ∃ g ∈ gaugeGroup Y, ∃ κ : ℝ → Y → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => κ p.1 p.2) ∧ ∀ t q,
        let a := MonopoleFloer.gaugeField he u g (y t)
        ‖imQ (a.1 q) - 2 * pathGradient e κ t q - A t q‖ ≤ 5 * (ε + ρ ^ (1 / 2 + τ)) ∧
          ‖spinorSMul (direction he u q) (exp (κ t q * I)) (a.2 q) - φ t q‖ ≤
            5 * (ε + ρ ^ (1 / 2 + τ)) := by
  obtain ⟨θ, g₀, hg₀, hθ, hθd, hz⟩ := hx.exists_gauge
  obtain ⟨l, hl, hl1⟩ := exists_eq_mul_exp hγ fun p => (h p.1 p.2).1
  have hg : (fun q => γ (0, q)) ∈ gaugeGroup Y :=
    ⟨hγ.comp (contMDiff_const.prodMk contMDiff_id), fun q => (h 0 q).1⟩
  have hg' := mul_mem_gaugeGroup hg (inv_mem_gaugeGroup hg₀)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ → Y → ℝ, ∀ t q, κ t q = l t q - θ t q := ⟨_, fun _ _ => rfl⟩
  have hκ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => κ p.1 p.2 :=
    (hl.sub hθ).congr fun p => hκ _ _
  refine ⟨_, hg', κ, hκ', fun t q => ?_⟩
  have hexp {f : ℝ → Y → ℝ}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f p.1 p.2) :
      (fun q => exp (f t q * I)) ∈ gaugeGroup Y := by
    simpa using exp_mem_gaugeGroup (IsSmoothFunctionFamily.contMDiff hf t) 1
  have hk := mul_mem_gaugeGroup (hexp hθ) hg₀
  set Φ : MonopoleFloer.Field Y :=
    (fun y => imPart (A t y - 2 * star (V t y).fst), fun y => φ t y + (V t y).snd) with hΦ
  set a := MonopoleFloer.gaugeField he u (fun q => γ (0, q) * (g₀ q)⁻¹) (y t) with ha
  set b := MonopoleFloer.gaugeField he u (fun q => exp (κ t q * I)) a with hb
  have h1 : x t = MonopoleFloer.gaugeField he u (fun q => exp (θ t q * I) * g₀ q) Φ := by
    rw [hz, gaugeField_gaugeField hu0 hg₀ (hexp hθ)]
  have h2 : MonopoleFloer.gaugeField he u (fun q => γ (t, q)) (y t) =
      MonopoleFloer.gaugeField he u (fun q => exp (θ t q * I) * g₀ q) b := by
    rw [hb, ha, gaugeField_gaugeField hu0 hk (hexp hκ'),
      gaugeField_gaugeField hu0 (mul_mem_gaugeGroup (hexp hκ') hk) hg']
    congr 1
    funext q
    have h3 : exp (l t q * I) = exp (κ t q * I) * exp (θ t q * I) := by
      rw [← exp_add, hκ]
      push_cast
      ring_nf
    have h4 : g₀ q ≠ 0 := norm_ne_zero_iff.1 (by simp [hg₀.2 q])
    rw [(hl1 t q).1, h3]
    field_simp
  obtain ⟨-, h3, h4, h5⟩ := h t q
  rw [h1, h2] at h4 h5
  have hn := direction_sq_add_sq_add_sq he u (hu0 q)
  have h6 : ‖b.1 q - Φ.1 q‖ ≤ ε := by
    refine le_of_eq_of_le (congrArg norm (funext fun j => ?_)) h4
    simp [MonopoleFloer.gaugeField]
  have h7 : ‖b.2 q - Φ.2 q‖ ≤ ε := by
    rw [← norm_spinorSMul hn (hk.2 q)]
    exact le_of_eq_of_le (congrArg norm (sub_mul _ _ _)) h5
  have h8 (j : Fin 3) : b.1 q j = a.1 q j - 2 * frameDeriv e j (κ t) q := by
    simpa [mul_comm I] using gaugeField_exp_fst_sub (he := he) (u := u)
      (IsSmoothFunctionFamily.contMDiff hκ' t) a 0 q j
  have h9 := hx.norm_le t q
  have h10 : deriv (fun s => κ s q) t = deriv (fun s => l s q) t - deriv (fun s => θ s q) t := by
    simp only [hκ]
    exact deriv_fun_sub (IsSmoothFunctionFamily.differentiableAt hl q t)
      (IsSmoothFunctionFamily.differentiableAt hθ q t)
  have h11 : imQ (a.1 q) - 2 * pathGradient e κ t q - A t q = imQ (b.1 q - Φ.1 q) -
      2 * ((deriv (fun s => l s q) t : ℝ) : ℍ[ℝ]) - 2 * star (V t q).fst := by
    have h12 : A t q - 2 * star (V t q).fst =
        ((2 * deriv (fun s => θ s q) t : ℝ) : ℍ[ℝ]) + imQ (Φ.1 q) := by
      rw [imQ_imPart, hθd, mul_div_cancel₀ _ two_ne_zero, Quaternion.re_add_im]
    have h13 (k) : (b.1 q - Φ.1 q) k = a.1 q k - 2 * frameDeriv e k (κ t) q - Φ.1 q k :=
      congrArg (· - Φ.1 q k) (h8 k)
    rw [eq_sub_iff_add_eq, sub_add, h12, pathGradient_eq, h10]
    simp only [two_mul]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, h13] <;> ring
  have h12 : spinorSMul (direction he u q) (exp (κ t q * I)) (a.2 q) - φ t q =
      b.2 q - Φ.2 q + (V t q).snd := by
    change _ = b.2 q - (φ t q + (V t q).snd) + (V t q).snd
    rw [sub_add_eq_sub_sub, sub_add_cancel]
    rfl
  have h13 := norm_imQ_le_of_abs_le fun k => (norm_le_pi_norm (b.1 q - Φ.1 q) k).trans h6
  have h14 := WithLp.norm_fst_le _ (V t q)
  have h15 := WithLp.norm_snd_le _ (V t q)
  have h16 := norm_nonneg (V t q)
  constructor
  · rw [h11]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    have h17 : ‖(2 : ℍ[ℝ])‖ = 2 := (Quaternion.norm_coe 2).trans abs_two
    rw [norm_mul, norm_mul, Quaternion.norm_coe, Real.norm_eq_abs, (hl1 t q).2, norm_star, h17]
    linarith [norm_nonneg (deriv (fun s => γ (s, q)) t)]
  · rw [h12]
    refine (norm_add_le _ _).trans ?_
    linarith [norm_nonneg (b.2 q - Φ.2 q)]

end SeibergWitten.VortexSurface
