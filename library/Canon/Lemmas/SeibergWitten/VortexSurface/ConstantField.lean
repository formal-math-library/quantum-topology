/-
The explicit field along a holomorphic curve, stopped at late times.
-/
import Canon.Lemmas.Analysis.DecayInequality
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldGluing
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldSize
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldStrength
import Canon.Lemmas.SeibergWitten.VortexSurface.LateField
import Canon.Lemmas.SeibergWitten.VortexSurface.SteadyEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.StoppingClock

/-!
# The explicit field with constant ends

The vortex along a normal section that converges exponentially at both ends is nearly constant at
late times. With a clock that stops at the time `ρ ^ τ` one obtains a field that is constant there,
and whose error in the Seiberg-Witten equations is no larger. The perturbation may turn and change
its length, if it comes to rest at both ends as well.

## Main results

* `SeibergWitten.VortexSurface.exists_clock_stop`: clocks that stop change slow paths little.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_norm_vortexForm_sub_le`: the vortex at late
  times.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_constant_ends`: the field with constant ends.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Powers are smaller than exponentials of powers. -/
private theorem eventually_pow_mul_exp_le {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (n : ℕ) :
    ∀ᶠ ρ : ℝ in atTop, ρ ^ n * Real.exp (-(δ * (ρ ^ τ - 1))) ≤ 1 := by
  have h1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n / τ) δ hδ).comp
    (tendsto_rpow_atTop hτ)).const_mul (Real.exp δ)
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_le_const zero_lt_one, eventually_gt_atTop 0] with ρ h2 hρ
  refine le_trans (le_of_eq ?_) h2
  rw [Function.comp_apply, ← Real.rpow_mul hρ.le, mul_div_cancel₀ _ hτ.ne', Real.rpow_natCast,
    mul_left_comm, ← Real.exp_add]
  ring_nf

section Clock

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {F : ℝ → W}

/-- Paths with exponentially small velocity are nearly constant. -/
private theorem norm_sub_le_exp {C δ : ℝ} (hδ : 0 < δ) (hF : Differentiable ℝ F)
    (h : ∀ t, ‖deriv F t‖ ≤ C * Real.exp (-(δ * |t|))) {R ς t t' : ℝ} (hR : 0 ≤ R)
    (hς : ς = 1 ∨ ς = -1) (ht : R ≤ ς * t) (ht' : R ≤ ς * t') :
    ‖F t - F t'‖ ≤ 2 * C / δ * Real.exp (-(δ * R)) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  have h1 : |ς| = 1 ∧ ς * ς = 1 := by rcases hς with rfl | rfl <;> simp
  obtain ⟨L, -, hL⟩ := DecayInequality.exists_limit_of_deriv_exp_bound (c := fun s => F (ς * s))
    (c' := fun s => ς • deriv F (ς * s)) (T := 0) (C := C) hδ
    (fun s _ => (((hF _).hasDerivAt.scomp s ((hasDerivAt_id s).const_mul ς)).congr_deriv
      (by simp)).hasDerivWithinAt)
    (hF.continuous.comp (continuous_const.mul continuous_id)).continuousOn fun s hs => by
      rw [norm_smul, Real.norm_eq_abs, h1.1, one_mul]
      simpa [abs_mul, h1.1, abs_of_nonneg hs] using h (ς * s)
  have h2 {t : ℝ} (ht : R ≤ ς * t) : ‖F t - L‖ ≤ C / δ * Real.exp (-(δ * R)) := by
    have h3 := hL (ς * t) (hR.trans ht)
    rw [← mul_assoc, h1.2, one_mul, neg_mul] at h3
    refine h3.trans ?_
    gcongr
  calc _ ≤ ‖F t - L‖ + ‖F t' - L‖ := by
        rw [← sub_sub_sub_cancel_right _ _ L]
        exact norm_sub_le _ _
    _ ≤ _ := (add_le_add (h2 ht) (h2 ht')).trans_eq (by ring)

/-- Paths with exponentially small velocity change little if the clock stops. -/
private theorem norm_comp_sub_le {ψ : ℝ → ℝ} {K R : ℝ} (hR : 0 ≤ R) (hψ : ∀ t, |t| ≤ R → ψ t = t)
    (hψ1 : ∀ ς : ℝ, ς = 1 ∨ ς = -1 → ∀ t, R ≤ ς * t → R ≤ ς * ψ t)
    (hψ2 : ∀ t, |deriv ψ t - 1| ≤ K) {C δ : ℝ} (hδ : 0 < δ)
    (hF : Differentiable ℝ F) (h : ∀ t, ‖deriv F t‖ ≤ C * Real.exp (-(δ * |t|))) (t : ℝ) :
    ‖F (ψ t) - F t‖ ≤ 2 * C / δ * Real.exp (-(δ * R)) ∧
      |deriv ψ t - 1| * ‖deriv F (ψ t)‖ ≤ K * (C * Real.exp (-(δ * R))) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ2 0)
  rcases lt_or_ge |t| R with ht | ht
  · have h1 : ψ =ᶠ[𝓝 t] id :=
      (continuous_abs.continuousAt.eventually_lt_const ht).mono fun s hs => hψ s hs.le
    rw [h1.deriv_eq, deriv_id, sub_self, abs_zero, zero_mul, hψ t ht.le, sub_self, norm_zero]
    exact ⟨by positivity, by positivity⟩
  · obtain ⟨ς, hς, hςt⟩ : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ R ≤ ς * t := by
      rcases le_abs.1 ht with h1 | h1
      · exact ⟨1, .inl rfl, by rwa [one_mul]⟩
      · exact ⟨-1, .inr rfl, by rwa [neg_one_mul]⟩
    have h1 := hψ1 ς hς t hςt
    have h2 : R ≤ |ψ t| := by
      rcases hς with rfl | rfl
      · exact h1.trans ((one_mul _).trans_le (le_abs_self _))
      · exact h1.trans ((neg_one_mul _).trans_le (neg_le_abs _))
    refine ⟨norm_sub_le_exp hδ hF h hR hς h1 hςt, mul_le_mul (hψ2 t) ((h _).trans ?_)
      (norm_nonneg _) hK⟩
    gcongr

end Clock

/-- A clock that stops is slow. -/
private theorem abs_clock_le {ψ : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hψ : ∀ t, |t| ≤ R → ψ t = t)
    (hψ1 : ∀ ς : ℝ, ς = 1 ∨ ς = -1 → ∀ t, R ≤ ς * t → R ≤ ς * ψ t ∧ ς * ψ t ≤ ς * t) (t : ℝ) :
    |ψ t| ≤ |t| ∧ 0 ≤ ψ t * t := by
  rcases le_total |t| R with ht | ht
  · rw [hψ t ht]
    exact ⟨le_rfl, mul_self_nonneg t⟩
  · rcases le_abs.1 ht with h1 | h1
    · obtain ⟨h2, h3⟩ := hψ1 1 (.inl rfl) t (by rwa [one_mul])
      simp only [one_mul] at h2 h3
      have h4 := hR.trans h2
      exact ⟨abs_le_abs_of_nonneg h4 h3, mul_nonneg h4 (h4.trans h3)⟩
    · obtain ⟨h2, h3⟩ := hψ1 (-1) (.inr rfl) t (by rwa [neg_one_mul])
      simp only [neg_one_mul] at h2 h3
      have h4 := hR.trans h2
      rw [← abs_neg, ← abs_neg t, ← neg_mul_neg]
      exact ⟨abs_le_abs_of_nonneg h4 h3, mul_nonneg h4 (h4.trans h3)⟩

/-- **Clocks that stop** at the times `ρ ^ τ` and `- ρ ^ τ` change slow paths little. -/
theorem exists_clock_stop {τ : ℝ} (hτ : 0 < τ) : ∃ K : ℝ, ∀ C δ : ℝ, 0 < δ →
    ∀ᶠ ρ : ℝ in atTop, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ ς : ℝ, ς = 1 ∨ ς = -1 → ∀ t, ρ ^ τ ≤ t → ψ (ς * t) = ς * (ρ ^ τ - 1)) ∧
      (∀ t, |ψ t| ≤ |t| ∧ 0 ≤ ψ t * t ∧ |deriv ψ t - 1| ≤ K) ∧
      ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {F : ℝ → W},
        Differentiable ℝ F → (∀ t, ‖deriv F t‖ ≤ C * ρ ^ 3 * Real.exp (-(δ * |t|))) → ∀ t,
          ‖F (ψ t) - F t‖ ≤ 2 * C / δ / ρ ^ 3 ∧
            |deriv ψ t - 1| * ‖deriv F (ψ t)‖ ≤ K * C / ρ ^ 3 := by
  obtain ⟨K, hK⟩ := exists_clock
  refine ⟨K, fun C δ hδ => ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_pow_mul_exp_le hτ hδ 6] with ρ hρ1 hρ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  have hR : 0 ≤ ρ ^ τ - 1 := sub_nonneg.2 (Real.one_le_rpow hρ1 hτ.le)
  obtain ⟨ψ, hψ, hψ1, hψ2, hψ3⟩ := hK (ρ ^ τ - 1) hR
  refine ⟨ψ, hψ, fun ς hς t ht => ?_, fun t => ?_, fun {W} _ _ _ F hF h t => ?_⟩
  · have h6 : ς * ς = 1 := by rcases hς with rfl | rfl <;> simp
    have h7 := (hψ2 ς hς (ς * t) (by rw [← mul_assoc, h6]; linarith)).2.2
      (by rw [← mul_assoc, h6]; linarith)
    rw [← h7, ← mul_assoc, h6, one_mul]
  · obtain ⟨h1, h2⟩ := abs_clock_le hR hψ1
      (fun ς hς t ht => ⟨(hψ2 ς hς t ht).1, (hψ2 ς hς t ht).2.1⟩) t
    exact ⟨h1, h2, (hψ3 t).1⟩
  · have hC : 0 ≤ C := by
      have h1 := (norm_nonneg _).trans (h 0)
      exact nonneg_of_mul_nonneg_left (h1.trans_eq (mul_assoc _ _ _)) (by positivity)
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hψ3 0).1
    obtain ⟨h1, h2⟩ := norm_comp_sub_le hR hψ1 (fun ς hς t ht => (hψ2 ς hς t ht).1)
      (fun t => (hψ3 t).1) hδ hF h t
    have h3 : ρ ^ 3 * Real.exp (-(δ * (ρ ^ τ - 1))) ≤ 1 / ρ ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      exact hρ.trans_eq' (by ring)
    constructor
    · calc _ ≤ 2 * C / δ * (ρ ^ 3 * Real.exp (-(δ * (ρ ^ τ - 1)))) := h1.trans_eq (by ring)
        _ ≤ 2 * C / δ * (1 / ρ ^ 3) := by gcongr
        _ = _ := by ring
    · calc _ ≤ K * C * (ρ ^ 3 * Real.exp (-(δ * (ρ ^ τ - 1)))) := h2.trans_eq (by ring)
        _ ≤ K * C * (1 / ρ ^ 3) := by gcongr
        _ = _ := by ring

/-- The correction of a spinor is small, and so is its velocity. -/
private theorem norm_correction_le {D ρ k t : ℝ} (hD : 0 ≤ D) (hρ : 1 ≤ ρ) (hk : 0 ≤ k)
    (hkD : k ≤ D) {g q : ℝ → ℍ[ℝ]} (hg : DifferentiableAt ℝ g t) (hq : DifferentiableAt ℝ q t)
    (h1 : ‖g t‖ ≤ D * ρ) (h2 : ‖q t‖ ≤ D) (h3 : ‖deriv q t‖ ≤ D) (h4 : k * ‖deriv g t‖ ≤ D * ρ⁻¹) :
    ‖(ρ ^ 2)⁻¹ • (q t * g t)‖ ≤ D ^ 2 * ρ⁻¹ ∧
      k * ‖deriv (fun s => g s - (ρ ^ 2)⁻¹ • (q s * g s)) t‖ ≤ (D + D ^ 2 + D ^ 3) * ρ⁻¹ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have h5 : ‖(ρ ^ 2)⁻¹‖ = (ρ ^ 2)⁻¹ := Real.norm_of_nonneg (by positivity)
  constructor
  · rw [norm_smul, norm_mul, h5]
    calc _ ≤ (ρ ^ 2)⁻¹ * (D * (D * ρ)) := by gcongr
      _ = _ := by field_simp
  · have h6 : ‖deriv (fun s => g s - (ρ ^ 2)⁻¹ • (q s * g s)) t‖ ≤
        ‖deriv g t‖ + (ρ ^ 2)⁻¹ * (D * (D * ρ) + D * ‖deriv g t‖) := by
      rw [deriv_fun_sub hg ((hq.fun_mul hg).fun_const_smul _),
        deriv_fun_const_smul _ (hq.fun_mul hg), deriv_fun_mul hq hg]
      refine norm_sub_le_of_le le_rfl ?_
      rw [norm_smul, h5]
      gcongr
      exact norm_add_le_of_le ((norm_mul _ _).trans_le (by gcongr))
        ((norm_mul _ _).trans_le (by gcongr))
    have h7 : ρ⁻¹ ≤ ρ := (inv_le_one_of_one_le₀ hρ).trans hρ
    calc _ ≤ k * (‖deriv g t‖ + (ρ ^ 2)⁻¹ * (D * (D * ρ) + D * ‖deriv g t‖)) := by gcongr
      _ = k * ‖deriv g t‖ + (ρ ^ 2)⁻¹ * (k * (D * (D * ρ)) + D * (k * ‖deriv g t‖)) := by ring
      _ ≤ D * ρ⁻¹ + (ρ ^ 2)⁻¹ * (D * (D * (D * ρ)) + D * (D * ρ)) :=
        add_le_add h4 (mul_le_mul_of_nonneg_left (add_le_add (by gcongr) (mul_le_mul_of_nonneg_left
          (h4.trans (mul_le_mul_of_nonneg_left h7 hD)) hD)) (by positivity))
      _ = _ := by
        field_simp
        ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ}

/-- A normal section with ends comes to rest, with its first order data. -/
theorem IsNormalSection.isSteady {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
    (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) {w w' : Fin 3 → Y → ℍ[ℝ]}
    (hw : ∀ j, HasEnd e (w j) (fun s => ![σ, P, B] j (-s)) ∧ HasEnd e (w' j) (![σ, P, B] j))
    (j : Fin 3) : IsSteady e (![σ, P, B] j) := by
  refine HasBoundedDerivs.isSteady he ?_ (hw j).1 (hw j).2
  fin_cases j
  · exact ⟨hσ.contMDiff, fun l => (hσ.exists_norm_le l).imp fun C h t y => (h t y).1⟩
  · exact ⟨hσ.contMDiff_form, fun l => (hσ.exists_norm_le l).imp fun C h t y => (h t y).2.1⟩
  · exact ⟨hσ.contMDiff_spinor, fun l => (hσ.exists_norm_le l).imp fun C h t y => (h t y).2.2⟩

section Fixed

variable [CompactSpace Y] (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℝ} (hf : IsProfile κ f) {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
  (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) {w w' : Fin 3 → Y → ℍ[ℝ]}
  (hw : ∀ j, HasEnd e (w j) (fun s => ![σ, P, B] j (-s)) ∧ HasEnd e (w' j) (![σ, P, B] j))
include hn hn1 hv hv1 hκ hf hσ hw

/-- **The explicit field at late times** is nearly constant. -/
theorem IsNormalSection.exists_norm_vortexForm_sub_le :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ (ρ R ς t t' : ℝ) (y : Y), 1 ≤ ρ → 0 ≤ R → ς = 1 ∨ ς = -1 → R ≤ ς * t →
      R ≤ ς * t' → ‖vortexForm he u (fun _ => v) f ρ P σ t y -
          vortexForm he u (fun _ => v) f ρ P σ t' y‖ ≤ C * ρ ^ 3 * Real.exp (-(δ * R)) ∧
        ‖vortexSpinor κ f ρ σ B t y - vortexSpinor κ f ρ σ B t' y‖ ≤
          C * ρ ^ 3 * Real.exp (-(δ * R)) := by
  obtain ⟨C, δ, hδ, h⟩ := hσ.exists_norm_deriv_vortexForm_le hn hn1 (fun _ => hv1) hκ hf
    (.const he hv) (hσ.isSteady hw)
  refine ⟨2 * C / δ, δ, hδ, fun ρ R ς t t' y hρ hR hς ht ht' => ?_⟩
  have h1 := contMDiff_vortexForm_vortexSpinor (κ := κ) hf (zero_lt_one.trans_le hρ) hn hn1
    (hv.comp contMDiff_snd) (fun _ => hv1) hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor
    hσ.imQ_mul
  have h2 := norm_sub_le_exp hδ (fun t => IsSmoothFunctionFamily.differentiableAt h1.1 y t)
    (fun t => (h ρ hρ t y).1) hR hς ht ht'
  have h3 := norm_sub_le_exp hδ (fun t => IsSmoothFunctionFamily.differentiableAt h1.2 y t)
    (fun t => (h ρ hρ t y).2) hR hς ht ht'
  exact ⟨h2.trans_eq (by ring), h3.trans_eq (by ring)⟩

end Fixed

variable {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {m κ : ℝ}

include he in
/-- The correction of the spinor of a vortex for a perturbation of variable length. -/
private theorem exists_correction (hv : HasBoundedDerivs e v) (hμ : HasBoundedDerivs e μ)
    (hm : 0 < m) (hμm : ∀ t y, m ≤ μ t y) {c b : ℝ → Y → Fin 3 → ℝ} (hc : HasBoundedDerivs e c)
    (hb : HasBoundedDerivs e b) : ∃ q : ℝ → Y → ℍ[ℝ], HasBoundedDerivs e q ∧
      ∀ (ρ : ℝ) (φ : ℝ → Y → ℍ[ℝ]), (fun t y => √(μ t y) • correctedSpinor κ ρ v
        (fun s z => (μ s z)⁻¹ • (c s z - b s z)) φ t y) =
          fun t y => √(μ t y) • φ t y - (ρ ^ 2)⁻¹ • (q t y * (√(μ t y) • φ t y)) := by
  refine ⟨fun t y => (4 * κ)⁻¹ • (imQ ((μ t y)⁻¹ • (c t y - b t y)) * imQ (v t y)), ?_,
    fun ρ φ => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun x : (ℝ × ((Fin 3 → ℝ) × (Fin 3 → ℝ))) × (Fin 3 → ℝ) =>
        x.1.1 • (x.1.2.1 - x.1.2.2) := by fun_prop
    exact (((hμ.comp_of_pos (he := he) hm hμm (F := fun x => x⁻¹) (contDiffOn_id.inv fun x hx =>
      (Set.mem_Ioi.1 hx).ne')).prodMk he (hc.prodMk he hb)).prodMk he hv).comp he
        (((imQCLM.contDiff.comp h1).mul (imQCLM.contDiff.comp contDiff_snd)).const_smul (4 * κ)⁻¹)
  · funext t y
    rw [correctedSpinor, smul_sub, mul_inv]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    ring_nf

/-- The error after a change of time, for a perturbation that changes little. -/
private theorem norm_pathError_comp_add_le {w : ℝ → Y → Fin 3 → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {ψ : ℝ → ℝ}
    (hψ : Differentiable ℝ ψ) (hA : IsSmoothFunctionFamily A) (hφ : IsSmoothFunctionFamily φ)
    {t r : ℝ} {y : Y} (h : ‖imQ (w t y) - imQ (w (ψ t) y)‖ ≤ 2 * r) :
    ‖pathError he u w (fun t => A (ψ t)) (fun t => φ (ψ t)) t y‖ ≤
      ‖pathError he u w A φ (ψ t) y‖ + (|deriv ψ t - 1| * ‖deriv (fun s => A s y) (ψ t)‖ +
        |deriv ψ t - 1| * ‖deriv (fun s => φ s y) (ψ t)‖) + r := by
  have h1 : pathError he u w (fun t => A (ψ t)) (fun t => φ (ψ t)) t y =
      pathError he u (fun _ => w (ψ t)) (fun t => A (ψ t)) (fun t => φ (ψ t)) t y +
        WithLp.toLp 2 ((1 / 2 : ℝ) • (imQ (w t y) - imQ (w (ψ t) y)), 0) := by
    rw [pathError, pathError, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero, ← smul_add,
      add_add_sub_cancel]
  rw [h1, ← mul_add]
  refine norm_add_le_of_le (norm_pathError_comp_le (hψ t) (hA.mdifferentiable (by simp) _)
    (hφ.mdifferentiable (by simp) _)) ((WithLp.norm_toLp_fst 2 _ _ _).trans_le ?_)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

variable [CompactSpace Y] [T2Space Y]
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hκ : 0 < κ) (hv : IsSteady e v)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hμ : IsSteady e μ) (hm : 0 < m) (hμm : ∀ t y, m ≤ μ t y)
  {f : ℂ → ℝ} (hf : IsProfile κ f) {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
  (hσ : IsNormalSection he u v Ω σ P B) (hσP : ∀ j, IsSteady e (![σ, P, B] j))
include hn hn1 hκ hv hv1 hμ hm hμm hf hσ hσP

/-- The explicit field for a perturbation of variable length, and its velocity. -/
private theorem IsNormalSection.exists_norm_deriv_strength_le : ∃ C δ : ℝ, 0 < δ ∧
    ∀ ρ, 1 ≤ ρ → (IsSmoothFunctionFamily fun t y =>
        vortexForm he u v f ρ P σ t y + strengthForm e v μ t y) ∧
      (IsSmoothFunctionFamily fun t y => √(μ t y) • vortexSpinor κ f ρ σ B t y) ∧
      ∀ t y, (‖vortexForm he u v f ρ P σ t y + strengthForm e v μ t y‖ ≤ C * ρ ∧
        ‖√(μ t y) • vortexSpinor κ f ρ σ B t y‖ ≤ C * ρ) ∧
      ‖deriv (fun s => vortexForm he u v f ρ P σ s y + strengthForm e v μ s y) t‖ ≤
          C * ρ ^ 3 * Real.exp (-(δ * |t|)) ∧
        ‖deriv (fun s => √(μ s y) • vortexSpinor κ f ρ σ B s y) t‖ ≤
          C * ρ ^ 3 * Real.exp (-(δ * |t|)) := by
  obtain ⟨N, hN⟩ := hμ.exists_norm_le []
  have hcomp {F : ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (Ioi 0)) : IsSteady e fun t y => F (μ t y) :=
    hμ.comp he isOpen_Ioi hF (isCompact_Icc (a := m) (b := N)) (fun x hx => hm.trans_le hx.1)
      fun t y => ⟨hμm t y, (le_abs_self _).trans (hN t y)⟩
  have hs := hcomp (F := Real.sqrt) fun x hx =>
    (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  have hS : IsSteady e (strengthForm e v μ) := (hv.clm he imQCLM).mul he (.sum he _ fun k =>
    ((hcomp (contDiffOn_id.log fun x hx => (ne_of_gt hx))).pathDeriv he k).smul he
      (.const he contMDiff_const))
  obtain ⟨C₂, δ₂, hδ₂, h2⟩ := hσ.exists_norm_deriv_vortexForm_le hn hn1 hv1 hκ hf hv hσP
  obtain ⟨⟨C, δ⟩, ⟨hC₂, hδ, hδ'⟩, ⟨-, h3⟩, -, h4⟩ :=
    (((eventually_ge_atTop |C₂|).prod_mk (Ioo_mem_nhdsGT hδ₂)).and
      (hS.eventually_norm_deriv_le.and hs.eventually_norm_deriv_le)).exists
  dsimp only at hC₂ hδ hδ' h3 h4
  obtain ⟨C₄, h7⟩ := hσ.exists_norm_vortex_le hn hn1 hv.contMDiff hv.exists_norm_le hv1 hκ hf
  obtain ⟨S₀, hS₀⟩ := hS.exists_norm_le []
  obtain ⟨s₀, hs₀⟩ := hs.exists_norm_le []
  obtain ⟨D, hD⟩ : ∃ D, ∀ x ∈ ({1, C, C₄, S₀, s₀} : Finset ℝ), x ≤ D := Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hD
  obtain ⟨hD1, hCD, hC₄, hS₁, hs₁⟩ := hD
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  refine ⟨2 * D ^ 2, δ, hδ, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  obtain ⟨ha, hx⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hf hρ0 hn hn1 hv.contMDiff hv1
    hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  refine ⟨ha.add hS.contMDiff, hs.contMDiff.smul hx, fun t y => ?_⟩
  have hle {Z A : ℝ} (h : Z ≤ A * ρ) (hA : A ≤ D) : Z ≤ D * ρ :=
    h.trans (mul_le_mul_of_nonneg_right hA hρ0.le)
  have na := hle (h7 ρ hρ t y).1 hC₄
  have nx := hle (h7 ρ hρ t y).2 hC₄
  have nS : ‖strengthForm e v μ t y‖ ≤ D := (hS₀ t y).trans hS₁
  have ns : ‖√(μ t y)‖ ≤ D := (hs₀ t y).trans hs₁
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-(δ * |t|)) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hX ▸ (Real.exp_pos _).le
  have hfast {Z : ℝ} (h : Z ≤ C₂ * ρ ^ 3 * Real.exp (-(δ₂ * |t|))) : Z ≤ D * (ρ ^ 3 * X) := by
    rw [← mul_assoc, hX]
    refine h.trans ?_
    gcongr
    exact (le_abs_self _).trans (hC₂.trans hCD)
  have da := hfast (h2 ρ hρ t y).1
  have dx := hfast (h2 ρ hρ t y).2
  have dS := (h3 t y).1.trans (mul_le_mul_of_nonneg_right hCD (Real.exp_pos _).le)
  have ds := (h4 t y).1.trans (mul_le_mul_of_nonneg_right hCD (Real.exp_pos _).le)
  rw [← hX] at dS ds
  rw [← hX, mul_assoc (2 * D ^ 2)]
  have hs' : IsSmoothFunctionFamily fun t y => √(μ t y) := hs.contMDiff
  have h10 : D ≤ D ^ 2 := le_self_pow₀ hD1 two_ne_zero
  have h11 : X ≤ ρ ^ 3 * X := le_mul_of_one_le_left hX0 (one_le_pow₀ hρ)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine (norm_add_le_of_le na nS).trans ?_
    linarith [le_mul_of_one_le_right hD0 hρ, mul_le_mul_of_nonneg_right h10 hρ0.le]
  · refine (norm_smul_le _ _).trans ((mul_le_mul ns nx (norm_nonneg _) hD0).trans ?_)
    linarith [mul_nonneg (sq_nonneg D) hρ0.le]
  · rw [deriv_fun_add (IsSmoothFunctionFamily.differentiableAt ha y t)
      (IsSmoothFunctionFamily.differentiableAt hS.contMDiff y t)]
    refine (norm_add_le_of_le da dS).trans ?_
    linarith [mul_le_mul_of_nonneg_left h11 hD0, mul_le_mul_of_nonneg_right h10 (hX0.trans h11)]
  · rw [deriv_fun_smul (hs'.differentiableAt y t) (IsSmoothFunctionFamily.differentiableAt hx y t)]
    refine (norm_add_le_of_le ((norm_smul_le _ _).trans (mul_le_mul ns dx (norm_nonneg _) hD0))
      ((norm_smul_le _ _).trans (mul_le_mul ds nx (norm_nonneg _) (by positivity)))).trans ?_
    have h12 : ρ * X ≤ ρ ^ 3 * X :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hρ three_ne_zero) hX0
    linarith [mul_le_mul_of_nonneg_left h12 (sq_nonneg D)]

/-- **The explicit field with constant ends**, for a perturbation that comes to rest. -/
theorem IsNormalSection.exists_constant_ends {M : ℝ}
    (hμσ : ∀ t y, (t, y) ∈ Ω → |μ t y - 1| ≤ M * ‖σ t y‖ ^ 2) {b₀ : Y → Fin 3 → ℝ}
    (hb₀ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b₀) {τ : ℝ} (hτ : 0 < τ) :
    ∃ C c ρ₀ : ℝ, 0 < c ∧ ∀ ρ, ρ₀ ≤ ρ → ∃ A φ : ℝ → Y → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) ∧
      (∀ ς : ℝ, ς = 1 ∨ ς = -1 → ∀ t, ρ ^ τ ≤ t → ∀ y,
        A (ς * t) y = A (ς * ρ ^ τ) y ∧ φ (ς * t) y = φ (ς * ρ ^ τ) y) ∧ ∀ t y,
        (‖A t y‖ ≤ C * ρ ∧ ‖φ t y‖ ≤ C * ρ) ∧
        (‖A t y - (vortexForm he u v f ρ P σ t y + strengthForm e v μ t y)‖ ≤ C / ρ ∧
          ‖φ t y - √(μ t y) • vortexSpinor κ f ρ σ B t y‖ ≤ C / ρ) ∧
        ((∀ s, |s| ≤ |t| → 0 ≤ s * t → (s, y) ∈ Ω) →
          ‖pathError he u (fun t y => (2 * κ * ρ ^ 2 * μ t y) • v t y - b₀ y) A φ t y‖ ≤
            C * (Real.exp (-(c * ρ * ‖σ t y‖)) + ρ⁻¹)) := by
  -- the error of the explicit field
  obtain ⟨c, hc, hcσ⟩ := exists_hasBoundedDerivs_strengthCurvature hn hn1 hv.toHasBoundedDerivs hv1
    hμ.toHasBoundedDerivs hm hμm
  obtain ⟨C₁, δ₁, ρ₁, hδ₁, h1⟩ := hσ.exists_norm_pathError_strength_le hn hf hκ hn1
    hv.toHasBoundedDerivs hv1 hμ.toHasBoundedDerivs hm hμm hμσ (hasBoundedDerivs_const he hb₀) hc
    (hcσ σ hσ.contMDiff hσ.imQ_mul)
  obtain ⟨q, hq, hqφ⟩ := exists_correction (he := he) (κ := κ) hv.toHasBoundedDerivs
    hμ.toHasBoundedDerivs hm hμm hc (hasBoundedDerivs_const he hb₀)
  -- sizes and velocities
  obtain ⟨C₂, δ₂, hδ₂, h2⟩ := hσ.exists_norm_deriv_strength_le hn hn1 hκ hv hv1 hμ hm hμm hf hσP
  have hw : IsSteady e fun t y => imQ (μ t y • v t y) := (hμ.smul he hv).clm he imQCLM
  obtain ⟨⟨C, δ⟩, ⟨hC₂, hδ, hδ'⟩, ⟨-, h3⟩, -, h4⟩ :=
    (((eventually_ge_atTop |C₂|).prod_mk (Ioo_mem_nhdsGT hδ₂)).and
      (hw.eventually_norm_deriv_le.and (hσP 0).eventually_norm_deriv_le)).exists
  dsimp only at hC₂ hδ hδ' h3 h4
  obtain ⟨q₀, hq₀⟩ := hq.exists_norm_le []
  obtain ⟨q₁, hq₁⟩ := hq.exists_norm_le [0]
  obtain ⟨K, hK⟩ := exists_clock_stop hτ
  obtain ⟨D, hD⟩ : ∃ D, ∀ x ∈ ({1, C₁, C, q₀, q₁, K, 2 * C / δ, K * C} : Finset ℝ), x ≤ D :=
    Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hD
  obtain ⟨hD1, hC₁, hCD, hq₂, hq₃, hKD, hCδ, hKC⟩ := hD
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  obtain ⟨ρ₀, hρ₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (max 1 ρ₁)).and (hK C δ hδ))
  refine ⟨D * Real.exp (δ₁ * D) + (5 * D ^ 3 + κ * D), δ₁, ρ₀, hδ₁, fun ρ hρ => ?_⟩
  obtain ⟨hρ, ψ, hψ, hψ1, hψ2, key⟩ := hρ₀ ρ hρ
  obtain ⟨hρ1, hρ₁⟩ := max_le_iff.1 hρ
  obtain ⟨A, φ, hA, hφ, h5, h6, hA₀, hφ₀⟩ : ∃ A φ : ℝ → Y → ℍ[ℝ], IsSmoothFunctionFamily A ∧
      IsSmoothFunctionFamily φ ∧ (∀ t y, (‖A t y‖ ≤ C₂ * ρ ∧ ‖φ t y‖ ≤ C₂ * ρ) ∧
        ‖deriv (fun s => A s y) t‖ ≤ C₂ * ρ ^ 3 * Real.exp (-(δ₂ * |t|)) ∧
        ‖deriv (fun s => φ s y) t‖ ≤ C₂ * ρ ^ 3 * Real.exp (-(δ₂ * |t|))) ∧
      (∀ t y, (t, y) ∈ Ω →
        ‖pathError he u (fun s z => (2 * κ * ρ ^ 2 * μ s z) • v s z - b₀ z) A
          (fun t y => φ t y - (ρ ^ 2)⁻¹ • (q t y * φ t y)) t y‖ ≤
        C₁ * (Real.exp (-(δ₁ * ρ * ‖σ t y‖)) + ρ⁻¹)) ∧
      (∀ t y, A t y = vortexForm he u v f ρ P σ t y + strengthForm e v μ t y) ∧
      ∀ t y, φ t y = √(μ t y) • vortexSpinor κ f ρ σ B t y :=
    ⟨_, _, (h2 ρ hρ1).1, (h2 ρ hρ1).2.1, (h2 ρ hρ1).2.2,
      fun t y h => by simpa only [hqφ] using h1 ρ hρ₁ t y h, fun _ _ => rfl, fun _ _ => rfl⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  have hq' : IsSmoothFunctionFamily q := hq.contMDiff
  have hφ₁ : IsSmoothFunctionFamily fun t y => φ t y - (ρ ^ 2)⁻¹ • (q t y * φ t y) :=
    hφ.sub ((isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) hq' hφ).const_smul _)
  refine ⟨fun t => A (ψ t), fun t y => φ (ψ t) y - (ρ ^ 2)⁻¹ • (q (ψ t) y * φ (ψ t) y),
    hA.comp_left hψ, hφ₁.comp_left hψ, fun ς hς t ht y => ?_, fun t y => ?_⟩
  · dsimp only
    rw [hψ1 ς hς t ht, hψ1 ς hς _ le_rfl]
    exact ⟨rfl, rfl⟩
  rw [← hA₀, ← hφ₀]
  obtain ⟨hψ3, hψ4, hψ5⟩ := hψ2 t
  have hε : D / ρ ^ 3 ≤ D * ρ⁻¹ := by
    rw [← div_eq_mul_inv]
    gcongr
    exact le_self_pow₀ hρ1 three_ne_zero
  -- the changes of slow paths
  have key' {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {F : ℝ → Y → W}
      (hF : IsSmoothFunctionFamily F) (h : ∀ t y, ‖deriv (fun s => F s y) t‖ ≤
        C * ρ ^ 3 * Real.exp (-(δ * |t|))) : ‖F (ψ t) y - F t y‖ ≤ D / ρ ^ 3 ∧
          |deriv ψ t - 1| * ‖deriv (fun s => F s y) (ψ t)‖ ≤ D / ρ ^ 3 :=
    (key (fun t => hF.differentiableAt y t) (fun t => h t y) t).imp
      (fun h => h.trans (div_le_div_of_nonneg_right hCδ (by positivity)))
      fun h => h.trans (div_le_div_of_nonneg_right hKC (by positivity))
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC₂
  have hslow {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {F : ℝ → Y → W}
      (hF : IsSmoothFunctionFamily F) (h : ∀ t y, ‖deriv (fun s => F s y) t‖ ≤
        C * Real.exp (-(δ * |t|))) := key' hF fun t y => (h t y).trans (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hC0 (one_le_pow₀ hρ1)) (Real.exp_pos _).le)
  have hfast {F : ℝ → Y → ℍ[ℝ]} (hF : IsSmoothFunctionFamily F) (h : ∀ t y,
      ‖deriv (fun s => F s y) t‖ ≤ C₂ * ρ ^ 3 * Real.exp (-(δ₂ * |t|))) :=
    key' hF fun t y => (h t y).trans (by
      gcongr
      exact (le_abs_self _).trans hC₂)
  obtain ⟨kA, kA'⟩ := hfast hA fun t y => (h5 t y).2.1
  obtain ⟨kφ, kφ'⟩ := hfast hφ fun t y => (h5 t y).2.2
  obtain ⟨kw, -⟩ := hslow (F := fun t y => imQ (μ t y • v t y)) hw.contMDiff fun t y => (h3 t y).1
  obtain ⟨kσ, -⟩ := hslow (F := σ) hσ.contMDiff fun t y => (h4 t y).1
  have nφ := (h5 (ψ t) y).1.2.trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC₂.trans hCD)) hρ0.le)
  have nq : ‖deriv (fun s => q s y) (ψ t)‖ ≤ D :=
    (congrArg norm (pathDeriv_unit_zero q (ψ t) y)).symm.trans_le ((hq₁ _ y).trans hq₃)
  obtain ⟨c1, c2⟩ := norm_correction_le hD0 hρ1 (abs_nonneg _) (hψ5.trans hKD)
    (hφ.differentiableAt y (ψ t)) (hq'.differentiableAt y (ψ t)) nφ ((hq₀ _ y).trans hq₂) nq
    (kφ'.trans hε)
  obtain ⟨L, hL⟩ : ∃ L, L = D * Real.exp (δ₁ * D) + (5 * D ^ 3 + κ * D) := ⟨_, rfl⟩
  have hD2 : D ≤ D ^ 3 ∧ D ^ 2 ≤ D ^ 3 :=
    ⟨le_self_pow₀ hD1 three_ne_zero, pow_le_pow_right₀ hD1 (by norm_num)⟩
  have hL1 {z : ℝ} (hz : 0 ≤ z) : 0 ≤ D * z ∧ 0 ≤ D ^ 2 * z ∧ (D + D ^ 2) * z ≤ L * z := by
    refine ⟨by positivity, by positivity, mul_le_mul_of_nonneg_right ?_ hz⟩
    have : 0 ≤ D * Real.exp (δ₁ * D) + κ * D := by positivity
    linarith
  obtain ⟨l1, l2, l3⟩ := hL1 hρ0.le
  obtain ⟨l1', l2', l3'⟩ := hL1 (inv_pos.2 hρ0).le
  rw [← hL, div_eq_mul_inv]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun hΩ => ?_⟩
  · refine ((h5 (ψ t) y).1.1.trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC₂.trans hCD)) hρ0.le)).trans ?_
    linarith
  · refine (norm_sub_le_of_le nφ c1).trans ?_
    linarith [mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ hρ1).trans hρ1) (sq_nonneg D)]
  · linarith
  · rw [sub_right_comm]
    refine (norm_sub_le_of_le (kφ.trans hε) c1).trans ?_
    linarith
  -- the error
  have h7 : ‖imQ ((2 * κ * ρ ^ 2 * μ t y) • v t y - b₀ y) -
      imQ ((2 * κ * ρ ^ 2 * μ (ψ t) y) • v (ψ t) y - b₀ y)‖ ≤ 2 * (κ * D * ρ⁻¹) := by
    have h8 (a b : Fin 3 → ℝ) : imQ (a - b) = imQ a - imQ b := map_sub imQCLM a b
    have h9 : imQ ((2 * κ * ρ ^ 2 * μ t y) • v t y - b₀ y) -
        imQ ((2 * κ * ρ ^ 2 * μ (ψ t) y) • v (ψ t) y - b₀ y) =
          -((2 * κ * ρ ^ 2) • (imQ (μ (ψ t) y • v (ψ t) y) - imQ (μ t y • v t y))) := by
      simp only [h8, imQ_smul]
      module
    rw [h9, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 2 * κ * ρ ^ 2 * (D / ρ ^ 3) := by gcongr
      _ = _ := by field_simp
  have h8 : Real.exp (-(δ₁ * ρ * ‖σ (ψ t) y‖)) ≤
      Real.exp (δ₁ * D) * Real.exp (-(δ₁ * ρ * ‖σ t y‖)) := by
    have h9 : ρ * (‖σ t y‖ - ‖σ (ψ t) y‖) ≤ D := by
      calc _ ≤ ρ * (D / ρ ^ 3) := by
            gcongr
            exact (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).trans_le kσ)
        _ = D / ρ ^ 2 := by field_simp
        _ ≤ D := div_le_self hD0 (one_le_pow₀ hρ1)
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left h9 hδ₁.le]
  have h9 := norm_pathError_comp_add_le (he := he) (u := u) (A := A)
    (w := fun t y => (2 * κ * ρ ^ 2 * μ t y) • v t y - b₀ y)
    (φ := fun t y => φ t y - (ρ ^ 2)⁻¹ • (q t y * φ t y)) (hψ.differentiable (by simp)) hA hφ₁ h7
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-(δ₁ * ρ * ‖σ t y‖)) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hX ▸ (Real.exp_pos _).le
  have h10 : C₁ * (Real.exp (-(δ₁ * ρ * ‖σ (ψ t) y‖)) + ρ⁻¹) ≤
      D * (Real.exp (δ₁ * D) * X + ρ⁻¹) := by
    rw [hX]
    gcongr
  have h11 : 0 ≤ D * Real.exp (δ₁ * D) * ρ⁻¹ + 5 * D ^ 3 * X + κ * D * X := by positivity
  rw [← hX, hL]
  linarith [h6 _ y (hΩ _ hψ3 hψ4), mul_le_mul_of_nonneg_right hD2.1 (inv_pos.2 hρ0).le,
    mul_le_mul_of_nonneg_right hD2.2 (inv_pos.2 hρ0).le]

end SeibergWitten.VortexSurface
