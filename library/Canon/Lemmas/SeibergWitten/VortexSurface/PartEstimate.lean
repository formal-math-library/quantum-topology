/-
The linearised Seiberg-Witten equations at solutions over a part of a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorDecay
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyUnique
import Canon.Lemmas.SeibergWitten.VortexSurface.PartGauge
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnVariation

/-!
# The linearised equations over a part

Let a pair solve the Seiberg-Witten equations over an open part of a three-manifold only, on the
product with the line. Let it be near an approximate solution there, and let its spinor be large off
a smaller part. Then the adjoint of the linearised equations is bounded below on the fields over the
smaller part.

## Main results

* `SeibergWitten.VortexSurface.exists_isSlowlySmall_over`: the difference to the approximate
  solution.
* `SeibergWitten.VortexSurface.exists_pathMean_le_of_isMovingStart`: the estimate.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **A variation that is cut off** solves the equations up to a small error if it is tiny where the
cutoff changes. -/
private theorem norm_cutoff_le {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {χ ξ : Y → ℝ}
    {t L g : ℝ} {y : Y} (hn : direction he u y ⬝ᵥ direction he u y = 1)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (h01 : χ y ∈ Icc 0 1)
    (hL : ‖pathGradient e (fun _ => χ) t y‖ ≤ L)
    (hξ : ξ y = 1 ∨ χ =ᶠ[𝓝 y] 0 ∨ χ =ᶠ[𝓝 y] 1) (hg : 0 ≤ g)
    (h : χ y ≠ 0 → ‖pathHessian he u 1 A φ V t y +
      pathQuadratic (direction he u y) (V t y) (V t y)‖ ≤ g) :
    ‖pathHessian he u 1 A φ (fun t y => χ y • V t y) t y +
      pathQuadratic (direction he u y) (χ y • V t y) (χ y • V t y)‖ ≤
        g + (L + 2 * ‖V t y‖) * ‖ξ y • V t y‖ := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  set H := pathHessian he u 1 A φ V t y
  set Q := pathQuadratic (direction he u y) (V t y) (V t y) with hQ
  set D := pathGradient e (fun _ => χ) t y
  have h1 : pathHessian he u 1 A φ (fun t y => χ y • V t y) t y =
      χ y • H + pathSymbol 1 D (V t y) :=
    pathHessian_smul (f := fun _ => χ) ((hχ.comp contMDiff_snd).mdifferentiableAt (by simp))
      (hV.mdifferentiableAt (by simp))
  have h2 : pathQuadratic (direction he u y) (χ y • V t y) (χ y • V t y) = (χ y * χ y) • Q := by
    rw [hQ]
    simp only [← quadraticBilin_apply, map_smul, smul_apply, smul_smul]
  have h3 : χ y • H + pathSymbol 1 D (V t y) + (χ y * χ y) • Q =
      χ y • (H + Q) + (pathSymbol 1 D (V t y) + (χ y * χ y - χ y) • Q) := by module
  have h4 : ‖χ y • (H + Q)‖ ≤ g := by
    rw [norm_smul, Real.norm_of_nonneg h01.1]
    by_cases h0 : χ y = 0
    · rwa [h0, zero_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) h01.2).trans (h h0)
  rw [h1, h2, h3]
  refine (norm_add_le _ _).trans (add_le_add h4 ?_)
  have key {c : ℝ} (hc : c = 0 ∨ c = 1) (h : χ =ᶠ[𝓝 y] fun _ => c) :
      pathSymbol 1 D (V t y) + (χ y * χ y - χ y) • Q = 0 := by
    have h5 : D = 0 := by
      have h6 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), χ p.2 = c := (continuous_snd.tendsto (t, y)).eventually h
      have h7 : pathDeriv e (fun _ => χ) t y = pathDeriv e (fun _ _ => c) t y :=
        pathDeriv_congr h6
      simp only [D, pathGradient, h7]
      simp [pathDeriv, frameDeriv_fun_const]
    rw [h5, h.self_of_nhds, ← symbolBilin_apply, map_zero, zero_apply]
    rcases hc with rfl | rfl <;> simp
  rcases hξ with hξ | hξ | hξ
  · rw [hξ, one_smul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_pathSymbol (.inl rfl)]
      exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      refine (mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)).trans
        (norm_pathQuadratic_le_mul hn _ _) <;> nlinarith [h01.1, h01.2]
  · rw [key (.inl rfl) hξ, norm_zero]
    positivity
  · rw [key (.inr rfl) hξ, norm_zero]
    positivity

variable [CompactSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- The covariant derivatives of a spinor in another gauge. -/
theorem exists_norm_spinorDeriv_gauge_le : ∃ C : ℝ, ∀ (A φ : ℝ → Y → ℍ[ℝ]) (θ : ℝ → Y → ℝ)
    (t : ℝ) (y : Y),
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => θ p.1 p.2) (t, y) →
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => φ p.1 p.2) (t, y) →
    ∀ k, ‖spinorDeriv he u (fun t y => A t y - 2 * pathGradient e θ t y) (fun t y =>
      spinorSMul (direction he u y) (Complex.exp (θ t y * Complex.I)) (φ t y)) t y (unit k)‖ ≤
        ‖spinorDeriv he u A φ t y (unit k)‖ + C * ‖φ t y‖ := by
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (direction he u y) :=
    imQCLM.contMDiff.comp (contMDiff_direction he u hu hu0)
  obtain ⟨C, hC0, hC⟩ := exists_norm_pathDeriv_le he hn
  refine ⟨C, fun A φ θ t y hθ hφ k => ?_⟩
  have hN : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => imQ (direction he u p.2)) (t, y) :=
    (hn.comp contMDiff_snd).mdifferentiable (by simp) _
  have hc := Real.differentiable_cos.differentiableAt.comp_mdifferentiableAt hθ
  have hs := Real.differentiable_sin.neg.differentiableAt.comp_mdifferentiableAt hθ
  have h0 (r : ℝ) (n : Fin 3 → ℝ) (q : ℍ[ℝ]) :
      spinorSMul n (Complex.exp (r * Complex.I)) q =
        Real.cos r • q + (-Real.sin r) • (q * imQ n) := by
    rw [spinorSMul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_sub,
      Quaternion.mul_coe_eq_smul, mul_smul_comm, neg_smul, sub_eq_add_neg]
  have h1 := pathDeriv_bilin (e := e) (g := fun _ y => imQ (direction he u y)) (.mul ℝ ℍ[ℝ]) hφ hN
    (unit k)
  have h2 := pathDeriv_comp (e := e) hθ Real.differentiable_cos.differentiableAt (unit k)
  have h3 := pathDeriv_comp (e := e) hθ Real.differentiable_sin.neg.differentiableAt (unit k)
  have h4 := pathDeriv_bilin (e := e) (f := fun t y => Real.cos (θ t y)) (.lsmul ℝ ℝ) hc hφ (unit k)
  have h5 := pathDeriv_bilin (e := e) (f := fun t y => -Real.sin (θ t y))
    (g := fun t y => φ t y * imQ (direction he u y)) (.lsmul ℝ ℝ) hs (hφ.mul hN) (unit k)
  have h6 := pathDeriv_add (e := e) (f := fun t y => Real.cos (θ t y) • φ t y)
    (g := fun t y => (-Real.sin (θ t y)) • (φ t y * imQ (direction he u y))) (hc.smul hφ)
    (hs.smul (hφ.mul hN)) (unit k)
  have h7 : ⟪A t y - 2 * pathGradient e θ t y, unit k⟫ =
      ⟪A t y, unit k⟫ - 2 * pathDeriv e θ t y (unit k) := by
    have h8 : ⟪pathGradient e θ t y, unit k⟫ = pathDeriv e θ t y (unit k) := by
      simp [pathGradient, sum_inner, real_inner_smul_left, inner_unit]
    rw [inner_sub_left, two_mul, inner_add_left, h8, two_mul]
  simp only [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply'] at h1 h4 h5
  rw [fderiv_eq_smul_deriv, Real.deriv_cos, smul_eq_mul] at h2
  rw [fderiv_eq_smul_deriv, deriv.neg', Real.deriv_sin, smul_eq_mul] at h3
  have h8 : spinorDeriv he u (fun t y => A t y - 2 * pathGradient e θ t y) (fun t y =>
      spinorSMul (direction he u y) (Complex.exp (θ t y * Complex.I)) (φ t y)) t y (unit k) =
      spinorSMul (direction he u y) (Complex.exp (θ t y * Complex.I))
        (spinorDeriv he u A φ t y (unit k)) - Real.sin (θ t y) •
          (φ t y * pathDeriv e (fun _ y => imQ (direction he u y)) t y (unit k)) := by
    have h9 : imQ (direction he u y) * imQ (direction he u y) = -1 :=
      imQ_mul_imQ_of_unit (direction_sq_add_sq_add_sq he u (hu0 y))
    simp only [spinorDeriv, h0, h7]
    rw [h6, h4, h5, h1, h2,
      show pathDeriv e (fun t y => -Real.sin (θ t y)) t y (unit k) = _ from h3]
    simp only [add_mul, sub_mul, smul_mul_assoc, mul_assoc, h9, mul_neg, mul_one]
    module
  rw [h8]
  refine (norm_sub_le _ _).trans (add_le_add (norm_spinorSMul
    (direction_sq_add_sq_add_sq he u (hu0 y)) (Complex.norm_exp_ofReal_mul_I _) _).le ?_)
  rw [norm_smul, norm_mul, mul_comm C]
  exact (mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)).trans
    (mul_le_mul_of_nonneg_left (hC k t y) (norm_nonneg _))

variable [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **A small variation over a part.** A pair solves the equations over an open set and is near a
start there, and its spinor is large off a smaller set. Then up to gauge it is the sum of the start
and a slowly small variation over the smaller set. The gauge hardly changes in time if the pair and
the start do not. -/
theorem exists_isSlowlySmall_over (K : ℝ) {c : ℝ} (hc : 0 < c) {B O : Set Y} (hB : IsClosed B)
    (hO : IsOpen O) (hBO : B ⊆ O) : ∃ ε : ℝ, 0 < ε ∧ ∀ τ : ℝ, 0 < τ → 4 * τ ≤ 1 → ∃ ρ₀ : ℝ,
      ∀ (ρ : ℝ) (v m w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) (W : Fin 0 → ℝ → Y → SpinorPair)
        (A φ A' φ' : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ → IsMovingStart he u w v m K τ ρ χ W A φ →
      (∀ t, ∀ y ∈ O,
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A' p.1 p.2) (t, y) ∧
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) (t, y) ∧
        pathError he u w A' φ' t y = 0 ∧ ‖A' t y - A t y‖ ≤ ε * localScale w (ρ ^ 2) t y ∧
        ‖φ' t y - φ t y‖ ≤ ε * localScale w (ρ ^ 2) t y) →
      (∀ t, ∀ y ∈ O \ B, ‖φ' t y‖ ≤ K * ρ ∧
        c * ρ ^ 2 + ∑ k, ‖spinorDeriv he u A' φ' t y (unit k)‖ ≤ ‖φ' t y‖ ^ 2) →
      ∃ (θ : ℝ → Y → ℝ) (V : ℝ → Y → SpinorPair),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) ∧
        IsSlowlySmall he u v m (6 * τ) ρ χ V ∧ (∀ t, ∀ y ∈ B,
          A' t y - 2 * pathGradient e θ t y = A t y - 2 * star (V t y).fst ∧
          spinorSMul (direction he u y) (Complex.exp (θ t y * Complex.I)) (φ' t y) =
            φ t y + (V t y).snd) ∧
        ((∀ t, A t = A 0 ∧ φ t = φ 0 ∧ ∀ y ∈ O, A' t y = A' 0 y ∧ φ' t y = φ' 0 y) →
          ∀ t y, |deriv (fun s => θ s y) t| ≤ ρ ^ (τ - 1)) := by
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨O₁, hO₁, hBO₁, hO₁O⟩ := normal_exists_closure_subset hB hO hBO
  obtain ⟨χ₁, L₁, hχ₁, hχ₁1, hχ₁O, h01, hL₁⟩ := exists_cutoff he hB hO₁ hBO₁
  -- where the cutoff changes
  obtain ⟨T, hT⟩ : ∃ T : Set Y, T = tsupport χ₁ \ interior {y | χ₁ y = 1} := ⟨_, rfl⟩
  have hTc : IsClosed T := hT ▸ (isClosed_tsupport χ₁).sdiff isOpen_interior
  have hTO : T ⊆ O₁ \ B := hT ▸ fun y hy => ⟨hχ₁O hy.1, fun h => hy.2
    (mem_interior_iff_mem_nhds.2 (hχ₁1.filter_mono (nhds_le_nhdsSet h)))⟩
  have hO₂ : IsOpen (O₁ \ B) := hO₁.sdiff hB
  obtain ⟨ξ, -, hξ, hξ1, hξO, hξ01, -⟩ := exists_cutoff he hTc hO₂ hTO
  obtain ⟨C₁, hC₁⟩ := exists_norm_spinorDeriv_gauge_le (he := he) hu hu0
  obtain ⟨δ₁, C, ρ₁, hδ₁, H1⟩ := exists_windowMean_smul_le_of_massive (he := he) hu hu0 hξ
    (hξO.trans_eq hO₂.interior_eq.symm) (half_pos hc) K
  obtain ⟨δ₂, hδ₂, H2⟩ := exists_windowFour_le_of_hasSmallSquares (he := he) hu hu0 K
  set k := 3 * K ^ 2 + 1 with hk
  have hk0 : 0 < k := by positivity
  have hδ : 0 < min δ₂ (min 1 δ₁ / k) := by positivity
  obtain ⟨ε, hε, H⟩ := exists_isGaugeVariation_over (he := he) hu hu0 K hδ isClosed_closure hO hO₁O
  refine ⟨ε, hε, fun τ hτ hτ1 => ?_⟩
  obtain ⟨ρ₂, H⟩ := H τ hτ hτ1
  obtain ⟨ρ₃, H2⟩ := H2 (2 * τ) (6 * τ) (by linarith) (by linarith)
  obtain ⟨ρ₄, H3⟩ := eventually_atTop.1 ((tendsto_rpow_atTop hτ).eventually_ge_atTop
    (2 + 9 * (|L₁| + 2) * |C|))
  refine ⟨max (max 1 (8 * |C₁| * |K| / c)) (max (max ρ₁ ρ₂) (max ρ₃ ρ₄)),
    fun ρ v m w χ W A φ A' φ' hρ h h' hm => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρc⟩, ⟨hρ₁, hρ₂⟩, hρ₃, hρ₄⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hA := h.contMDiff_form
  have hφ := h.contMDiff_spinor
  have hO₁' : O₁ ⊆ closure O₁ := subset_closure
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ = √((frameVolume e).real univ) := ⟨_, rfl⟩
  have hv0 : 0 ≤ v₀ := hv₀ ▸ Real.sqrt_nonneg _
  obtain ⟨η, hη⟩ : ∃ η, η = ρ ^ (τ - 1) / (v₀ + 1) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηv : η * v₀ ≤ ρ ^ (τ - 1) := by
    rw [hη]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  obtain ⟨θ, V, hθ, hV, hVΛ, hVB, hst⟩ := H ρ v m w χ W A φ A' φ' hρ₂ h h' η hη0
  -- the size of the variation
  have hΛ0 (t : ℝ) (y : Y) : 0 ≤ localScale w (ρ ^ 2) t y := (localScale_pos (by positivity)).le
  have hVρ (t : ℝ) (y : Y) : ‖V t y‖ ≤ min 1 δ₁ * ρ := by
    refine (hVΛ t y).trans ((mul_le_mul (min_le_right _ _)
      (localScale_le_mul hρ1 (h.norm_perturbation_le t y)) (hΛ0 t y) (by positivity)).trans_eq ?_)
    rw [← hk]
    field_simp
  have hV1 (t : ℝ) (y : Y) : ‖V t y‖ ≤ ρ := (hVρ t y).trans (mul_le_of_le_one_left hρ0.le
    (min_le_left _ _))
  -- the error
  obtain ⟨E, hE⟩ : ∃ E : ℝ → Y → ℝ, E = fun t y => ‖pathError he u w A φ t y‖ + η := ⟨_, rfl⟩
  have hEc := (contMDiff_pathError (he := he) hu hu0 hA hφ h.contMDiff_perturbation).continuous
  have hE0 (t : ℝ) (y : Y) : 0 ≤ E t y := by rw [hE]; positivity
  have hEs : Continuous fun p : ℝ × Y => E p.1 p.2 := hE ▸ hEc.norm.add continuous_const
  have hEm (s : ℝ) : windowMean e E s ≤ 2 * ρ ^ (τ - 1) := by
    have h1 := windowMean_le_add he (g := fun _ _ => η) hEc continuous_const hEs zero_le_one
      zero_le_one (fun t y => by
        rw [hE, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hη0.le, one_mul,
          one_mul]) s
    have h2 := windowMean_le_mul he (f := fun (_ : ℝ) (_ : Y) => η) (s := s) hη0.le fun _ _ _ =>
      (Real.norm_of_nonneg hη0.le).le
    rw [← hv₀] at h2
    linarith [h.windowMean_le s]
  -- the variation is tiny where the spinor is large
  have hξV := H1 ρ (2 * ρ ^ (τ - 1)) A φ V E hρ₁ hA hφ hV hEs hEm fun t y hy => by
    have hyO : y ∈ O := hO₁O (hO₁' hy.1)
    obtain ⟨h1, h2, h3⟩ := hVB t y (hO₁' hy.1)
    obtain ⟨h4, h5⟩ := hm t y ⟨hyO, hy.2⟩
    have h6 : ‖φ t y + (V t y).snd‖ = ‖φ' t y‖ := by
      rw [← h2]
      exact norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y))
        (Complex.norm_exp_ofReal_mul_I _) _
    refine ⟨(hVρ t y).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hρ0.le), h6.trans_le h4,
      ?_, by rw [hE]; exact h3⟩
    have h7 (i : Fin 4) : ‖spinorDeriv he u (fun t y => A t y - 2 * star (V t y).fst)
        (fun t y => φ t y + (V t y).snd) t y (unit i)‖ ≤
          ‖spinorDeriv he u A' φ' t y (unit i)‖ + C₁ * ‖φ' t y‖ := by
      have h8 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), φ p.1 p.2 + (V p.1 p.2).snd =
          spinorSMul (direction he u p.2) (Complex.exp (θ p.1 p.2 * Complex.I)) (φ' p.1 p.2) := by
        filter_upwards [(continuous_snd.tendsto (t, y)).eventually (hO₁.mem_nhds hy.1)] with p hp
        exact (hVB p.1 p.2 (hO₁' hp)).2.1.symm
      have h9 := hC₁ A' φ' θ t y (hθ.mdifferentiableAt (by simp))
        ((h' t y hyO).2.1.mdifferentiableAt (by simp)) i
      simp only [spinorDeriv, h1, h2] at h9 ⊢
      rwa [pathDeriv_congr (g := fun t y => spinorSMul (direction he u y)
        (Complex.exp (θ t y * Complex.I)) (φ' t y)) h8]
    have h8 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => h7 i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h8
    have h9 : C₁ * ‖φ' t y‖ ≤ |C₁| * (|K| * ρ) :=
      mul_le_mul (le_abs_self _) (h4.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hρ0.le))
        (norm_nonneg _) (abs_nonneg _)
    have h10 : 8 * |C₁| * |K| * ρ ≤ c * ρ ^ 2 := by
      have h11 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).1 hρc) hρ0.le
      linarith
    rw [h6]
    push_cast at h8
    linarith
  -- the variation that is cut off
  obtain ⟨V', hV'⟩ : ∃ V' : ℝ → Y → SpinorPair, V' = fun t y => χ₁ y • V t y := ⟨_, rfl⟩
  have hV's : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V' p.1 p.2 :=
    hV' ▸ (hχ₁.comp contMDiff_snd).smul hV
  have hV'V (t : ℝ) (y : Y) : ‖V' t y‖ ≤ ‖V t y‖ := by
    rw [hV', norm_smul, Real.norm_of_nonneg (h01 y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h01 y).2
  have hG (t : ℝ) (y : Y) : ‖pathHessian he u 1 A φ V' t y +
      pathQuadratic (direction he u y) (V' t y) (V' t y)‖ ≤
        1 * ‖E t y‖ + (|L₁| + 2) * ρ * ‖ξ y • V t y‖ := by
    have h1 := norm_cutoff_le (he := he) (A := A) (φ := φ) (ξ := ξ) (g := E t y) (hn1 y) hV hχ₁
      (h01 y) (hL₁ t y) (by
        by_cases hy : y ∈ T
        · exact .inl (hξ1.self_of_nhdsSet y hy)
        · rw [hT, Set.mem_sdiff, not_and_not_right] at hy
          by_cases hy' : y ∈ tsupport χ₁
          · exact .inr (.inr (mem_interior_iff_mem_nhds.1 (hy hy')))
          · exact .inr (.inl (notMem_tsupport_iff_eventuallyEq.1 hy'))) (hE0 t y) fun hy => by
        rw [hE]
        exact (hVB t y (hO₁' (hχ₁O (subset_tsupport _ hy)))).2.2
    rw [hV', one_mul, Real.norm_of_nonneg (hE0 t y)]
    refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    nlinarith [hV1 t y, le_abs_self L₁, abs_nonneg L₁]
  have hGm (s : ℝ) : windowMean e (fun t y => pathHessian he u 1 A φ V' t y +
      pathQuadratic (direction he u y) (V' t y) (V' t y)) s ≤ ρ ^ (2 * τ - 1) := by
    have h1 := windowMean_le_add he hEs ((hξ.comp contMDiff_snd).smul hV).continuous
      (continuous_add_pathQuadratic (he := he) hu hu0 hA hφ hV's) zero_le_one (by positivity) hG s
    have h2 : ρ * (C * (2 * ρ ^ (τ - 1) / ρ + ρ⁻¹ ^ 3)) ≤ |C| * (3 * ρ ^ (τ - 1)) := by
      have h3 : ρ * (2 * ρ ^ (τ - 1) / ρ + ρ⁻¹ ^ 3) = 2 * ρ ^ (τ - 1) + ρ ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hρ0.le]
        norm_num
        field_simp
      have h4 : ρ ^ (-2 : ℝ) ≤ ρ ^ (τ - 1) := Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
      rw [mul_left_comm, h3]
      exact mul_le_mul (le_abs_self C) (by linarith) (by positivity) (abs_nonneg C)
    have h3 := mul_le_mul_of_nonneg_left (hξV s) (by positivity : 0 ≤ (|L₁| + 2) * ρ)
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ |L₁| + 2)
    have h5 := mul_le_mul_of_nonneg_right (H3 ρ hρ₄) (by positivity : 0 ≤ ρ ^ (τ - 1))
    rw [← Real.rpow_add hρ0, show τ + (τ - 1) = 2 * τ - 1 by ring] at h5
    have h6 : 0 ≤ (|L₁| + 2) * |C| * ρ ^ (τ - 1) := by positivity
    linarith [hEm s]
  refine ⟨θ, V', hθ, hV's, fun s => ?_, fun t y hy => ?_, fun h0 t y => (hst h0 t y).trans ?_⟩
  · obtain ⟨_, -, -, hF⟩ := h.exists_clock
    exact H2 v m ρ (max ρ (2 * |s|)) χ (localScale w (ρ ^ 2)) A φ _ V' hρ₃ (le_max_left _ _)
      h.contMDiff_unit.continuous h.isUniformlyOnto.continuous_plane
      h.isUniformlyOnto.continuous_cutoff hA hφ hV's (h.hasSmallSquares.mono (by linarith) hρ1) hF
      (fun t y => ⟨(hV'V t y).trans ((hVΛ t y).trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (hΛ0 t y))), ((hV'V t y).trans (hV1 t y)).trans (le_self_pow₀ hρ1 two_ne_zero)⟩)
      (fun i => i.elim0) (fun s _ => hGm s) s (by linarith [le_max_right ρ (2 * |s|)])
  · obtain ⟨h1, h2, -⟩ := hVB t y (hO₁' (hBO₁ hy))
    have h3 : V' t y = V t y := by
      simp only [hV', hχ₁1.self_of_nhdsSet y hy, one_smul]
    rw [h3]
    exact ⟨h1, h2⟩
  · rw [hη]
    exact div_le_self (by positivity) (le_add_of_nonneg_left hv0)

/-- **The linearised equations near the zeros.** A pair solves the equations over an open set and is
near a start there, and its spinor is large off a smaller set. Then the adjoint of the linearised
equations is bounded below on the fields over the smaller set. -/
theorem exists_pathMean_le_of_isMovingStart (K : ℝ) {c : ℝ} (hc : 0 < c) {B O : Set Y}
    (hB : IsClosed B) (hO : IsOpen O) (hBO : B ⊆ O) : ∃ N ε τ₀ : ℝ, 1 ≤ N ∧ 0 < ε ∧ 0 < τ₀ ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (v m w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ)
        (W : Fin 0 → ℝ → Y → SpinorPair) (A φ A' φ' : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
      IsMovingStart he u w v m K τ ρ χ W A φ →
      (∀ t, ∀ y ∈ O,
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A' p.1 p.2) (t, y) ∧
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) (t, y) ∧
        pathError he u w A' φ' t y = 0 ∧ ‖A' t y - A t y‖ ≤ ε * localScale w (ρ ^ 2) t y ∧
        ‖φ' t y - φ t y‖ ≤ ε * localScale w (ρ ^ 2) t y) →
      (∀ t, ∀ y ∈ O \ B, ‖φ' t y‖ ≤ K * ρ ∧
        c * ρ ^ 2 + ∑ k, ‖spinorDeriv he u A' φ' t y (unit k)‖ ≤ ‖φ' t y‖ ^ 2) →
      ∀ U : ℝ → Y → SpinorPair, IsTestField (univ ×ˢ B) U →
        pathMean e U ≤ ρ ^ (N * τ) * pathMean e (pathHessian he u (-1) A' φ' U) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨ε, hε, H⟩ := exists_isSlowlySmall_over (he := he) hu hu0 K hc hB hO hBO
  obtain ⟨N, hN, H'⟩ := exists_isUniformlyOnto_add (he := he) hu hu0
  refine ⟨6 * N + 1, ε, 1 / (6 * N), by linarith, hε, by positivity, fun τ hτ hτ0 => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hτ0
  obtain ⟨ρ₁, H⟩ := H τ hτ (by nlinarith)
  obtain ⟨ρ₂, H'⟩ := H' (6 * τ) (by positivity) (by linarith)
  obtain ⟨ρ₃, H3⟩ := eventually_atTop.1 ((tendsto_rpow_atTop hτ).eventually_ge_atTop 2)
  refine ⟨max (max 1 ρ₁) (max ρ₂ ρ₃), fun ρ v m w χ W A φ A' φ' hρ h h' hm U hU => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ₁⟩, hρ₂, hρ₃⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨θ, V, hθ, hV, hVs, hVB, -⟩ := H ρ v m w χ W A φ A' φ' hρ₁ h h' hm
  -- the variation while the test field lives
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ p ∈ tsupport fun p : ℝ × Y => U p.1 p.2, |p.1| ≤ R := by
    obtain ⟨R, hR⟩ := (hU.2.1.isCompact.image continuous_fst).isBounded.exists_norm_le
    exact ⟨max 1 R, by positivity, fun p hp => (hR _ (mem_image_of_mem _ hp)).trans
      (le_max_right _ _)⟩
  obtain ⟨b, hb, hb1, hb0, hb01⟩ : ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ t, |t| ≤ R → b t = 1) ∧
      (∀ t, R + 1 ≤ |t| → b t = 0) ∧ ∀ t, b t ∈ Icc 0 1 := by
    let f : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR0, lt_add_one R⟩
    exact ⟨f, f.contDiff, fun t ht => f.one_of_mem_closedBall (by simpa using ht),
      fun t ht => f.zero_of_le_dist (by simpa using ht), fun t => ⟨f.nonneg, f.le_one⟩⟩
  obtain ⟨V', hV'⟩ : ∃ V' : ℝ → Y → SpinorPair, V' = fun t y => b t • V t y := ⟨_, rfl⟩
  have hV's : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V' p.1 p.2 :=
    hV' ▸ (hb.contMDiff.comp contMDiff_fst).smul hV
  have hb' (t : ℝ) (W : SpinorPair) : ‖b t • W‖ ≤ 1 * ‖W‖ + 0 * ‖W‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hb01 t).1, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_right (hb01 t).2 (norm_nonneg _)
  have hV'S : IsSlowlySmall he u v m (6 * τ) ρ χ V' := by
    have hf {V : ℝ → Y → SpinorPair} (hV : Continuous fun p : ℝ × Y => V p.1 p.2) :=
      continuous_fastVariation (he := he) hn.continuous h.contMDiff_unit.continuous
        h.isUniformlyOnto.continuous_plane h.isUniformlyOnto.continuous_cutoff hV
    refine fun s => ⟨?_, ?_⟩
    · refine (windowFour_le_add he hV.continuous hV.continuous hV's.continuous zero_le_one le_rfl
        (fun t y => hV' ▸ hb' t _) s).trans ?_
      linarith [(hVs s).1]
    · refine (windowFour_le_add he (hf hV.continuous) (hf hV.continuous) (hf hV's.continuous)
        zero_le_one le_rfl (fun t y => ?_) s).trans ?_
      · refine le_of_eq_of_le (congrArg norm ?_) (hb' t _)
        rw [fastVariation, hV', (isLinearMap_slowPart _ _ _).map_smul, smul_comm, ← smul_sub]
        rfl
      · linarith [(hVs s).2]
  have hL := H' ρ v m χ A φ V' hρ₂ h.contMDiff_unit h.dotProduct_unit h.contMDiff_form
    h.contMDiff_spinor hV's (fun l => by
      obtain ⟨B₁, h₁⟩ := exists_norm_pathDerivs_le he h.contMDiff_form
        (fun s hs t ht y => congrFun (h.eq_end s hs t ht).2.2.2.2.1 y) l
      obtain ⟨B₂, h₂⟩ := exists_norm_pathDerivs_le he h.contMDiff_spinor
        (fun s hs t ht y => congrFun (h.eq_end s hs t ht).2.2.2.2.2 y) l
      obtain ⟨B₃, h₃⟩ := exists_norm_pathDerivs_le he hV's (R := R + 1) (fun s hs t ht y => by
        have h1 (t : ℝ) (ht : R + 1 ≤ t) : b (s * t) = 0 := hb0 _ (by
          have h2 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
          rw [abs_mul, h2, one_mul]
          exact ht.trans (le_abs_self t))
        simp only [hV', h1 t ht, h1 _ le_rfl, zero_smul]) l
      exact ⟨max B₁ (max B₂ B₃), fun t y => ⟨(h₁ t y).trans (le_max_left _ _),
        ((h₂ t y).trans (le_max_left _ _)).trans (le_max_right _ _),
        ((h₃ t y).trans (le_max_right _ _)).trans (le_max_right _ _)⟩⟩)
    (h.isUniformlyOnto.mono (by linarith) hρ1) hV'S
  -- the test field in the gauge of the start
  obtain ⟨U', hU'⟩ : ∃ U', U' = turnVariation he u θ U := ⟨_, rfl⟩
  have hU't : IsTestField univ U' := by
    have h1 := hU.turnVariation (he := he) hu0 hu hθ
    rw [hU']
    exact ⟨h1.1, h1.2.1, subset_univ _⟩
  have hn1 (t : ℝ) (y : Y) : ‖U' t y‖ = ‖U t y‖ := hU' ▸ norm_turnVariation hu0
  have h1 : pathMean e U' = pathMean e U := by simp only [pathMean, hn1]
  have h2 : pathMean e (pathHessian he u (-1) (fun t y => A t y - 2 * star (V' t y).fst)
      (fun t y => φ t y + (V' t y).snd) U') = pathMean e (pathHessian he u (-1) A' φ' U) := by
    have h3 (t : ℝ) (y : Y) : ‖pathHessian he u (-1) (fun t y => A t y - 2 * star (V' t y).fst)
        (fun t y => φ t y + (V' t y).snd) U' t y‖ = ‖pathHessian he u (-1) A' φ' U t y‖ := by
      rw [← norm_turnVariation (he := he) (θ := θ) (V := pathHessian he u (-1) A' φ' U) hu0,
        ← pathHessian_turnVariation hu0 hu hθ hU,
        ← hU', pathHessian_eq_add (fun t y => A' t y - 2 * pathGradient e θ t y) fun t y =>
          spinorSMul (direction he u y) (Complex.exp (θ t y * Complex.I)) (φ' t y)]
      refine congrArg norm (add_eq_left.2 ?_)
      by_cases hp : (t, y) ∈ tsupport fun p : ℝ × Y => U p.1 p.2
      · obtain ⟨h4, h5⟩ := hVB t y (hU.2.2 hp).2
        have h6 : V' t y = V t y := by simp only [hV', hb1 t (hR _ hp), one_smul]
        simp only [h4, h5, h6, sub_self]
        simp [fieldTerm]
      · have h4 : U' t y = 0 := by
          rw [← norm_eq_zero, hn1, norm_eq_zero]
          exact image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => U p.1 p.2) hp
        rw [h4]
        simp [fieldTerm]
    simp only [pathMean, h3]
  have h3 := hL.abs_inner_le U' U' hU't hU't
  have h4 := hL.pathMean_slowValue_le hu0 h.dotProduct_unit hU't.isCompactPath
  simp only [real_inner_self_eq_norm_sq] at h3
  have h5 : ∫ p : ℝ × Y, ‖U' p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)) = pathMean e U' ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun p => by positivity)).symm
  rw [h2, h5, abs_sq] at h3
  rw [← h1, show (6 * N + 1) * τ = τ + N * (6 * τ) by ring, Real.rpow_add hρ0]
  obtain ⟨x, hx⟩ : ∃ x, x = pathMean e U' := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = pathMean e (pathHessian he u (-1) A' φ' U) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ pathMean_nonneg _
  have hz0 : 0 ≤ z := hz ▸ pathMean_nonneg _
  rw [← hx] at h3 h4 ⊢
  rw [← hz] at h3 ⊢
  have h6 : ρ ^ (-1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by norm_num)
  have h7 := mul_le_mul_of_nonneg_right h6 hx0
  have h8 : x ^ 2 ≤ ρ ^ (N * (6 * τ)) * (2 * x) * z :=
    h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
      (by positivity)) hz0)
  have h9 := mul_le_mul_of_nonneg_right (H3 ρ hρ₃) (by positivity : 0 ≤ ρ ^ (N * (6 * τ)) * z)
  rcases hx0.eq_or_lt with h10 | h10
  · rw [← h10]
    positivity
  · refine le_of_mul_le_mul_left ?_ h10
    have h11 := mul_le_mul_of_nonneg_left h9 hx0
    linarith

end SeibergWitten.VortexSurface
