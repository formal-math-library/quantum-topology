/-
The stress of solutions with a large perturbation.
-/
import Canon.Lemmas.SeibergWitten.LargeField.FamilyBounds
import Canon.Lemmas.SeibergWitten.LargeField.FieldVacuumExists
import Canon.Lemmas.SeibergWitten.LargeField.VacuumMeans
import Canon.Lemmas.SeibergWitten.LargeField.VectorJet

/-!
# The stress of solutions

Let `φ` be the spinor of a solution for the perturbation `r v` with large `r`.  Off the zeros of `v`
the products of `φ` with its derivatives are nearly those of the vacua, in the mean.  Indeed, for
every harmonic spinor that is parallel to `v` they are given by the first derivatives of its vector.

## Main results

* `SeibergWitten.LargeField.exists_abs_integral_stress_sub_le`
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

section Algebra

variable {n V : Fin 3 → ℝ} {φ : ℍ[ℝ]}

/-- The product of a spinor and another one, by products with `n` and with the conjugate. -/
theorem inner_imQ_mul_eq (hn : n ⬝ᵥ n = 1) (w V : Fin 3 → ℝ) (φ D : ℍ[ℝ]) :
    ⟪φ, imQ w * D⟫ = -⟪imQ w * imQ V, D * imQ n * star φ⟫ +
      ⟪imQ w * (imQ V * φ - φ * imQ n), D * imQ n⟫ := by
  have h1 : ⟪imQ w * imQ V, D * imQ n * star φ⟫ = ⟪imQ w * (imQ V * φ), D * imQ n⟫ := by
    simp only [Quaternion.inner_def, star_mul, star_star, mul_assoc]
  have h2 : ⟪imQ w * (φ * imQ n), D * imQ n⟫ = ⟪imQ w * φ, D⟫ := by
    rw [← mul_assoc, inner_mul_imQ, mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one,
      inner_neg_right, neg_neg]
  rw [h1, mul_sub, inner_sub_left, h2, inner_imQ_mul w φ]
  ring

/-- The defect of a spinor from being parallel is twice its second part. -/
theorem norm_imQ_mul_sub (hn : n ⬝ᵥ n = 1) (V : Fin 3 → ℝ) (φ : ℍ[ℝ]) :
    ‖imQ V * φ - φ * imQ n‖ = 2 * ‖betaPart V n φ‖ := by
  have h1 : (imQ V * φ - φ * imQ n) * imQ n = (2 : ℝ) • betaPart V n φ := by
    rw [betaPart, smul_smul, sub_mul, mul_assoc φ, imQ_mul_self_of_dotProduct_self hn]
    norm_num
    rw [add_comm]
  rw [← mul_one ‖imQ V * φ - φ * imQ n‖, ← norm_imQ hn, ← norm_mul, h1, norm_smul, Real.norm_two]

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- **The stress of a harmonic spinor** by the derivatives of its vector. -/
theorem sum_stress_eq {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {x : MonopoleFloer.Field Y} {y : Y}
    (hx : IsSmoothField x)
    (hd : ∀ᶠ z in 𝓝 y, dirac he u z (x.1 z) (x.2 z) (fun i => frameDeriv e i x.2 z) = 0)
    (S : Fin 3 → Fin 3 → ℝ) (V : Fin 3 → ℝ) :
    ∑ j, ∑ k, S j k * ⟪x.2 y, imQ (Pi.single k 1) * spinorDeriv he u y (x.1 y) (x.2 y)
        (fun i => frameDeriv e i x.2 y) j⟫ =
      ∑ j, ⟪-(imQ (S j) * imQ V),
        vectorJet he (fun y => spinorVector (direction he u y) (x.2 y)) j y⟫ +
      ∑ j, ⟪imQ (S j) * (imQ V * x.2 y - x.2 y * imQ (direction he u y)),
        covariantPath he u (fun _ => x.1) (some j) (fun _ => x.2) 0 y *
          imQ (direction he u y)⟫ := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 (D : ℍ[ℝ]) : ∑ k, S j k * ⟪x.2 y, imQ (Pi.single k 1) * D⟫ = ⟪x.2 y, imQ (S j) * D⟫ := by
    simp only [← sum_smul_units (S j), Finset.sum_mul, inner_sum, smul_mul_assoc,
      real_inner_smul_right]
  rw [vectorJet_spinorVector hdir hn hx hd, inner_neg_left, ← inner_imQ_mul_eq (hn y), h1,
    covariantPath_some]

/-- The spinor of a vacuum is parallel to the field. -/
theorem IsVacuumAt.imQ_mul_eq {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {v : Y → Fin 3 → ℝ}
    {x : MonopoleFloer.Field Y} {y : Y} (hx : IsVacuumAt he u v x y) (hy : v y ≠ 0) :
    imQ ((√(v y ⬝ᵥ v y))⁻¹ • v y) * x.2 y = x.2 y * imQ (direction he u y) := by
  have h1 := imQ_spinorVector_mul_self (direction he u y) (x.2 y)
  have h2 := norm_imQ_spinorVector (hn y) (x.2 y)
  have h3 : √(v y ⬝ᵥ v y) ≠ 0 := fun h4 => hy (dotProduct_self_eq_zero.1 ((Real.sqrt_eq_zero
    (Finset.sum_nonneg fun i _ => mul_self_nonneg _)).1 h4))
  rw [hx.spinorVector_eq.self_of_nhds] at h1 h2
  rw [norm_eq_sqrt_real_inner, inner_imQ] at h2
  rw [show imQ _ = _ from map_smul imQCLM _ _, imQCLM_apply, smul_mul_assoc, h1, ← h2]
  exact inv_smul_smul₀ h3 _

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v : W → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : IsSmoothFunctionFamily fun w => direction (he w) (u w))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1)
  (hv : IsSmoothFunctionFamily v)
  (hv0 : ∀ w y, FrameHodge.codifferential (he w) (fun k x => v w x k) y = 0)
  (hM : IsCompact M) {K : Set Y} (hK : IsCompact K) (hK0 : ∀ w ∈ M, ∀ y ∈ K, v w y ≠ 0)
  (hvol : ∃ C, ∀ w ∈ M, ∀ ε > 0,
    (frameVolume (e w)).real {y | √(v w y ⬝ᵥ v w y) ≤ ε} ≤ C * ε ^ 2)
  {A : W → Y → Fin 3 → ℝ} {τ : W → Y → Fin 3 → Fin 3 → ℝ}
  (hA : ∀ w, IsVacuumData (he w) (u w) (v w) (A w) (τ w))

include hE hdir hn hv hv0 hM hK hK0 hvol hA in
/-- **The stress of a solution** off the zeros of the field is nearly that of the vacua, in the
mean. -/
theorem exists_abs_integral_stress_sub_le {S : W → Y → Fin 3 → Fin 3 → ℝ}
    (hS : IsSmoothFunctionFamily S) (hS0 : ∀ w, ∀ y ∉ K, S w y = 0) :
    ∃ C, 0 < C ∧ ∀ w ∈ M, ∀ r, C ≤ r → ∀ x, IsPath (he w) (u w) (v w) 0 r (fun _ => x) →
      |∫ y, ∑ j, ∑ k, S w y j k * (⟪x.2 y, imQ (Pi.single k 1) * spinorDeriv (he w) (u w) y (x.1 y)
          (x.2 y) (fun i => frameDeriv (e w) i x.2 y) j⟫ - τ w y j k) ∂frameVolume (e w)| ≤
        C / r * (∫ y, r * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖
          ∂frameVolume (e w) + 1) := by
  obtain ⟨c, hc, hcK, σ, hσ, h₀⟩ := exists_inv_sqrt_eventuallyEq hv hM hK hK0
  obtain ⟨V, hV, hVv⟩ : ∃ V : W → Y → Fin 3 → ℝ, IsSmoothFunctionFamily V ∧ ∀ w ∈ M, ∀ y ∈ K,
      V w y = (√(v w y ⬝ᵥ v w y))⁻¹ • v w y :=
    ⟨fun w y => σ w y • v w y, hσ.smul hv, fun w hw y hy =>
      congrArg (· • v w y) (h₀ w hw y hy).self_of_nhds⟩
  have hSj (j : Fin 3) : IsSmoothFunctionFamily fun w y => imQ (S w y j) :=
    imQCLM.contMDiff.comp (contMDiff_pi_space.1 hS j)
  obtain ⟨H, hH, hI⟩ := exists_integral_inner_vectorJet hE he
    (G := fun j w y => -(imQ (S w y j) * imQ (V w y))) fun j =>
      (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (hSj j) (hV.clm_comp imQCLM)).neg
  obtain ⟨B, hB, hSB⟩ := exists_norm_le_of_isCompact hM hSj
  obtain ⟨B', hB', hHB⟩ := exists_norm_le_of_isCompact hM fun _ : Unit => hH
  obtain ⟨Q, hQ, hVol⟩ := hE.exists_frameVolume_le he hM
  obtain ⟨C₁, hC₁, h₁⟩ := exists_mul_norm_sq_betaPart_le (he := he) hE (fun w => hdir.contMDiff w)
    hn hM hv hc hcK
  obtain ⟨C₂, hC₂, h₂⟩ := exists_integral_gradientNorm_sq_le (he := he) hE
    (fun w => hdir.contMDiff w) hn hM hv hvol
  refine ⟨1 + C₁ + 2 * B' + 3 * B * (C₁ * (1 + Q) + C₂), by positivity, fun w hw r hr x hx => ?_⟩
  have hr1 : 1 ≤ r := le_trans (by
    have : 0 ≤ C₁ + 2 * B' + 3 * B * (C₁ * (1 + Q) + C₂) := by positivity
    linarith) hr
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hrC : C₁ ≤ r := le_trans (by
    have : 0 ≤ 1 + 2 * B' + 3 * B * (C₁ * (1 + Q) + C₂) := by positivity
    linarith) hr
  obtain ⟨hxs, -, hxd⟩ := isPath_const_iff.1 hx
  set n := direction (he w) (u w)
  set q : Y → Fin 3 → ℝ := fun y => spinorVector (n y) (x.2 y)
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ q := contMDiff_pi_space.2 fun k =>
    (isSmoothFunctionFamily_spinorVector (hdir.contMDiff w) (isSmoothFunctionFamily_const hxs.2)
      k).contMDiff 0
  set g := gradientNorm (he w) (u w) (fun _ => x.1) (fun _ => x.2) 0
  set R : Y → ℝ := fun y => ∑ j, ⟪imQ (S w y j) * (imQ (V w y) * x.2 y - x.2 y * imQ (n y)),
        covariantPath (he w) (u w) (fun _ => x.1) (some j) (fun _ => x.2) 0 y * imQ (n y)⟫
  have hz : imQ (0 : Fin 3 → ℝ) = 0 := map_zero imQCLM
  have h3 (y : Y) : ∑ j, ∑ k, S w y j k * (⟪x.2 y, imQ (Pi.single k 1) *
      spinorDeriv (he w) (u w) y (x.1 y) (x.2 y) (fun i => frameDeriv (e w) i x.2 y) j⟫ -
        τ w y j k) = ∑ j, ⟪-(imQ (S w y j) * imQ (V w y)),
          vectorJet (he w) (fun y => q y - v w y) j y⟫ + R y := by
    by_cases hy : y ∈ K
    · obtain ⟨a, ψ, -, -, h⟩ := exists_isVacuumAt hE hdir hn hv hv0 (hK0 w hw y hy)
      have h := h.self_of_nhds
      have h4 := sum_stress_eq (y := y) (hdir.contMDiff w) (hn w) hxs (.of_forall hxd) (S w y)
        (V w y)
      have h5 := sum_stress_eq (hdir.contMDiff w) (hn w) h.isSmoothField h.dirac_eq_zero (S w y)
        (V w y)
      have h6 := h.imQ_mul_eq (hn w) (hK0 w hw y hy)
      rw [← hVv w hw y hy] at h6
      have h7 (j : Fin 3) := vectorJet_congr (he := he w) h.spinorVector_eq j
      simp only [(hA w).inner_eq (hK0 w hw y hy) h, h6, sub_self, mul_zero, inner_zero_left,
        Finset.sum_const_zero, add_zero, h7] at h5
      simp only [mul_sub, Finset.sum_sub_distrib, h4, h5, vectorJet_sub hq (hv.contMDiff w),
        inner_sub_right, R]
      ring
    · simp [R, hS0 w y hy, hz]
  have h4 (y : Y) : |R y| ≤ 3 * B / r * (C₁ * (r * ‖q y - v w y‖ + 1) + g y ^ 2) := by
    by_cases hy : y ∈ K
    · have h5 := h₁ w hw r hrC x hx y hy _ (hVv w hw y hy)
      set b := ‖betaPart (V w y) (n y) (x.2 y)‖
      have h6 : |R y| ≤ ∑ j : Fin 3, B * (2 * b) * g y := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_mul, norm_mul, norm_imQ (hn w y), mul_one, norm_imQ_mul_sub (hn w y)]
        gcongr
        · exact hSB j w hw y
        · exact norm_covariantPath_le (some j) 0 y
      have h7 : 2 * b * g y ≤ (r ^ 2 * b ^ 2 + g y ^ 2) / r := by
        rw [le_div_iff₀ hr0]
        nlinarith [sq_nonneg (r * b - g y)]
      refine h6.trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      calc 3 * (B * (2 * b) * g y) = 3 * B * (2 * b * g y) := by ring
        _ ≤ 3 * B * ((r ^ 2 * b ^ 2 + g y ^ 2) / r) := by gcongr
        _ ≤ 3 * B * ((C₁ * (r * ‖q y - v w y‖ + 1) + g y ^ 2) / r) := by gcongr
        _ = _ := by ring
    · have h5 : R y = 0 := by simp [R, hS0 w y hy, hz]
      rw [h5, abs_zero]
      positivity
  have hf := hq.sub (hv.contMDiff w)
  have hcq : Continuous fun y => ‖q y - v w y‖ := hf.continuous.norm
  have hgc : Continuous fun y => g y ^ 2 := ((isSmoothFunctionFamily_gradientNorm_sq (he := he w)
    (hdir.contMDiff w) (isSmoothFunctionFamily_const hxs.1)
      (isSmoothFunctionFamily_const hxs.2)).contMDiff 0).continuous
  have hc1 : Continuous fun y => ∑ j, ⟪-(imQ (S w y j) * imQ (V w y)),
      vectorJet (he w) (fun y => q y - v w y) j y⟫ :=
    continuous_finsetSum _ fun j _ => (((hSj j).contMDiff w).continuous.mul
      ((hV.clm_comp imQCLM).contMDiff w).continuous).neg.inner
        (((isFrameFamily_const (he w)).vectorJet (fun _ => he w)
          (isSmoothFunctionFamily_const (P := ℝ) hf) j).contMDiff 0).continuous
  have hcn : Continuous fun y => imQ (n y) := ((hdir.clm_comp imQCLM).contMDiff w).continuous
  have hc2 : Continuous R :=
    continuous_finsetSum _ fun j _ => (((hSj j).contMDiff w).continuous.mul
      ((((hV.clm_comp imQCLM).contMDiff w).continuous.mul hxs.2.continuous).sub
        (hxs.2.continuous.mul hcn))).inner ((((isSmoothFunctionFamily_covariantPath
          (hdir.contMDiff w) (isSmoothFunctionFamily_const hxs.1) (some j)
            (isSmoothFunctionFamily_const hxs.2)).contMDiff 0).continuous).mul hcn)
  set I := ∫ y, r * ‖q y - v w y‖ ∂frameVolume (e w)
  have hI0 : 0 ≤ I := integral_nonneg fun y => by positivity
  have h5 : ‖∫ y, ⟪H w y, imQ (q y - v w y)⟫ ∂frameVolume (e w)‖ ≤ 2 * B' / r * I := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (integrable_frameVolume (he w) (by fun_prop))
      (.of_forall fun y => ?_)
    have h6 : ‖imQ (q y - v w y)‖ ≤ 2 * ‖q y - v w y‖ :=
      norm_imQ_le_of_abs_le fun k => norm_le_pi_norm (q y - v w y) k
    calc ‖⟪H w y, imQ (q y - v w y)⟫‖ ≤ ‖H w y‖ * ‖imQ (q y - v w y)‖ := norm_inner_le_norm _ _
      _ ≤ B' * (2 * ‖q y - v w y‖) := by
        gcongr
        exact hHB () w hw y
      _ = _ := by field_simp
  have h6 : ‖∫ y, R y ∂frameVolume (e w)‖ ≤ 3 * B / r * (C₁ * (I + Q) + C₂ * (I + 1)) := by
    refine (norm_integral_le_of_norm_le (integrable_frameVolume (he w) (by fun_prop))
      (.of_forall h4)).trans ?_
    have hfin := isFiniteMeasure_frameVolume (he w)
    rw [integral_const_mul, integral_add, integral_const_mul, integral_add, integral_const,
      smul_eq_mul, mul_one]
    · gcongr
      · exact hVol w hw
      · exact h₂ w hw r hr1 x hx
    all_goals exact integrable_frameVolume (he w) (by fun_prop)
  simp only [h3]
  rw [integral_add (integrable_frameVolume (he w) hc1) (integrable_frameVolume (he w) hc2),
    hI w _ hf]
  refine (abs_add_le _ _).trans ((add_le_add h5 h6).trans ?_)
  have h7 : I + Q ≤ (1 + Q) * (I + 1) := by nlinarith
  calc 2 * B' / r * I + 3 * B / r * (C₁ * (I + Q) + C₂ * (I + 1)) ≤
      2 * B' / r * (I + 1) + 3 * B / r * (C₁ * ((1 + Q) * (I + 1)) + C₂ * (I + 1)) := by
        gcongr
        linarith
    _ = (2 * B' + 3 * B * (C₁ * (1 + Q) + C₂)) / r * (I + 1) := by ring
    _ ≤ _ := by
      gcongr
      linarith

end SeibergWitten.LargeField
