/-
The energy of solutions from their mass off the zeros of the field.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.FieldLength
import Canon.Lemmas.SeibergWitten.MovingPath.FlowEnergy
import Canon.Lemmas.SeibergWitten.MovingPath.LineOver
import Canon.Lemmas.SeibergWitten.MovingPath.NearZeroFlux
import Canon.Lemmas.SeibergWitten.MovingPath.OuterFlux

/-!
# The energy from the mass off the zeros

Let the perturbation `r F` of the Seiberg-Witten equations on a closed three-manifold be nearly a
gradient near the zeros of `F`. The energy of a solution is bounded by that of its velocity and the
flux of its curvature through `F`. The flux through a gradient is zero. Near the zeros the rest of
the flux is small against the energy, and elsewhere it is bounded by the mass of the solution.

## Main results

* `SeibergWitten.MovingPath.exists_integral_energyDensity_le_of_mass`: the energy is at most a
  multiple of `r`, if that of the velocity is and if the mass off the zeros is bounded.
-/

open Manifold MeasureTheory Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The derivatives of a path of functions up to the order `k` vanish off its support. -/
private theorem derivSize_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set (ℝ × Y)} (hK : IsClosed K) {f : ℝ → Y → V} (h : ∀ p ∉ K, f p.1 p.2 = 0) (k : ℕ)
    {p : ℝ × Y} (hp : p ∉ K) : derivSize e k f p.1 p.2 = 0 := by
  induction k generalizing f with
  | zero => simp [derivSize, h p hp]
  | succ k ih =>
    simp [derivSize, h p hp, fun i => ih fun p hp => pathDeriv_eq_zero (e := e) hK h i hp]

variable [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

include hdir hn

/-- The energy at one time, from the flux of the curvature off the zeros of the field. -/
private theorem exists_integral_energyDensity_le_of_flux {F₀ : Y → Fin 3 → ℝ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F₀) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {D : ℝ} (h : ∀ y k, |F₀ y k - frameDeriv e k f y| ≤ D * (F₀ y ⬝ᵥ F₀ y)) {c : ℝ} (hc : 0 < c) :
    ∃ χ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ ∧ (∃ c' > 0, ∀ y, F₀ y ⬝ᵥ F₀ y < c' → χ y = 0) ∧
      ∃ C, 0 ≤ C ∧ ∀ F r z t, 1 ≤ r → IsSmoothFunctionFamily F →
        (∀ y, ‖F t y‖ ≤ D ∧ (F₀ y ⬝ᵥ F₀ y < c → F t y = F₀ y)) →
        IsFlowOn he u (fun t _ => (r • F t, 0)) univ z →
        ∫ y, energyDensity he u (fun t => r • F t) z t y ∂frameVolume e ≤ C * r +
          18 * ∫ y, (∑ k, deriv (fun s => (z s).1 y k) t ^ 2 + ‖deriv (fun s => (z s).2 y) t‖ ^ 2)
            ∂frameVolume e -
          8 * r * ∫ y, χ y * ((F t y - fun k => frameDeriv e k f y) ⬝ᵥ
            MonopoleFloer.starCurvature he u (z t).1 y) ∂frameVolume e := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_energyDensity_slice_le (he := he) hdir hn D
  obtain ⟨χ, hχ, hχ0, hχ1, C₂, h₂⟩ :=
    exists_abs_integral_near_zeros_le hdir hn hF hf h hc (by norm_num : (0 : ℝ) < 1 / 8)
  refine ⟨fun y => 1 - χ y, contMDiff_const.sub hχ, hχ1.imp fun c' hc' => ⟨hc'.1, fun y hy => by
    simp [hc'.2 y hy]⟩, 2 * C₁ + 8 * |C₂|, by positivity, fun F r z t hr hF' hFt hz => ?_⟩
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1.1
  set B := MonopoleFloer.starCurvature he u (z t).1
  set G : Y → Fin 3 → ℝ := fun y k => frameDeriv e k f y
  have hB : Continuous B := continuous_pi fun k =>
    ((isSmoothFunctionFamily_starCurvature hdir ha k).contMDiff t).continuous
  have hG : Continuous G := continuous_pi fun k =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hf).continuous
  have hi {k : Y → ℝ} (hk : Continuous k) : Integrable k (frameVolume e) :=
    integrable_frameVolume he hk
  have hi₁ : Integrable (fun y => G y ⬝ᵥ B y) (frameVolume e) := hi (hG.dotProduct hB)
  have hi₂ : Integrable (fun y => χ y * ((F₀ y - G y) ⬝ᵥ B y)) (frameVolume e) :=
    hi (hχ.continuous.mul ((hF.continuous.sub hG).dotProduct hB))
  have hi₃ : Integrable (fun y => (1 - χ y) * ((F t y - G y) ⬝ᵥ B y)) (frameVolume e) :=
    hi ((continuous_const.sub hχ.continuous).mul
      (((hF'.contMDiff t).continuous.sub hG).dotProduct hB))
  have h3 : ∫ y, F t y ⬝ᵥ B y ∂frameVolume e = ∫ y, χ y * ((F₀ y - G y) ⬝ᵥ B y) ∂frameVolume e +
      ∫ y, (1 - χ y) * ((F t y - G y) ⬝ᵥ B y) ∂frameVolume e := by
    have h3 : ∫ y, G y ⬝ᵥ B y ∂frameVolume e = 0 :=
      integral_frameDeriv_dotProduct_starCurvature hdir hn hf (isSmoothField_slice hz.1 t).1
    rw [← zero_add (∫ y, χ y * _ ∂_), ← h3, ← integral_add' hi₁ hi₂,
      ← integral_add' (hi₁.add hi₂) hi₃]
    refine integral_congr_ae (.of_forall fun y => ?_)
    rcases (le_or_gt c (F₀ y ⬝ᵥ F₀ y)).imp (hχ0 y) (hFt y).2 with h4 | h4
    · simp [h4, sub_dotProduct]
    · simp only [h4, sub_dotProduct, Pi.add_apply]
      ring
  have h4 : r * |∫ y, χ y * ((F₀ y - G y) ⬝ᵥ B y) ∂frameVolume e| ≤ C₂ * r +
    1 / 8 * ∫ y, energyDensity he u (fun t => r • F t) z t y ∂frameVolume e :=
      h₂ F r z t hr hF' hz.1 hFt
  have h5 := h₁ F r z univ t hr hF' (fun y => (hFt y).1) hz (mem_univ t)
  have h6 := mul_le_mul_of_nonneg_left (neg_le_abs (∫ y, χ y * ((F₀ y - G y) ⬝ᵥ B y)
    ∂frameVolume e)) (by linarith : 0 ≤ r)
  have h7 := mul_le_mul_of_nonneg_right (le_abs_self C₂) (by linarith : 0 ≤ r)
  rw [h3] at h5
  linarith

/-- The energy from the mass off the zeros, in a fixed interval of time. -/
private theorem exists_integral_energyDensity_zero_le {F₀ : Y → Fin 3 → ℝ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F₀) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (D : ℝ) (h : ∀ y k, |F₀ y k - frameDeriv e k f y| ≤ D * (F₀ y ⬝ᵥ F₀ y)) {c : ℝ}
    (hc : 0 < c) : ∃ c' > 0, ∀ E, ∃ C, ∀ F r z, C ≤ r → IsSmoothFunctionFamily F →
      (∀ t ∈ Icc (-1) 2, ∀ y, derivSize e 3 F t y ≤ D ∧
        (F₀ y ⬝ᵥ F₀ y < c → F t y = F₀ y) ∧ (c ≤ F₀ y ⬝ᵥ F₀ y → 1 ≤ D * (F t y ⬝ᵥ F t y))) →
      IsFlowOn he u (fun t _ => (r • F t, 0)) univ z →
      ∫ p in Icc (-1) 2 ×ˢ univ, (∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 +
        ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2) ∂(volume.prod (frameVolume e)) ≤ E * r →
      ∫ p in Icc (-1) 2 ×ˢ {y | c' ≤ F₀ y ⬝ᵥ F₀ y},
        |r * √(F p.1 p.2 ⬝ᵥ F p.1 p.2) - ‖(z p.1).2 p.2‖ ^ 2| ∂(volume.prod (frameVolume e)) ≤ E →
      ∫ p in Icc 0 1 ×ˢ univ, energyDensity he u (fun t => r • F t) z p.1 p.2
        ∂(volume.prod (frameVolume e)) ≤ C * r := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨χ, hχ, ⟨c', hc', hχ0⟩, C₁, hC₁, h₁⟩ :=
    exists_integral_energyDensity_le_of_flux hdir hn hF hf h hc
  refine ⟨c', hc', fun E => ?_⟩
  have hm : 0 < min (c' / 2) (|D| + 1)⁻¹ := lt_min (half_pos hc') (by positivity)
  obtain ⟨D₁, hD₁⟩ := exists_isFieldAt he (Real.sqrt_pos.2 hm) D
  have hF2 : Continuous fun y => F₀ y ⬝ᵥ F₀ y := hF.continuous.dotProduct hF.continuous
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb : closedBall (1 / 2 : ℝ) 1 ⊆ Ioo (-1) 2 := fun t ht => by
    rw [Real.closedBall_eq_Icc] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set A : Set (ℝ × Y) := closedBall (1 / 2) 1 ×ˢ {y | c' ≤ F₀ y ⬝ᵥ F₀ y}
  set B : Set (ℝ × Y) := Icc (-1) 2 ×ˢ {y | c' / 2 ≤ F₀ y ⬝ᵥ F₀ y} with hB'
  have hA : IsCompact A :=
    (isCompact_closedBall _ _).prod (isClosed_le continuous_const hF2).isCompact
  have hB : IsCompact B := isCompact_Icc.prod (isClosed_le continuous_const hF2).isCompact
  have hAB : A ⊆ interior B := by
    rw [hB', interior_prod_eq, interior_Icc]
    exact prod_mono hb fun y hy => mem_interior.2 ⟨{y | c' / 2 < F₀ y ⬝ᵥ F₀ y},
      ofPred_subset_ofPred.2 fun _ => le_of_lt, isOpen_lt continuous_const hF2,
        (half_lt_self hc').trans_le hy⟩
  set g : ℝ → Y → ℝ := fun t y => b t * χ y
  have hg : IsSmoothFunctionFamily g :=
    (b.contDiff.contMDiff.comp contMDiff_fst).mul (hχ.comp contMDiff_snd)
  have hg0 : ∀ p ∉ A, g p.1 p.2 = 0 := by
    intro p hp
    rcases not_and_or.1 hp with hp | hp
    · simp [g, b.zero_of_le_dist (not_le.1 hp).le]
    · simp [g, hχ0 _ (not_le.1 hp)]
  obtain ⟨K₁, hK₁⟩ := exists_derivSize_le he hA 2 hg hg0
  set G : Y → Fin 3 → ℝ := fun y k => frameDeriv e k f y
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ G := contMDiff_pi_space.2 fun k =>
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hf
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_derivSize_const_le he hG.neg 2
  set L := (2 ^ (2 + 1) - 1) *
    ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))‖ * (|K₁| * (|D| + K₂))
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (by positivity)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_abs_integral_dotProduct_starCurvature_le (he := he) hdir hn
    (max D₁ L) E hB hA hAB
  refine ⟨C₂ + |3 * C₁ + 18 * E + 8 * C₂|, fun F r z hr hF' hFt hz h3 h4 => ?_⟩
  have hr1 : C₂ ≤ r := by linarith [abs_nonneg (3 * C₁ + 18 * E + 8 * C₂)]
  obtain ⟨l, v, hlv, hl⟩ := hD₁ F hF'
  set X : ℝ → Y → Fin 3 → ℝ := fun t y => g t y • (F t y + -G y)
  have hG' : IsSmoothFunctionFamily fun (_ : ℝ) y => -G y :=
    LargeField.isSmoothFunctionFamily_const hG.neg
  have hX : IsSmoothFunctionFamily X :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.lsmul ℝ ℝ) hg (hF'.add hG')
  have hX0 : ∀ p ∉ A, X p.1 p.2 = 0 := fun p hp => by simp [X, hg0 p hp]
  have hXD : ∀ t y, derivSize e 2 X t y ≤ max D₁ L := by
    intro t y
    by_cases hp : (t, y) ∈ A
    · refine ((derivSize_bilin_le he (ContinuousLinearMap.lsmul ℝ ℝ) 2 hg (hF'.add hG') t y).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul ((hK₁ t y).trans (le_abs_self _)) ?_
          (derivSize_nonneg _ _ _ _) (abs_nonneg _)) (mul_nonneg (by norm_num)
            (ContinuousLinearMap.opNorm_nonneg _)))).trans (le_max_right D₁ L)
      exact (derivSize_add_le he 2 hF' hG' t y).trans (add_le_add ((derivSize_mono (by norm_num) F
        t y).trans ((hFt t (interior_subset (hAB hp)).1 y).1.trans (le_abs_self D))) (hK₂ t y))
    · exact (derivSize_eq_zero hA.isClosed hX0 2 hp).trans_le (hL.trans (le_max_right D₁ L))
  have h5 : ∀ p ∈ B, √(min (c' / 2) (|D| + 1)⁻¹) ≤ √(F p.1 p.2 ⬝ᵥ F p.1 p.2) := by
    intro p hp
    refine Real.sqrt_le_sqrt ?_
    obtain ⟨-, h5, h6⟩ := hFt _ hp.1 p.2
    rcases lt_or_ge (F₀ p.2 ⬝ᵥ F₀ p.2) c with h7 | h7
    · exact (min_le_left _ _).trans (hp.2.trans_eq (by rw [h5 h7]))
    · refine (min_le_right _ _).trans ((inv_le_iff_one_le_mul₀ (by positivity)).2 ?_)
      have h8 : 0 ≤ F p.1 p.2 ⬝ᵥ F p.1 p.2 := dotProduct_self_star_nonneg _
      linarith [h6 h7, mul_le_mul_of_nonneg_right (le_abs_self D) h8]
  have hr0 : 0 < r := by linarith
  have hsq (x : ℍ[ℝ]) : r * ‖(√r)⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt hr0.le,
      mul_inv_cancel_left₀ hr0.ne']
  set z' : ℝ → MonopoleFloer.Field Y := fun t => ((z t).1, (√r)⁻¹ • (z t).2)
  have h6 : ∀ p ∈ B, l p.1 p.2 = √(F p.1 p.2 ⬝ᵥ F p.1 p.2) ∧
      IsFieldAt e (max D₁ L) l v p.1 p.2 ∧ IsPathAt he u l v r z' p.1 p.2 := by
    intro p hp
    obtain ⟨h6, h7⟩ := hl p.1 p.2 (h5 p hp)
    refine ⟨h6, (h7 (hFt _ hp.1 _).1).mono (le_max_left _ _), isPathAt_of_timeDeriv_eq hr0 hz.1
      (fun t => hz.2 t (mem_univ t)) (.of_forall fun q => ?_)⟩
    rw [mul_smul, (hlv q.1 q.2).2]
    rfl
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.1.2
  set e₁ : ℝ × Y → ℝ := fun p => energyDensity he u (fun t => r • F t) z p.1 p.2
  set e₂ : ℝ × Y → ℝ := fun p => ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 +
    ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2
  set e₃ : ℝ × Y → ℝ := fun p => X p.1 p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2
  set e₄ : ℝ × Y → ℝ := fun p => |r * √(F p.1 p.2 ⬝ᵥ F p.1 p.2) - ‖(z p.1).2 p.2‖ ^ 2|
  have hc₁ : Continuous e₁ := continuous_energyDensity hdir (hF'.const_smul r) hz.1
  have hc₂ : Continuous e₂ := (continuous_finsetSum _ fun k _ =>
    ((isSmoothFunctionFamily_apply ha k).pathDeriv he none).continuous.pow 2).add
      ((hφ.pathDeriv he none).continuous.norm.pow 2)
  have hc₃ : Continuous e₃ := continuous_finsetSum _ fun k _ =>
    (isSmoothFunctionFamily_apply hX k).continuous.mul
      (isSmoothFunctionFamily_starCurvature hdir ha k).continuous
  have hc₄ : Continuous e₄ := ((continuous_const.mul (hF'.continuous.dotProduct
    hF'.continuous).sqrt).sub (hφ.continuous.norm.pow 2)).abs
  have hi {k : ℝ × Y → ℝ} (hk : Continuous k) {S : Set (ℝ × Y)} (hS : IsCompact S) :
      IntegrableOn k S (volume.prod (frameVolume e)) := hk.continuousOn.integrableOn_compact hS
  have hS : IsCompact (Icc (-1 : ℝ) 2 ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  have h7 : |∫ p, e₃ p ∂(volume.prod (frameVolume e))| ≤ C₂ := by
    refine h₂ l v r z' X hr1 (fun p hp => (h6 p hp).2) ?_ ?_ hX hXD hX0
    · refine (setIntegral_congr_fun hB.measurableSet fun p hp => ?_).trans_le ((setIntegral_mono_set
        (hi hc₂ hS) (.of_forall fun p => ?_) (prod_mono_right (subset_univ _)).eventuallyLE).trans
          h3)
      · have h7 : deriv (fun s => (z' s).2 p.2) p.1 = (√r)⁻¹ • deriv (fun s => (z s).2 p.2) p.1 :=
          deriv_const_smul _ (hφ.differentiableAt p.2 p.1)
        simp only [h7, hsq]
        rfl
      · simp only [e₂, Pi.zero_apply]
        positivity
    · refine (setIntegral_congr_fun hA.measurableSet fun p hp => ?_).trans_le ((setIntegral_mono_set
        (hi hc₄ (isCompact_Icc.prod (isClosed_le continuous_const hF2).isCompact))
          (.of_forall fun p => abs_nonneg _)
            (prod_mono_left (hb.trans Ioo_subset_Icc_self)).eventuallyLE).trans h4)
      have h7 : r * defect l z' p.1 p.2 =
          r * √(F p.1 p.2 ⬝ᵥ F p.1 p.2) - ‖(z p.1).2 p.2‖ ^ 2 := by
        rw [defect, (h6 p (interior_subset (hAB hp))).1, mul_sub]
        exact congrArg _ (hsq _)
      simp only [e₄, ← h7, abs_mul, abs_of_pos hr0]
  have hbc : Continuous fun p : ℝ × Y => b p.1 * e₁ p :=
    (b.continuous.comp continuous_fst).mul hc₁
  have he₁ (p : ℝ × Y) : 0 ≤ e₁ p := by
    simp only [e₁, energyDensity]
    positivity
  have h8 : ∫ p in Icc 0 1 ×ˢ univ, e₁ p ∂(volume.prod (frameVolume e)) ≤
      ∫ p in Icc (-1) 2 ×ˢ univ, b p.1 * e₁ p ∂(volume.prod (frameVolume e)) := by
    refine (setIntegral_congr_fun (measurableSet_Icc.prod .univ) fun p hp => ?_).trans_le
      (setIntegral_mono_set (hi hbc hS) (.of_forall fun p => mul_nonneg b.nonneg (he₁ p))
        (prod_mono_left (Icc_subset_Icc (by norm_num) (by norm_num))).eventuallyLE)
    rw [b.one_of_mem_closedBall, one_mul]
    rw [Real.closedBall_eq_Icc]
    exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have h9 : ∀ t ∈ Icc (-1 : ℝ) 2, ∫ y, b t * e₁ (t, y) ∂frameVolume e ≤ C₁ * r +
      18 * ∫ y, e₂ (t, y) ∂frameVolume e - 8 * r * ∫ y, e₃ (t, y) ∂frameVolume e := by
    intro t ht
    have h9 := mul_le_mul_of_nonneg_left (h₁ F r z t (hC₂.trans hr1) hF' (fun y =>
      ⟨(norm_le_derivSize (e := e) 3 F t y).trans (hFt t ht y).1, (hFt t ht y).2.1⟩) hz)
        (b.nonneg (x := t))
    have h10 : ∫ y, e₃ (t, y) ∂frameVolume e = b t * ∫ y, χ y * ((F t y - G y) ⬝ᵥ
        MonopoleFloer.starCurvature he u (z t).1 y) ∂frameVolume e := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [e₃, X, g, smul_dotProduct, smul_eq_mul, mul_assoc, sub_eq_add_neg]
    have h11 : 0 ≤ ∫ y, e₂ (t, y) ∂frameVolume e := integral_nonneg fun y => by
      simp only [e₂, Pi.zero_apply]
      positivity
    have h12 := mul_nonneg (sub_nonneg.2 (b.le_one (x := t)))
      (by positivity : 0 ≤ C₁ * r + 18 * ∫ y, e₂ (t, y) ∂frameVolume e)
    rw [integral_const_mul, h10]
    refine h9.trans ?_
    simp only [e₂] at h12 ⊢
    linarith
  have hμ {k : ℝ × Y → ℝ} (hk : Continuous k) :
      Integrable k ((volume.restrict (Icc (-1 : ℝ) 2)).prod (frameVolume e)) := by
    have h := hi hk hS
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h
  have hi₂ := (hμ hc₂).integral_prod_left.const_mul 18
  have hi₃ := (hμ hc₃).integral_prod_left.const_mul (8 * r)
  have h10 : ∫ p in Icc (-1) 2 ×ˢ univ, e₃ p ∂(volume.prod (frameVolume e)) =
      ∫ p, e₃ p ∂(volume.prod (frameVolume e)) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      simp only [e₃, hX0 p fun h => hp ⟨Ioo_subset_Icc_self (hb h.1), mem_univ _⟩, zero_dotProduct]
  rw [← h10] at h7
  rw [← Measure.prod_restrict, Measure.restrict_univ, integral_prod _ (hμ hc₂)] at h3
  rw [← Measure.prod_restrict, Measure.restrict_univ, integral_prod _ (hμ hc₃)] at h7
  rw [← Measure.prod_restrict (s := Icc (-1) 2), Measure.restrict_univ,
    integral_prod _ (hμ hbc)] at h8
  have h11 := setIntegral_mono_on (hμ hbc).integral_prod_left
    (((integrable_const (C₁ * r)).add hi₂).sub hi₃) measurableSet_Icc h9
  rw [integral_sub' ((integrable_const (C₁ * r)).add hi₂) hi₃,
    integral_add' (integrable_const (C₁ * r)) hi₂, integral_const_mul 18,
    integral_const_mul (8 * r), setIntegral_const, Real.volume_real_Icc, smul_eq_mul,
    (by norm_num : max (2 - -1) 0 = (3 : ℝ))] at h11
  have h12 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h7) hr0.le
  have h13 := mul_le_mul_of_nonneg_right (le_abs_self (3 * C₁ + 18 * E + 8 * C₂)) hr0.le
  have h14 : 0 ≤ C₂ * r := by positivity
  linarith

/-- **The energy from the mass off the zeros**, for fields that do not move near their zeros and are
nearly gradients there. -/
theorem exists_integral_energyDensity_le_of_mass {F₀ : Y → Fin 3 → ℝ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F₀) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (D : ℝ) (h : ∀ y k, |F₀ y k - frameDeriv e k f y| ≤ D * (F₀ y ⬝ᵥ F₀ y)) {c : ℝ}
    (hc : 0 < c) : ∃ c' > 0, ∀ E, ∃ C, ∀ F r z s, C ≤ r → IsSmoothFunctionFamily F →
      (∀ t ∈ Icc (s - 1) (s + 2), ∀ y, derivSize e 3 F t y ≤ D ∧
        (F₀ y ⬝ᵥ F₀ y < c → F t y = F₀ y) ∧ (c ≤ F₀ y ⬝ᵥ F₀ y → 1 ≤ D * (F t y ⬝ᵥ F t y))) →
      IsFlowOn he u (fun t _ => (r • F t, 0)) univ z →
      ∫ p in Icc (s - 1) (s + 2) ×ˢ univ, (∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 +
        ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2) ∂(volume.prod (frameVolume e)) ≤ E * r →
      ∫ p in Icc (s - 1) (s + 2) ×ˢ {y | c' ≤ F₀ y ⬝ᵥ F₀ y},
        |r * √(F p.1 p.2 ⬝ᵥ F p.1 p.2) - ‖(z p.1).2 p.2‖ ^ 2| ∂(volume.prod (frameVolume e)) ≤ E →
      ∫ p in Icc s (s + 1) ×ˢ univ, energyDensity he u (fun t => r • F t) z p.1 p.2
        ∂(volume.prod (frameVolume e)) ≤ C * r := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨c', hc', h₁⟩ := exists_integral_energyDensity_zero_le hdir hn hF hf D h hc
  refine ⟨c', hc', fun E => ?_⟩
  obtain ⟨C, h₁⟩ := h₁ E
  refine ⟨C, fun F r z s hr hF' hFt hz h2 h3 => ?_⟩
  have hs : s - 1 = -1 + s ∧ s + 2 = 2 + s := ⟨by ring, add_comm _ _⟩
  rw [hs.1, hs.2, ← setIntegral_comp_add_const] at h2 h3
  have h4 (t : ℝ) (y : Y) (k : Fin 3) := deriv_comp_add_const (fun t => (z t).1 y k) s t
  have h5 := h₁ (fun t => F (t + s)) r (fun t => z (t + s)) hr
    (isSmoothFunctionFamily_comp_add_const hF' s) (fun t ht y => ?_) (hz.shift s) ?_ h3
  · have h6 := setIntegral_comp_add_const (ν := frameVolume e)
      (fun p => energyDensity he u (fun t => r • F t) z p.1 p.2) univ s 0 1
    have h7 (t : ℝ) (y : Y) := gradientNorm_comp_add_const (he := he) (u := u) (fun t => (z t).1)
      (fun t => (z t).2) s t y
    rw [zero_add, add_comm 1 s] at h6
    refine (h6.symm.trans (integral_congr_ae (.of_forall fun p => ?_))).trans_le h5
    simp only [energyDensity, h4, h7]
  · have h5 := hFt (t + s) ⟨by linarith [ht.1], by linarith [ht.2]⟩ y
    exact ⟨(derivSize_comp_add_const 3 F s t y).trans_le h5.1, h5.2⟩
  · have h5 (t : ℝ) (y : Y) := deriv_comp_add_const (fun t => (z t).2 y) s t
    simpa only [h4, h5] using h2

end SeibergWitten.MovingPath
