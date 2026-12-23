/-
The mass of a solution over an open set from the number of its zeros.
-/
import Canon.Lemmas.SeibergWitten.LargeField.FlowBox
import Canon.Lemmas.SeibergWitten.LargeField.LocalMass
import Canon.Lemmas.SeibergWitten.LargeField.WindingEnergy

/-!
# The mass from the number of zeros

Let `(a, φ)` be a solution with the perturbation `r v - b` over an open set `U` of a closed
three-manifold. The two-form of the zeros of the part `α` of `φ` is the derivative of its phase
minus the curvature, and along the field `v` the curvature is minus the density of the mass. So in a
flow box of `v` the mass is bounded by the integral of the numbers of zeros on the discs across the
lines.

## Main results

* `SeibergWitten.LargeField.exists_integral_le_of_isWindingForm`: the mass from the two-form of the
  zeros.
* `SeibergWitten.LargeField.exists_mass_le_of_integral`: the mass in a flow box.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix Topology
open Set Quaternion Manifold MeasureTheory FurtherProofs.MonopoleKnot EmbeddedContact

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] {S : ℝ} {U : Set Y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hS : 0 < S) (hU : IsOpen U)

include hdir hn hv hv1 hb hS hU in
/-- **The derivative of the phase** has an integral with a cut-off that is bounded by the root of
the mass. -/
theorem exists_integral_mul_norm_phaseForm_le (K : ℝ) : ∃ C, 0 < C ∧
    ∀ η, IsCutOff he K S U η → ∀ r, 0 ≤ r → ∀ D z, IsPathOn he u v b r D S U z →
      ∫ t in (-S)..S, ∫ y in U, η t y * ‖imQ (phaseForm he u v z t y)‖ ∂frameVolume e ≤
      C * √(1 + ∫ t in (-S)..S, ∫ y in U,
        η t y ^ 2 * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|) ∂frameVolume e) := by
  have hSS : -S ≤ S := by linarith
  obtain ⟨P, hP, h₁⟩ := exists_gradientNorm_parts_le (W := ℝ) (M := {0}) (he := fun _ => he)
    (u := fun _ => u) (v := fun _ => v) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn)
    isCompact_singleton (isSmoothFunctionFamily_const hv) (fun _ => hv1)
  obtain ⟨C₀, hC₀, h₂⟩ := exists_integral_sq_mul_gradientNorm_sq_le (he := he) hdir hn hv
    (fun y _ => hv1 y) hb hS hU K
  set V := (S - -S) * (frameVolume e).real U
  have hV : 0 ≤ V := mul_nonneg (by linarith) measureReal_nonneg
  refine ⟨2 * C₀ + 2 * V + 8 * P * |K| * V, by positivity, fun η hη r hr D z hz => ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp only [Measure.restrict_empty, integral_zero_measure, intervalIntegral.integral_zero]
    positivity
  have hs := (hz.isPathAt 0 (by simpa using hS) y₀ hy₀).smooth
  have hα := isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hs
  have hθ := isSmoothFunctionFamily_phaseForm (he := he) (u := u) hdir hv hs
  have hG := isSmoothFunctionFamily_gradientNorm_sq (he := he) (u := u) (a := fun t => (z t).1)
    (f := fun t => (z t).2) hdir hs.1 hs.2
  have hη' := hη.smooth.continuous
  have h3 (t : ℝ) (y : Y) (k : Fin 3) := abs_phaseForm_le (he := he) (v := v) (z := z) hn t y k
  set g := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2)
  set θ := phaseForm he u v z
  let T : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 * ‖imQ (θ p.1 p.2)‖,
    hη'.mul (imQCLM.continuous.comp hθ.continuous).norm⟩
  let G : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 ^ 2 * g p.1 p.2 ^ 2, (hη'.pow 2).mul hG.continuous⟩
  let M : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 ^ 2 * (r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2|),
    (hη'.pow 2).mul
      (continuous_const.mul (continuous_const.sub (hα.continuous.norm.pow 2)).abs)⟩
  have hm : 0 ≤ slabIntegral he U (-S) S M := slabIntegral_nonneg hU.measurableSet hSS
    fun t _ y _ => by
      change 0 ≤ η t y ^ 2 * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|)
      positivity
  have h4 : slabIntegral he U (-S) S G ≤ C₀ * (1 + slabIntegral he U (-S) S M) :=
    h₂ η hη r hr D z hz
  change slabIntegral he U (-S) S T ≤ _ * √(1 + slabIntegral he U (-S) S M)
  have hc := Real.sq_sqrt (by linarith : 0 ≤ 1 + slabIntegral he U (-S) S M)
  have hc1 : 1 ≤ √(1 + slabIntegral he U (-S) S M) := Real.one_le_sqrt.2 (by linarith)
  set c := √(1 + slabIntegral he U (-S) S M)
  have h5 : slabIntegral he U (-S) S (c • T) ≤
      slabIntegral he U (-S) S ((2 : ℝ) • G + (2 * c ^ 2 + 8 * P * |K| * c) • 1) := by
    refine slabIntegral_mono hU.measurableSet hSS fun t ht y hy => ?_
    change c * (η t y * ‖imQ (θ t y)‖) ≤
      2 * (η t y ^ 2 * g t y ^ 2) + (2 * c ^ 2 + 8 * P * |K| * c) * 1
    have h6 : ‖imQ (θ t y)‖ ≤ 4 * g t y + 8 * P := by
      have h7 := (h₁ 0 rfl z hs t y).1
      have h8 := mul_le_mul_of_nonneg_left (hz.norm_le t (abs_lt.2 ht) y hy) hP
      have h9 (k : Fin 3) : θ t y k ^ 2 ≤ (2 * (g t y + P * 2)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((h3 t y k).trans (by linarith)) 2
      have h10 : 0 ≤ g t y := gradientNorm_nonneg t y
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [← real_inner_self_eq_norm_sq, inner_imQ, Fin.sum_univ_three, ← sq, ← sq, ← sq]
      linarith [h9 0, h9 1, h9 2, sq_nonneg (g t y + P * 2)]
    have h7 := mul_le_mul_of_nonneg_left h6 (hη.nonneg t y)
    have h8 := mul_le_mul_of_nonneg_right ((hη.le t y).trans (le_abs_self K)) hP
    have h9 := mul_le_mul_of_nonneg_left (h7.trans (by linarith : _ ≤
      4 * (η t y * g t y) + 8 * P * |K|)) (zero_le_one.trans hc1)
    linarith [sq_nonneg (η t y * g t y - c)]
  simp only [map_add, map_smul, slabIntegral_one, smul_eq_mul] at h5
  change _ ≤ _ + _ * V at h5
  rw [← hc] at h4
  refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le hc1)
  have h6 : 8 * P * |K| * V * c ≤ 8 * P * |K| * V * (c * c) := mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (zero_le_one.trans hc1) hc1) (by positivity)
  linarith

variable (hv0 : ∀ y ∈ U, FrameHodge.codifferential he (fun k x => v x k) y = 0)
  (hb0 : ∀ y ∈ U, FrameHodge.codifferential he (fun k x => b x k) y = 0)

include hdir hn hv hv1 hb hS hU hv0 hb0 in
/-- **The mass from the two-form of the zeros.** -/
theorem exists_integral_le_of_isWindingForm {l : Y → Fin 3 → ℝ}
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) {κ : ℝ} (hκ : 0 < κ) (K D : ℝ) : ∃ C, 0 < C ∧
      ∀ η, IsCutOff he K S U η → (∀ t y, η t y ≠ 0 → l y ⬝ᵥ v y = 1) → ∀ r, C ≤ r → ∀ z,
        IsTamePathOn he u v b κ r D S U z → ∀ τ, IsWindingForm he u v z τ →
        |∫ t in (-S)..S, ∫ y in U, η t y ^ 2 *
          ∑ k, l y k * τ (t, y) ![(0, e (k + 1) y), (0, e (k + 2) y)] ∂frameVolume e| ≤ D →
        ∫ t in (-S)..S, ∫ y in U, η t y ^ 2 * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|)
          ∂frameVolume e ≤ C := by
  have hSS : -S ≤ S := by linarith
  obtain ⟨L, hL, h₀⟩ := exists_norm_le_of_continuous fun _ : Fin 1 =>
    (imQCLM.contMDiff.comp hl).continuous
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_integral_dotProduct_add_le (he := he) hdir hn hv
    (fun y _ => hv1 y) hb hS hU hv0 hb0 hκ K D (|K| * L)
  obtain ⟨K', hK', h₂⟩ := exists_abs_slabIntegral_frameCurl_le (he := he) (U := U) hl K
  obtain ⟨C₃, hC₃, h₃⟩ := exists_integral_mul_norm_phaseForm_le (he := he) hdir hn hv hv1 hb hS hU K
  obtain ⟨B, hB, h₄⟩ := exists_four_pi_mul_apply_eq (he := he) (u := u) hdir hn hv hv1
  obtain ⟨C₅, hC₅, h₅⟩ := exists_norm_le_of_continuous fun _ : Fin 1 =>
    continuous_finsetSum Finset.univ fun k _ => ((continuous_apply k).comp hl.continuous).mul
      ((continuous_apply k).comp hB.continuous)
  set V := (S - -S) * (frameVolume e).real U
  have hV : 0 ≤ V := mul_nonneg (by linarith) measureReal_nonneg
  refine ⟨(1 + C₁ + K ^ 2 * C₅ * V + 2 * (K' * C₃) + 4 * Real.pi * |D|) ^ 2 + C₁, by positivity,
    fun η hη hηl r hr z hz τ hτ hD => ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp only [Measure.restrict_empty, integral_zero_measure, intervalIntegral.integral_zero]
    positivity
  have hK : 0 ≤ K := (hη.nonneg 0 y₀).trans (hη.le 0 y₀)
  have hr1 : C₁ ≤ r := (le_add_of_nonneg_left (sq_nonneg _)).trans hr
  have hs := (hz.isPathAt 0 (by simpa using hS) y₀ hy₀).smooth
  have hα := isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hs
  have hθ := isSmoothFunctionFamily_phaseForm (he := he) (u := u) hdir hv hs
  have hη' := hη.smooth.continuous
  have hl' (k : Fin 3) : Continuous fun p : ℝ × Y => l p.2 k :=
    (continuous_apply k).comp (hl.continuous.comp continuous_snd)
  have h6 := h₃ η hη r (hC₁.le.trans hr1) D z hz.toIsPathOn
  set θ := phaseForm he u v z
  let T : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 * ‖imQ (θ p.1 p.2)‖,
    hη'.mul (imQCLM.continuous.comp hθ.continuous).norm⟩
  let FB : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 ^ 2 * ∑ k, l p.2 k * B p.2 k,
    (hη'.pow 2).mul (continuous_finsetSum _ fun k _ =>
      (hl' k).mul ((continuous_apply k).comp (hB.continuous.comp continuous_snd)))⟩
  let FS : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 ^ 2 *
    (l p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2), (hη'.pow 2).mul
      (continuous_finsetSum _ fun k _ => (hl' k).mul (isSmoothFunctionFamily_starCurvature
        (a := fun t => (z t).1) hdir hs.1 k).continuous)⟩
  let FC : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 ^ 2 *
    ∑ k, l p.2 k * frameCurl he (fun k y => θ p.1 y k) k p.2, (hη'.pow 2).mul
      (continuous_finsetSum _ fun k _ => (hl' k).mul
        ((continuous_apply k).comp (isSmoothFunctionFamily_frameCurl hθ).continuous))⟩
  let M : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 ^ 2 * (r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2|),
    (hη'.pow 2).mul
      (continuous_const.mul (continuous_const.sub (hα.continuous.norm.pow 2)).abs)⟩
  have h7 : |slabIntegral he U (-S) S (FS + M)| ≤ C₁ * √(1 + slabIntegral he U (-S) S M) := by
    refine Eq.trans_le (congrArg abs (intervalIntegral.integral_congr fun t _ =>
      integral_congr_ae (.of_forall fun y => ?_))) (h₁ η hη r hr1 z hz (fun t y => η t y ^ 2 • l y)
        ((hη.smooth.pow 2).smul (hl.comp contMDiff_snd)) fun t y => ?_)
    · simp only [smul_dotProduct, smul_eq_mul]
      rcases eq_or_ne (η t y) 0 with h | h
      · change η t y ^ 2 * _ + η t y ^ 2 * _ = _
        simp [h]
      · rw [hηl t y h, mul_one]
        rfl
    · rw [abs_of_nonneg hK, show imQ (η t y ^ 2 • l y) = η t y ^ 2 • imQ (l y) from
        imQCLM.map_smul _ _, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      have h8 : ‖imQ (l y)‖ ≤ L := h₀ 0 y
      have h9 := mul_le_mul (hη.le t y) h8 (norm_nonneg _) hK
      linarith [mul_le_mul_of_nonneg_left h9 (hη.nonneg t y)]
  have h8 : |slabIntegral he U (-S) S FC| ≤ K' * slabIntegral he U (-S) S T :=
    h₂ η hη.smooth hη.nonneg hη.le (fun i => hη.abs_pathDeriv_le (some i)) (fun t y hy =>
      image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => η p.1 p.2) (x := (t, y)) fun h =>
        hy (hη.tsupport_subset h).2) θ T FC hθ (fun _ _ => rfl) (fun _ _ => rfl) (-S) S hSS
  have h9 : |slabIntegral he U (-S) S ((4 * Real.pi)⁻¹ • (FB - FS + (2 : ℝ) • FC))| ≤ D := by
    refine Eq.trans_le (congrArg abs (intervalIntegral.integral_congr fun t _ =>
      integral_congr_ae (.of_forall fun y => ?_))) hD
    have h9 (k : Fin 3) := (eq_inv_mul_iff_mul_eq₀ (by positivity)).2 (h₄ z hs τ hτ t y k)
    change (4 * Real.pi)⁻¹ * (η t y ^ 2 * ∑ k, l y k * B y k - η t y ^ 2 *
      ∑ k, l y k * MonopoleFloer.starCurvature he u (z t).1 y k +
        2 * (η t y ^ 2 * ∑ k, l y k * frameCurl he (fun k y => θ t y k) k y)) = η t y ^ 2 *
          ∑ k, l y k * τ (t, y) ![(0, e (k + 1) y), (0, e (k + 2) y)]
    simp only [h9, Fin.sum_univ_three]
    ring
  have h10 : |slabIntegral he U (-S) S FB| ≤ slabIntegral he U (-S) S ((K ^ 2 * C₅) • 1) := by
    refine abs_slabIntegral_le hU.measurableSet hSS fun t _ y _ => ?_
    change |η t y ^ 2 * ∑ k, l y k * B y k| ≤ K ^ 2 * C₅ * 1
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_one]
    exact mul_le_mul (pow_le_pow_left₀ (hη.nonneg t y) (hη.le t y) 2) (h₅ 0 y) (abs_nonneg _)
      (sq_nonneg K)
  have hm : 0 ≤ slabIntegral he U (-S) S M := slabIntegral_nonneg hU.measurableSet hSS
    fun t _ y _ => mul_nonneg (sq_nonneg _) (mul_nonneg (hC₁.le.trans hr1) (abs_nonneg _))
  change slabIntegral he U (-S) S T ≤ C₃ * √(1 + slabIntegral he U (-S) S M) at h6
  change slabIntegral he U (-S) S M ≤ _
  have hc := Real.sq_sqrt (by linarith : 0 ≤ 1 + slabIntegral he U (-S) S M)
  have hc1 : 1 ≤ √(1 + slabIntegral he U (-S) S M) := Real.one_le_sqrt.2 (by linarith)
  simp only [map_add, map_sub, map_smul, slabIntegral_one, smul_eq_mul] at h7 h9 h10
  change _ ≤ _ * V at h10
  set m := slabIntegral he U (-S) S M
  set c := √(1 + m)
  rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)] at h9
  have h11 := h8.trans (mul_le_mul_of_nonneg_left h6 hK')
  have h12 := mul_le_mul_of_nonneg_left (le_abs_self D) (by positivity : 0 ≤ 4 * Real.pi)
  have h13 := mul_le_mul_of_nonneg_left hc1
    (by positivity : 0 ≤ 1 + K ^ 2 * C₅ * V + 4 * Real.pi * |D|)
  have h14 : c * c ≤ (1 + C₁ + K ^ 2 * C₅ * V + 2 * (K' * C₃) + 4 * Real.pi * |D|) * c := by
    linarith [abs_le.1 h7, abs_le.1 h9, abs_le.1 h10, abs_le.1 h11]
  have h15 := pow_le_pow_left₀ (by linarith) (le_of_mul_le_mul_right h14 (by linarith)) 2
  linarith

omit [CompactSpace Y] [T2Space Y] in
/-- The mass over the empty set and over negative times. -/
theorem mass_nonpos {K : Set Y} {z : ℝ → MonopoleFloer.Field Y} {r : ℝ} (hr : 0 ≤ r)
    (h : S < 0 ∨ K = ∅) : mass he u v r z S K ≤ 0 := by
  rcases h with h | rfl
  · rw [mass, intervalIntegral.integral_symm, neg_nonpos]
    exact intervalIntegral.integral_nonneg (by linarith) fun t _ => integral_nonneg fun y =>
      mul_nonneg hr (abs_nonneg _)
  · simp [mass]

/-- The integral of a function with support in a piece of the cylinder. -/
theorem slabIntegral_eq_integral_prod {F : C(ℝ × Y, ℝ)} {c d : ℝ} (hcd : c ≤ d)
    (h : ∀ p ∉ Ioo c d ×ˢ U, F p = 0) :
    slabIntegral he U c d F = ∫ p, F p ∂(volume.prod (frameVolume e)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have h1 : IntegrableOn F (Ioc c d ×ˢ U) (volume.prod (frameVolume e)) :=
    (F.continuous.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono Ioc_subset_Icc_self (subset_univ U))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc c d ×ˢ U) fun p hp =>
    h p fun h => hp ⟨Ioo_subset_Ioc_self h.1, h.2⟩, setIntegral_prod _ h1,
    ← intervalIntegral.integral_of_le hcd]
  rfl

include hdir hn hv hv1 hb hU hv0 hb0 in
/-- **The mass from the number of zeros**: in a flow box the mass is bounded by the integral of the
number of zeros across the lines. -/
theorem exists_mass_le_of_integral {f : OpenPartialHomeomorph (ℂ × ℝ) Y}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f f.source)
    (hf' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ f.symm f.target)
    (hfv : ∀ p ∈ f.source, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (0, 1) = ∑ k, v (f p) k • e k (f p))
    (hfU : f.target ⊆ U) {Q : Set (ℂ × ℝ)} (hQ : IsPreconnected Q) (hQf : Q ⊆ f.source) {S : ℝ}
    {g : ℝ × ℂ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg0 : ∀ p, 0 ≤ g p) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ Ioo (-S) S ×ˢ Q) (D : ℝ) :
    ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ z τ, IsPathOn he u v b r D S U z → IsWindingForm he u v z τ →
      |∫ p, g p ^ 2 * discDensity τ (fun w => (p.1, f (w, p.2.2))) p.2.1| ≤ D →
        ∀ (S' : ℝ) (K : Set Y), K ⊆ f.target → (∀ t, |t| ≤ S' → ∀ y ∈ K, 1 ≤ g (t, f.symm y)) →
          mass he u v r z S' K ≤ C := by
  rcases le_or_gt S 0 with hS | hS
  · refine ⟨1, one_pos, fun r hr z τ _ _ _ S' K _ h => (mass_nonpos (by linarith) ?_).trans
      zero_le_one⟩
    by_contra! h1
    obtain ⟨h1, y, hy⟩ := h1
    have h2 := h 0 (by rwa [abs_zero]) y hy
    exact hS.not_gt (hgs (subset_tsupport g (one_pos.trans_le h2).ne')).1.2
  obtain ⟨S₀, hS₀, hgS⟩ : ∃ S₀ < S, ∀ p ∈ tsupport g, |p.1| ≤ S₀ := by
    obtain ⟨a, ha, h⟩ := IsCompact.exists_forall_le' hgc (f := fun p => -|p.1|) (a := -S)
      continuous_fst.abs.neg.continuousOn fun p hp => neg_lt_neg (abs_lt.2 (hgs hp).1)
    exact ⟨-a, by linarith, fun p hp => by linarith [h p hp]⟩
  obtain ⟨S₁, hS₀₁, hS₁S⟩ := exists_between (max_lt hS₀ hS)
  have hS₁ : 0 < S₁ := (le_max_right _ _).trans_lt hS₀₁
  -- the support, and functions of the coordinates
  have hgf (p : ℝ × ℂ × ℝ) (hp : p ∈ tsupport g) : p.2 ∈ f.source := hQf (hgs hp).2
  have hA : IsCompact ((fun p : ℝ × ℂ × ℝ => (p.1, f p.2)) '' tsupport g) :=
    hgc.isCompact.image_of_continuousOn (continuousOn_fst.prodMk
      (f.continuousOn.comp continuousOn_snd hgf))
  obtain ⟨V, hV, hPV, hVf⟩ := (hA.image continuous_snd).exists_isOpen_closure_subset
    (f.open_target.mem_nhdsSet.2 (by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact f.map_source (hgf p hp)))
  have hVU := hVf.trans hfU
  have hVU' := subset_closure.trans hVU
  obtain ⟨η, hη, hηg, hη0, hηs⟩ := exists_isSmoothFunctionFamily_comp_symm hf' hg hgc hgf
  obtain ⟨H, hH, hHf⟩ := exists_contMDiff_comp_eq_snd hf' (hgc.isCompact.image continuous_snd)
    (by rintro _ ⟨p, hp, rfl⟩; exact hgf p hp)
  have hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => frameDeriv e k H y :=
    contMDiff_pi_space.2 fun k =>
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hH
  have hη' (t : ℝ) (y : Y) : 0 ≤ η t y := by
    by_cases hy : y ∈ f.target
    · exact (hηg t y hy).symm ▸ hg0 _
    · exact (hη0 t y hy).ge
  have hηV : tsupport (fun p : ℝ × Y => η p.1 p.2) ⊆ Ioo (-S₁) S₁ ×ˢ V := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hηs hx
    exact ⟨abs_lt.1 (((hgS p hp).trans (le_max_left _ _)).trans_lt hS₀₁),
      hPV ⟨_, ⟨p, hp, rfl⟩, rfl⟩⟩
  obtain ⟨K₀, hK₀⟩ := exists_isCutOff (he := he) hη hη'
    (hA.of_isClosed_subset (isClosed_tsupport _) hηs) hηV
  have hηv (t : ℝ) (y : Y) (h : η t y ≠ 0) : (fun k => frameDeriv e k H y) ⬝ᵥ v y = 1 := by
    obtain ⟨p, hp, hpy⟩ := hηs (subset_tsupport (fun p : ℝ × Y => η p.1 p.2) (a := (t, y)) h)
    obtain rfl : f p.2 = y := congrArg Prod.snd hpy
    have h1 := mfderiv_mfderiv_of_eventually ((hf.contMDiffAt (f.open_source.mem_nhds
      (hgf p hp))).mdifferentiableAt (by simp)) (hH.mdifferentiableAt (by simp))
      (hHf p.2 ⟨p, hp, rfl⟩) (0, 1)
    rw [hfv p.2 (hgf p hp), map_sum] at h1
    exact (Finset.sum_congr rfl fun k _ => (mul_comm _ _).trans
      ((mfderiv (𝓡 3) 𝓘(ℝ) H (f p.2)).map_smul (v (f p.2) k) (e k (f p.2))).symm).trans h1
  obtain ⟨κ, hκ, ht⟩ := exists_isTamePathOn (he := he) hdir hn hv hv1 hb hU hVU hS₁S hS
  obtain ⟨C, hC, h⟩ := exists_integral_le_of_isWindingForm (he := he) hdir hn hv hv1 hb hS₁ hV
    (fun y hy => hv0 y (hVU' hy)) (fun y hy => hb0 y (hVU' hy)) hl (zero_lt_one.trans_le hκ) K₀ D
  refine ⟨C + κ, by positivity, fun r hr z τ hz hτ hD S' K hK h1 => ?_⟩
  by_cases h0 : S' < 0 ∨ K = ∅
  · exact (mass_nonpos (by linarith) h0).trans (by positivity)
  push Not at h0
  obtain ⟨hS', y₀, hy₀⟩ := h0
  have hs := (hz.isPathAt 0 (by simpa using hS) y₀ (hfU (hK hy₀))).smooth
  have hKg (t : ℝ) (ht : |t| ≤ S') (y : Y) (hy : y ∈ K) : (t, f.symm y) ∈ tsupport g :=
    subset_tsupport g (one_pos.trans_le (h1 t ht y hy)).ne'
  let F : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 ^ 2 * ∑ k, frameDeriv e k H p.2 *
    τ p ![(0, e (k + 1) p.2), (0, e (k + 2) p.2)], (hη.continuous.pow 2).mul
      (continuous_finsetSum _ fun k _ =>
        ((continuous_apply k).comp (hl.continuous.comp continuous_snd)).mul
          (contMDiff_apply_of_boxForm (fun Φ W hW hΦ =>
            (hτ.contDiffOn_boxForm hdir hn hv hv1 hs hW hΦ).1) 0 0
              (contMDiff_totalSpace_of_isLocalFrameOn he (k + 1))
              (contMDiff_totalSpace_of_isLocalFrameOn he (k + 2))).continuous)⟩
  have h2 : |slabIntegral he V (-S₁) S₁ F| ≤ D := by
    rw [slabIntegral_eq_integral_prod (by linarith) fun p hp => ?_]
    · exact (abs_integral_sq_mul_sum_eq he hf hf' hQ hQf (fun p hp => (hgs hp).2) hηg hη0 hH
        (fun p hp => hHf p.2 ⟨p, hp, rfl⟩) F.continuous).trans_le hD
    · have h3 : η p.1 p.2 = 0 := image_eq_zero_of_notMem_tsupport
        (f := fun p : ℝ × Y => η p.1 p.2) fun h => hp (hηV h)
      change η p.1 p.2 ^ 2 * _ = 0
      rw [h3, zero_pow two_ne_zero, zero_mul]
  let M : C(ℝ × Y, ℝ) := ⟨fun p => r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2|,
    continuous_const.mul (continuous_const.sub ((isSmoothFunctionFamily_alphaPath (he := he)
      (u := u) hdir hv hs).continuous.norm.pow 2)).abs⟩
  have hS₁' : S' ≤ S₁ := ((le_abs_self S').trans
    ((hgS _ (hKg S' (abs_of_nonneg hS').le y₀ hy₀)).trans (le_max_left _ _))).trans hS₀₁.le
  have h3 := integral_le_slabIntegral_mul (he := he) (F := M) (w := ⟨_, hη.continuous.pow 2⟩)
    (fun p => mul_nonneg (by linarith) (abs_nonneg _)) (fun p => sq_nonneg _) hV.measurableSet
    (fun y hy => hPV ⟨_, ⟨_, hKg 0 (by rwa [abs_zero]) y hy, rfl⟩, f.right_inv (hK hy)⟩)
    (neg_le_neg hS₁') (neg_le_self hS') hS₁' fun t ht y hy => one_le_pow₀
      ((h1 t (abs_le.2 ht) y hy).trans_eq (hηg t y (hK hy)).symm)
  exact h3.trans ((h η hK₀ hηv r (by linarith) z (ht r (by linarith) D z hz) τ hτ h2).trans
    (by linarith))

end SeibergWitten.LargeField
