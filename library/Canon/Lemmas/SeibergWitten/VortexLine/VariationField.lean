/-
Cut-off variations of a vortex along a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.IsDecaying
import Canon.Lemmas.SeibergWitten.VortexLine.TubeDecay
import Canon.Lemmas.SeibergWitten.VortexLine.TubeEstimate
import Canon.Lemmas.SeibergWitten.VortexLine.VariationOperator

/-!
# Variations of a vortex as fields in a tube

Let the linearised equation on a space of variations `M s` of a vortex along a closed orbit be
`s' = A s`, with the second parts `N s`. Cut off in a linear tube these are fields on the manifold,
and near the vortex the extended Hessian maps them to the fields `i M (s' - A s)`, up to an error of
the order of `ρ⁻¹` in square mean.

## Main definition

* `SeibergWitten.VortexLine.LinearTube.variation`: the fields.

## Main result

* `SeibergWitten.VortexLine.LinearTube.IsAdapted.exists_norm_sliceOperator_variation_sub_le`: the
  estimate.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex
open FarTopology.InstantonClosed (FrameFields)
open scoped ComplexConjugate ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : ℂ → E →L[ℝ] EuclideanSpace ℂ (Fin 2)} {N : ℝ × ℂ → E →L[ℝ] EuclideanSpace ℂ (Fin 2)}

/-- Decaying functions absorb squares. -/
private theorem exists_sq_mul_le (hM : HasDecay fun p : ℝ × ℂ => M p.2) (hN : HasDecay N) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ p : ℝ × ℂ,
      (1 + ‖p.2‖) ^ 2 * (‖M p.2‖ + ‖N p‖ + ‖fderiv ℝ N p‖) ≤ K * Real.exp (-(c * ‖p.2‖)) := by
  obtain ⟨c₁, h₁, hM⟩ := hM
  obtain ⟨c₂, h₂, hN⟩ := hN
  obtain ⟨c, hc, hc1, hcm⟩ : ∃ c, 0 < c ∧ c ≤ 1 ∧ 2 * c ≤ min c₁ c₂ :=
    ⟨min 1 (min c₁ c₂ / 2), by positivity, min_le_left _ _,
      by linarith [min_le_right 1 (min c₁ c₂ / 2)]⟩
  obtain ⟨K₁, hK₁, h1⟩ := (hM.mono (neg_le_neg (hcm.trans (min_le_left _ _)))).exists_nonneg 0
  have hN' := hN.mono (neg_le_neg (hcm.trans (min_le_right _ _)))
  obtain ⟨K₂, hK₂, h2⟩ := hN'.exists_nonneg 0
  obtain ⟨K₃, hK₃, h3⟩ := hN'.fderiv.exists_nonneg 0
  simp only [norm_iteratedFDeriv_zero] at h1 h2 h3
  refine ⟨c, 2 / c ^ 2 * (K₁ + K₂ + K₃), hc, by positivity, fun p => ?_⟩
  have h4 : (1 + ‖p.2‖) ^ 2 ≤ 2 / c ^ 2 * Real.exp (c * ‖p.2‖) := by
    have h5 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc.le (norm_nonneg p.2))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← mul_pow]
    have h6 : (1 + ‖p.2‖) * c ≤ 1 + c * ‖p.2‖ := by linarith
    calc _ ≤ (1 + c * ‖p.2‖) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith
  have h7 : Real.exp (-(c * ‖p.2‖)) = Real.exp (c * ‖p.2‖) * Real.exp (-(2 * c) * ‖p.2‖) := by
    rw [← Real.exp_add]
    ring_nf
  calc _ ≤ 2 / c ^ 2 * Real.exp (c * ‖p.2‖) * (K₁ * Real.exp (-(2 * c) * ‖p.2‖) +
        K₂ * Real.exp (-(2 * c) * ‖p.2‖) + K₃ * Real.exp (-(2 * c) * ‖p.2‖)) := by
        gcongr
        exacts [h1 p, h2 p, h3 p]
    _ = _ := by
        rw [h7]
        ring

private theorem norm_pairValue_le (x y : EuclideanSpace ℂ (Fin 2)) :
    ‖pairValue x y‖ ≤ ‖x‖ + ‖y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_pairValue_sq]
  nlinarith [norm_nonneg x, norm_nonneg y]

private theorem norm_parts_le (V : SpinorPair) : ‖firstPart V‖ ≤ ‖V‖ ∧ ‖secondPart V‖ ≤ ‖V‖ := by
  have h := norm_parts_sq V
  constructor <;> refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_ <;>
    linarith [sq_nonneg ‖firstPart V‖, sq_nonneg ‖secondPart V‖]

private theorem firstPart_sub_smul (c : ℝ) (V W : SpinorPair) :
    firstPart (c • V - W) = c • firstPart V - firstPart W :=
  congrArg Prod.fst ((map_sub pairEquiv.symm (c • V) W).trans
    (congrArg (· - _) (map_smul pairEquiv.symm c V)))

private theorem secondPart_sub_smul (c : ℝ) (V W : SpinorPair) :
    secondPart (c • V - W) = c • secondPart V - secondPart W :=
  congrArg Prod.snd ((map_sub pairEquiv.symm (c • V) W).trans
    (congrArg (· - _) (map_smul pairEquiv.symm c V)))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

section Cutoff

variable (T : LinearTube e)

/-- The cut-off function is constant near the orbit. -/
private theorem LinearTube.exists_fderiv_cutoff_le :
    ∃ K : ℝ, ∀ z : ℂ, ‖fderiv ℝ T.cutoff z‖ ≤ K * ‖z‖ := by
  have hr := T.radius_pos
  have hs : HasCompactSupport T.cutoff := .intro (isCompact_closedBall 0 (2 * T.radius / 3))
    fun z hz => T.cutoff_eq_zero (by simpa using (not_le.1 fun h => hz (by simpa using h)).le)
  obtain ⟨C, hC⟩ := (hs.fderiv ℝ).exists_bound_of_continuous
    (T.contDiff_cutoff.continuous_fderiv (by simp))
  refine ⟨3 * C / T.radius, fun z => ?_⟩
  by_cases hz : ‖z‖ < T.radius / 3
  · have h : T.cutoff =ᶠ[nhds z] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
      exact T.cutoff_eq_one (le_of_lt hw)
    rw [h.fderiv_eq, fderiv_const_apply, norm_zero]
    have := (norm_nonneg _).trans (hC 0)
    positivity
  · refine (hC z).trans ?_
    have := (norm_nonneg _).trans (hC 0)
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    nlinarith

/-- The cut-off function is constant near the orbit. -/
private theorem LinearTube.exists_cutoff_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ,
    |T.cutoff (2 * z) - T.cutoff z| ≤ K * ‖z‖ ∧ ∀ ρ : ℝ, 0 < ρ →
      ρ ^ 2 * ‖fderiv ℝ (fun w : ℂ => T.cutoff (2 * (w / ρ))) z‖ ≤ K * ‖z‖ := by
  have hr := T.radius_pos
  obtain ⟨K, hK⟩ := T.exists_fderiv_cutoff_le
  have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 1)
  refine ⟨max (6 / T.radius) (4 * K), by positivity, fun z => ⟨?_, fun ρ hρ => ?_⟩⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))
    by_cases hz : ‖z‖ ≤ T.radius / 6
    · rw [T.cutoff_eq_one (by simp; linarith), T.cutoff_eq_one (by linarith), sub_self, abs_zero]
      positivity
    · have h1 := T.cutoff_mem_Icc (2 * z)
      have h2 := T.cutoff_mem_Icc z
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      have h3 : |T.cutoff (2 * z) - T.cutoff z| ≤ 1 := abs_sub_le_iff.2
        ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
      nlinarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z))
    have h1 : (fun w : ℂ => T.cutoff (2 * (w / ρ))) = fun w => T.cutoff ((2 / ρ) • w) := by
      ext w
      simp
      ring_nf
    rw [h1, fderiv_comp_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 := hK ((2 / ρ) • z)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h2
    calc _ ≤ ρ ^ 2 * (2 / ρ * (K * (2 / ρ * ‖z‖))) := by gcongr
      _ = _ := by
        field_simp
        ring

end Cutoff

/-- The variation `M s` of the vortex with its correction `N s`, in lengths `ρ⁻¹`, cut off in the
tube. -/
def LinearTube.variation (T : LinearTube e) (ρ : ℝ) (M : ℂ → E →L[ℝ] EuclideanSpace ℂ (Fin 2))
    (N : ℝ × ℂ → E →L[ℝ] EuclideanSpace ℂ (Fin 2)) (s : ℝ → E) (p : ℝ × ℂ) : SpinorPair :=
  pairValue ((ρ * T.cutoff (2 * p.2)) • M (ρ * p.2) (s p.1))
    (T.cutoff (2 * p.2) • N (p.1, ρ * p.2) (s p.1))

variable {T : LinearTube e} {s : ℝ → E} {ρ : ℝ}

theorem LinearTube.variation_eq_zero {p : ℝ × ℂ} (hp : T.radius / 3 ≤ ‖p.2‖) :
    T.variation ρ M N s p = 0 := by
  have h : T.cutoff (2 * p.2) = 0 := T.cutoff_eq_zero (by
    rw [norm_mul, Complex.norm_ofNat]
    linarith)
  rw [variation, h, mul_zero, zero_smul, zero_smul, pairValue_zero]

theorem LinearTube.contDiff_variation (hM : ContDiff ℝ ∞ M) (hN : ContDiff ℝ ∞ N)
    (hs : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ (T.variation ρ M N s) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => T.cutoff (2 * p.2) :=
    T.contDiff_cutoff.comp (contDiff_const.mul contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (ρ : ℂ) * p.2 := contDiff_const.mul contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ => s p.1 := hs.comp contDiff_fst
  exact pairEquiv.contDiff.comp (((contDiff_const.mul h1).smul ((hM.comp h2).clm_apply h3)).prodMk
    (h1.smul ((hN.comp (contDiff_fst.prodMk h2)).clm_apply h3)))

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {κ : ℝ} {q α : ℂ → ℂ}
  {η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {A : ℝ → E →L[ℝ] E}

/-- The extended Hessian at a cut-off variation of the vortex, in the tube. -/
private theorem LinearTube.IsAdapted.norm_sliceOperator_sub_le (hT : T.IsAdapted he u v b)
    (hκ : 0 < κ) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hM : ContDiff ℝ ∞ M) (hN : ContDiff ℝ ∞ N)
    (hM0 : ∀ s z, linearised κ q α (fun w => M w s) z = 0)
    (hE : ∀ t z s, adjointLinearised κ q α (fun w => N (t, w) s) z +
      bracketFirst κ (M z s) (η t z) +
      I • (transport q (T.rotation t) (T.shear t) (fun w => M w s) z + M z (A t s)) = 0)
    {K C : ℝ} (hK : 1 ≤ K) (hκK : 3 * √(2 * κ) ≤ K) (hCK : C ≤ √(2 * κ) * K)
    (hB : ∀ t, |T.rotation t| ≤ K / 2 ∧ ‖T.shear t‖ ≤ K / 2)
    (hc : ∀ z : ℂ, |T.cutoff (2 * z) - T.cutoff z| ≤ K * ‖z‖ ∧ ∀ ρ : ℝ, 0 < ρ →
      ρ ^ 2 * ‖fderiv ℝ (fun w : ℂ => T.cutoff (2 * (w / ρ))) z‖ ≤ K * ‖z‖)
    (hq : ∀ z, ‖q z‖ ≤ K) (hη : ∀ t z, ‖η t z‖ ≤ K) (hA : ∀ t, ‖A t‖ ≤ K)
    {ρ : ℝ} (hρ : 1 ≤ ρ) {w : MonopoleFloer.Field Y} (hw : IsSmoothField w)
    (hwv : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius / 3 → ‖extendedSection (0, w) (T p) -
      vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 -
      √(2 * κ) • pairValue 0 (η p.1 (ρ * p.2))‖ * ρ ≤ C) {s : ℝ → E} (hs : ContDiff ℝ ∞ s)
    {V P : FrameFields he SpinorPair}
    (hV : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → V (T p) = T.variation ρ M N s p)
    (hP : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → P (T p) =
      T.firstField ρ (fun t z => I • M z (deriv s t - A t (s t))) p)
    {t : ℝ} {z : ℂ} (hz : ‖z‖ < T.radius) :
    ‖sliceOperator hn isSmoothMap_zero hw V (T (t, z)) - P (T (t, z))‖ ≤
      24 * K ^ 2 * ((1 + ‖(ρ : ℂ) * z‖) ^ 2 * (‖M (ρ * z)‖ + ‖N (t, ρ * z)‖ +
        ‖fderiv ℝ N (t, ρ * z)‖) * (‖s t‖ + ‖deriv s t‖)) := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ0.ne'
  have hk : 0 < √(2 * κ) := by positivity
  set D : ℝ × ℂ → SpinorPair := fun p => (ρ * √(2 * κ))⁻¹ • (extendedSection (0, w) (T p) -
    vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2) with hD
  set φ : ℂ → ℝ := fun w => T.cutoff (2 * (w / ρ)) with hφ
  have hφz (z : ℂ) : φ (ρ * z) = T.cutoff (2 * z) := by
    rw [hφ]
    simp only [mul_div_cancel_left₀ _ hρc]
  have hL := hT.sliceOperator_eq (κ := κ) (q := q) (α := α) hρ0 hn hw
    (x := fun t z => firstPart (D (t, z / ρ))) (y := fun t z => secondPart (D (t, z / ρ)))
    (V := V) (x' := fun r w => (ρ * φ w) • M w (s r)) (y' := fun r w => φ w • N (r, w) (s r))
    (p := (t, z))
    (fun p hp => by
      rw [mul_div_cancel_left₀ _ hρc, pairValue_parts, hD, smul_inv_smul₀ (by positivity)]
      abel)
    (fun p hp => by rw [hV p hp, LinearTube.variation, hφz]) hz
  simp only at hL
  set Z : ℂ := ρ * z with hZ
  have hDz : D (t, Z / ρ) = D (t, z) := by rw [hZ, mul_div_cancel_left₀ _ hρc]
  have hd : |φ Z| * (ρ * ‖ρ • D (t, z) - pairValue 0 (η t Z)‖) ≤ K := by
    by_cases h : ‖z‖ < T.radius / 3
    · have h0 : √(2 * κ) • (ρ • D (t, z) - pairValue 0 (η t Z)) =
          extendedSection (0, w) (T (t, z)) - vortexSection κ q α ρ (T.rotation t) (T.shear t) z -
            √(2 * κ) • pairValue 0 (η t Z) := by
        rw [smul_sub, smul_smul, mul_comm _ ρ]
        exact congrArg (· - _) (smul_inv_smul₀ (by positivity) _)
      have h1 : √(2 * κ) * (‖ρ • D (t, z) - pairValue 0 (η t Z)‖ * ρ) ≤ √(2 * κ) * K := by
        rw [← mul_assoc, ← abs_of_pos hk, ← Real.norm_eq_abs, ← norm_smul, Real.norm_eq_abs,
          abs_of_pos hk, h0]
        exact (hwv (t, z) h).trans hCK
      have h2 := le_of_mul_le_mul_left h1 hk
      have h3 : |φ Z| ≤ 1 := by
        rw [hφz, abs_of_nonneg (T.cutoff_mem_Icc _).1]
        exact (T.cutoff_mem_Icc _).2
      rw [mul_comm ρ]
      exact (mul_le_of_le_one_left (by positivity) h3).trans h2
    · rw [hφz, T.cutoff_eq_zero (by rw [norm_mul, Complex.norm_ofNat]; linarith), abs_zero,
        zero_mul]
      linarith
  have hx : ρ ^ 2 * (|φ Z| * ‖firstPart (D (t, Z / ρ))‖) ≤ K := by
    have h1 : firstPart (ρ • D (t, z) - pairValue 0 (η t Z)) = ρ • firstPart (D (t, z)) := by
      rw [firstPart_sub_smul, firstPart_pairValue, sub_zero]
    have h2 := (norm_parts_le (ρ • D (t, z) - pairValue 0 (η t Z))).1
    rw [h1, norm_smul, Real.norm_of_nonneg hρ0.le] at h2
    rw [hDz]
    calc _ = |φ Z| * (ρ * (ρ * ‖firstPart (D (t, z))‖)) := by ring
      _ ≤ _ := le_trans (by gcongr) hd
  have hy : ρ * (|φ Z| * ‖ρ • secondPart (D (t, Z / ρ)) - η t Z‖) ≤ K := by
    have h1 : secondPart (ρ • D (t, z) - pairValue 0 (η t Z)) =
        ρ • secondPart (D (t, z)) - η t Z := by
      rw [secondPart_sub_smul, secondPart_pairValue]
    have h2 := (norm_parts_le (ρ • D (t, z) - pairValue 0 (η t Z))).2
    rw [h1] at h2
    rw [hDz]
    calc _ = |φ Z| * (ρ * ‖ρ • secondPart (D (t, z)) - η t Z‖) := by ring
      _ ≤ _ := le_trans (by gcongr) hd
  have hφd : DifferentiableAt ℝ φ Z := (T.contDiff_cutoff.comp (contDiff_const.mul
    (contDiff_id.div_const (ρ : ℂ)))).differentiable (by simp) Z
  have hφ1 : |φ Z| ≤ 1 := by
    rw [abs_of_nonneg (T.cutoff_mem_Icc _).1]
    exact (T.cutoff_mem_Icc _).2
  have h1 := norm_operatorFirst_sub_le (x := fun t z => firstPart (D (t, z / ρ)))
    (y := fun t z => secondPart (D (t, z / ρ))) (a := A t (s t)) hK hκK hρ
    (hM.differentiable (by simp) Z) (hN.differentiable (by simp) (t, Z)) hφd
    (hs.differentiable (by simp) t) ((hc Z).2 ρ hρ0) (hB t).1 (hB t).2 hx hy hκ.le (hE t Z (s t))
  have h2 := norm_operatorSecond_le (x := fun t z => firstPart (D (t, z / ρ)))
    (y := fun t z => secondPart (D (t, z / ρ))) hK hκK hρ
    (hM.differentiable (by simp) Z) (hN.differentiable (by simp) (t, Z)) hφd
    (hs.differentiable (by simp) t) ((hc Z).2 ρ hρ0) (hB t).1 (hB t).2 hx hy (hM0 (s t) Z) hφ1
    (hq Z) (hη t Z)
  set B := ‖M Z‖ + ‖N (t, Z)‖ + ‖fderiv ℝ N (t, Z)‖ with hBd
  set S := (1 + ‖Z‖) ^ 2 * B * (‖s t‖ + ‖deriv s t‖) with hS
  have hB1 : ‖M Z‖ + ‖N (t, Z)‖ ≤ B :=
    le_add_of_nonneg_right (norm_nonneg (fderiv ℝ N (t, Z)))
  have hS1 : 7 * K ^ 2 * ((1 + ‖Z‖) ^ 2 * (‖M Z‖ + ‖N (t, Z)‖) * ‖s t‖) ≤ 7 * K ^ 2 * S := by
    rw [hS]
    gcongr
    exact le_add_of_nonneg_right (norm_nonneg _)
  have h3 : ‖(ρ * (φ Z - T.cutoff z)) • I • M Z (deriv s t - A t (s t))‖ ≤ K ^ 2 * S := by
    have h4 : ‖deriv s t - A t (s t)‖ ≤ K * (‖s t‖ + ‖deriv s t‖) := by
      refine (norm_sub_le _ _).trans ?_
      have h5 : ‖A t (s t)‖ ≤ K * ‖s t‖ := ((A t).le_opNorm _).trans (by gcongr; exact hA t)
      linarith [le_mul_of_one_le_left (norm_nonneg (deriv s t)) hK]
    have h5 : ρ * |φ Z - T.cutoff z| ≤ K * (1 + ‖Z‖) ^ 2 := by
      rw [hφz]
      have h6 : ‖Z‖ = ρ * ‖z‖ := by rw [hZ, norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
      calc _ ≤ ρ * (K * ‖z‖) := by gcongr; exact (hc z).1
        _ = K * ‖Z‖ := by rw [h6]; ring
        _ ≤ _ := by
          gcongr
          nlinarith [norm_nonneg Z]
    rw [norm_smul, norm_smul, norm_I, one_mul, norm_mul, Real.norm_of_nonneg hρ0.le,
      Real.norm_eq_abs]
    calc _ ≤ K * (1 + ‖Z‖) ^ 2 * (‖M Z‖ * (K * (‖s t‖ + ‖deriv s t‖))) := by
          gcongr
          exact ((M Z).le_opNorm _).trans (by gcongr)
      _ = K ^ 2 * ((1 + ‖Z‖) ^ 2 * ‖M Z‖ * (‖s t‖ + ‖deriv s t‖)) := by ring
      _ ≤ _ := by
        rw [hS]
        gcongr
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans hB1
  have h6 := pairValue_add_smul (operatorFirst κ q α ρ T.rotation T.shear
      (fun t z => firstPart (D (t, z / ρ))) (fun t z => secondPart (D (t, z / ρ)))
      (fun r w => (ρ * φ w) • M w (s r)) (fun r w => φ w • N (r, w) (s r)) t Z)
    (operatorSecond κ q α ρ T.rotation T.shear (fun t z => firstPart (D (t, z / ρ)))
      (fun t z => secondPart (D (t, z / ρ))) (fun r w => (ρ * φ w) • M w (s r))
      (fun r w => φ w • N (r, w) (s r)) t Z) (I • M Z (deriv s t - A t (s t))) 0
    (-(ρ * T.cutoff z))
  rw [neg_smul, ← sub_eq_add_neg, smul_zero, add_zero, Complex.coe_smul] at h6
  rw [hL, hP (t, z) hz, LinearTube.firstField, h6]
  refine (norm_pairValue_le _ _).trans ?_
  rw [neg_smul, ← sub_eq_add_neg]
  have h7 := (norm_add_le _ _).trans (add_le_add (h1.trans hS1) h3)
  rw [sub_add, ← sub_smul, ← mul_sub, sub_sub_cancel] at h7
  linarith

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The extended Hessian at a cut-off variation of the vortex** with its correction. -/
theorem LinearTube.IsAdapted.exists_norm_sliceOperator_variation_sub_le (hT : T.IsAdapted he u v b)
    (hκ : 0 < κ) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hM : HasDecay fun p : ℝ × ℂ => M p.2) (hN : HasDecay N)
    (hNl : ∀ t z, N (t + T.period, z) = N (t, z)) (hA : Continuous A)
    (hAl : ∀ t, A (t + T.period) = A t) (hM0 : ∀ s z, linearised κ q α (fun w => M w s) z = 0)
    (hE : ∀ t z s, adjointLinearised κ q α (fun w => N (t, w) s) z +
      bracketFirst κ (M z s) (η t z) +
      I • (transport q (T.rotation t) (T.shear t) (fun w => M w s) z + M z (A t s)) = 0)
    (hq : ∃ C, ∀ z, ‖q z‖ ≤ C) (hη : IsDecaying η) (C : ℝ) :
    ∃ K, 0 < K ∧ ∀ ρ, 1 ≤ ρ → ∀ (w : MonopoleFloer.Field Y) (hw : IsSmoothField w),
      (∀ p : ℝ × ℂ, ‖p.2‖ < T.radius / 3 → ‖extendedSection (0, w) (T p) -
        vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 -
        √(2 * κ) • pairValue 0 (η p.1 (ρ * p.2))‖ * ρ ≤ C) →
      ∀ s : ℝ → E, ContDiff ℝ ∞ s → (∀ t, s (t + T.period) = s t) →
      ∀ V P : FrameFields he SpinorPair, ⇑V = T.extend (T.variation ρ M N s) →
        ⇑P = T.extend (T.firstField ρ fun t z => I • M z (deriv s t - A t (s t))) →
        ρ ^ 2 * ‖sliceOperator hn isSmoothMap_zero hw V - P‖ ^ 2 ≤
          K * ∫ t in 0..T.period, (‖s t‖ ^ 2 + ‖deriv s t‖ ^ 2) ∧
        ‖V‖ ^ 2 ≤ K * ∫ t in 0..T.period, ‖s t‖ ^ 2 := by
  have hM' : ContDiff ℝ ∞ M := hM.contDiff.comp (contDiff_prodMk_right (0 : ℝ))
  obtain ⟨c, K₁, hc, hK₁, h1⟩ := exists_sq_mul_le hM hN
  obtain ⟨B, hB⟩ := T.exists_norm_le
  obtain ⟨Kc, hKc, hcut⟩ := T.exists_cutoff_le
  obtain ⟨Kq, hKq⟩ := hq
  obtain ⟨Ka, hKa⟩ := (Function.Periodic.isBounded_of_continuous (f := A) hAl
    T.period_pos.ne' hA).exists_norm_le
  obtain ⟨cη, hcη, hη'⟩ := isDecaying_iff.1 hη
  obtain ⟨Kη, hKη, hη''⟩ := hη'.exists_nonneg 0
  have hk : 0 < √(2 * κ) := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 3 * √(2 * κ) + |C| / √(2 * κ) + 2 * |B| + Kc + |Kq| + |Ka| +
    Kη := ⟨_, rfl⟩
  have hC0 : 0 ≤ |C| / √(2 * κ) := by positivity
  have hK1 : 1 ≤ K ∧ 3 * √(2 * κ) ≤ K ∧ |C| / √(2 * κ) ≤ K ∧ 2 * |B| ≤ K ∧ Kc ≤ K ∧ |Kq| ≤ K ∧
      |Ka| ≤ K ∧ Kη ≤ K := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [abs_nonneg B, abs_nonneg Kq, abs_nonneg Ka, Real.sqrt_nonneg (2 * κ)]
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hK1
  refine ⟨4 / c ^ 2 * (24 * K ^ 2 * K₁) ^ 2 + 1, by positivity,
    fun ρ hρ w hw hwv s hs hsl V P hV hP => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hs0 : Continuous s := hs.continuous
  have hs1 : Continuous (deriv s) := hs.continuous_deriv (by simp)
  have hVp : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → V (T p) = T.variation ρ M N s p := fun p hp => by
    rw [hV, T.extend_apply (fun t z => by simp only [LinearTube.variation, hNl, hsl]) hp]
  have hsl' (t : ℝ) : deriv s (t + T.period) = deriv s t := by
    rw [← deriv_comp_add_const, funext hsl]
  have hPp : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → P (T p) =
      T.firstField ρ (fun t z => I • M z (deriv s t - A t (s t))) p := fun p hp => by
    rw [hP, T.extend_apply (fun t z => by simp only [LinearTube.firstField, hAl, hsl, hsl']) hp]
  have hV0 : ∀ y ∉ T.image (T.radius / 3), V y = 0 := fun y hy => by
    by_cases h : y ∈ T.image T.radius
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hVp p hp, LinearTube.variation_eq_zero (not_lt.1 fun h => hy ⟨p, h, rfl⟩)]
    · rw [hV, T.extend_eq_zero h]
  have hr : T.radius / 3 < T.radius := by linarith [T.radius_pos]
  have hn0 (z : ℂ) : ‖(ρ : ℂ) * z‖ = ρ * ‖z‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
  constructor
  · have h2 := LinearTube.norm_sq_le_of_le_exp (T := T)
      (V := sliceOperator hn isSmoothMap_zero hw V - P)
      (g := fun t => 24 * K ^ 2 * K₁ * (‖s t‖ + ‖deriv s t‖)) (a := c * ρ) ?_ ?_ (by positivity) ?_
    · have h3 : ∫ t in 0..T.period, (24 * K ^ 2 * K₁ * (‖s t‖ + ‖deriv s t‖)) ^ 2 ≤
          2 * (24 * K ^ 2 * K₁) ^ 2 * ∫ t in 0..T.period, (‖s t‖ ^ 2 + ‖deriv s t‖ ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on T.period_pos.le
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ => ?_
        calc _ = (24 * K ^ 2 * K₁) ^ 2 * (‖s t‖ + ‖deriv s t‖) ^ 2 := by ring
          _ ≤ (24 * K ^ 2 * K₁) ^ 2 * (2 * (‖s t‖ ^ 2 + ‖deriv s t‖ ^ 2)) := by
              gcongr
              linarith [two_mul_le_add_sq ‖s t‖ ‖deriv s t‖, add_sq ‖s t‖ ‖deriv s t‖]
          _ = _ := by ring
      have h4 : 0 ≤ ∫ t in 0..T.period, (‖s t‖ ^ 2 + ‖deriv s t‖ ^ 2) :=
        intervalIntegral.integral_nonneg T.period_pos.le fun t _ => by positivity
      calc _ ≤ ρ ^ 2 * (2 / (c * ρ) ^ 2 * (2 * (24 * K ^ 2 * K₁) ^ 2 *
            ∫ t in 0..T.period, (‖s t‖ ^ 2 + ‖deriv s t‖ ^ 2))) := by
            gcongr
            exact h2.trans (by gcongr)
        _ = 4 / c ^ 2 * (24 * K ^ 2 * K₁) ^ 2 *
            ∫ t in 0..T.period, (‖s t‖ ^ 2 + ‖deriv s t‖ ^ 2) := by
            field_simp
            ring
        _ ≤ _ := by
            gcongr
            linarith
    · intro y hy
      rw [FrameFields.coe_sub, Pi.sub_apply, hP, T.extend_eq_zero hy, sub_zero]
      exact sliceOperator_eq_zero hn hw (T.eventuallyEq_zero hr hV0 fun ⟨p, hp, h⟩ =>
        hy ⟨p, lt_of_le_of_lt hp hr, h⟩)
    · fun_prop
    · intro t z hz
      refine (hT.norm_sliceOperator_sub_le hκ hn hM' hN.contDiff hM0 hE k1 k2 ?_ ?_ ?_ ?_ ?_ ?_ hρ
        hw hwv hs hVp hPp hz).trans ?_
      · rw [div_le_iff₀' hk] at k3
        exact (le_abs_self C).trans k3
      · refine fun t => ⟨(hB t).1.trans ?_, (hB t).2.trans ?_⟩ <;> linarith [le_abs_self B]
      · exact fun z => ⟨(hcut z).1.trans (by gcongr),
          fun ρ hρ => ((hcut z).2 ρ hρ).trans (by gcongr)⟩
      · exact fun z => (hKq z).trans ((le_abs_self _).trans k6)
      · intro t z
        have h5 := hη'' (t, z)
        rw [norm_iteratedFDeriv_zero] at h5
        refine h5.trans ((mul_le_of_le_one_right hKη (Real.exp_le_one_iff.2 ?_)).trans k8)
        simpa using mul_nonneg hcη.le (norm_nonneg z)
      · exact fun t => (hKa _ ⟨t, rfl⟩).trans ((le_abs_self _).trans k7)
      · have h5 := h1 (t, ρ * z)
        rw [hn0] at h5
        rw [hn0]
        calc _ ≤ 24 * K ^ 2 * (K₁ * Real.exp (-(c * (ρ * ‖z‖))) * (‖s t‖ + ‖deriv s t‖)) := by
              gcongr
          _ = _ := by ring_nf
  · have h2 := LinearTube.norm_sq_le_of_le_exp (T := T) (V := V)
      (g := fun t => ρ * K₁ * ‖s t‖) (a := c * ρ) ?_ (by fun_prop) (by positivity) ?_
    · simp only [mul_pow, intervalIntegral.integral_const_mul] at h2
      have h4 : 0 ≤ ∫ t in 0..T.period, ‖s t‖ ^ 2 :=
        intervalIntegral.integral_nonneg T.period_pos.le fun t _ => by positivity
      refine h2.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ h4
      have h5 : 1 ≤ K ^ 2 := one_le_pow₀ k1
      have h6 : K₁ ≤ 24 * K ^ 2 * K₁ := le_mul_of_one_le_left hK₁ (by linarith)
      calc _ = 2 / c ^ 2 * K₁ ^ 2 := by field_simp
        _ ≤ 4 / c ^ 2 * (24 * K ^ 2 * K₁) ^ 2 := by gcongr; norm_num
        _ ≤ _ := by linarith
    · exact fun y hy => by rw [hV, T.extend_eq_zero hy]
    · intro t z hz
      have h5 := h1 (t, ρ * z)
      rw [hn0] at h5
      have h6 : |T.cutoff (2 * z)| ≤ 1 := by
        rw [abs_of_nonneg (T.cutoff_mem_Icc _).1]
        exact (T.cutoff_mem_Icc _).2
      have h7 : ‖M (ρ * z)‖ + ‖N (t, ρ * z)‖ ≤ K₁ * Real.exp (-(c * (ρ * ‖z‖))) := by
        refine le_trans ?_ h5
        have h8 := norm_nonneg (fderiv ℝ N (t, ρ * z))
        refine le_trans (by linarith) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_))
        linarith [mul_nonneg hρ0.le (norm_nonneg z)]
      rw [hVp (t, z) hz, LinearTube.variation]
      refine (norm_pairValue_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg hρ0.le, Real.norm_eq_abs]
      calc _ ≤ ρ * 1 * (‖M (ρ * z)‖ * ‖s t‖) + ρ * 1 * (‖N (t, ρ * z)‖ * ‖s t‖) := by
            gcongr
            · exact (M _).le_opNorm _
            · exact h6.trans (by linarith)
            · exact (N _).le_opNorm _
        _ = ρ * (‖M (ρ * z)‖ + ‖N (t, ρ * z)‖) * ‖s t‖ := by ring
        _ ≤ ρ * (K₁ * Real.exp (-(c * (ρ * ‖z‖)))) * ‖s t‖ := by gcongr
        _ = _ := by ring_nf

end SeibergWitten.VortexLine
