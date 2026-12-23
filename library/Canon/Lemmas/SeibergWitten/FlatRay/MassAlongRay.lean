/-
The mass along a flat ray of solutions that are nearly as long as the field off the ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.FirstCurvature
import Canon.Lemmas.SeibergWitten.FlatRay.Flux
import Canon.Lemmas.SeibergWitten.FlatRay.LongCurvature
import Canon.Lemmas.SeibergWitten.FlatRay.LongPhase
import Canon.Lemmas.SeibergWitten.MovingField.LongBounds
import Canon.Lemmas.SeibergWitten.MovingField.TimeCurvature

/-!
# The mass along a ray

The phase of a solution that is nearly as long as the field off the half of a flat ray bounds the
flux of the connection through the fibres. The equations give the mass near this half in terms of
the flux and of the curvature along the first factor, which is small in the mean. So the mass over a
disc is bounded, if the field has no zeros there.

## Main result

* `SeibergWitten.FlatRay.exists_integral_le_of_isLongOffRay`
-/

open Complex EmbeddedContact MeasureTheory Metric SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

variable {D ε L κ k₁ r : ℝ} {k : ℝ → ℝ} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ}
  {p : ℂ × ℂ}

private theorem closedBall_subset_prod {R : ℝ} (h1 : ‖p.1‖ + r < L) (h2 : ‖p.2‖ + r < R) :
    closedBall p r ⊆ ball 0 L ×ˢ ball 0 R := by
  rw [← closedBall_prod_same]
  exact Set.prod_mono (closedBall_subset_ball' (by rwa [dist_zero_right, add_comm]))
    (closedBall_subset_ball' (by rwa [dist_zero_right, add_comm]))

private theorem abs_im_sub_le {q : ℂ × ℂ} (hq : q ∈ closedBall p r) : |q.1.im - p.1.im| ≤ r := by
  rw [← sub_im]
  exact (abs_im_le_norm _).trans ((norm_fst_le (q - p)).trans (mem_closedBall_iff_norm.1 hq))

/-- The defect of a long solution. -/
private theorem IsLongOffRay.defect_le (h : IsLongOffRay D ε L κ k A α β)
    (hp : p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2) (hε : ε ≤ ‖p.2‖ ∨ p.1.im ≤ -ε)
    (hc : ‖s p‖ ^ 2 - ‖t p‖ ^ 2 = rayFst k p) (hw : conj (s p) * t p = raySnd k p) :
    defect s t α β p ≤ ε := by
  rw [defect, norm_sq_add_norm_sq_eq_rayLength hc hw]
  linarith [h.rayLength_le p hp hε]

/-- The curvature is at most a multiple of `κ`. -/
private theorem exists_sum_sq_le_of_isLongOffRay (D L : ℝ) : ∃ D' : ℝ, ∀ {ε κ : ℝ} {k : ℝ → ℝ}
    {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}, 1 ≤ κ → IsFlatProfile (1 / 100) L k →
      IsLongOffRay D ε L κ k A α β → ∀ p ∈ ball (0 : ℂ) (L - 1 / 16) ×ˢ ball (0 : ℂ) (31 / 16),
        ∑ i, antiSelfDual A p i ^ 2 ≤ (|D'| * κ) ^ 2 := by
  obtain ⟨D₁, H₁⟩ := exists_integral_curvature_le_of_isLongOffRay D L (r := 1 / 64) (by norm_num)
  obtain ⟨D₂, H₂⟩ := exists_sum_sq_le_of_integral_closedBall_le D₁ (r := 1 / 32) (by norm_num)
  refine ⟨D₂, fun {ε κ k α β A} hκ hk h p hp => ?_⟩
  have h1 := mem_ball_zero_iff.1 hp.1
  have h2 := mem_ball_zero_iff.1 hp.2
  rw [mul_pow, sq_abs, ← mul_pow]
  exact H₂ hκ hk h.isSolutionOn (H₁ hκ hk h _ (isCompact_closedBall _ _)
    (closedBall_subset_prod (by linarith) (by linarith))) (by linarith) (by linarith)

/-- **The flux through the fibres** of a long solution. -/
private theorem exists_abs_flux_le (D : ℝ) (hk₁ : 0 < k₁) {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hs : tsupport ρ ⊆ closedBall 0 (7 / 4)) (h1 : ∀ z ∈ ball (0 : ℂ) (5 / 4), ρ z = 1) :
    ∃ C ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ {D' L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ}, K ≤ κ → 3 ≤ L → IsFlatProfile (1 / 100) L k →
        (∀ t, 1 / 4 ≤ t → t < L → k (-t) ≤ -k₁) → IsLongOffRay D' ε L κ k A α β →
        (∀ p ∈ ball (0 : ℂ) (L - 1 / 16) ×ˢ ball (0 : ℂ) (31 / 16),
          ∑ i, antiSelfDual A p i ^ 2 ≤ (|D| * κ) ^ 2) → ‖b‖ ≤ L - 1 →
        |∫ z, ρ z * MovingField.curvature A 2 3 (b, z)| ≤ C := by
  obtain ⟨ε₁, K₁, hε₁, hK₁, H₁⟩ := exists_phase_of_isLongOffRay hk₁ (r := 1 / 16) (by norm_num)
    (by norm_num)
  obtain ⟨ε₂, K₂, hε₂, hK₂, H₂⟩ := exists_norm_sub_le_of_isLongOffRay (η := 1 / 16) (δ := 1 / 32)
    (by norm_num) (by norm_num)
  obtain ⟨D₃, H₃⟩ := exists_isVacuumOn_ray (η := 1 / 4) (by norm_num)
  obtain ⟨ε₄, K₄, hε₄, hK₄, H₄⟩ := exists_le_of_defect_le (max D₃ |D|) (r := 1 / 32) (by norm_num)
  obtain ⟨C, hC⟩ := exists_abs_integral_curvature_le_of_phase hρ hs h1 (2 * K₄)
  refine ⟨C, min (min ε₁ ε₂) (min ε₄ (1 / 4)), K₁ + K₂ + K₄, by positivity, by positivity,
    fun {D' L κ k α β A b} hκ hL hk hk' h hA hb => ?_⟩
  have hκ0 : 0 < κ := by linarith
  set U := {p ∈ ball (0 : ℂ) (L - 1 / 16) ×ˢ ball (0 : ℂ) (31 / 16) | 1 / 4 < ‖p.2‖}
  have hUo : IsOpen U :=
    (isOpen_ball.prod isOpen_ball).inter (isOpen_lt continuous_const continuous_snd.norm)
  have hL2 : ball (0 : ℂ) (L - 1 / 16) ×ˢ ball (0 : ℂ) (31 / 16) ⊆ ball 0 L ×ˢ ball 0 2 :=
    Set.prod_mono (ball_subset_ball (by linarith)) (ball_subset_ball (by norm_num))
  obtain ⟨ξ, hξ, hαξ⟩ := H₁ (by linarith) (by linarith) hk hk'
    (h.mono ((min_le_left _ _).trans (min_le_left _ _)))
  rw [show (2 : ℝ) - 1 / 16 = 31 / 16 by norm_num] at hξ hαξ
  obtain ⟨s, t, hst, hf⟩ := H₃ hk
  have hf' (q : ℂ × ℂ) (hq : q ∈ U) := hf q (hL2 hq.1) hq.2
  refine hC (by norm_num) (h.isSolutionOn.contDiffOn_form.mono hL2)
    (h.isSolutionOn.contDiffOn_first.mono hL2) (hξ.mono fun p hp => ⟨hp.1, by linarith [hp.2]⟩)
    (fun p hp hp2 => hαξ p hp (by linarith)) (mem_ball_zero_iff.2 (by linarith)) fun z hz hz' => ?_
  -- the spinor is not small off the ray
  have hα : 1 / 2 ≤ ‖α (b, z)‖ ^ 2 := by
    obtain ⟨h4, h5⟩ := H₂ (p := (b, z)) (by linarith) hk (h.mono ((min_le_left _ _).trans
      (min_le_right _ _))) (by linarith) (by linarith) (by linarith)
    have h6 := (hk.norm_raySnd_bounds (p := (b, z)) (by linarith)).1
    have h7 := (abs_le.1 (hk.abs_rayFst_le (p := (b, z)) (by linarith))).1
    have h8 := norm_le_norm_add_norm_sub (conj (α (b, z)) * β (b, z)) (raySnd k (b, z))
    rw [norm_mul, norm_conj] at h8
    linarith [(abs_le.1 h4).1, sq_nonneg (‖α (b, z)‖ - ‖β (b, z)‖)]
  have hsub : closedBall (b, z) (1 / 32) ⊆ U := fun q hq =>
    ⟨closedBall_subset_prod (by linarith) (by linarith) hq, by
      have h4 := (norm_snd_le (q - (b, z))).trans (mem_closedBall_iff_norm.1 hq)
      rw [Prod.snd_sub] at h4
      linarith [norm_le_norm_add_norm_sub q.2 z]⟩
  have h4 := (H₄ κ (by linarith) ((hst.subset hUo fun q hq => ⟨hL2 hq.1, hq.2⟩).mono
    (le_max_left _ |D|)) ((h.isSolutionOn.subset fun q hq => hL2 hq.1).congr
      (fun q hq => (hf' q hq).1) fun q hq => (hf' q hq).2) (fun q hq => (hA q hq.1).trans (by
        gcongr
        exact le_max_right _ _)) hsub
    fun q hq => (h.defect_le (hL2 (hsub hq).1) (.inl (((min_le_right _ _).trans
      (min_le_right _ _)).trans (hsub hq).2.le)) (hf' q (hsub hq)).1 (hf' q (hsub hq)).2).trans
        ((min_le_right _ _).trans (min_le_left _ _))).2.2.1
  refine ⟨fun h0 => ?_, by nlinarith [gradientSq_nonneg (A := A) (p := (b, z)) β]⟩
  rw [h0, norm_zero] at hα
  norm_num at hα

/-- A cut-off function on the first factor. -/
private def baseBump : ContDiffBump (0 : ℂ) := ⟨1 / 2, 5 / 8, by norm_num, by norm_num⟩

/-- A cut-off function on the fibres. -/
private def fibreBump : ContDiffBump (0 : ℂ) := ⟨5 / 4, 7 / 4, by norm_num, by norm_num⟩

/-- A cut-off function near the fibre over `b`. -/
private def cutoff (b : ℂ) (p : ℂ × ℂ) : ℝ := baseBump (p.1 - b) * fibreBump p.2

private theorem contDiff_cutoff (b : ℂ) : ContDiff ℝ ∞ (cutoff b) :=
  (baseBump.contDiff.comp (contDiff_fst.sub contDiff_const)).mul
    (fibreBump.contDiff.comp contDiff_snd)

private theorem cutoff_nonneg : 0 ≤ cutoff b p := mul_nonneg baseBump.nonneg fibreBump.nonneg

private theorem cutoff_le_one : cutoff b p ≤ 1 :=
  mul_le_one₀ baseBump.le_one fibreBump.nonneg fibreBump.le_one

private theorem cutoff_eq_one (hp : p ∈ ball b (1 / 2) ×ˢ ball 0 1) : cutoff b p = 1 := by
  have h1 := mem_ball_iff_norm.1 hp.1
  have h2 := mem_ball_zero_iff.1 hp.2
  rw [cutoff, baseBump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h1.le),
    fibreBump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (h2.le.trans (by
      norm_num [fibreBump]))), one_mul]

private theorem tsupport_cutoff_subset :
    tsupport (cutoff b) ⊆ closedBall b (5 / 8) ×ˢ closedBall 0 (7 / 4) := by
  refine closure_minimal (fun p hp => ⟨?_, fibreBump.tsupport_eq.subset (subset_tsupport _
    (right_ne_zero_of_mul hp))⟩) (isClosed_closedBall.prod isClosed_closedBall)
  have h1 : p.1 - b ∈ closedBall 0 (5 / 8) :=
    baseBump.tsupport_eq.subset (subset_tsupport _ (left_ne_zero_of_mul hp))
  rwa [mem_closedBall_iff_norm, ← mem_closedBall_zero_iff]

private theorem hasCompactSupport_cutoff (b : ℂ) : HasCompactSupport (cutoff b) :=
  ((isCompact_closedBall b _).prod (isCompact_closedBall 0 _)).of_isClosed_subset
    (isClosed_tsupport _) tsupport_cutoff_subset

/-- The Laplacian of the cut-off functions is bounded. -/
private theorem exists_abs_flatLaplacian_cutoff_le :
    ∃ M : ℝ, ∀ b p, |flatLaplacian (cutoff b) p| ≤ M := by
  obtain ⟨M, hM⟩ := ((contDiff_cutoff 0).continuous_iteratedFDeriv
    (m := 2) (by norm_cast)).bounded_above_of_compact_support ((hasCompactSupport_cutoff
      0).iteratedFDeriv 2)
  refine ⟨4 * M, fun b p => (norm_flatLaplacian_le (cutoff b) p).trans ?_⟩
  have h1 : cutoff b = fun p => cutoff 0 (p - (b, 0)) := by
    funext p
    simp [cutoff]
  rw [h1, iteratedFDeriv_comp_sub]
  linarith [hM (p - (b, 0))]

/-- The integral over the fibres first. -/
private theorem abs_integral_cutoff_mul_le {C : ℝ} {f : ℂ × ℂ → ℝ}
    (hf : Integrable fun p => cutoff b p * f p)
    (h : ∀ x ∈ closedBall b (5 / 8), |∫ z, fibreBump z * f (x, z)| ≤ C) :
    |∫ p, cutoff b p * f p| ≤ C * ∫ x, baseBump x := by
  have h1 : ∫ p, cutoff b p * f p = ∫ x, baseBump (x - b) * ∫ z, fibreBump z * f (x, z) := by
    refine (integral_prod _ hf).trans (integral_congr_ae (.of_forall fun x => ?_))
    simp only [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [cutoff, mul_assoc]
  rw [h1, ← integral_sub_right_eq_self baseBump b, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((baseBump.integrable.comp_sub_right b).const_mul C)
    (.of_forall fun x => ?_)
  by_cases hx : x ∈ closedBall b (5 / 8)
  · rw [norm_mul, Real.norm_of_nonneg baseBump.nonneg, mul_comm C]
    exact mul_le_mul_of_nonneg_left (h x hx) baseBump.nonneg
  · rw [mem_closedBall_iff_norm, not_le] at hx
    rw [baseBump.zero_of_le_dist (hx.le.trans_eq (dist_zero_right _).symm), zero_mul, norm_zero,
      mul_zero]

/-- **The mass along the ray** where the field points into its direction. -/
private theorem exists_integral_le_of_im_pos (D D' : ℝ) (hk₁ : 0 < k₁) :
    ∃ C ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ {L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ}, K ≤ κ → 3 ≤ L → IsFlatProfile (1 / 100) L k →
        (∀ t, 1 / 4 ≤ t → t < L → k₁ ≤ k t ∧ k (-t) ≤ -k₁) → IsLongOffRay D ε L κ k A α β →
        (∀ p ∈ ball (0 : ℂ) (L - 1 / 16) ×ˢ ball (0 : ℂ) (31 / 16),
          ∑ i, antiSelfDual A p i ^ 2 ≤ (|D'| * κ) ^ 2) → ‖b‖ ≤ L - 2 → 1 ≤ b.im →
        ∫ p in ball b (1 / 2) ×ˢ ball 0 1, κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| ≤ C := by
  obtain ⟨D₁, H₁⟩ := exists_isVacuumOn_of_le hk₁
  obtain ⟨M, hM⟩ := exists_abs_flatLaplacian_cutoff_le
  obtain ⟨C₂, ε₂, K₂, hε₂, hK₂, H₂⟩ := exists_abs_flux_le D' hk₁ fibreBump.contDiff
    fibreBump.tsupport_eq.subset fun z hz =>
      fibreBump.one_of_mem_closedBall (ball_subset_closedBall hz)
  obtain ⟨K₃, N, hK₃, hN, H₃⟩ := exists_mul_abs_defect_le D₁ (r := 1 / 16) (by norm_num) hk₁
  obtain ⟨K₄, hK₄, H₄⟩ := exists_integral_mul_abs_curvature_le (max (max D D₁) (max M 2))
    (r := 1 / 16) (by norm_num)
  set V₁ := ∫ p, cutoff 0 p
  set V₂ := ∫ x, baseBump x
  refine ⟨2 * (K₃ * V₁ + N * (C₂ * V₂)) + (N * K₄) ^ 2 + K₄, ε₂, 1 + K₂ + K₃ + K₄, hε₂,
    by positivity, fun {L κ k α β A b} hκ hL hk hk' h hA hb hb1 => ?_⟩
  have hκ0 : 0 < κ := by linarith
  set V : Set (ℂ × ℂ) := {p ∈ ball 0 L ×ˢ ball 0 2 | 1 / 4 < p.1.im} with hV
  have hVo : IsOpen V := (isOpen_ball.prod isOpen_ball).inter
    (isOpen_lt continuous_const (continuous_im.comp continuous_fst))
  have hVk (p : ℂ × ℂ) (hp : p ∈ V) : k₁ ≤ rayFst k p :=
    (hk' p.1.im hp.2.le ((abs_le.1 (abs_im_le_norm p.1)).2.trans_lt
      (mem_ball_zero_iff.1 hp.1.1))).1
  obtain ⟨s, t, hst, hf⟩ := H₁ hk hVo (fun p hp => hp.1) (.inl hVk)
  have hsol : IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) V A α β :=
    (h.isSolutionOn.subset fun q hq => hq.1).congr (fun q hq => (hf q hq).1) fun q hq => (hf q hq).2
  have hsub (p) (hp : p ∈ tsupport (cutoff b)) : ‖p - (b, 0)‖ ≤ 2 ∧ closedBall p (1 / 16) ⊆ V := by
    obtain ⟨h1, h2⟩ := tsupport_cutoff_subset hp
    rw [mem_closedBall_iff_norm] at h1
    rw [mem_closedBall_zero_iff] at h2
    have h3 := norm_le_norm_add_norm_sub' p.1 b
    refine ⟨?_, fun q hq => ⟨closedBall_subset_prod (by linarith) (by linarith) hq, ?_⟩⟩
    · rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero]
      exact max_le (by linarith) (by linarith)
    · have h4 := (abs_le.1 (abs_im_sub_le hq)).1
      have h5 := (abs_le.1 (abs_im_le_norm (p.1 - b))).1
      rw [sub_im] at h5
      linarith
  have hsV : tsupport (cutoff b) ⊆ V := fun p hp =>
    (hsub p hp).2 (mem_closedBall_self (by norm_num))
  have hint {g : ℂ × ℂ → ℝ} (hg : ContinuousOn g V) : Integrable fun p => cutoff b p * g p :=
    (continuous_of_tsupport fun p hp => (contDiff_cutoff b).continuous.continuousAt.mul
      (hg.continuousAt (hVo.mem_nhds (hsV (tsupport_mul_subset_left hp))))
      ).integrable_of_hasCompactSupport (hasCompactSupport_cutoff b).mul_right
  -- the functions
  have hF (i j : Fin 4) : ContinuousOn (MovingField.curvature A i j) V := fun p hp =>
    (contDiffAt_curvature (hsol.contDiffOn_form.contDiffAt (hVo.mem_nhds hp)) i
      j).continuousAt.continuousWithinAt
  have hd : ContinuousOn (defect s t α β) V := (hst.contDiffOn_defect hsol).continuousOn
  have hD {η : ℂ × ℂ → ℂ} (hη : ContDiffOn ℝ ∞ η V) :
      ContinuousOn (fun p => covariantDeriv A η p (axis 0)) V := fun p hp =>
    (contDiffAt_covariantDeriv (hsol.contDiffOn_form.contDiffAt (hVo.mem_nhds hp))
      (hη.contDiffAt (hVo.mem_nhds hp)) _).continuousAt.continuousWithinAt
  have hD1 := hD hsol.contDiffOn_first
  have hD2 := hD hsol.contDiffOn_second
  have hI1 := hint continuousOn_const (g := fun _ => K₃)
  have hI2 := hint (hF 0 1).abs
  have hI3 := hint (hF 2 3)
  have hI4 := hint (continuousOn_const.mul hd.abs (f := fun _ => κ))
  -- the curvature along the first factor
  have h1 : ∫ p, cutoff b p * |MovingField.curvature A 0 1 p| ≤
      K₄ * √(K₄ + ∫ p, cutoff b p * (κ * |defect s t α β p|)) := by
    refine H₄ κ (by linarith) (b := (b, 0)) (hst.mono ((le_max_right _ _).trans (le_max_left _ _)))
      hsol (contDiff_cutoff b) (fun p => ⟨cutoff_nonneg, cutoff_le_one.trans ((by norm_num :
        (1 : ℝ) ≤ 2).trans ((le_max_right _ _).trans (le_max_right _ _))), (hM b p).trans
          ((le_max_left _ _).trans (le_max_right _ _))⟩) (fun p hp => ⟨(hsub p hp).1.trans
            ((le_max_right _ _).trans (le_max_right _ _)), (hsub p hp).2⟩) ?_
    have hc : IsCompact (tsupport (cutoff b)) := hasCompactSupport_cutoff b
    refine (setIntegral_mono_on (ContinuousOn.integrableOn_compact hc ?_)
      (ContinuousOn.integrableOn_compact hc ?_) hc.measurableSet fun p hp => ?_).trans
        ((h.integral_le _ hc (hsV.trans fun p hp => hp.1)).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_left _ _)) hκ0.le))
    · have h2 := (hF 0 1).mono hsV
      have h3 := hD1.mono hsV
      have h4 := hD2.mono hsV
      fun_prop
    · have h2 (j : Fin 4) := (hF 0 j).mono hsV
      have h3 := hD1.mono hsV
      have h4 := hD2.mono hsV
      fun_prop
    · exact add_le_add_left (Finset.single_le_sum (f := fun j => MovingField.curvature A 0 j p ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ 1)) _
  -- the flux through the fibres
  have h2 : |∫ p, cutoff b p * MovingField.curvature A 2 3 p| ≤ C₂ * V₂ := by
    refine abs_integral_cutoff_mul_le hI3 fun x hx => H₂ (by linarith) hL hk
      (fun t h1 h2 => (hk' t h1 h2).2) h hA ?_
    linarith [norm_le_norm_add_norm_sub' x b, mem_closedBall_iff_norm.1 hx]
  -- the mass
  have hV₁ : ∫ p, cutoff b p * K₃ = K₃ * V₁ := by
    have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    rw [integral_mul_const, mul_comm]
    refine congrArg (K₃ * ·) ((integral_congr_ae (.of_forall fun p => ?_)).trans
      (integral_sub_right_eq_self (cutoff 0) ((b, 0) : ℂ × ℂ)))
    simp [cutoff]
  have h3 : ∫ p, cutoff b p * (κ * |defect s t α β p|) ≤ K₃ * V₁ +
      N * (∫ p, cutoff b p * |MovingField.curvature A 0 1 p|) -
        N * ∫ p, cutoff b p * MovingField.curvature A 2 3 p := by
    have hI5 : Integrable fun p => cutoff b p * K₃ +
      N * (cutoff b p * |MovingField.curvature A 0 1 p|) := hI1.add (hI2.const_mul N)
    rw [← hV₁, ← integral_const_mul, ← integral_const_mul, ← integral_add hI1 (hI2.const_mul N),
      ← integral_sub hI5 (hI3.const_mul N)]
    refine integral_mono hI4 (hI5.sub (hI3.const_mul N)) fun p => ?_
    by_cases hp : p ∈ tsupport (cutoff b)
    · have h4 := H₃ κ (by linarith) hst hsol (hsub p hp).2 ((hVk p (hsV hp)).trans_eq
        (hf p (hsV hp)).1.symm)
      have h5 := mul_le_mul_of_nonneg_left (neg_abs_le (MovingField.curvature A 0 1 p)) hN.le
      have h6 : κ * |defect s t α β p| ≤ K₃ + N * |MovingField.curvature A 0 1 p| -
        N * MovingField.curvature A 2 3 p := by linarith
      linarith [mul_le_mul_of_nonneg_left h6 (cutoff_nonneg (b := b) (p := p))]
    · simp [image_eq_zero_of_notMem_tsupport hp]
  set x := ∫ p, cutoff b p * (κ * |defect s t α β p|) with hx
  have hx0 : 0 ≤ x := integral_nonneg fun p => mul_nonneg cutoff_nonneg (by positivity)
  have h4 : x ≤ 2 * (K₃ * V₁ + N * (C₂ * V₂)) + (N * K₄) ^ 2 + K₄ := by
    have h5 := Real.sq_sqrt (show 0 ≤ K₄ + x by positivity)
    linarith [mul_le_mul_of_nonneg_left h1 hN.le, mul_le_mul_of_nonneg_left (abs_le.1 h2).1 hN.le,
      sq_nonneg (N * K₄ - √(K₄ + x))]
  refine le_trans ?_ h4
  refine (setIntegral_congr_fun (g := fun p => cutoff b p * (κ * |defect s t α β p|))
    (isOpen_ball.prod isOpen_ball).measurableSet fun p hp => ?_).trans_le
      (setIntegral_le_integral hI4 (.of_forall fun p => mul_nonneg cutoff_nonneg (by positivity)))
  have h5 := cutoff_eq_one hp
  have h6 := hsV (subset_tsupport _ (show cutoff b p ≠ 0 by simp [h5]))
  simp only [h5, one_mul, defect, norm_sq_add_norm_sq_eq_rayLength (hf p h6).1 (hf p h6).2]

/-- **The mass along the ray** where the field points against its direction. -/
private theorem exists_integral_le_of_im_neg (D' L : ℝ) (hk₁ : 0 < k₁) :
    ∃ C ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ {D κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ}, K ≤ κ → IsFlatProfile (1 / 100) L k →
        (∀ t, 1 / 4 ≤ t → t < L → k (-t) ≤ -k₁) → IsLongOffRay D ε L κ k A α β →
        (∀ p ∈ ball (0 : ℂ) (L - 1 / 16) ×ˢ ball (0 : ℂ) (31 / 16),
          ∑ i, antiSelfDual A p i ^ 2 ≤ (|D'| * κ) ^ 2) → ‖b‖ ≤ L - 2 → b.im ≤ -1 →
        ∫ p in ball b (1 / 2) ×ˢ ball 0 1, κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| ≤ C := by
  obtain ⟨D₁, H₁⟩ := exists_isVacuumOn_of_le hk₁
  obtain ⟨ε₂, K₂, hε₂, hK₂, H₂⟩ := exists_le_of_defect_le (max D₁ |D'|) (r := 1 / 16) (by norm_num)
  refine ⟨K₂ * volume.real (ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2), min ε₂ (1 / 4), K₂, by positivity,
    hK₂, fun {D κ k α β A b} hκ hk hk' h hA hb hb1 => ?_⟩
  have hκ0 : 0 < κ := by linarith
  set V : Set (ℂ × ℂ) :=
    {p ∈ ball 0 (L - 1 / 16) ×ˢ ball 0 (31 / 16) | p.1.im < -(1 / 4)} with hV
  have hVo : IsOpen V := (isOpen_ball.prod isOpen_ball).inter
    (isOpen_lt (continuous_im.comp continuous_fst) continuous_const)
  have hVL : V ⊆ ball 0 L ×ˢ ball 0 2 := fun p hp => Set.prod_mono
    (ball_subset_ball (by linarith)) (ball_subset_ball (by norm_num)) hp.1
  have hVk (p : ℂ × ℂ) (hp : p ∈ V) : rayFst k p ≤ -k₁ := by
    have h4 := (abs_le.1 (abs_im_le_norm p.1)).1
    have h5 := hk' (-p.1.im) (by linarith [hp.2]) (by linarith [mem_ball_zero_iff.1 (hVL hp).1])
    rwa [neg_neg] at h5
  obtain ⟨s, t, hst, hf⟩ := H₁ hk hVo hVL (.inr hVk)
  have key (p) (hp : p ∈ ball b (1 / 2) ×ˢ ball (0 : ℂ) 1) : p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 ∧
      κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| ≤ K₂ := by
    have h1 := mem_ball_iff_norm.1 hp.1
    have h2 := mem_ball_zero_iff.1 hp.2
    have h3 := norm_le_norm_add_norm_sub' p.1 b
    have hsub : closedBall p (1 / 16) ⊆ V := fun q hq =>
      ⟨closedBall_subset_prod (by linarith) (by linarith) hq, by
        have h4 := (abs_le.1 (abs_im_sub_le hq)).2
        have h5 := (abs_le.1 (abs_im_le_norm (p.1 - b))).2
        rw [sub_im] at h5
        linarith⟩
    have hpV := hsub (mem_closedBall_self (by norm_num))
    have h4 := (H₂ κ hκ (hst.mono (le_max_left _ |D'|)) ((h.isSolutionOn.subset hVL).congr
      (fun q hq => (hf q hq).1) fun q hq => (hf q hq).2) (fun q hq => (hA q hq.1).trans (by
        gcongr
        exact le_max_right _ _)) hsub fun q hq => (h.defect_le (hVL (hsub hq))
          (.inr (by linarith [(hsub hq).2, min_le_right ε₂ (1 / 4)])) (hf q (hsub hq)).1
            (hf q (hsub hq)).2).trans (min_le_left _ _)).1
    rw [defect, norm_sq_add_norm_sq_eq_rayLength (hf p hpV).1 (hf p hpV).2] at h4
    exact ⟨hVL hpV, h4⟩
  have hfin : volume (ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2) < ⊤ :=
    (isBounded_ball.prod isBounded_ball).measure_lt_top
  refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const (C := K₂)
    ((measure_mono fun p hp => (key p hp).1).trans_lt hfin) fun p hp => ?_).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono (fun p hp => (key p hp).1) hfin.ne) hK₂.le))
  rw [Real.norm_of_nonneg (by positivity)]
  exact (key p hp).2

/-- **The mass along the ray** at a fixed scale. -/
theorem exists_integral_le_of_isLongOffRay (D L k₁ : ℝ) (hL : 3 ≤ L) (hk₁ : 0 < k₁) : ∃ D' ε K : ℝ,
    0 < ε ∧ 0 < K ∧ ∀ {κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ},
      K ≤ κ → IsFlatProfile (1 / 100) L k →
      (∀ t, 1 / 4 ≤ t → t < L → k₁ ≤ k t ∧ k (-t) ≤ -k₁) → IsLongOffRay D ε L κ k A α β →
      ‖b‖ ≤ L - 2 → 1 ≤ |b.im| → ∫ p in ball b (1 / 2) ×ˢ ball 0 1,
        κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| ≤ D' := by
  obtain ⟨D₀, H₀⟩ := exists_sum_sq_le_of_isLongOffRay D L
  obtain ⟨C₁, ε₁, K₁, hε₁, hK₁, H₁⟩ := exists_integral_le_of_im_pos D D₀ hk₁
  obtain ⟨C₂, ε₂, K₂, hε₂, hK₂, H₂⟩ := exists_integral_le_of_im_neg D₀ L hk₁
  refine ⟨max C₁ C₂, min ε₁ ε₂, 1 + K₁ + K₂, by positivity, by positivity,
    fun {κ k α β A b} hκ hk hk' h hb hb1 => ?_⟩
  rcases le_abs'.1 hb1 with h1 | h1
  · exact (H₂ (by linarith) hk (fun t h1 h2 => (hk' t h1 h2).2) (h.mono (min_le_right _ _))
      (H₀ (by linarith) hk h) hb h1).trans (le_max_right _ _)
  · exact (H₁ (by linarith) hL hk hk' (h.mono (min_le_left _ _)) (H₀ (by linarith) hk h) hb
      h1).trans (le_max_left _ _)

end SeibergWitten.FlatRay
