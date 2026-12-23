/-
Solutions along a flat ray are sections with one sheet of zeros near the ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.AxisSection
import Canon.Lemmas.SeibergWitten.VortexPosition.MomentLimit
import Canon.Lemmas.SeibergWitten.VortexPosition.SheetLength

/-!
# One sheet of zeros near a flat ray

Along a flat ray on which the field does not vanish the part of the spinor along the field has one
sheet of zeros near the ray. All points where this part is small are near its zeros.

## Main results

* `SeibergWitten.FlatRay.fieldFrame_rayVacuum`: on the ray the basis given by the field is complex
  linear.
* `SeibergWitten.FlatRay.exists_isNearAxis_zoom`
-/

open Complex EmbeddedContact Metric Set SeibergWitten.MovingField SeibergWitten.VortexPosition
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

/-- On the ray the basis given by the field is complex linear. -/
theorem fieldFrame_rayVacuum (k : ℝ → ℝ) (ζ : ℂ) (x : ℂ × ℂ) :
    fieldFrame (rayVacuumFst k) (rayVacuumSnd k) (ζ, 0) (I • x) =
      I • fieldFrame (rayVacuumFst k) (rayVacuumSnd k) (ζ, 0) x := by
  have h : rayVacuumSnd k (ζ, 0) = 0 := by simp [rayVacuumSnd, raySnd]
  ext1 <;> simp [fieldFrame, turn, h] <;> ring

private theorem smul_mem_prod {c R M N : ℝ} (hc : 0 < c) (hM : c * R ≤ M) (hN : c * R ≤ N)
    {p : ℂ × ℂ} (hp : p ∈ ball 0 R) : c • p ∈ ball (0 : ℂ) M ×ˢ ball (0 : ℂ) N := by
  have h (z : ℂ) (hz : ‖z‖ ≤ ‖p‖) : ‖c • z‖ < c * R := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_lt_mul_of_pos_left (hz.trans_lt (mem_ball_zero_iff.1 hp)) hc
  exact ⟨mem_ball_zero_iff.2 ((h _ (norm_fst_le p)).trans_le hM),
    mem_ball_zero_iff.2 ((h _ (norm_snd_le p)).trans_le hN)⟩

/-- **One sheet of zeros** near a flat ray, in coordinates of the scale `l`: the points where the
part of the spinor along the field is small are near the zeros. -/
theorem exists_isNearAxis_zoom {δ l : ℝ} (hδ : δ ≤ 1 / 100) (hl : 0 < l) (hlδ : 800 * l ≤ δ)
    (D : ℝ) : ∃ η₁ K K' C : ℝ, 0 < η₁ ∧ 0 < K ∧ 0 < K' ∧ 0 < C ∧ 1 ≤ K * C ∧ ∀ {κ d : ℝ} {k : ℝ → ℝ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ}, K' ≤ κ → IsFlatProfile δ 2 k →
      (∀ t, |t| < 2 → δ / 4 ≤ k t) → IsAxisSolution 1 D 2 κ k A α β →
      (∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 2, ‖rayPart k α β p‖ ^ 2 < 3 / 4 → ‖p.2‖ ≤ η₁) →
      (∀ p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 2, rayPart k α β p = 0 → ‖p.2‖ ≤ d) →
      let J := fieldStructure (rayVacuumFst (zoomProfile 0 l k)) (rayVacuumSnd (zoomProfile 0 l k))
      let L := fieldFrame (rayVacuumFst (zoomProfile 0 l k)) (rayVacuumSnd (zoomProfile 0 l k))
      let u := fun p => rayPart k α β (l • p)
      IsAlongAxis J K ∧ HasVortexTrace L K (2 * (l ^ 3 * κ)) (ball 0 2) u (zoomForm 0 l A) ∧
        IsNearAxis J K (2 * (l ^ 3 * κ)) (d / l + C / √(l ^ 3 * κ)) u (zoomForm 0 l A) := by
  obtain ⟨K₁, hK₁, h1⟩ := exists_isVortexSection_zoom hδ hl (by linarith) D
  obtain ⟨K₂, hK₂, h2⟩ :=
    exists_isVortexSection_zoom hδ (l := 2 * l) (by positivity) (by linarith) D
  obtain ⟨C₁, hC₁, h3⟩ := exists_exists_eq_zero K₂
  obtain ⟨C₂, hC₂, h4⟩ := exists_sqrt_mul_norm_sub_le K₂ 0
  refine ⟨min (l / 2) (min (2 * l / C₁) (2 * l / C₂)), K₁, K₁ + K₂ + (C₁ + C₂) / l ^ 3,
    C₂ + 1 / K₁, by positivity, hK₁, by positivity, by positivity, ?_, ?_⟩
  · rw [mul_add, mul_one_div_cancel hK₁.ne']
    exact le_add_of_nonneg_left (by positivity)
  intro κ d k A α β hκ hk hk1 hA hη hd J L u
  have h5 : 0 < (C₁ + C₂) / l ^ 3 := by positivity
  have hκ0 : 0 < κ := by linarith
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1 (by linarith) hk hk1 hA
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2 (by linarith) hk hk1 hA
  have h6 : C₁ + C₂ ≤ l ^ 3 * κ := by
    rw [← div_le_iff₀' (by positivity)]
    linarith
  have hl3 : 0 < l ^ 3 * κ := by positivity
  have hl4 : 0 < √(l ^ 3 * κ) := Real.sqrt_pos.2 hl3
  have hl8 : 2 * ((2 * l) ^ 3 * κ) = (4 * √(l ^ 3 * κ)) ^ 2 := by
    rw [mul_pow 4, Real.sq_sqrt hl3.le]
    ring
  have hl1 : 800 * l ≤ 1 := by linarith
  -- the larger scale
  have h7 : IsNearAxis (fieldStructure (rayVacuumFst (zoomProfile 0 (2 * l) k))
      (rayVacuumSnd (zoomProfile 0 (2 * l) k))) K₂ (2 * ((2 * l) ^ 3 * κ)) (min (1 / C₁) (1 / C₂))
      (fun p => rayPart k α β ((2 * l) • p)) (zoomForm 0 (2 * l) A) := by
    refine ⟨b2, b3, b5, ?_, fun p hp hw => ?_⟩
    · simpa using b6 fun p hp hw => (hη p ⟨ball_subset_ball one_le_two hp.1, hp.2⟩ hw).trans
        ((min_le_left _ _).trans (by linarith))
    · have h8 := (hη _ (smul_mem_prod (by positivity) (by linarith) (by linarith) hp) hw).trans
        (min_le_right _ _)
      rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg (by positivity), ← mul_one_div,
        ← mul_one_div (2 * l), ← mul_min_of_nonneg _ _ (by positivity)] at h8
      exact le_of_mul_le_mul_left h8 (by positivity)
  have h8 (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 1)
      (hw : ‖rayPart k α β ((2 * l) • p)‖ ^ 2 < 3 / 4) :
      ‖p.2‖ ≤ d / (2 * l) + C₂ / (4 * √(l ^ 3 * κ)) := by
    have hp1 : ‖p.1‖ < 1 := (norm_fst_le p).trans_lt (mem_ball_zero_iff.1 hp)
    obtain ⟨z, hz, hz0⟩ := h3 _ _ _ _ _ (by linarith) ((mul_le_mul_of_nonneg_left (min_le_left _ _)
      hC₁.le).trans (mul_one_div_cancel hC₁.ne').le) b1 h7 p.1 (mem_ball_zero_iff.2 hp1)
    have hz1 := mem_ball_zero_iff.1 hz
    have hpz : (p.1, z) ∈ ball (0 : ℂ × ℂ) 1 := mem_ball_zero_iff.2 (max_lt hp1 hz1)
    have h9 := h4 _ _ _ _ _ (by linarith) ((mul_le_mul_of_nonneg_left (min_le_right _ _)
      hC₂.le).trans (mul_one_div_cancel hC₂.ne').le) b1 h7 p (ball_subset_ball one_le_two hp)
      (p.1, z) (ball_subset_ball one_le_two hpz) hp1.le hp1.le hw
      ((congrArg (‖·‖ ^ 2) hz0).trans_lt (by norm_num)) (by simp)
    have h10 := hd _ (smul_mem_prod (by positivity) (by linarith) (by linarith) hpz) hz0
    rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm,
      ← le_div_iff₀ (by positivity)] at h10
    rw [hl8, Real.sqrt_sq (by positivity), mul_comm, ← le_div_iff₀ (by positivity)] at h9
    linarith [norm_sub_norm_le p.2 z]
  refine ⟨a1, a4, a2, a3, a5, ?_, fun p hp hw => ?_⟩
  · simpa using a6 fun p hp hw => (hη p ⟨ball_subset_ball one_le_two hp.1, hp.2⟩ hw).trans
      (min_le_left _ _)
  · have h9 := h8 ((1 / 2 : ℝ) • p) (by
      rw [mem_ball_zero_iff, norm_smul] at *
      norm_num
      linarith) (by
      rw [smul_smul, mul_assoc, mul_comm l, ← mul_assoc]
      norm_num
      exact hw)
    rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg one_half_pos.le] at h9
    calc ‖p.2‖ ≤ 2 * (d / (2 * l) + C₂ / (4 * √(l ^ 3 * κ))) := by linarith
      _ = d / l + C₂ / 2 / √(l ^ 3 * κ) := by
        field_simp
        ring
      _ ≤ _ := by
        gcongr
        linarith [one_div_pos.2 hK₁]

end SeibergWitten.FlatRay
