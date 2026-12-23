/-
The staircase of secant frames over an arc on which a curve is injective.
-/
import Canon.Lemmas.QuantumTrace.Classical.FrameSign

/-!
# The staircase of secant frames

Let `c` be a curve of the upper half-plane, injective on `[α, β + δ]`.  The frame lift of the
secant directions of step `δ` over `[α, β]` (at time `s`, the direction at `c s` towards
`c (s + δ)`) is also the frame lift of the *staircase*: first the base point stays at `c α`
while the target runs from `c (α + δ)` to `c (β + δ)`, then the target stays there while the
base point runs from `c α` to `c β`.  Along the staircase the forward vector of the frame
cannot change the sign of its lower entry unless a target passes straight above its base point.

## Main statements

* `Teichmuller.IsFrameLiftOn.staircase`: the frame lift of the secant directions is the frame
  lift of the staircase.
* `Teichmuller.IsFrameLiftOn.apply_one_zero_mul_pos`: the sign of the lower entry of the forward
  vector at the two ends of an arc, in any Möbius coordinate.
-/

open UpperHalfPlane Set
open scoped MatrixGroups

namespace Teichmuller

/-- The frame lift of the secant directions of step `δ` of a curve over an arc `[α, β]`, the
curve being injective on `[α, β + δ]`, is the frame lift of the staircase: the base point waits
at `c α` while the target runs to `c (β + δ)`, then the base point runs to `c β`. -/
theorem IsFrameLiftOn.staircase {c : ℝ → ℍ} (hc : Continuous c) {α β δ : ℝ} (hαβ : α ≤ β)
    (hδ : 0 < δ) (hinj : InjOn c (Icc α (β + δ))) {M : SL(2, ℝ)}
    (hM : IsFrameLiftOn c (fun s => secantDir (c s) (c (s + δ))) α β M) :
    IsFrameLiftOn (fun r => c (α + max 0 (r - 1) * (β - α)))
      (fun r => secantDir (c (α + max 0 (r - 1) * (β - α)))
        (c (α + δ + min r 1 * (β - α)))) 0 2 M := by
  have hL : 0 ≤ β - α := sub_nonneg.2 hαβ
  -- the homotopy from the staircase to the diagonal, in the plane of (base, target) times
  set σ : ℝ → ℝ → ℝ := fun s r => α + ((1 - s) * max 0 (r - 1) + s * (r / 2)) * (β - α) with hσ
  set τ : ℝ → ℝ → ℝ :=
    fun s r => α + δ + ((1 - s) * min r 1 + s * (r / 2)) * (β - α) with hτ
  have hσc : Continuous fun p : ℝ × ℝ => σ p.1 p.2 := by
    simp only [hσ]
    fun_prop
  have hτc : Continuous fun p : ℝ × ℝ => τ p.1 p.2 := by
    simp only [hτ]
    fun_prop
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 2,
      σ s r ∈ Icc α (β + δ) ∧ τ s r ∈ Icc α (β + δ) ∧ σ s r < τ s r := by
    intro s hs r hr
    have h1 : 0 ≤ max 0 (r - 1) := le_max_left _ _
    have h2 : max 0 (r - 1) ≤ 1 := max_le zero_le_one (by linarith [hr.2])
    have h3 : 0 ≤ min r 1 := le_min hr.1 zero_le_one
    have h4 : min r 1 ≤ 1 := min_le_right _ _
    have h5 : max 0 (r - 1) ≤ min r 1 :=
      max_le (le_min hr.1 zero_le_one) (le_min (by linarith) (by linarith [hr.2]))
    have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
    have hA0 : 0 ≤ (1 - s) * max 0 (r - 1) + s * (r / 2) :=
      add_nonneg (mul_nonneg hs1 h1) (mul_nonneg hs.1 (by linarith [hr.1]))
    have hA1 : (1 - s) * max 0 (r - 1) + s * (r / 2) ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hs1, mul_le_mul_of_nonneg_left
        (show r / 2 ≤ 1 by linarith [hr.2]) hs.1]
    have hB0 : 0 ≤ (1 - s) * min r 1 + s * (r / 2) :=
      add_nonneg (mul_nonneg hs1 h3) (mul_nonneg hs.1 (by linarith [hr.1]))
    have hB1 : (1 - s) * min r 1 + s * (r / 2) ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left h4 hs1, mul_le_mul_of_nonneg_left
        (show r / 2 ≤ 1 by linarith [hr.2]) hs.1]
    have hAB : (1 - s) * max 0 (r - 1) + s * (r / 2) ≤ (1 - s) * min r 1 + s * (r / 2) := by
      linarith [mul_le_mul_of_nonneg_left h5 hs1]
    have e1 := mul_nonneg hA0 hL
    have e2 := mul_le_mul_of_nonneg_right hA1 hL
    have e3 := mul_nonneg hB0 hL
    have e4 := mul_le_mul_of_nonneg_right hB1 hL
    have e5 := mul_le_mul_of_nonneg_right hAB hL
    simp only [hσ, hτ, mem_Icc]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  have hne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2,
      secantDir (c (σ p.1 p.2)) (c (τ p.1 p.2)) ≠ 0 := by
    rintro ⟨s, r⟩ ⟨hs, hr⟩
    obtain ⟨m1, m2, hlt⟩ := hmem s hs r hr
    exact secantDir_ne_zero fun h => hlt.ne (hinj m1 m2 h.symm)
  have hC : Continuous fun p : ℝ × ℝ => c (σ p.1 p.2) := hc.comp hσc
  have hU : Continuous fun p : ℝ × ℝ => secantDir (c (σ p.1 p.2)) (c (τ p.1 p.2)) :=
    continuous_secantDir hC (hc.comp hτc)
  have h02 : (0 : ℝ) ≤ 2 := by norm_num
  -- the staircase has a frame lift
  obtain ⟨M₀, hM₀⟩ := exists_isFrameLiftOn (c := fun r => c (σ 0 r))
    (u := fun r => secantDir (c (σ 0 r)) (c (τ 0 r))) h02
    (hC.comp (Continuous.prodMk_right 0)).continuousOn
    (hU.comp (Continuous.prodMk_right 0)).continuousOn
    (fun r hr => hne (0, r) ⟨by simp, hr⟩)
  -- the diagonal is the given frame lift, reparametrised
  have h1 : IsFrameLiftOn (fun r => c (σ 1 r))
      (fun r => secantDir (c (σ 1 r)) (c (τ 1 r))) 0 2 M := by
    have hM' : IsFrameLiftOn c (fun s => secantDir (c s) (c (s + δ)))
        (α + (β - α) / 2 * 0) (α + (β - α) / 2 * 2) M := by
      have e1 : α + (β - α) / 2 * 0 = α := by ring
      have e2 : α + (β - α) / 2 * 2 = β := by ring
      rw [e1, e2]
      exact hM
    have h := hM'.comp_affine (by positivity)
    have eσ : ∀ r : ℝ, σ 1 r = α + (β - α) / 2 * r := fun r => by
      simp only [hσ]
      ring
    have eτ : ∀ r : ℝ, τ 1 r = α + (β - α) / 2 * r + δ := fun r => by
      simp only [hτ]
      ring
    simp only [eσ, eτ]
    exact h
  -- the two end frames do not move
  have hσ0 : ∀ s : ℝ, σ s 0 = α := fun s => by
    simp only [hσ]
    norm_num
  have hτ0 : ∀ s : ℝ, τ s 0 = α + δ := fun s => by
    simp only [hτ]
    norm_num
  have hσ2 : ∀ s : ℝ, σ s 2 = β := fun s => by
    simp only [hσ]
    norm_num
  have hτ2 : ∀ s : ℝ, τ s 2 = β + δ := fun s => by
    simp only [hτ]
    norm_num
    ring
  have hT : ∀ s ∈ Icc (0 : ℝ) 1, CarriesFrame M (c (σ s 0))
      (secantDir (c (σ s 0)) (c (τ s 0))) (c (σ s 2))
      (secantDir (c (σ s 2)) (c (τ s 2))) := by
    intro s _
    rw [hσ0, hτ0, hσ2, hτ2]
    obtain ⟨g, -, -, hb, H⟩ := hM
    rw [← hb]
    exact H β ⟨hαβ, le_rfl⟩
  have hEq : M₀ = M := IsFrameLiftOn.eq_of_homotopy (c := fun s r => c (σ s r))
    (u := fun s r => secantDir (c (σ s r)) (c (τ s r))) h02 hC.continuousOn hU.continuousOn
    hne hT hM₀ h1
  rw [hEq] at hM₀
  have eσ : ∀ r : ℝ, σ 0 r = α + max 0 (r - 1) * (β - α) := fun r => by
    simp only [hσ]
    ring
  have eτ : ∀ r : ℝ, τ 0 r = α + δ + min r 1 * (β - α) := fun r => by
    simp only [hτ]
    ring
  simp only [eσ, eτ] at hM₀
  exact hM₀

/-- The lower entry of the forward vector of the secant frame of a curve, read in the Möbius
coordinate `A`, has the same sign at the two ends of an arc `[α, β]`, provided that in this
coordinate no point `c τ`, `τ ∈ [α + δ, β + δ]`, lies straight above `c α` and the point
`c (β + δ)` lies straight above no point `c σ`, `σ ∈ [α, β]`. -/
theorem IsFrameLiftOn.apply_one_zero_mul_pos {c : ℝ → ℍ} (hc : Continuous c) {α β δ : ℝ}
    (hαβ : α ≤ β) (hδ : 0 < δ) (hinj : InjOn c (Icc α (β + δ))) {M : SL(2, ℝ)}
    (hM : IsFrameLiftOn c (fun s => secantDir (c s) (c (s + δ))) α β M) {G : SL(2, ℝ)}
    (hG : CarriesFrame G UpperHalfPlane.I Complex.I (c α) (secantDir (c α) (c (α + δ))))
    (A : SL(2, ℝ))
    (h₁ : ∀ τ ∈ Icc (α + δ) (β + δ),
      ¬((A • c τ).re = (A • c α).re ∧ (A • c α).im < (A • c τ).im))
    (h₂ : ∀ σ ∈ Icc α β,
      ¬((A • c (β + δ)).re = (A • c σ).re ∧ (A • c σ).im < (A • c (β + δ)).im)) :
    0 < (A * G) 1 0 * (A * (M * G)) 1 0 := by
  obtain ⟨g, hg, h0, h2, H⟩ := hM.staircase hc hαβ hδ hinj
  have hL : 0 ≤ β - α := sub_nonneg.2 hαβ
  have e0 : α + max 0 ((0 : ℝ) - 1) * (β - α) = α := by norm_num
  have e0' : α + δ + min (0 : ℝ) 1 * (β - α) = α + δ := by norm_num
  have hcont : Continuous fun r => (A * (g r * G)) 1 0 := by
    have h1 : Continuous fun r => A * (g r * G) :=
      continuous_const.mul (hg.mul continuous_const)
    exact (continuous_subtype_val.comp h1).matrix_elem 1 0
  have key := mul_pos_of_forall_ne_zero (φ := fun r => (A * (g r * G)) 1 0)
    (by norm_num : (0 : ℝ) ≤ 2) hcont.continuousOn ?_
  · beta_reduce at key
    rwa [h0, h2, one_mul] at key
  intro r hr
  have hr' := H r hr
  beta_reduce at hr'
  rw [e0, e0'] at hr'
  have hF := (hG.mul hr').mul (carriesFrame_secantDir A _ _)
  rw [← mul_assoc] at hF
  rw [← mul_assoc]
  refine hF.apply_one_zero_ne_zero ?_
  have key2 : ∀ z w : ℍ, (secantDir z w).re = 0 ∧ 0 < (secantDir z w).im →
      w.re = z.re ∧ z.im < w.im := by
    intro z w
    rw [secantDir_re, secantDir_im]
    rintro ⟨e1, e2⟩
    have hre : w.re = z.re := by
      rcases mul_eq_zero.1 e1 with h | h
      · exact absurd h (mul_pos two_pos z.im_pos).ne'
      · linarith
    refine ⟨hre, ?_⟩
    rw [hre, sub_self] at e2
    nlinarith [z.im_pos, w.im_pos]
  intro hu
  rcases le_total r 1 with hr1 | hr1
  · have em : max 0 (r - 1) = 0 := max_eq_left (by linarith)
    have en : min r 1 = r := min_eq_left hr1
    rw [em, en, zero_mul, add_zero] at hu
    refine h₁ (α + δ + r * (β - α)) ⟨?_, ?_⟩ (key2 _ _ hu)
    · nlinarith [mul_nonneg hr.1 hL]
    · nlinarith [mul_le_mul_of_nonneg_right hr1 hL]
  · have em : max 0 (r - 1) = r - 1 := max_eq_right (by linarith)
    have en : min r 1 = 1 := min_eq_right hr1
    have e : α + δ + 1 * (β - α) = β + δ := by ring
    rw [em, en, e] at hu
    refine h₂ (α + (r - 1) * (β - α)) ⟨?_, ?_⟩ (key2 _ _ hu)
    · nlinarith [mul_nonneg (sub_nonneg.2 hr1) hL]
    · nlinarith [mul_le_mul_of_nonneg_right (show r - 1 ≤ 1 by linarith [hr.2]) hL]

/-- The frame lift of the secant directions over an arc carries a frame at the start of the arc
to a frame at its end. -/
theorem IsFrameLiftOn.carriesFrame_mul {c : ℝ → ℍ} {u : ℝ → ℂ} {α β : ℝ} (hαβ : α ≤ β)
    {M : SL(2, ℝ)} (hM : IsFrameLiftOn c u α β M) {G : SL(2, ℝ)} {z : ℍ} {v : ℂ}
    (hG : CarriesFrame G z v (c α) (u α)) : CarriesFrame (M * G) z v (c β) (u β) := by
  obtain ⟨g, -, -, hb, H⟩ := hM
  rw [← hb]
  exact hG.mul (H β ⟨hαβ, le_rfl⟩)

end Teichmuller
