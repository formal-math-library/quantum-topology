import Canon.Other.Proofs.Lemmas.Manifold.Surface.Adapted.PlaneDiscTheorem

/-!
# Straightening a disc inside a small disc

An embedded closed disc preserving orientation, inside the disc of radius `ε` about the origin, is
isotopic inside that disc, on the open disc, to a small homothety: halved, scaled down, and then
straightened by the disc theorem of the plane.

## Main results

* `Canon.exists_isotopy_scaling`
-/

open Set Metric Topology Filter
open scoped unitInterval

noncomputable section

namespace Canon

/-- An embedded disc inside a round disc is isotopic in it to a small homothety. -/
theorem exists_isotopy_scaling {φ : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hc : ContinuousOn φ (closedBall 0 1)) (hi : InjOn φ (closedBall 0 1))
    (hp : ∀ z ∈ ball (0 : ℂ) 1, IsPlaneOrientationPreservingAt φ z)
    (hm : MapsTo φ (closedBall 0 1) (ball 0 ε)) :
    ∃ (l : ℝ) (G : I → ℂ → ℂ), 0 < l ∧ l < ε ∧
      ContinuousOn (fun q : I × ℂ => G q.1 q.2) (univ ×ˢ ball 0 1) ∧
      (∀ t, InjOn (G t) (ball 0 1)) ∧
      (∀ t, ∀ z ∈ ball (0 : ℂ) 1, IsPlaneOrientationPreservingAt (G t) z) ∧
      (∀ t, MapsTo (G t) (ball 0 1) (ball 0 ε)) ∧
      EqOn (G 0) φ (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, G 1 z = l * z := by
  have hhalf : ∀ w ∈ closedBall (0 : ℂ) 2, (1 / 2 : ℂ) * w ∈ closedBall (0 : ℂ) 1 := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_mul]
    norm_num
    linarith
  have hhalf' : ∀ w ∈ ball (0 : ℂ) 2, (1 / 2 : ℂ) * w ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul]
    norm_num
    linarith
  obtain ⟨τ, hτ, hτ1⟩ := exists_planeMotion_discs (e := fun w => φ ((1 / 2 : ℂ) * w)) (e' := id)
    (hc.comp (by fun_prop) hhalf)
    (fun v hv w hw h => by simpa using hi (hhalf v hv) (hhalf w hw) h)
    (fun w hw => ((SurfaceOrientation.isPositiveAt_plane
        (hc.continuousAt (closedBall_mem_nhds_of_mem (hhalf' w hw))) (hp _ (hhalf' w hw))).comp
      ((isPlaneOrientationPreservingAt_affine (one_div_ne_zero (two_ne_zero (α := ℂ))) 0 w).congr
        (.of_forall fun v => by simp)) (by fun_prop) (isOpen_ball.mem_nhds (hhalf' w hw))
      (hc.mono ball_subset_closedBall) (hi.mono ball_subset_closedBall)).preserves)
    continuousOn_id (injOn_id _) fun w _ => isPlaneOrientationPreservingAt_id w
  obtain ⟨R, hR⟩ := ((isCompact_univ.prod ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    hc)).image hτ.continuous).isBounded.exists_norm_le
  set m := min (min 1 (ε / 2)) (ε / (2 * (max R 0 + 1)))
  have hm0 : 0 < m := lt_min (lt_min one_pos (by linarith)) (by positivity)
  have hm1 : m ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hmε : m < ε := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hmR : m * R < ε := by
    rcases le_or_gt R 0 with h | h
    · nlinarith
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) h.le) ?_
      rw [max_eq_left h.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
  let a : I → ℝ := fun t => max (1 / 2) (1 - 3 / 2 * t)
  let b : I → ℝ := fun t => max m (min 1 (1 - (1 - m) * (3 * t - 1)))
  let s : I → I := fun t => projIcc 0 1 zero_le_one (3 * (t : ℝ) - 2)
  have ha : ∀ t, a t ∈ Ioc (0 : ℝ) 1 := fun t =>
    ⟨lt_max_of_lt_left (by norm_num), max_le (by norm_num) (by linarith [t.2.1])⟩
  have hb : ∀ t, b t ∈ Ioc (0 : ℝ) 1 := fun t =>
    ⟨lt_max_of_lt_left hm0, max_le hm1 (min_le_left _ _)⟩
  have hmem : ∀ t, ∀ z ∈ ball (0 : ℂ) 1, (a t : ℂ) * z ∈ ball (0 : ℂ) 1 := fun t z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha t).1.le]
    nlinarith [(ha t).2, norm_nonneg z]
  let G : I → ℂ → ℂ := fun t z => (b t : ℂ) * τ (s t) (φ ((a t : ℂ) * z))
  have hτc : ∀ t, Continuous (τ t) := fun t => hτ.continuous.comp (Continuous.prodMk_right t)
  have hτp : ∀ t z, IsPlaneOrientationPreservingAt (τ t) z := fun t z => by
    refine isPlaneOrientationPreservingAt_of_isotopy
      (fun u v => τ (projIcc 0 1 zero_le_one (u * t)) v) ?_ (fun _ _ => (hτ.bijective _).1)
      (funext fun v => by simp [hτ.zero]) (by simp [projIcc_of_mem _ t.2]) z
    exact hτ.continuous.comp (((continuous_projIcc (h := zero_le_one (α := ℝ))).comp
      (continuous_fst.mul continuous_const)).prodMk continuous_snd)
  refine ⟨m, G, hm0, hmε, ?_, fun t => ?_, fun t z hz => ?_,
    fun t z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine (by fun_prop : Continuous fun q : I × ℂ => (b q.1 : ℂ)).continuousOn.mul ?_
    refine hτ.continuous.comp_continuousOn (ContinuousOn.prodMk
      (f := fun q : I × ℂ => s q.1) (g := fun q : I × ℂ => φ ((a q.1 : ℂ) * q.2))
      (show Continuous fun q : I × ℂ => s q.1 from
        continuous_projIcc.comp (by fun_prop)).continuousOn ?_)
    exact hc.comp (by fun_prop) fun q hq => ball_subset_closedBall (hmem q.1 q.2 hq.2)
  · intro v hv w hw h
    have h' := (hτ.bijective (s t)).1
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hb t).1.ne') h)
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (ha t).1.ne')
      (hi (ball_subset_closedBall (hmem t v hv)) (ball_subset_closedBall (hmem t w hw)) h')
  · have h1 : IsPlaneOrientationPreservingAt (fun v => φ ((a t : ℂ) * v)) z :=
      ((SurfaceOrientation.isPositiveAt_plane
          (hc.continuousAt (closedBall_mem_nhds_of_mem (hmem t z hz))) (hp _ (hmem t z hz))).comp
        ((isPlaneOrientationPreservingAt_affine (Complex.ofReal_ne_zero.2 (ha t).1.ne') 0 z).congr
          (.of_forall fun v => by simp)) (by fun_prop) (isOpen_ball.mem_nhds (hmem t z hz))
        (hc.mono ball_subset_closedBall) (hi.mono ball_subset_closedBall)).preserves
    have hc1 : ContinuousAt (fun v => φ ((a t : ℂ) * v)) z :=
      (hc.continuousAt (closedBall_mem_nhds_of_mem (hmem t z hz))).comp
        (f := fun v => (a t : ℂ) * v) (by fun_prop)
    have h2 := ((SurfaceOrientation.isPositiveAt_plane (hτc (s t)).continuousAt (hτp (s t) _)).comp
      h1 hc1 univ_mem (hτc (s t)).continuousOn (hτ.bijective (s t)).1.injOn).preserves
    exact (((SurfaceOrientation.isPositiveAt_plane (f := fun v : ℂ => (b t : ℂ) * v) (by fun_prop)
      ((isPlaneOrientationPreservingAt_affine (Complex.ofReal_ne_zero.2 (hb t).1.ne') 0 _).congr
        (.of_forall fun v => by simp))).comp h2 ((hτc (s t)).continuousAt.comp hc1) univ_mem
      (by fun_prop) (mul_right_injective₀ (Complex.ofReal_ne_zero.2 (hb t).1.ne')).injOn).preserves)
  · have hφ := hm (ball_subset_closedBall (hmem t z hz))
    rw [mem_ball_zero_iff] at hφ ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb t).1.le]
    rcases le_or_gt (t : ℝ) (2 / 3) with h | h
    · have e : s t = 0 := projIcc_of_le_left _ (by linarith)
      rw [e, hτ.zero]
      nlinarith [(hb t).2, norm_nonneg (φ ((a t : ℂ) * z))]
    · have e : b t = m := max_eq_left (min_le_of_right_le (by nlinarith))
      rw [e]
      exact (mul_le_mul_of_nonneg_left
        (hR _ ⟨(s t, φ ((a t : ℂ) * z)), ⟨mem_univ _, mem_image_of_mem φ
          (ball_subset_closedBall (hmem t z hz))⟩, rfl⟩) hm0.le).trans_lt hmR
  · have e : s 0 = 0 := projIcc_of_le_left _ (by norm_num)
    have ea : a 0 = 1 := by simp [a]; norm_num
    have eb : b 0 = 1 := by
      simp only [b, Icc.coe_zero]
      rw [min_eq_left (by linarith), max_eq_right hm1]
    simp [G, e, ea, eb, hτ.zero]
  · have e : s 1 = 1 := projIcc_of_right_le _ (by norm_num)
    have ea : a 1 = 1 / 2 := by simp [a]; norm_num
    have eb : b 1 = m := max_eq_left (min_le_of_right_le (by simp; linarith))
    have h32 : z ∈ closedBall (0 : ℂ) (3 / 2) :=
      closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hz)
    simp only [G, e, ea, eb, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [hτ1 z h32, id]

end Canon

end
