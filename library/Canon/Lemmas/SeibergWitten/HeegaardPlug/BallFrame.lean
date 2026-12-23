/-
Two frames of a three-manifold with the same lengths, joined over a ball.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Rotations

/-!
# Frames on balls

A frame over a ball in a three-manifold that has the lengths and the orientation of a given frame of
the manifold differs from it by a field of rotations.  A path of fields of rotations, which are the
identity outside a slightly larger ball, leads from the identity to this field. Nothing changes near
the centre if the two frames are equal there.

## Main results

* `SeibergWitten.HeegaardPlug.IsPositiveFrame.exists_eq_on_ball`: the path.
-/

open Manifold Matrix Metric Module Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A smooth field of rotations over a ball is joined to the identity by fields of rotations that
are the identity near the boundary of the ball. -/
theorem exists_isRotation_path {r m R : ℝ} (hr : 0 < r) (hrm : r < m) (hmR : m < R)
    {A : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) (ball 0 R))
    (hAr : ∀ p ∈ ball 0 R, IsRotation (A p)) :
    ∃ C : ℝ × EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, ContDiff ℝ ∞ fun q => C q i j) ∧ (∀ q, IsRotation (C q)) ∧ (∀ p, C (0, p) = 1) ∧
        (∀ s p, m ≤ ‖p‖ → C (s, p) = 1) ∧ (∀ p ∈ closedBall 0 r, C (1, p) = A p) ∧
          ((∀ᶠ p in 𝓝 0, A p = 1) → ∀ᶠ p in 𝓝 0, ∀ s, C (s, p) = 1) := by
  have hR : 0 < R := hr.trans (hrm.trans hmR)
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 R := mem_ball_self hR
  obtain ⟨γ, hγ, hγr, hγ0, hγ1, hγA⟩ : ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, ContDiff ℝ ∞ fun t => γ t i j) ∧ (∀ t, IsRotation (γ t)) ∧ γ 0 = 1 ∧ γ 1 = A 0 ∧
        (A 0 = 1 → ∀ t, γ t = 1) := by
    by_cases h : A 0 = 1
    · exact ⟨fun _ => 1, fun _ _ => contDiff_const, fun _ => isRotation_one, rfl, h.symm,
        fun _ _ => rfl⟩
    · obtain ⟨γ, h1, h2, h3, h4⟩ := (hAr 0 h0).exists_path
      exact ⟨γ, h1, h2, h3, h4, fun h' => absurd h' h⟩
  have hm : 0 < m ^ 2 - r ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hrm hr.le two_ne_zero)
  let χ (q : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ := q.1.smoothTransition *
    (1 - ((‖q.2‖ ^ 2 - r ^ 2) / (m ^ 2 - r ^ 2)).smoothTransition)
  have hχ : ContDiff ℝ ∞ χ := (Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((((contDiff_norm_sq ℝ).comp contDiff_snd).sub contDiff_const).div_const _)))
  have hχ0 (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (hp : m ≤ ‖p‖) : χ (s, p) = 0 := by
    have h1 : 1 ≤ (‖p‖ ^ 2 - r ^ 2) / (m ^ 2 - r ^ 2) := (one_le_div₀ hm).2
      (sub_le_sub_right (pow_le_pow_left₀ (hr.trans hrm).le hp 2) _)
    simp only [χ, Real.smoothTransition.one_of_one_le h1, sub_self, mul_zero]
  have hχ1 (q : ℝ × EuclideanSpace ℝ (Fin 3)) : ‖χ q • q.2‖ ≤ ‖q.2‖ := by
    have h1 : 0 ≤ χ q := mul_nonneg (Real.smoothTransition.nonneg _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _))
    have h2 : χ q ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (sub_le_self _ (Real.smoothTransition.nonneg _))
    rw [norm_smul, Real.norm_of_nonneg h1]
    exact mul_le_of_le_one_left (norm_nonneg _) h2
  have hχR (q : ℝ × EuclideanSpace ℝ (Fin 3)) : χ q • q.2 ∈ ball 0 R := by
    rcases le_or_gt m ‖q.2‖ with h | h
    · rwa [hχ0 q.1 q.2 h, zero_smul]
    · exact mem_ball_zero_iff.2 ((hχ1 q).trans_lt (h.trans hmR))
  have h1 (q : ℝ × EuclideanSpace ℝ (Fin 3)) (hq : χ q = 0) :
      A (χ q • q.2) * (A 0)ᵀ * γ (χ q) = 1 := by
    rw [hq, zero_smul, (hAr 0 h0).1, hγ0, Matrix.one_mul]
  refine ⟨fun q => A (χ q • q.2) * (A 0)ᵀ * γ (χ q), fun i j => ?_, fun q =>
    ((hAr _ (hχR q)).mul (hAr 0 h0).transpose).mul (hγr _), fun p => h1 _ ?_,
    fun s p hp => h1 _ (hχ0 s p hp), fun p hp => ?_, fun hA1 => ?_⟩
  · have h2 (i j : Fin 3) : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
        (fun q => A (χ q • q.2) i j) univ :=
      ((hA i j).comp_contDiff (hχ.smul contDiff_snd) hχR).contMDiff.contMDiffOn
    have h3 (i j : Fin 3) : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
        (fun q => γ (χ q) i j) univ := ((hγ i j).comp hχ).contMDiff.contMDiffOn
    exact contMDiff_iff_contDiff.1 (contMDiffOn_univ.1 (contMDiffOn_mul_apply
      (contMDiffOn_mul_apply h2 (B := fun _ => (A 0)ᵀ) fun _ _ => contMDiffOn_const) h3 i j))
  · simp only [χ, Real.smoothTransition.zero, zero_mul]
  · have h2 : χ (1, p) = 1 := by
      have h3 : (‖p‖ ^ 2 - r ^ 2) / (m ^ 2 - r ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg p) (mem_closedBall_zero_iff.1 hp) 2)) hm.le
      simp only [χ, Real.smoothTransition.one, Real.smoothTransition.zero_of_nonpos h3, sub_zero,
        mul_one]
    simp only [h2, one_smul, hγ1, Matrix.mul_assoc, mul_eq_one_comm.1 (hAr 0 h0).1,
      Matrix.mul_one]
  · obtain ⟨t, ht, h2⟩ := Metric.eventually_nhds_iff_ball.1 hA1
    filter_upwards [ball_mem_nhds 0 ht] with p hp s
    have h3 := h2 _ (mem_ball_zero_iff.2 ((hχ1 (s, p)).trans_lt (mem_ball_zero_iff.1 hp)))
    have h4 := hA1.self_of_nhds
    simp only [h3, h4, hγA h4, transpose_one, Matrix.mul_one]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Frames on balls**: two frames with the same lengths are joined by a path, which changes
nothing outside a ball, nor near its centre if the frames are equal there. -/
theorem IsPositiveFrame.exists_eq_on_ball [T2Space M]
    {e f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : IsPositiveFrame o e)
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M}
    (hφ : IsSmoothChart (𝓡 3) (𝓡 3) φ) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hR : φ.source = ball 0 R)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f φ.target)
    (hpos : ∀ x ∈ φ.target, 0 < (frameMatrix he.isFrame f x).det)
    (hef : ∀ x ∈ φ.target, HasSameLengths e f x) :
    ∃ Q : ℝ × M → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => Q p i j) ∧
        (∀ p, Q p * (Q p)ᵀ = 1 ∧ (Q p).det = 1) ∧ (∀ x, Q (0, x) = 1) ∧
          (∀ s, ∀ x ∉ φ '' closedBall 0 ((r + R) / 2), Q (s, x) = 1) ∧
            (∀ x ∈ φ '' closedBall 0 r, ∀ k, f k x = ∑ j, Q (1, x) k j • e j x) ∧
              ((∀ᶠ x in 𝓝 (φ 0), ∀ k, f k x = e k x) → ∀ᶠ x in 𝓝 (φ 0), ∀ s, Q (s, x) = 1) := by
  classical
  have h1 (x : M) (hx : x ∈ φ.target) : IsRotation (frameMatrix he.isFrame f x) := by
    have h2 : frameMatrix he.isFrame e x = 1 :=
      frameMatrix_eq_of_forall_eq_sum_smul he.isFrame fun i => by simp [Matrix.one_apply]
    have h3 := (hasSameLengths_iff he.isFrame (by simp [h2]) (hpos x hx).ne').1 (hef x hx)
    rw [h2, transpose_one, Matrix.one_mul] at h3
    refine ⟨mul_eq_one_comm.1 h3.symm, ?_⟩
    have h4 := congrArg det h3
    rw [det_mul, det_transpose, det_one, ← sq] at h4
    exact (pow_eq_one_iff_of_nonneg (hpos x hx).le two_ne_zero).1 h4.symm
  obtain ⟨C, hC, hCr, hC0, hCm, hC1, hCA⟩ := exists_isRotation_path hr (m := (r + R) / 2)
    (by linarith) (by linarith) (A := fun p => frameMatrix he.isFrame f (φ p)) (fun i j => by
      rw [← hR]
      exact contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_pi_space.1
        ((contMDiff_frame_coeff_totalSpace he.isFrame).comp_contMDiffOn (hf.contMDiffOn i)) j).comp
          hφ.contMDiffOn fun p hp => φ.map_source hp))
    fun p hp => h1 _ (φ.map_source (hR ▸ hp))
  let Q (q : ℝ × M) : Matrix (Fin 3) (Fin 3) ℝ := if q.2 ∈ φ.target then C (q.1, φ.symm q.2) else 1
  have hQ (s : ℝ) (x : M) (hx : x ∉ φ '' closedBall 0 ((r + R) / 2)) : Q (s, x) = 1 := by
    by_cases h : x ∈ φ.target
    · refine (if_pos h).trans (hCm s _ (le_of_not_ge fun h2 => hx ⟨φ.symm x, ?_, φ.right_inv h⟩))
      exact mem_closedBall_zero_iff.2 h2
    · exact if_neg h
  refine ⟨Q, fun i j q => ?_, fun q => ?_, fun x => ?_, hQ, ?_, fun hfe => ?_⟩
  · by_cases hq : q.2 ∈ φ.target
    · have h2 : φ.target ∈ 𝓝 q.2 := φ.open_target.mem_nhds hq
      refine ((hC i j).contMDiff.contMDiffAt.comp q (contMDiffAt_fst.prodMk_space
        ((hφ.contMDiffOn_symm.contMDiffAt h2).comp q contMDiffAt_snd))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds h2] with y hy
      exact congrArg (fun B : Matrix (Fin 3) (Fin 3) ℝ => B i j) (if_pos hy)
    · refine (contMDiffAt_const (c := (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).congr_of_eventuallyEq ?_
      have h2 : closedBall 0 ((r + R) / 2) ⊆ φ.source :=
        hR ▸ closedBall_subset_ball (by linarith)
      have h3 : (φ '' closedBall 0 ((r + R) / 2))ᶜ ∈ 𝓝 q.2 :=
        ((isCompact_closedBall _ _).image_of_continuousOn
          (φ.continuousOn.mono h2)).isClosed.isOpen_compl.mem_nhds
            fun ⟨p, hp, hpx⟩ => hq (hpx ▸ φ.map_source (h2 hp))
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds h3] with y hy
      exact congrArg (fun B : Matrix (Fin 3) (Fin 3) ℝ => B i j) (hQ y.1 y.2 hy)
  · change IsRotation (Q q)
    simp only [Q]
    split_ifs
    exacts [hCr _, isRotation_one]
  · by_cases hx : x ∈ φ.target
    · exact (if_pos hx).trans (hC0 _)
    · exact if_neg hx
  · rintro _ ⟨p, hp, rfl⟩ k
    have h2 : p ∈ φ.source := hR ▸ closedBall_subset_ball hrR hp
    have h3 : Q (1, φ p) = frameMatrix he.isFrame f (φ p) := by
      refine (if_pos (φ.map_source h2)).trans ?_
      rw [φ.left_inv h2, hC1 p hp]
    rw [h3, sum_frameMatrix_smul]
  · have h2 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ φ.source := hR ▸ mem_ball_self (hr.trans hrR)
    have h3 := hCA (((φ.continuousAt h2).eventually hfe).mono fun p hp =>
      frameMatrix_eq_of_forall_eq_sum_smul he.isFrame fun i => by simp [hp, Matrix.one_apply])
    have h4 := (φ.continuousAt_symm (φ.map_source h2)).eventually ((φ.left_inv h2).symm ▸ h3)
    filter_upwards [h4, φ.open_target.mem_nhds (φ.map_source h2)] with x hx hxφ s
    exact (if_pos hxφ).trans (hx s)

end SeibergWitten.HeegaardPlug
