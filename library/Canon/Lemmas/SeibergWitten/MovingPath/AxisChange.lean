/-
Discs across a surface in two systems of coordinates along it.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.PhaseOfLength
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChartLimit

/-!
# Discs across a surface in other coordinates

Let two systems of coordinates along a surface have bounded derivatives. A small disc across the
surface in the first coordinates is nearly a complex line in the second ones, with uniform
constants.

## Main result

* `SeibergWitten.MovingPath.exists_disc_of_isAxisChart`: small discs in other coordinates.
-/

open Complex EmbeddedContact Filter Function Manifold Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **Changes of coordinates** along a surface are nearly complex linear, with uniform constants. -/
theorem exists_change_of_isAxisChart
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (K : ℝ) : ∃ ε M : ℝ, 0 < ε ∧
      1 ≤ M ∧ ∀ v Z Ψ J Ψ' J' ζ, IsAxisChart he v K Z Ψ J → IsAxisChart he v K Z Ψ' J' →
        ‖ζ‖ ≤ 1 / 2 → Ψ' 0 = Ψ (ζ, 0) → ∃ (f : ℂ × ℂ → ℂ × ℂ) (L : ℂ × ℂ →L[ℝ] ℂ × ℂ),
          (∀ x, L (I • x) = I • L x) ∧
          (∀ x, ‖x‖ ≤ M * ‖L x‖ ∧ ‖L x‖ ≤ M * ‖x‖) ∧ ∀ x, ‖x‖ ≤ ε →
            ContinuousAt f x ∧ ‖f x‖ ≤ 1 ∧ Ψ (f x) = Ψ' x ∧ ‖f x - (ζ, 0) - L x‖ ≤ M * ‖x‖ ^ 2 := by
  obtain ⟨c, hc, h0⟩ := exists_mem_closedBall_of_isWithin he K
  obtain ⟨A, hA⟩ : ∃ A, A = (|K| + 1) / c := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  refine ⟨min 1 (1 / (2 * A)), 1 + |K| ^ 2 + |K| * (|K| * A * |K| ^ 2 + |K|), by positivity,
    by rw [add_assoc, le_add_iff_nonneg_right]; positivity,
    fun v Z Ψ J Ψ' J' ζ h h' hζ h00 => ?_⟩
  have hb0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  have hζb : ((ζ, 0) : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := by simpa using hζ.trans_lt (by norm_num)
  have hK : 0 ≤ K := h.nonneg hb0
  rw [abs_of_nonneg hK] at hA ⊢
  have hAc : c * A = K + 1 := by rw [hA]; field_simp
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (1 / (2 * A)) := ⟨_, rfl⟩
  have hε1 : ε ≤ 1 := hε ▸ min_le_left _ _
  have hεA : A * ε ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (hε ▸ min_le_right _ _) hA0.le).trans_eq ?_
    field_simp
  rw [← hε]
  let f (x : ℂ × ℂ) : ℂ × ℂ := invFunOn Ψ (ball 0 2) (Ψ' x)
  have hf0 : f 0 = (ζ, 0) := by
    have h1 : f 0 = invFunOn Ψ (ball 0 2) (Ψ (ζ, 0)) := congrArg (invFunOn Ψ (ball 0 2)) h00
    rw [h1, h.injOn.leftInvOn_invFunOn hζb]
  have hb {x : ℂ × ℂ} (hx : ‖x‖ ≤ ε) : x ∈ ball (0 : ℂ × ℂ) 2 :=
    mem_ball_zero_iff.2 (by linarith)
  have hs {x : ℂ × ℂ} (hx : ‖x‖ ≤ ε) : A * ‖x‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hx hA0.le).trans hεA
  have hcb {x : ℂ × ℂ} (hx : ‖x‖ ≤ ε) : closedBall ((ζ, 0) : ℂ × ℂ) (A * ‖x‖) ⊆ closedBall 0 1 :=
    closedBall_subset_closedBall' (by
      have h1 : ‖((ζ, 0) : ℂ × ℂ)‖ = ‖ζ‖ := by simp
      rw [dist_zero_right, h1]
      linarith [hs hx])
  have h12 : closedBall (0 : ℂ × ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  have h1 {x : ℂ × ℂ} (hx : ‖x‖ ≤ ε) : Ψ' x ∈ Ψ '' closedBall (ζ, 0) (A * ‖x‖) := by
    obtain rfl | hx0 := eq_or_ne x 0
    · exact ⟨(ζ, 0), by simp, h00.symm⟩
    refine h0 v _ Ψ J isOpen_ball h.toIsFieldChart (ζ, 0) (A * ‖x‖) (K * ‖x - 0‖)
      (by linarith [hs hx]) ((hcb hx).trans h12) ?_ _ (h00 ▸ isWithin_of_chart isOpen_ball
        h'.contMDiffOn (convex_ball _ _) subset_rfl
          (fun y hy => h'.norm_boxQuaternion_apply_le hy) hb0 (hb hx))
    rw [sub_zero, ← mul_assoc, hAc]
    linarith [norm_pos_iff.2 hx0]
  have h2 {x : ℂ × ℂ} (hx : ‖x‖ ≤ ε) : f x ∈ closedBall (ζ, 0) (A * ‖x‖) ∧ Ψ (f x) = Ψ' x := by
    obtain ⟨y, hy, hyx⟩ := h1 hx
    have h3 : f x = y := by
      simp only [f]
      rw [← hyx, h.injOn.leftInvOn_invFunOn (h12 (hcb hx hy))]
    rw [h3]
    exact ⟨hy, hyx⟩
  have h3 {x : ℂ × ℂ} (hx : ‖x‖ ≤ ε) : ContDiffAt ℝ ∞ f x ∧
      boxQuaternion he Ψ' x = boxQuaternion he Ψ (f x) ∘L fderiv ℝ f x := by
    have h4 : Ψ' x ∈ Ψ '' ball 0 2 := ⟨f x, h12 (hcb hx (h2 hx).1), (h2 hx).2⟩
    have h5 := h'.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (hb hx))
    have h6 : ContDiffAt ℝ ∞ f x :=
      ((h.isBox.contMDiffAt_invFunOn isOpen_ball h4).comp x h5).contDiffAt
    refine ⟨h6, boxQuaternion_eq_comp ?_ (h.contMDiffOn.contMDiffAt
      (isOpen_ball.mem_nhds (h12 (hcb hx (h2 hx).1)))) (h6.differentiableAt (by simp))⟩
    filter_upwards [h5.continuousAt ((h.isBox.isOpen_image isOpen_ball isOpen_ball
      subset_rfl).mem_nhds h4)] with y hy
    exact (invFunOn_eq hy).symm
  have h00' : ‖(0 : ℂ × ℂ)‖ ≤ ε := by rw [norm_zero, hε]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = fderiv ℝ f 0 := ⟨_, rfl⟩
  have hL0 (y : ℂ × ℂ) : boxQuaternion he Ψ' 0 y = boxQuaternion he Ψ (ζ, 0) (L y) := by
    rw [(h3 h00').2, hf0, ← hL]
    rfl
  have hfd {x : ℂ × ℂ} (hx : ‖x‖ ≤ ε) (y : ℂ × ℂ) : ‖fderiv ℝ f x y‖ ≤ K ^ 2 * ‖y‖ := by
    refine (h.norm_le _ (h12 (hcb hx (h2 hx).1)) _).trans ?_
    have h4 := h'.norm_boxQuaternion_apply_le (hb hx) y
    rw [(h3 hx).2] at h4
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 hK
  have h5 {x : ℂ × ℂ} (hx : ‖x‖ ≤ ε) (y : ℂ × ℂ) :
      ‖fderiv ℝ f x y - L y‖ ≤ K * (K * A * K ^ 2 + K) * ‖x‖ * ‖y‖ := by
    have h6 := h12 (hcb hx (h2 hx).1)
    have h7 := (h2 hx).1
    rw [mem_closedBall_iff_norm] at h7
    have h8 : boxQuaternion he Ψ (ζ, 0) (fderiv ℝ f x y - L y) =
        (boxQuaternion he Ψ (ζ, 0) - boxQuaternion he Ψ (f x)) (fderiv ℝ f x y) +
          (boxQuaternion he Ψ' x - boxQuaternion he Ψ' 0) y := by
      rw [map_sub, sub_apply, sub_apply, hL0, (h3 hx).2, ContinuousLinearMap.comp_apply]
      abel
    have h9 := (h.norm_boxQuaternion_sub_le isOpen_ball (convex_ball 0 2) h6 hζb)
    have h10 := (h'.norm_boxQuaternion_sub_le isOpen_ball (convex_ball 0 2) hb0 (hb hx))
    rw [norm_sub_rev] at h7
    rw [sub_zero] at h10
    refine (h.norm_le _ hζb _).trans ?_
    rw [h8, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hK
    calc _ ≤ K * (A * ‖x‖) * (K ^ 2 * ‖y‖) + K * ‖x‖ * ‖y‖ := by
          refine add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
            (ContinuousLinearMap.le_of_opNorm_le _ h10 y)
          exact mul_le_mul (h9.trans (by gcongr)) (hfd hx y) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hM : 0 ≤ K ^ 2 ∧ 0 ≤ K * (K * A * K ^ 2 + K) := ⟨by positivity, by positivity⟩
  refine ⟨f, L, fun x => ?_, fun x => ⟨?_, ?_⟩,
    fun x hx => ⟨(h3 hx).1.continuousAt, ?_, (h2 hx).2, ?_⟩⟩
  · have h6 := h'.boxQuaternion_apply 0 hb0 x
    rw [show J' 0 x = I • x from h'.apply_eq 0 (by simp) x, hL0, hL0, h00,
      ← h.boxQuaternion_apply _ hζb, h.apply_eq ζ (by linarith)] at h6
    have h7 := h.norm_le _ hζb (L (I • x) - I • L x)
    rw [map_sub, h6, sub_self, norm_zero, mul_zero] at h7
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h7)
  · refine (h'.norm_le 0 hb0 x).trans ?_
    rw [hL0]
    refine (mul_le_mul_of_nonneg_left (h.norm_boxQuaternion_apply_le hζb _) hK).trans ?_
    rw [← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (by linarith [hM]) (norm_nonneg _)
  · rw [hL]
    exact (hfd h00' x).trans (mul_le_mul_of_nonneg_right (by linarith [hM]) (norm_nonneg _))
  · exact mem_closedBall_zero_iff.1 (hcb hx (h2 hx).1)
  · have h6 {y : ℂ × ℂ} (hy : y ∈ closedBall (0 : ℂ × ℂ) ‖x‖) : ‖y‖ ≤ ε :=
      (mem_closedBall_zero_iff.1 hy).trans hx
    have h7 := (convex_closedBall (0 : ℂ × ℂ) ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := f) (f' := fderiv ℝ f) (φ := L) (C := K * (K * A * K ^ 2 + K) * ‖x‖)
      (fun y hy => ((h3 (h6 hy)).1.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => by
        refine (h5 (h6 hy) w).trans ?_
        have := mem_closedBall_zero_iff.1 hy
        gcongr) (mem_closedBall_self (norm_nonneg x)) (mem_closedBall_zero_iff.2 le_rfl)
    rw [hf0, sub_zero, mul_assoc, ← sq] at h7
    exact h7.trans (mul_le_mul_of_nonneg_right (by linarith [hM]) (by positivity))

/-- **Small discs** across a surface are nearly complex lines in other coordinates along it. -/
theorem exists_disc_of_isAxisChart
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (K : ℝ) : ∃ ε M : ℝ, 0 < ε ∧
      ε ≤ 1 ∧ 0 < M ∧ ∀ v Z Ψ J Ψ' J' ζ, IsAxisChart he v K Z Ψ J → IsAxisChart he v K Z Ψ' J' →
        ‖ζ‖ ≤ 1 / 2 → Ψ' 0 = Ψ (ζ, 0) → ∃ (g : ℂ → ℂ × ℂ) (c : ℂ), ContinuousOn g (closedBall 0 ε) ∧
          1 ≤ M * ‖c‖ ∧ ‖c‖ * ε ≤ 1 ∧ ∀ x ∈ closedBall 0 ε, g x ∈ closedBall 0 1 ∧
            Ψ (g x) = Ψ' (0, x) ∧ 2 * ‖(g x).2 - c * x‖ ≤ ‖c‖ * ‖x‖ := by
  obtain ⟨ε, M, hε, hM, h0⟩ := exists_change_of_isAxisChart he K
  have hM0 : 0 < M := one_pos.trans_le hM
  refine ⟨min 1 (min ε (1 / (2 * M ^ 2))), M, by positivity, min_le_left _ _, hM0,
    fun v Z Ψ J Ψ' J' ζ h h' hζ h00 => ?_⟩
  obtain ⟨f, L, hI, hL, hf⟩ := h0 v Z Ψ J Ψ' J' ζ h h' hζ h00
  have hs (a : ℂ) (x : ℂ × ℂ) : L (a • x) = a • L x := by
    rw [← re_add_im a, add_smul, add_smul, map_add, mul_smul, mul_smul]
    simp only [Complex.coe_smul, map_smul, hI]
  have hs1 (x : ℂ) : L (x, 0) = x • L (1, 0) := by rw [← hs]; simp
  have hs2 (x : ℂ) : L (0, x) = x • L (0, 1) := by rw [← hs]; simp
  have hε' : min 1 (min ε (1 / (2 * M ^ 2))) ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hεM : 2 * M ^ 2 * min 1 (min ε (1 / (2 * M ^ 2))) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
      (by positivity)).trans_eq ?_
    field_simp
  obtain ⟨ε', hε0, hε'1⟩ : ∃ ε', ε' = min 1 (min ε (1 / (2 * M ^ 2))) ∧ ε' ≤ 1 :=
    ⟨_, rfl, min_le_left _ _⟩
  rw [← hε0] at hε' hεM ⊢
  have hε'0 : 0 < ε' := by rw [hε0]; positivity
  -- the axis
  have h1 : (L (1, 0)).2 = 0 := by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η hη => ?_)
    obtain ⟨s, hs0, hsη, hs1'⟩ : ∃ s : ℝ, 0 < s ∧ M * s ≤ η ∧ s ≤ ε' :=
      ⟨min (η / M) ε', by positivity, by
        rw [← le_div_iff₀' hM0]; exact min_le_left _ _, min_le_right _ _⟩
    have h3 : ‖((s : ℂ), (0 : ℂ))‖ = s := by simp [abs_of_pos hs0, hs0.le]
    obtain ⟨-, h4, h5, h6⟩ := hf (s, 0) (by rw [h3]; linarith)
    have h7 : (f (s, 0)).2 = 0 := by
      rw [← h.mem_iff _ (mem_ball_zero_iff.2 (by linarith)), h5,
        h'.mem_iff _ (mem_ball_zero_iff.2 (by rw [h3]; linarith))]
    have h8 := (norm_snd_le _).trans h6
    rw [h3, hs1, Prod.snd_sub, Prod.snd_sub, h7, sub_zero, zero_sub, norm_neg, Prod.smul_snd,
      norm_smul, norm_real, Real.norm_of_nonneg hs0.le, sq, ← mul_assoc, mul_comm s] at h8
    linarith [le_of_mul_le_mul_right h8 hs0]
  have h2 : 1 ≤ M * ‖(L (0, 1)).2‖ := by
    have h3 : (L (1, 0)).1 ≠ 0 := fun h3 => by
      have h4 := (hL (1, 0)).1
      rw [show L (1, 0) = 0 from Prod.ext h3 h1, norm_zero, mul_zero] at h4
      norm_num at h4
    have h4 := (hL (-(L (0, 1)).1 / (L (1, 0)).1, 1)).1
    have h5 : L (-(L (0, 1)).1 / (L (1, 0)).1, 1) = (0, (L (0, 1)).2) := by
      have h6 : L (-(L (0, 1)).1 / (L (1, 0)).1, 1) =
          L (-(L (0, 1)).1 / (L (1, 0)).1, 0) + L (0, 1) := by
        rw [← map_add]
        simp
      rw [h6, hs1]
      ext <;> simp [h1, h3]
    rw [h5] at h4
    refine le_trans ?_ (h4.trans_eq (by simp))
    exact (le_of_eq (by simp)).trans (norm_snd_le _)
  have h3 : ‖(L (0, 1)).2‖ ≤ M := by
    refine (norm_snd_le _).trans ((hL _).2.trans_eq ?_)
    simp
  refine ⟨fun x => f (0, x), (L (0, 1)).2, fun x hx => ?_, h2, ?_, fun x hx => ?_⟩
  · have h4 : ‖((0 : ℂ), x)‖ ≤ ε := by
      simpa using (mem_closedBall_zero_iff.1 hx).trans hε'
    exact ((hf _ h4).1.comp (f := fun x : ℂ => ((0 : ℂ), x)) (by fun_prop)).continuousWithinAt
  · have h4 := mul_le_mul_of_nonneg_right h3 hε'0.le
    nlinarith
  · have h5 : ‖((0 : ℂ), x)‖ = ‖x‖ := by simp
    rw [mem_closedBall_zero_iff] at hx
    obtain ⟨-, h6, h7, h8⟩ := hf (0, x) (by rw [h5]; linarith)
    refine ⟨mem_closedBall_zero_iff.2 h6, h7, ?_⟩
    have h9 := (norm_snd_le _).trans h8
    rw [hs2, h5, Prod.snd_sub, Prod.snd_sub, sub_zero, Prod.smul_snd, smul_eq_mul, mul_comm x] at h9
    have h10 : 2 * (M * ‖x‖) ≤ ‖(L (0, 1)).2‖ := by
      refine le_of_mul_le_mul_left ?_ hM0
      nlinarith
    nlinarith [norm_nonneg x]

end SeibergWitten.MovingPath
