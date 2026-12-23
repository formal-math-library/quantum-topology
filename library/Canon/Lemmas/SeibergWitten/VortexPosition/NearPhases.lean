/-
Two phases between solutions of the Seiberg-Witten equations agree nearly near a point.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxCover
import Canon.Lemmas.SeibergWitten.VortexPosition.NearPoints
import Canon.Lemmas.SeibergWitten.VortexPosition.SmallerChart

/-!
# Two phases near a point

There are coordinates near each point of the product of the line with a closed three-manifold, with
one constant for all points. Hence two phases near a point that take one solution nearly to another
are near each other, if the spinor is long at some point near by. Lengths are measured in units
that depend on the point.

## Main results

* `SeibergWitten.VortexPosition.exists_isBox_near`: coordinates near each point.
* `SeibergWitten.VortexPosition.exists_norm_sub_le_of_isPhaseAt`: two phases near a point.
-/

open EmbeddedContact Metric SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

theorem IsWithin.mono {ρ ρ' : ℝ} {p q : ℝ × Y} (h : IsWithin e ρ p q) (hρ : ρ ≤ ρ') :
    IsWithin e ρ' p q := fun f hf hf1 => (h f hf hf1).trans hρ

theorem IsWithin.trans {ρ ρ' : ℝ} {p q x : ℝ × Y} (h : IsWithin e ρ p q) (h' : IsWithin e ρ' q x) :
    IsWithin e (ρ + ρ') p x := fun f hf hf1 => by
  linarith [h f hf hf1, h' f hf hf1, _root_.abs_sub_le (f x.1 x.2) (f q.1 q.2) (f p.1 p.2)]

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- **Coordinates near each point** of `ℝ × Y`, with one constant. -/
theorem exists_isBox_near (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ × Y, ∃ (Φ : ℂ × ℂ → ℝ × Y) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
      (x : ℂ × ℂ), IsBox (leftMul he fun _ => Pi.single 0 1) (ball x C⁻¹) Φ J ∧ Φ x = p ∧
        (∀ y ∈ ball x C⁻¹, (∀ i, ‖boxForms he Φ y i‖ ≤ C) ∧ IsWithin e (C * ‖y - x‖) p (Φ y)) ∧
          ∀ ρ ≤ C⁻¹, ∀ q, IsWithin e ρ p q → ∃ y, ‖y - x‖ ≤ C * ρ ∧ Φ y = q := by
  borelize Y
  have h0 (y : Y) : (Pi.single 0 1 : Fin 3 → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  have hd := direction_frame_eq he 0
  obtain ⟨m, Φ, J, _, _, hbox, hcov⟩ := exists_boxes (he := he) (u := e 0)
    (v := fun _ => Pi.single 0 1) (hd ▸ contMDiff_const) (fun y => hd ▸ h0 y) contMDiff_const h0
  have hΦ j := (hbox j).1
  have h2 : closedBall (0 : ℂ × ℂ) (3 / 2) ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  choose A hA0 hA using fun j => LargeField.exists_norm_boxComponent_le (he := he)
    (isCompact_closedBall (0 : ℂ × ℂ) (3 / 2)) h2 isOpen_ball (hΦ j).contMDiffOn
  choose B hB using fun j => (isCompact_closedBall (0 : ℂ × ℂ) (3 / 2)).exists_bound_of_continuousOn
    (f := LargeField.boxQuaternion he (Φ j))
      ((LargeField.continuousOn_boxQuaternion isOpen_ball (hΦ j).contMDiffOn).mono h2)
  choose L c hL hc hLc using fun j => exists_norm_sub_le_of_isWithin he isOpen_ball
    (hΦ j).contMDiffOn (hΦ j).injOn (hΦ j).injective_boxDeriv (isCompact_closedBall (0 : ℂ × ℂ) 1)
      (closedBall_subset_ball one_lt_two)
  obtain ⟨C, hC2, hC⟩ : ∃ C : ℝ, 2 ≤ C ∧ ∀ j, A j ≤ C ∧ B j ≤ C ∧ L j ≤ C ∧ (c j)⁻¹ ≤ C := by
    obtain ⟨D₁, h1⟩ := Finite.exists_le A
    obtain ⟨D₂, h2⟩ := Finite.exists_le B
    obtain ⟨D₃, h3⟩ := Finite.exists_le L
    obtain ⟨D₄, h4⟩ := Finite.exists_le fun j => (c j)⁻¹
    exact ⟨max 2 (max (max D₁ D₂) (max D₃ D₄)), le_max_left _ _, fun j =>
      ⟨(h1 j).trans (by simp), (h2 j).trans (by simp), (h3 j).trans (by simp),
        (h4 j).trans (by simp)⟩⟩
  have hC0 : 0 < C := two_pos.trans_le hC2
  refine ⟨C, hC0, fun p => ?_⟩
  obtain ⟨j, x, hx, hxp⟩ := hcov p.2
  set a := p.1 - (Φ j x).1
  have hp : raise a (Φ j x) = p := Prod.ext (by simp [raise, a]) hxp
  have h3 : ball x C⁻¹ ⊆ ball 0 (3 / 2) := by
    have h4 : C⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ two_pos hC2
    exact ball_subset_ball' (by linarith [mem_ball.1 hx])
  have h4 : ball x C⁻¹ ⊆ ball 0 2 := h3.trans (ball_subset_closedBall.trans h2)
  refine ⟨raise a ∘ Φ j, J j, x, ((hΦ j).raise a).mono h4, hp, fun y hy => ⟨fun i => ?_, ?_⟩,
    fun ρ hρ q hq => ?_⟩
  · rw [boxForms_raise]
    have h5 i := (hA j y (ball_subset_closedBall (h3 hy)) i).trans (hC j).1
    exact Fin.cases (h5 none) (fun k => h5 (some k)) i
  · rw [← hp]
    refine isWithin_of_chart (he := he) (Φ := raise a ∘ Φ j) (V := ball 0 2) isOpen_ball
      ((hΦ j).raise a).contMDiffOn (convex_ball x C⁻¹) h4 (fun y hy w => ?_)
      (mem_ball_self (by positivity)) hy
    rw [show LargeField.boxQuaternion he (raise a ∘ Φ j) = LargeField.boxQuaternion he (Φ j) from
      boxQuaternion_raise a]
    exact (LargeField.boxQuaternion he (Φ j) y).le_of_opNorm_le ((hB j y
      (ball_subset_closedBall (h3 hy))).trans (hC j).2.1) w
  · have h5 : C⁻¹ ≤ c j := (inv_anti₀ (inv_pos.2 (hc j)) (hC j).2.2.2).trans_eq (inv_inv _)
    obtain ⟨y, -, h6, h7⟩ := hLc j a x (ball_subset_closedBall hx) ρ (hρ.trans h5) q (hp ▸ hq)
    exact ⟨y, h6.trans (mul_le_mul_of_nonneg_right (hC j).2.2.1 hq.nonneg), h7⟩

/-- **Two phases near a point** are near each other there, if the spinor is long near by. -/
theorem exists_norm_sub_le_of_isPhaseAt
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ X C : ℝ, 0 ≤ X ∧ 0 < C ∧ ∀ {s δ : ℝ} {φ φ' : ℝ → Y → ℍ[ℝ]} {z z' : ℝ → MonopoleFloer.Field Y}
      {g g' : ℝ × Y → ℂ} {p : ℝ × Y}, C ≤ s → 0 ≤ δ → (∀ q, IsWithin e (X / s) p q →
        IsPhaseAt he u φ φ' (δ * s) 1 z z' g q ∧ IsPhaseAt he u φ φ' (δ * s) 1 z z' g' q) →
      (∃ q, IsWithin e (K / s) p q ∧ s ≤ K * ‖φ q.1 q.2‖) → ‖g p - g' p‖ ≤ C * δ := by
  obtain ⟨C, hC, h⟩ := exists_isBox_near he
  refine ⟨C * (C * K + 1), 2 * K + 8 * (C * (C * K + 1)) + C * K, by positivity, by positivity,
    fun {s δ φ φ' z z' g g' p} hs hδ hg => ?_⟩
  rintro ⟨q, hq, hqs⟩
  have hX : 0 < C * (C * K + 1) := by positivity
  have hCK : 0 ≤ C * K := by positivity
  have hs0 : 0 < s := by linarith
  have hK0 : 0 < K := hK.lt_of_ne fun h => by
    rw [← h, zero_mul] at hqs
    linarith
  obtain ⟨Φ, J, x, hΦ, rfl, h1, h2⟩ := h p
  obtain ⟨y, hy, rfl⟩ := h2 (K / s) (by
    rw [div_le_iff₀ hs0, inv_mul_eq_div, le_div_iff₀ hC]
    linarith) q hq
  have hR : (C * K + 1) / s ≤ C⁻¹ := by
    rw [div_le_iff₀ hs0, inv_mul_eq_div, le_div_iff₀ hC]
    linarith
  have hR' := ball_subset_ball (x := x) hR
  have hy' : y ∈ ball x ((C * K + 1) / s) := by
    rw [mem_ball, dist_eq_norm]
    refine hy.trans_lt ?_
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (lt_add_one _) hs0
  refine (norm_sub_le_of_isPhaseAt isOpen_ball hΦ hn (a := s / K) hR'
    (fun y hy => (h1 y (hR' hy)).1) (fun y hy => hg _ ((h1 y (hR' hy)).2.mono ?_)) hy'
    (div_pos hs0 hK0) ?_).trans ?_
  · rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    rw [← dist_eq_norm]
    exact (mem_ball.1 hy).le
  · rwa [div_le_iff₀ hK0, mul_comm]
  · have h3 : 2 * (δ * s) / (s / K) + 8 * C * (δ * s * 1) * ((C * K + 1) / s) =
        (2 * K + 8 * (C * (C * K + 1))) * δ := by
      field_simp
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by linarith) hδ

end SeibergWitten.VortexPosition
