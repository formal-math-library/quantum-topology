/-
Corrections of a nearly parallel function on a small ball.
-/
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.ChartBall
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.MissedBall
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Rotation

/-!
# Corrections on a small ball

Let `σ` be a function with values in the quaternions that is bounded and nearly parallel at the
scale `1 / r`.  A small function with support in a ball of that size, nearly parallel at the same
scale, moves `σ` away from zero on the ball of half the size, by an amount that does not depend on
`r`.

## Main result

* `SeibergWitten.FlowAsymptotics.exists_correction`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

omit [T2Space Y] in
/-- The derivatives of a smooth function on a closed manifold are bounded. -/
theorem exists_norm_frameDeriv_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f : Y → V}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) : ∃ C, 0 ≤ C ∧ ∀ k y, ‖frameDeriv e k f y‖ ≤ C := by
  have h (k : Fin 3) := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hf).continuous.continuousOn
  choose C hC using h
  exact ⟨∑ k, |C k|, by positivity, fun k y => (hC k y (mem_univ y)).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)))⟩

/-- **A correction on a small ball.** -/
theorem exists_correction (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {n : Y → ℍ[ℝ]} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n) (hn1 : ∀ y, n y * n y = -1) (x₀ : Y)
    {p : EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hs : 0 < s)
    (hs3 : Metric.closedBall p (3 * s) ⊆ (extChartAt (𝓡 3) x₀).target) {M δ : ℝ} (hM : 0 ≤ M)
    (hδ : 0 < δ) :
    ∃ M' η : ℝ, 0 < η ∧ ∀ r ≥ 1, ∀ a : Fin 3 → Y → ℝ, (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (a k)) →
      (∀ k y, |frameCurl he a k y| ≤ r ^ 2) → ∀ q ∈ Metric.closedBall p (s / 2),
        ∀ σ : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ → (∀ y, ‖σ y‖ ≤ M) →
          (∀ k y, ‖twistedDeriv e n a k σ y‖ ≤ M * r) →
            ∃ τ : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ τ ∧
              tsupport τ ⊆ chartPatch (𝓡 3) x₀ q (2 * (s / (4 * r))) ∧ (∀ y, ‖τ y‖ ≤ δ) ∧
                (∀ k y, ‖twistedDeriv e n a k τ y‖ ≤ M' * r) ∧
                  ∀ x ∈ Metric.closedBall q (s / (4 * r)),
                    η ≤ ‖σ ((extChartAt (𝓡 3) x₀).symm x) - τ ((extChartAt (𝓡 3) x₀).symm x)‖ := by
  have hs1 : Metric.closedBall p s ⊆ (extChartAt (𝓡 3) x₀).target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hs3
  obtain ⟨C₁, hC₁, hprim⟩ := exists_chartPatch_primitive_le he x₀ hs hs3
  obtain ⟨C₂, hC₂, hlip⟩ := exists_norm_comp_symm_sub_le (V := ℍ[ℝ]) he x₀ hs1
  obtain ⟨C₃, hC₃, hcut⟩ := exists_chartCutoff he x₀ hs1
  obtain ⟨C₄, hC₄, hdn⟩ := exists_norm_frameDeriv_le he hn
  set B := M + M * (C₁ * s / 2 + C₄)
  have hB : 0 ≤ B := by positivity
  obtain ⟨η, hη, hmiss⟩ := exists_forall_le_norm_sub (L := C₂ * B * s / 4) (by positivity) hδ
  refine ⟨δ * (4 * C₃ / s + (C₁ * s / 2 + C₄)), η, hη, fun r hr a ha hcurl q hq σ hσ hσM hσd => ?_⟩
  have hr0 : 0 < r := by linarith
  set t := s / (4 * r)
  have ht : 0 < t := by positivity
  have htr : t * r = s / 4 := by
    simp only [t]
    field_simp
  have ht2 : 2 * t ≤ s / 2 := by nlinarith
  have hqp : Metric.ball q (2 * t) ⊆ Metric.closedBall p s := fun x hx => by
    have h1 := Metric.mem_ball.1 hx
    have h2 := Metric.mem_closedBall.1 hq
    exact Metric.mem_closedBall.2 ((dist_triangle x q p).trans (by linarith))
  obtain ⟨θ, hθ, hθa⟩ := hprim a ha (r ^ 2) hcurl q hq (2 * t) (by linarith)
  have hθa' {y} (hy : y ∈ chartPatch (𝓡 3) x₀ q (2 * t)) (k : Fin 3) :
      |a k y - frameDeriv e k θ y| + ‖frameDeriv e k n y‖ ≤ (C₁ * s / 2 + C₄) * r := by
    have h1 : C₁ * (2 * t) * r ^ 2 = C₁ * s / 2 * r := by
      linear_combination 2 * C₁ * r * htr
    rw [add_mul]
    exact add_le_add ((hθa y hy k).trans_eq h1)
      ((hdn k y).trans (le_mul_of_one_le_right hC₄ hr))
  obtain ⟨φ, hφ, hφI, hφ1, hφs, hφd⟩ := hcut q t ht hqp
  set S := (extChartAt (𝓡 3) x₀).symm
  set g : Y → ℍ[ℝ] := fun y => σ y * rotation (n y) (-θ y)
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hσ (contMDiff_rotation hn hθ.neg)
  have hgd {y} (hy : y ∈ chartPatch (𝓡 3) x₀ q (2 * t)) (k : Fin 3) :
      ‖frameDeriv e k g y‖ ≤ B * r := by
    refine (norm_frameDeriv_mul_rotation_neg_le hn hn1 hθ hσ a k).trans ?_
    have := mul_le_mul (hσM y) (hθa' hy k) (by positivity) hM
    calc _ ≤ M * r + M * ((C₁ * s / 2 + C₄) * r) := add_le_add (hσd k y) this
      _ = B * r := by ring
  have hball {x : EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hx : ‖x‖ < c) :
      q + t • x ∈ Metric.ball q (c * t) := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_comm]
    exact mul_lt_mul_of_pos_right hx ht
  obtain ⟨v, hv, hv'⟩ := hmiss (fun x => g (S (q + t • x))) fun x hx x' hx' => by
    refine (hlip g hg q (2 * t) (B * r) hqp (fun y hy k => hgd hy k) _
      (hball (mem_ball_zero_iff.1 hx)) _ (hball (mem_ball_zero_iff.1 hx'))).trans_eq ?_
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le]
    linear_combination C₂ * B * ‖x - x'‖ * htr
  refine ⟨fun y => φ y • (v * rotation (n y) (θ y)), hφ.smul
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ] v).contDiff.comp_contMDiff (contMDiff_rotation hn hθ)),
    (tsupport_smul_subset_left _ _).trans hφs, fun y => ?_, fun k y => ?_, fun x hx => ?_⟩
  · rw [norm_smul, norm_mul, norm_rotation (hn1 y), mul_one, Real.norm_of_nonneg (hφI y).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hφI y).2).trans hv
  · refine (norm_twistedDeriv_smul_mul_rotation_le hn hn1 hθ hφ v a k).trans ?_
    rw [mul_assoc]
    refine mul_le_mul hv ?_ (by positivity) hδ.le
    rw [add_mul]
    refine add_le_add ((hφd k y).trans_eq ?_) ?_
    · simp only [t]
      field_simp
    · by_cases hy : y ∈ tsupport φ
      · rw [abs_of_nonneg (hφI y).1]
        exact (mul_le_of_le_one_left (by positivity) (hφI y).2).trans (hθa' (hφs hy) k)
      · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero, zero_mul]
        positivity
  · have h1 := hv' (t⁻¹ • (x - q)) (by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ht.le,
        inv_mul_le_iff₀ ht, mul_one]
      exact mem_closedBall_iff_norm.1 hx)
    rw [smul_inv_smul₀ ht.ne', add_sub_cancel] at h1
    refine h1.trans_eq ?_
    have h2 := rotation_mul_rotation_neg (hn1 (S x)) (-θ (S x))
    rw [neg_neg] at h2
    simp only [hφ1 x hx, one_smul]
    rw [← mul_one ‖g (S x) - v‖, ← norm_rotation (hn1 (S x)) (θ (S x)), ← norm_mul, sub_mul,
      mul_assoc, h2, mul_one]

end SeibergWitten.FlowAsymptotics
