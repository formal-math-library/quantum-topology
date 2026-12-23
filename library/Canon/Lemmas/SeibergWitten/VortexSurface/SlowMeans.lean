/-
Means of slow variations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowStability

/-!
# Means of slow variations

If a field changes slowly along planes then the mean of the slow value of a slow variation without
the field is bounded by the mean of its linearised equations. The derivatives where the spinor is
large are bounded by the Sobolev norm with a weight.

## Main results

* `SeibergWitten.VortexSurface.sum_pathMean_smul_le`
* `SeibergWitten.VortexSurface.pathMean_slowValue_le`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Slow variations: the derivatives where the spinor is large. -/
theorem sum_pathMean_smul_le {K ρ : ℝ} {Ω : Set (ℝ × Y)} {A φ : ℝ → Y → ℍ[ℝ]}
    {w : ℝ → Y → ℝ} {V : ℝ → Y → SpinorPair} (hK : 0 ≤ K)
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => w p.1 p.2)
    (h : IsMassiveWeight he u Ω K ρ A φ w) (hV : IsTestField Ω V) :
    ∑ i, pathMean e (fun t y => w t y • pathDeriv e V t y (unit i)) ≤
      pathMeanOne e (fun t y => w t y • V t y) + 4 * K * pathMean e V := by
  have h1 : IsTestField Ω fun t y => w t y • V t y :=
    hV.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip hw
  have h2 (i : Fin 4) : pathMean e (fun t y => w t y • pathDeriv e V t y (unit i)) ≤
      pathMean e (fun t y => pathDeriv e (fun t y => w t y • V t y) t y (unit i)) +
        K * pathMean e V := by
    refine ((h1.pathDeriv he (unit i)).pathMean_le_add he hV zero_le_one hK
      fun t y => ?_).trans_eq (by rw [one_mul])
    have h3 := pathDeriv_bilin (e := e) (.lsmul ℝ ℝ) (hw.mdifferentiable (by simp) (t, y))
      (hV.1.mdifferentiable (by simp) (t, y)) (unit i)
    simp only [ContinuousLinearMap.lsmul_apply] at h3
    rw [← sub_eq_of_eq_add' h3, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rcases eq_or_ne (V t y) 0 with hy | hy
    · simp [hy]
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right
        (h.abs_le t y i (hV.2.2 (subset_tsupport _ hy))).2 (norm_nonneg _)
  refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, pathMeanOne]
  push_cast
  linarith [pathMean_nonneg (e := e) fun t y => w t y • V t y]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {v : ℝ → Y → Fin 3 → ℝ}
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hu0 hv1

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Slow variations at a point: the slow value without the field. -/
theorem norm_slowValue_le_add {K ρ : ℝ} {Ω : Set (ℝ × Y)} {m : ℝ → Y → Fin 3 → ℝ}
    {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} (hK : 0 ≤ K)
    (h : IsSlowAlong he u v m Ω K ρ A φ)
    (hs : ∀ t y, slowPart (v t y) (m t y) (direction he u y) (V t y) = V t y) {t : ℝ} {y : Y}
    (hy : (t, y) ∈ Ω) :
    ‖slowValue (v t y) (m t y) (direction he u y)
      (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)‖ ≤
        ‖slowValue (v t y) (m t y) (direction he u y) (pathHessian he u 1 A φ V t y)‖ +
          2 * K * ‖V t y‖ := by
  have hn := dotProduct_direction_self he u (hu0 y)
  have hm := h.dotProduct_plane t y hy
  have h1 := pathHessian_eq_add (he := he) (u := u) (V := V) (s := 1) (t := t) (y := y)
    (fun _ _ => 0) (fun _ _ => 0) A φ
  simp only [sub_zero] at h1
  rw [eq_sub_of_add_eq h1.symm, (isLinearMap_slowValue _ _ _).map_sub,
    slowValue_fieldTerm hn ⟨?_, ?_⟩]
  · refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_fieldTerm_le (.inl rfl) hn _ _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))))
    linarith [(h.norm_betaPart_le t y 0 hy).1, h.norm_betaPart_form_le hK (hv1 t y) hy]
  · rw [← hs t y]
    exact imQ_mul_alphaPart hm (hv1 t y)
  · rw [← hs t y]
    exact imQ_mul_alphaPart (hv1 t y) hn

include hu in
/-- Slow variations: the slow value without the field. -/
theorem pathMean_slowValue_le {K ρ : ℝ} {Ω : Set (ℝ × Y)} {m : ℝ → Y → Fin 3 → ℝ}
    {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} (hK : 0 ≤ K)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (h : IsSlowAlong he u v m Ω K ρ A φ) (hV : IsTestField Ω V)
    (hs : ∀ t y, slowPart (v t y) (m t y) (direction he u y) (V t y) = V t y) :
    pathMean e (fun t y => slowValue (v t y) (m t y) (direction he u y)
      (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)) ≤
        pathMean e (pathHessian he u 1 A φ V) + 2 * K * pathMean e V := by
  have h0 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun _ : ℝ × Y => (0 : ℍ[ℝ]) :=
    contMDiff_const
  refine ((hV.pathHessian (he := he) hu hu0 hA hφ 1).pathMean_le_add he hV zero_le_one
    (by linarith : 0 ≤ 2 * K) fun t y => ?_).trans_eq (by rw [one_mul])
  by_cases hy : (t, y) ∈ Ω
  · refine (norm_slowValue_le_add hu0 hv1 hK h hs hy).trans (add_le_add ?_ le_rfl)
    have h1 := norm_slowHalf_le (hv1 t y).le (h.dotProduct_plane t y hy).le
      (dotProduct_direction_self he u (hu0 y)).le (-1) (pathHessian he u 1 A φ V t y)
    rw [slowHalf, if_neg (by norm_num)] at h1
    rwa [one_mul]
  · have h1 : pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y = 0 := by
      by_contra h2
      exact hy ((hV.pathHessian (he := he) hu hu0 h0 h0 1).2.2 (subset_tsupport _ h2))
    rw [h1, (isLinearMap_slowValue _ _ _).map_zero, norm_zero]
    positivity

end SeibergWitten.VortexSurface
