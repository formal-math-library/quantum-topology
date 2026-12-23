/-
Functions with support in small balls in coordinates, uniform over the coordinates.
-/
import Canon.Lemmas.SeibergWitten.LargeField.BoxFunction
import Canon.Lemmas.SeibergWitten.MovingPath.Basic

/-!
# Barriers in coordinates

In coordinates for a field that moves there are functions with support in a small ball and with
bounded derivatives. The bounds depend only on a bound for the derivatives of the coordinates.

## Main results

* `SeibergWitten.MovingPath.IsFieldChart.norm_boxFrame_le`: the time and the frame in coordinates.
* `SeibergWitten.MovingPath.exists_barrier`
-/

open EmbeddedContact Manifold Metric FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion Topology

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ} {K : ℝ}
  {V : Set (ℂ × ℂ)} {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {p : ℂ × ℂ}

/-- Coordinates for a field are coordinates of the product. -/
theorem IsFieldChart.isBox (h : IsFieldChart he v K V Φ J) :
    IsBox (fun _ => .id ℝ _) V Φ fun _ => .id ℝ _ where
  contMDiffOn := h.contMDiffOn
  injOn := h.injOn
  injective_boxDeriv p hp := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => norm_le_zero_iff.1 ?_
    have h1 (i : Option (Fin 3)) : boxComponent he Φ p i x = 0 := by
      rcases i with _ | k
      · exact congrArg Prod.fst hx
      · show (he.toBasisAt (mem_univ (Φ p).2)).equivFun (boxDeriv Φ p x).2 k = 0
        rw [hx]
        exact congrFun (map_zero (he.toBasisAt (mem_univ (Φ p).2)).equivFun) k
    simpa [boxQuaternion, h1] using h.norm_le p hp x
  contDiffOn := contDiffOn_const
  boxDeriv_apply _ _ _ := rfl

/-- The time and the frame have bounded derivatives in the coordinates. -/
theorem IsFieldChart.norm_boxFrame_le (h : IsFieldChart he v K V Φ J) (hV : IsOpen V) (hp : p ∈ V)
    (i : Option (Fin 3)) :
    ‖boxFrame he Φ i p‖ ≤ K ∧ ‖fderiv ℝ (boxFrame he Φ i) p‖ ≤ K ^ 3 := by
  have h1 {q : ℂ × ℂ} (hq : q ∈ V) : boxQuaternion he Φ q (boxFrame he Φ i q) = pathUnit i :=
    (isInvertible_boxQuaternion he (h.isBox.injective_boxDeriv q hq)).self_apply_inverse _
  have h2 : ‖boxFrame he Φ i p‖ ≤ K := by
    have h3 := h.norm_le p hp (boxFrame he Φ i p)
    rwa [h1 hp, norm_pathUnit, mul_one] at h3
  have hK : 0 ≤ K := (norm_nonneg _).trans h2
  have h3 : ContDiffOn ℝ ∞ (boxQuaternion he Φ) V := ContDiffOn.sum fun i _ =>
    (contDiffOn_boxComponent he hV h.contMDiffOn i).smulRight contDiffOn_const
  have h4 := ((h3.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (((contDiffOn_boxFrame he h.isBox hV i).contDiffAt (hV.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt
  have h5 : (fun q => boxQuaternion he Φ q (boxFrame he Φ i q)) =ᶠ[𝓝 p] fun _ => pathUnit i := by
    filter_upwards [hV.mem_nhds hp] with q hq using h1 hq
  refine ⟨h2, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_⟩
  have h6 : boxQuaternion he Φ p (fderiv ℝ (boxFrame he Φ i) p x) +
      fderiv ℝ (boxQuaternion he Φ) p x (boxFrame he Φ i p) = 0 := by
    have h7 := h4.fderiv
    rw [h5.fderiv_eq, fderiv_const_apply] at h7
    exact (congrArg (· x) h7).symm
  have h7 : ‖fderiv ℝ (boxQuaternion he Φ) p x‖ ≤ K * ‖x‖ := by
    simpa using (iteratedFDeriv ℝ 1 (boxQuaternion he Φ) p).le_of_opNorm_le
      (h.norm_iteratedFDeriv_le p hp 1 one_le_two) fun _ => x
  have h8 := (fderiv ℝ (boxQuaternion he Φ) p x).le_of_opNorm_le_of_le h7 h2
  calc ‖fderiv ℝ (boxFrame he Φ i) p x‖ ≤ K * (K * ‖x‖ * K) := by
        refine (h.norm_le p hp _).trans (mul_le_mul_of_nonneg_left ?_ hK)
        rwa [eq_neg_of_add_eq_zero_left h6, norm_neg]
    _ = K ^ 3 * ‖x‖ := by ring

/-- **Barriers in coordinates**, uniform over the coordinates. -/
theorem exists_barrier [T2Space Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (K : ℝ) : ∃ c, 0 < c ∧ ∀ v V Φ J, IsOpen V → IsFieldChart he v K V Φ J →
      ∀ p s, 0 < s → s ≤ 1 → closedBall p s ⊆ V → ∃ h : ℝ → Y → ℝ, IsSmoothFunctionFamily h ∧
        (∀ t y, ∑ i, pathDeriv e i h t y ^ 2 ≤ 1) ∧ (∀ t y, -(1 / s) ≤ pathLaplacian e h t y) ∧
        h (Φ p).1 (Φ p).2 = c * s ∧ ∀ t y, 0 < h t y → (t, y) ∈ Φ '' closedBall p s := by
  obtain ⟨c, hc, H⟩ := exists_barrier_of_norm_le he (max K (K ^ 3))
  exact ⟨c, hc, fun v V Φ J hV h p s hs hs1 hp => H h.isBox hV p s hs hs1 hp fun q hq i =>
    ⟨(h.norm_boxFrame_le hV (hp hq) i).1.trans (le_max_left _ _),
      (h.norm_boxFrame_le hV (hp hq) i).2.trans (le_max_right _ _)⟩⟩

end SeibergWitten.MovingPath
