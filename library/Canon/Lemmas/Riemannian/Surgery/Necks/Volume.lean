/-
The volume of a neck.
-/
import Canon.Lemmas.Riemannian.Flat.Volume
import Canon.Lemmas.Riemannian.Global.ImageVolume
import Canon.Lemmas.Riemannian.Global.LocalComparison
import Canon.Lemmas.Riemannian.Surgery.Necks.Basic

/-!
# The volume of a neck

A neck of scale `Q` has, on each side of its middle sphere, a volume of at least a dimensional
constant times `Q^(-n/2)`, and on bounded parts of its shell at most such a multiple. Cutting along
the middle sphere and discarding one side therefore loses a definite volume.

* `Riemannian.Surgery.IsNeck.le_volumeMeasure_image`, `volumeMeasure_image_le`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Bundle MeasureTheory Set

namespace Riemannian.Surgery

open Coord (Space)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {ε Q R : ℝ} {φ : Space n → M} {S : Set (Space n)}

/-- The inner product of the coordinates is a metric. -/
theorem isMetricOn_innerSL :
    IsMetricOn (fun _ : Space n => (innerSL ℝ : Space n →L[ℝ] Space n →L[ℝ] ℝ)) univ where
  isOpen := isOpen_univ
  contDiffOn := contDiffOn_const
  symm _ u v := real_inner_comm v u
  pos _ _ u hu := real_inner_self_pos.2 hu

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The pullback to a neck is comparable to the coordinates' inner product at each radius. -/
theorem IsNeck.pullback_bounds (h : IsNeck g ε Q φ) (hε : ε ≤ 1) {x : Space n}
    (hx : x ∈ shell n ε⁻¹) (v : Space n) :
    1 / (Q * ‖x‖ ^ 2) * ⟪v, v⟫ ≤ pullback g φ x v v ∧
      pullback g φ x v v ≤ 3 / (Q * ‖x‖ ^ 2) * ⟪v, v⟫ := by
  have hQ := h.scale_pos
  have hx0 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 (ne_zero_of_mem_shell hx)) 2
  obtain ⟨h1, h2⟩ := abs_le.1 (h.abs_sub_cylinder_le hx v v)
  have hv : ε / ‖x‖ ^ 2 * ‖v‖ * ‖v‖ ≤ 1 / ‖x‖ ^ 2 * ⟪v, v⟫ := by
    rw [real_inner_self_eq_norm_sq, mul_assoc, ← pow_two]
    gcongr
  constructor
  · refine le_of_mul_le_mul_left ?_ hQ
    calc Q * (1 / (Q * ‖x‖ ^ 2) * ⟪v, v⟫) = 2 / ‖x‖ ^ 2 * ⟪v, v⟫ - 1 / ‖x‖ ^ 2 * ⟪v, v⟫ := by
          field_simp
          ring
      _ ≤ _ := by linarith
  · refine le_of_mul_le_mul_left ?_ hQ
    calc Q * pullback g φ x v v ≤ 2 / ‖x‖ ^ 2 * ⟪v, v⟫ + 1 / ‖x‖ ^ 2 * ⟪v, v⟫ := by linarith
      _ = Q * (3 / (Q * ‖x‖ ^ 2) * ⟪v, v⟫) := by
          field_simp
          ring

/-- The image of a set of the shell in the ball of radius `R` has volume at least `(R √Q)^(-n)`
times its Lebesgue measure. -/
theorem IsNeck.le_volumeMeasure_image (h : IsNeck g ε Q φ) (hε : ε ≤ 1) (hS : MeasurableSet S)
    (hSW : S ⊆ shell n ε⁻¹) (hR : 0 < R) (hSR : ∀ x ∈ S, ‖x‖ ≤ R) :
    ENNReal.ofReal (√(1 / (Q * R ^ 2)) ^ n) * volume S ≤
      Riemannian.volumeMeasure g (φ '' S) := by
  have hQ := h.scale_pos
  rw [volumeMeasure_image_eq_lintegral_gramDensity (isOpen_shell n _) h.contMDiffOn
    (G := pullback g φ) (fun _ _ _ _ => rfl) hS hSW (h.injOn.mono hSW), ← setLIntegral_const]
  refine setLIntegral_mono' hS fun x hx => ?_
  have := Global.ofReal_mul_gramDensity_le (P := pullback g φ x) (c := 1 / (Q * R ^ 2))
    isMetricOn_innerSL (mem_univ x) (fun v w => g.symm (φ x) _ _) (by positivity) fun v => by
      refine le_trans ?_ (h.pullback_bounds hε (hSW hx) v).1
      rw [innerSL_apply_apply]
      refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le ?_ ?_) real_inner_self_nonneg
      · exact mul_pos hQ (pow_pos (norm_pos_iff.2 (ne_zero_of_mem_shell (hSW hx))) 2)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) (hSR x hx) 2) hQ.le
  rwa [Flat.gramDensity_innerSL, mul_one] at this

/-- The image of a set of the shell outside the ball of radius `R` has volume at most
`(√3 / (R √Q))^n` times its Lebesgue measure. -/
theorem IsNeck.volumeMeasure_image_le (h : IsNeck g ε Q φ) (hε : ε ≤ 1) (hS : MeasurableSet S)
    (hSW : S ⊆ shell n ε⁻¹) (hR : 0 < R) (hSR : ∀ x ∈ S, R ≤ ‖x‖) :
    Riemannian.volumeMeasure g (φ '' S) ≤
      ENNReal.ofReal (√(3 / (Q * R ^ 2)) ^ n) * volume S := by
  have hQ := h.scale_pos
  rw [volumeMeasure_image_eq_lintegral_gramDensity (isOpen_shell n _) h.contMDiffOn
    (G := pullback g φ) (fun _ _ _ _ => rfl) hS hSW (h.injOn.mono hSW), ← setLIntegral_const]
  refine setLIntegral_mono' hS fun x hx => ?_
  have := Global.gramDensity_le_ofReal_mul (P := pullback g φ x) (c := 3 / (Q * R ^ 2))
    isMetricOn_innerSL (mem_univ x) (fun v w => g.symm (φ x) _ _) (by positivity)
    (fun v => (mul_nonneg (by positivity) real_inner_self_nonneg).trans
      (h.pullback_bounds hε (hSW hx) v).1) fun v => by
      refine (h.pullback_bounds hε (hSW hx) v).2.trans ?_
      rw [innerSL_apply_apply]
      refine mul_le_mul_of_nonneg_right ?_ real_inner_self_nonneg
      gcongr
      exact hSR x hx
  rwa [Flat.gramDensity_innerSL, mul_one] at this

end Riemannian.Surgery
