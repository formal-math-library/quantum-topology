/-
Functions with bounded derivatives hardly change on small normal discs.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscLipschitz
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseSection

/-!
# Normal discs are small

## Main result

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_abs_sub_foot_le`: a function with bounded
  derivatives at a point near the zeros of a section and at the centre of its normal disc.
-/

open Manifold SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- **Normal discs are small**: functions with bounded derivatives hardly change on them. -/
theorem IsCurveSetting.exists_abs_sub_foot_le (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) {f : ℝ → Y → ℝ} (hf : HasBoundedDerivs e f) :
    ∃ C, ∀ t y, ‖σ t y‖ < d →
      |f t y - f (foot (t, y)).1 (foot (t, y)).2| ≤ C * ‖σ t y‖ := by
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap h.exists_norm_le
  obtain ⟨K, -, hK⟩ := exists_norm_pathDeriv_le_of_forall hf.exists_norm_le
  obtain ⟨c, hc, hσc⟩ := hσ.exists_le
  refine ⟨K * C, fun t y hp => abs_sub_foot_le (p := (t, y)) hσ.contMDiff hσ.imQ_mul
    (contMDiff_direction he u h.contMDiff_field h.field_ne_zero) hn1 h.contMDiff h.dotProduct_self
    h.isRetraction hC0 hC hp ?_ fun q _ _ => ⟨.of_forall hf.contMDiff, hK q.1 q.2⟩⟩
  refine mem_regularSet_of_normalVector (h.dotProduct_self (foot (t, y)).1 (foot (t, y)).2)
    (hn1 (foot (t, y)).2) fun w hw hw0 => ?_
  have h1 := hσc _ _ (by rwa [h.isRetraction.eq_zero (t, y) hp, norm_zero]) w hw
  rw [hw0, norm_zero] at h1
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 hc)

end SeibergWitten.VortexSurface
