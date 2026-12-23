/-
The linearised equation of a holomorphic curve in coordinates with walls.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.WallOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartUnion
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartValues

/-!
# Walls in the linearised equation

In coordinates with walls behind the edges the linearised equation of a holomorphic curve is nearly
the Cauchy–Riemann equation. We choose the frame of its values so that the coefficient of the
derivative along `1` is `-I`.

## Main result

* `SeibergWitten.VortexSurface.IsSurfaceChart.exists_isCurveChart_of_wall`
-/

open Complex MeasureTheory SeibergWitten.DiscSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The normal vectors of a complement of the tangent planes have the size of their coordinates. -/
theorem IsSurfaceChart.norm_derivMap {K : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → ℂ →L[ℝ] ℂ} (hF : IsSurfaceChart he v K U F E A A' C)
    (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (h0 : ∀ z ∈ U, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0) {z : ℂ} (hz : z ∈ U) (b : ℂ) :
    ‖b‖ ≤ K * ‖derivMap e σ (F z) (E z b)‖ ∧ ‖derivMap e σ (F z) (E z b)‖ ≤ K * ‖b‖ := by
  have h1 := (hF.isCurvePoint hS.contMDiff_field hS.field_ne_zero hS.contMDiff hS.dotProduct_self
    hS.isNormalSection h0 hz).norm_chartNormal b
  rwa [chartNormal, surfaceMap, ContinuousLinearMap.coprod_comp_inr] at h1

/-- **The linearised equation in coordinates with walls.** The products of the conormal spinors with
a tangent vector are the normal vectors, turned by the field, up to the factor `M`. -/
theorem IsSurfaceChart.exists_isCurveChart_of_wall {K : ℝ} {U V V₀ : Set ℂ} {F : ℂ → ℝ × Y}
    {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ} (hF : IsSurfaceChart he v K U F E A A' C)
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hK : 1 ≤ K) (hV : IsOpen V) (hVU : V ⊆ U)
    (h0 : ∀ z ∈ V, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0) (hV₀ : V ⊆ V₀) {K₀ κ r : ℝ} {p q : ℂ}
    {W : Set ℝ} {m c : ℂ → ℝ} (hw : IsWallOperator K₀ κ 1 r (-1) p q V₀ W m c A A' C) :
    ∃ (k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (M N : ℂ → ℂ) (S : ℂ → ℂ →L[ℝ] ℂ),
      IsCurveChart he u v σ P B d foot (4 * K ^ 6) V F (fun z => (derivMap e σ (F z)).comp (E z)) k'
        (fun _ => .mul ℝ ℂ (-I)) (fun z => .mul ℝ ℂ (N z)) (fun z => -S z) ∧
      ContDiffOn ℝ ∞ S V₀ ∧ IsWalled K₀ κ 1 r p q V₀ W m c S ∧ ∀ z ∈ V₀,
        ‖M z - 1‖ ≤ 1 / 8 ∧ ‖N z - 1‖ ≤ 1 / 8 ∧ ‖fderiv ℝ N z I‖ ≤ K₀ ∧
        (z.re ∈ Icc 0 1 → M z = 1 ∧ N z = 1) ∧ ∀ b : ℂ,
          (A z b = M z * (I * b) ∧ A' z b = -(M z * (N z * b)) ∧ C z b = M z * S z b) ∧
          (z ∈ V → ∀ h : ℍ[ℝ],
            mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) h →
              h * k' z b = -(imQ (v (F z).1 (F z).2) * derivMap e σ (F z) (E z (M z * b)))) := by
  obtain ⟨k', hk, hk'⟩ := (hF.mono hV hVU le_rfl).exists_isCurveChart hS.contMDiff_field
    hS.field_ne_zero hS.contMDiff hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le hK h0
  obtain ⟨M, N, S, hM, hN, hSc, hSw, h1⟩ := hw.exists_factors
  have h2 := hk.comp_mul (by positivity) hV (hM.mono hV₀).neg one_le_two (fun z hz => ?_)
    (D := fun _ => .mul ℝ ℂ (-I)) (D' := fun z => .mul ℝ ℂ (-N z)) (Q := fun z => -S z)
    fun z hz b => ?_
  · rw [show (2 : ℝ) ^ 2 * K ^ 6 = 4 * K ^ 6 by ring] at h2
    refine ⟨_, M, fun z => -N z, S, h2, hSc, hSw, fun z hz => ?_⟩
    obtain ⟨h3, h4, h5, h6, h7⟩ := h1 z hz
    refine ⟨h3, ?_, ?_, fun hz1 => ⟨(h6 hz1).1, by simp [(h6 hz1).2]⟩,
      fun b => ⟨⟨(h7 b).1, by simp [(h7 b).2.1], (h7 b).2.2⟩, fun hz' h hh => ?_⟩⟩
    · rw [← norm_neg]
      simpa [sub_eq_add_neg, add_comm] using h4
    · rw [fderiv_fun_neg, neg_apply, norm_neg]
      exact h5
    · simp [← hk' z hz' (M z * b) h hh]
  · obtain ⟨h3, -⟩ := h1 z (hV₀ hz)
    have h4 := abs_le.1 ((abs_norm_sub_norm_le (M z) 1).trans h3)
    rw [norm_one] at h4
    rw [norm_neg]
    constructor <;> linarith [h4.1, h4.2]
  · obtain ⟨-, -, -, -, h3⟩ := h1 z (hV₀ hz)
    rw [(h3 b).1, (h3 b).2.1, (h3 b).2.2]
    simp

end SeibergWitten.VortexSurface
