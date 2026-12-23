/-
Conormal spinors along a holomorphic curve from coordinates on its parts.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartAdjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.DualCover

/-!
# Conormal spinors from charts

In coordinates on a part of a holomorphic curve, functions with compact support are conormal spinors
along the curve. Sums of such spinors are conormal spinors on larger parts of the curve, and the
values of the adjoint of the linearised equation at them are sums too.

## Main results

* `SeibergWitten.VortexSurface.IsCurveSetting.isDualValue_sum`: values of the adjoint add up.
* `SeibergWitten.VortexSurface.IsCurveSetting.exists_conormal_of_charts`
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- Values of the adjoint of the linearised equation add up. -/
theorem IsCurveSetting.isDualValue_sum (hS : IsCurveSetting he u v Ω σ P B d foot R) {ι : Type*}
    [Fintype ι] {Ω₀ : Set (ℝ × Y)} {Z : ι → Set (ℝ × Y)} (hZ : ∀ j, IsClosed (Z j) ∧ Z j ⊆ Ω)
    {w s : ι → ℝ → Y → ℍ[ℝ]} (hw : ∀ j, IsTestField univ (w j)) (hs : ∀ j, IsTestField univ (s j))
    (h0 : ∀ j t y, σ t y = 0 → (t, y) ∉ Z j → w j t y = 0 ∧ s j t y = 0) {δ : ι → ℝ}
    (h : ∀ j, IsDualValue he u v σ P B d foot Ω₀ (w j) (s j) (δ j)) :
    IsDualValue he u v σ P B d foot Ω₀ (fun t y => ∑ j, w j t y) (fun t y => ∑ j, s j t y)
      (∑ j, δ j) := by
  intro η w' e1 e2 e3 e4 e5
  have h1 (j : ι) : IsCurveFunction σ Ω fun t y => ⟪s j t y, η t y⟫ - ⟪w j t y, w' t y⟫ :=
    isCurveFunction_inner_sub (hZ j).1 (hZ j).2 (hs j).1.continuous e1.isCompactPath
      (hw j).1.continuous e4.isCompactPath fun t y h2 h3 =>
        ⟨.inl (h0 j t y h2 h3).2, (h0 j t y h2 h3).1⟩
  rw [curveIntegral_sum (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
    (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le h1 fun t y _ => by rw [sum_inner, sum_inner, Finset.sum_sub_distrib],
    Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => h j η w' e1 e2 e3 e4 e5)

/-- **A conormal spinor from charts**: functions on the plane in finitely many charts of the curve
give a conormal spinor along the curve, and a value of the adjoint of the linearised equation. -/
theorem IsCurveSetting.exists_conormal_of_charts (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {ι : Type*} [Fintype ι] {K K' : ι → ℝ} {U : ι → Set ℂ} {F : ι → ℂ → ℝ × Y}
    {k k' : ι → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {a : ι → ℂ → ℝ} {A A' C : ι → ℂ → ℂ →L[ℝ] ℂ}
    (hF : ∀ j, IsDualChart he u v σ d foot Ω (K j) (U j) (F j) (k j) (k' j) (a j))
    (hF' : ∀ j, IsCurveChart he u v σ P B d foot (K' j) (U j) (F j) (k j) (k' j) (A j) (A' j) (C j))
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) (U j) ∧ ContDiffOn ℝ ∞ (A' j) (U j) ∧
      ContDiffOn ℝ ∞ (C j) (U j)) (hFU : ∀ j, ContinuousOn (F j) (U j) ∧ MapsTo (F j) (U j) Ω)
    {g : ι → ℂ → ℂ} (hg : ∀ j, IsPlaneTest (U j) (g j)) :
    ∃ (w : ι → ℝ → Y → ℍ[ℝ]) (s : ℝ → Y → ℍ[ℝ]), IsTestField univ (fun t y => ∑ j, w j t y) ∧
      IsConormal he u v σ (fun t y => ∑ j, w j t y) ∧ IsTestField univ s ∧
      (∀ t y, imQ (v t y) * s t y = s t y * imQ (direction he u y)) ∧
      (∀ j t y, σ t y = 0 → (t, y) ∉ F j '' tsupport (g j) → w j t y = 0) ∧
      (∀ t y, σ t y = 0 → (∀ j, (t, y) ∉ F j '' tsupport (g j)) → s t y = 0) ∧
      (∀ j, ∀ z ∈ U j, ∀ b, ⟪w j (F j z).1 (F j z).2, k' j z b⟫ * a j z = ⟪g j z, b⟫) ∧
      (∀ Ω' : Set (ℝ × Y), (∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → (∃ j, foot p ∈ F j '' tsupport (g j)) →
        p ∈ Ω') → IsTestField Ω' (spread σ d foot fun t y => ∑ j, w j t y)) ∧
      ∀ Z : Set (ℝ × Y), IsClosed Z → Z ⊆ Ω → IsDualValue he u v σ P B d foot
        (curveRegion σ d foot Z) (fun t y => ∑ j, w j t y) s 0 := by
  choose w s h1 h2 h3 h4 h5 h6 h7 _ h8 using fun j => (hF j).exists_isDualValue (hF' j)
    hS.isRetraction (hA j).1 (hA j).2.1 (hA j).2.2 (hg j)
  refine ⟨w, fun t y => ∑ j, s j t y, .sum h1, fun t y h0 a b ha hb => ?_, .sum h3, fun t y => ?_,
    fun j t y h0 hy => (h5 j t y h0 hy).1,
    fun t y h0 hy => Finset.sum_eq_zero fun j _ => (h5 j t y h0 (hy j)).2,
    fun j z hz b => (h6 j z hz b).1, fun Ω' hΩ' => ?_, fun Z hZ hZΩ => ?_⟩
  · rw [sum_inner]
    exact Finset.sum_eq_zero fun j _ => h2 j t y h0 a b ha hb
  · simp only [Finset.mul_sum, Finset.sum_mul, h4]
  · have h9 : spread σ d foot (fun t y => ∑ j, w j t y) =
        fun t y => ∑ j, spread σ d foot (w j) t y := by
      funext t y
      simp only [spread, Finset.smul_sum]
    rw [h9]
    exact .sum fun j => h7 j Ω' fun p hp hpj => hΩ' p hp ⟨j, hpj⟩
  · have h9 (j : ι) : IsClosed (F j '' tsupport (g j)) ∧ F j '' tsupport (g j) ⊆ Ω :=
      ⟨((hg j).hasCompactSupport.isCompact.image_of_continuousOn
        ((hFU j).1.mono (hg j).tsupport_subset)).isClosed,
        ((hFU j).2.mono_left (hg j).tsupport_subset).image_subset⟩
    simpa using hS.isDualValue_sum h9 h1 h3 h5 fun j => h8 j Z hZ hZΩ

end SeibergWitten.VortexSurface
