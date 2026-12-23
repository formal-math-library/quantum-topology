/-
Normal fields on a holomorphic curve from coordinates on its parts.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveChart
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLinear

/-!
# Normal fields from charts

A vector field on a holomorphic curve that is smooth in coordinates is a normal field.  The
linearised equation of the curve at it can be computed in the coordinates.

## Main result

* `SeibergWitten.VortexSurface.exists_normalField_of_charts`
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Multiples of a cut-off. -/
private theorem isPlaneTest_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set ℂ} (hU : IsOpen U) {r : ℂ → ℝ} (hr : IsPlaneTest U r) {g : ℂ → E}
    (hg : ContDiffOn ℝ ∞ g U) : IsPlaneTest U fun z => r z • g z := by
  refine ⟨?_, hr.hasCompactSupport.smul_right, (tsupport_smul_subset_left _ _).trans
    hr.tsupport_subset⟩
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport r
  · exact hr.contDiff.contDiffAt.smul (hg.contDiffAt (hU.mem_nhds (hr.tsupport_subset hz)))
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with x hx
    rw [hx, Pi.zero_apply, zero_smul]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
  {foot : ℝ × Y → ℝ × Y}

/-- **A normal field from charts.** A field on the curve that is smooth in each chart is a normal
field, and the linearised equation at it can be computed in each chart. -/
theorem exists_normalField_of_charts (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    {ι : Type*} [Finite ι] {K : ι → ℝ} {U : ι → Set ℂ} {F : ι → ℂ → ℝ × Y}
    {k k' : ι → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' Q : ι → ℂ → ℂ →L[ℝ] ℂ} (hU : ∀ j, IsOpen (U j))
    (h : ∀ j, IsCurveChart he u v σ P B d foot (K j) (U j) (F j) (k j) (k' j) (A j) (A' j) (Q j))
    (hF : ∀ j, ∀ z ∈ U j, σ (F j z).1 (F j z).2 = 0) {X : ℝ → Y → ℍ[ℝ]} {χ : ι → ℝ → Y → ℝ}
    {r : ι → ℂ → ℝ} {g : ι → ℂ → ℂ} (hr : ∀ j, IsPlaneTest (U j) (r j))
    (hχ : ∀ j, ∀ z ∈ U j, χ j (F j z).1 (F j z).2 = r j z)
    (hχ0 : ∀ j t y, σ t y = 0 → (t, y) ∉ F j '' U j → χ j t y = 0)
    (hχ1 : ∀ t y, σ t y = 0 → X t y ≠ 0 → ∑ᶠ j, χ j t y = 1)
    (hg : ∀ j, ContDiffOn ℝ ∞ (g j) (U j))
    (hX : ∀ j, ∀ z ∈ U j, X (F j z).1 (F j z).2 = k j z (g j z)) :
    ∃ η w : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧
      (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) ∧ IsTestField univ w ∧
      (∀ t y, σ t y = 0 → η t y = X t y ∧
        w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) ∧
      (∀ j, ∀ z ∈ U j, w (F j z).1 (F j z).2 = k' j z (planeOperator (A j) (A' j) (Q j) (g j) z)) ∧
      (∀ t y, σ t y = 0 → (∀ j, (t, y) ∉ F j '' tsupport fun z => r j z • g j z) → w t y = 0) ∧
      ∀ Ω : Set (ℝ × Y), (∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d →
        (∃ j, foot p ∈ F j '' tsupport fun z => r j z • g j z) → p ∈ Ω) →
        IsTestField Ω (spread σ d foot η) := by
  have := Fintype.ofFinite ι
  have hrg (j : ι) := isPlaneTest_smul (hU j) (hr j) (hg j)
  choose η w h1 h2 h3 h4 h5 h6 h7 using fun j => (h j).exists_field _ (hrg j)
  have h8 (j : ι) (t : ℝ) (y : Y) (h0 : σ t y = 0) : η j t y = χ j t y • X t y := by
    by_cases hy : (t, y) ∈ F j '' U j
    · obtain ⟨z, hz, hzy⟩ := hy
      have h9 := (h5 j z hz).1
      rw [map_smul, ← hχ j z hz, ← hX j z hz, hzy] at h9
      exact h9
    · rw [hχ0 j t y h0 hy, zero_smul]
      exact (h6 j t y h0 fun h => hy (image_mono (hrg j).tsupport_subset h)).1
  have h9 (t : ℝ) (y : Y) (h0 : σ t y = 0) : ∑ j, η j t y = X t y := by
    simp only [h8 _ t y h0, ← Finset.sum_smul]
    by_cases hy : X t y = 0
    · rw [hy, smul_zero]
    · rw [← finsum_eq_sum_of_fintype, hχ1 t y h0 hy, one_smul]
  have h10 : spread σ d foot (fun t y => ∑ j, η j t y) =
      fun t y => ∑ j, spread σ d foot (η j) t y := by
    funext t y
    simp only [spread, Finset.smul_sum]
  have h11 (Ω : Set (ℝ × Y)) (hΩ : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d →
      (∃ j, foot p ∈ F j '' tsupport fun z => r j z • g j z) → p ∈ Ω) :
      IsTestField Ω (spread σ d foot fun t y => ∑ j, η j t y) := by
    rw [h10]
    exact .sum fun j => h7 j Ω fun p hp hpj => hΩ p hp ⟨j, hpj⟩
  have h12 (t : ℝ) (y : Y) (h0 : σ t y = 0) : ∑ j, w j t y = curveOperator he u P B σ
      (normalField he u v σ d foot fun t y => ∑ j, η j t y) t y := by
    refine (Finset.sum_congr rfl fun j _ => h4 j t y h0).trans ?_
    rw [← curveOperator_sum fun j => (isTestField_normalField hn hv
      (h7 j univ fun _ _ _ => mem_univ _)).1]
    exact congrArg (fun N => curveOperator he u P B σ N t y)
      (funext₂ fun _ _ => normalField_sum.symm)
  refine ⟨fun t y => ∑ j, η j t y, fun t y => ∑ j, w j t y, .sum h1, fun t y => ?_, .sum h2,
    fun t y h0 => ⟨h9 t y h0, h12 t y h0⟩, fun j z hz => ?_,
    fun t y h0 hy => Finset.sum_eq_zero fun j _ => (h6 j t y h0 (hy j)).2, h11⟩
  · simp only [Finset.mul_sum, Finset.sum_mul, h3]
  · refine (h12 _ _ (hF j z hz)).trans ((h j).curveOperator_eq _ (.sum h1)
      (h11 univ fun _ _ _ => mem_univ _) (fun t y => ?_) _ z hz
        ((hg j).contDiffAt ((hU j).mem_nhds hz)) ?_)
    · simp only [Finset.mul_sum, Finset.sum_mul, h3]
    · filter_upwards [(hU j).mem_nhds hz] with x hx
      rw [h9 _ _ (hF j x hx), hX j x hx]

end SeibergWitten.VortexSurface
