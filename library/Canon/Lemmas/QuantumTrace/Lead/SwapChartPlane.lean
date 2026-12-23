/-
A thin ruled map stays in the plane triangle; plane coordinates of an arc read from an end.
-/
import Canon.Lemmas.QuantumTrace.Lead.SwapChartRuled
import Canon.Lemmas.Skein.Wall.StrandParam
import Canon.Lemmas.QuantumTrace.CornerArcClass

/-!
# The ruled map in the plane triangle

Two statements used when the swap charts of a triangle (`Skein.IsSwapChart`) are built from the
ruled map between two arcs of the plane triangle which start on the side of the points with
second coordinate `0`.

## Main statements

* `Skein.IsRuledBound.planeToTriangle_mem`: a thin ruled map over a function with values in a
  compact part of the open side sends the half-square into the plane triangle minus its
  vertices, the points with `x 0 = 0` onto the side and the others into the open triangle.
* `Skein.contDiffOn_plane_fromEnd`: the plane coordinates of an arc which is smooth on `[0, 1]`,
  read from an end, are smooth on `[0, 1]`.
-/

open scoped Manifold ContDiff Topology
open Set Surface

noncomputable section

namespace Skein

open KRel (fromEnd)

/-- A thin ruled map between two arcs, over a function `φ` with values in `[lo, hi] ⊆ (0, 1)`,
maps the half-square into the plane triangle without its vertices: the points with `x 0 = 0`
onto the side of the points with second coordinate `0`, the points with `x 0 > 0` into the open
triangle. -/
theorem IsRuledBound.planeToTriangle_mem {φ u₀ u₁ v₀ v₁ : ℝ → ℝ} {ca cb c Λ m lo hi : ℝ}
    (h : IsRuledBound φ u₀ u₁ v₀ v₁ ca cb c Λ m) (hlo : 0 < lo)
    (hφ : ∀ t, lo ≤ φ t ∧ φ t ≤ hi) (hΛ : 40 * Λ ≤ lo) (hΛ' : 40 * Λ ≤ 1 - hi)
    (hc : 20 * c ≤ 1 - hi) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ swapSquare) :
    planeToTriangle (ruledMap φ u₀ u₁ v₀ v₁ ca cb x) ∈ idealTriangle ∧
      (x 0 = 0 → ruledMap φ u₀ u₁ v₀ v₁ ca cb x 1 = 0) ∧
      (0 < x 0 → ∀ i, 0 < planeToTriangle (ruledMap φ u₀ u₁ v₀ v₁ ca cb x) i) := by
  obtain ⟨hx0, hx4, hx1⟩ := id hx
  have hc0 := h.c_pos
  -- the first coordinate stays in `[lo / 2, (1 + hi) / 2]`
  obtain ⟨hφl, hφh⟩ := hφ (x 1)
  obtain ⟨hz1, hz2⟩ := abs_le.1 (h.abs_apply_zero_sub_le hx)
  -- the second coordinate stays between `3 / 4 * (c * x 0)` and `5 / 4 * (c * x 0)`
  have hcx : 0 ≤ c * x 0 := mul_nonneg hc0.le hx0
  have hcx4 : c * x 0 ≤ 4 * c := by nlinarith
  have hdepth : (1 + |x 1|) * (c / 20 * x 0) ≤ c * x 0 / 4 := by
    have e : (1 + |x 1|) * (c / 20 * x 0) = (1 + |x 1|) * (c * x 0) / 20 := by ring
    rw [e]
    nlinarith [abs_nonneg (x 1)]
  obtain ⟨ho1, ho2⟩ := abs_le.1 ((h.abs_apply_one_sub_le hx).trans hdepth)
  set P := ruledMap φ u₀ u₁ v₀ v₁ ca cb x with hP
  have hP0l : lo / 2 ≤ P 0 := by linarith
  have hP0h : P 0 < 1 := by linarith
  have hP1l : 3 / 4 * (c * x 0) ≤ P 1 := by linarith
  have hP1h : P 0 + P 1 < 1 := by linarith
  have hP1 : 0 ≤ P 1 := le_trans (by positivity) hP1l
  refine ⟨?_, fun hx00 => ?_, fun hxpos i => ?_⟩
  · rw [mem_idealTriangle_iff]
    refine ⟨fun i => ?_, planeToTriangle_sum P, fun i => ?_⟩
    · fin_cases i
      · change 0 ≤ 1 - P 0 - P 1
        linarith
      · change 0 ≤ P 0
        linarith
      · exact hP1
    · fin_cases i
      · change 1 - P 0 - P 1 ≠ 1
        linarith
      · change P 0 ≠ 1
        linarith
      · change P 1 ≠ 1
        linarith
  · rw [hP, ruledMap_apply_one, hx00, mul_zero, mul_zero, h.u₁_zero, h.v₁_zero, mul_zero,
      mul_zero, add_zero]
  · have hcx' : 0 < c * x 0 := mul_pos hc0 hxpos
    fin_cases i
    · change 0 < 1 - P 0 - P 1
      linarith
    · change 0 < P 0
      linarith
    · change 0 < P 1
      linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The plane coordinates of an arc which is smooth on `[0, 1]`, read from an end, are smooth
on `[0, 1]`. -/
theorem contDiffOn_plane_fromEnd {pl : S → EuclideanSpace ℝ (Fin 2)}
    (hpl : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ pl) {γ : ℝ → S}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1)) (e : Bool) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun s => pl (γ (fromEnd e s)) i) (Icc 0 1) := by
  have h1 : ContDiffOn ℝ ∞ (pl ∘ γ) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (hpl.comp_contMDiffOn hγ)
  have h2 : ContDiff ℝ ∞ (fromEnd e) := by
    cases e
    · exact contDiff_id
    · exact contDiff_const.sub contDiff_id
  have h3 : ContDiffOn ℝ ∞ ((pl ∘ γ) ∘ fromEnd e) (Icc 0 1) :=
    h1.comp h2.contDiffOn fun s hs => KRel.fromEnd_mem_Icc e hs
  exact (contDiffOn_euclidean.1 h3) i

end Skein
