/-
Link diagrams on a surface: graph pictures read over the second coordinate.
-/
import Canon.Lemmas.SurfaceDiagram.GraphPicture
import Canon.Lemmas.SurfaceDiagram.PlaneChart

/-!
# Graph pictures read over the second coordinate

The graph of a strictly monotone bijection of the line with a smooth inverse is also the graph
of the inverse function over the second coordinate.  So a graph picture of a link diagram whose
graphs are of this kind is again a graph picture in the chart with the two coordinates
exchanged; the sign of two graphs is kept if both are increasing or both are decreasing, and
changed if one is increasing and the other decreasing.

## Main results

* `Skein.SurfaceDiagram.IsGraphPicture.transSwap`: the graph picture in the chart with the
  coordinates exchanged.
* `Skein.SurfaceDiagram.AgreeOff.transSwap`: agreement outside a window, in the chart with the
  coordinates exchanged.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {z₀ w₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}

/-- Smooth plane coordinates with the two coordinates exchanged are smooth plane
coordinates. -/
theorem IsSmoothChart.transSwap (he : IsSmoothChart (𝓡 2) e) :
    IsSmoothChart (𝓡 2) (e.transHomeomorph (swapSub 0 0)) :=
  he.transHomeomorph _ (contDiff_swapSub 0 0) (contDiff_swapSub_symm 0 0)

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The first coordinate of a point in the chart with the coordinates exchanged is its second
coordinate. -/
theorem transSwap_apply_zero (q : F) : e.transHomeomorph (swapSub 0 0) q 0 = e q 1 := by
  show (swapSub 0 0 (e q)) 0 = _
  simp [swapSub]

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The second coordinate of a point in the chart with the coordinates exchanged is its first
coordinate. -/
theorem transSwap_apply_one (q : F) : e.transHomeomorph (swapSub 0 0) q 1 = e q 0 := by
  show (swapSub 0 0 (e q)) 1 = _
  simp [swapSub]

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The point of the surface with given coordinates in the chart with the coordinates
exchanged. -/
theorem transSwap_symm_apply (v u : ℝ) :
    (e.transHomeomorph (swapSub 0 0)).symm !₂[v, u] = e.symm !₂[u, v] := by
  show e.symm ((swapSub 0 0).symm !₂[v, u]) = _
  simp [swapSub]

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- A closed window of the chart with the coordinates exchanged which lies in the exchanged
window of a chart whose closed window lies in the image of the chart lies in the image of the
new chart. -/
theorem window_subset_target_transSwap
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target) (hw₀ : w₀ 0 = z₀ 1)
    (hw₁ : w₀ 1 = z₀ 0) {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ≤ r₂) (hρ₂ : ρ₂ ≤ r₁) :
    {z | |z 0 - w₀ 0| ≤ ρ₁ ∧ |z 1 - w₀ 1| ≤ ρ₂} ⊆
      (e.transHomeomorph (swapSub 0 0)).target := by
  intro z hz
  rw [OpenPartialHomeomorph.transHomeomorph_target]
  refine hW ?_
  obtain ⟨h1, h2⟩ := hz
  rw [hw₀] at h1
  rw [hw₁] at h2
  show |((swapSub 0 0).symm z) 0 - z₀ 0| ≤ r₁ ∧ |((swapSub 0 0).symm z) 1 - z₀ 1| ≤ r₂
  simp only [swapSub, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk]
  simpa using ⟨h2.trans hρ₂, h1.trans hρ₁⟩

/-- A point is above the graph of a strictly monotone function exactly when it is on the
corresponding side of the graph of the inverse function, read over the second coordinate: to
the left of it for an increasing function (`σ = 1`), to the right of it for a decreasing one
(`σ = -1`). -/
theorem sign_sub_eq_of_inverse {f g : ℝ → ℝ} {σ : ℝ} (hfg : ∀ y, f (g y) = y)
    (hσ : (σ = 1 ∧ StrictMono f) ∨ (σ = -1 ∧ StrictAnti f)) (x y : ℝ) :
    SignType.sign (y - f x) = SignType.sign (-σ * (x - g y)) := by
  rcases hσ with ⟨rfl, hf⟩ | ⟨rfl, hf⟩
  · rcases lt_trichotomy x (g y) with h | h | h
    · have h1 : f x < y := by
        rw [← hfg y]
        exact hf h
      rw [sign_pos (sub_pos.2 h1), sign_pos (by linarith)]
    · rw [h, hfg]
      simp
    · have h1 : y < f x := by
        rw [← hfg y]
        exact hf h
      rw [sign_neg (sub_neg.2 h1), sign_neg (by linarith)]
  · rcases lt_trichotomy x (g y) with h | h | h
    · have h1 : y < f x := by
        rw [← hfg y]
        exact hf h
      rw [sign_neg (sub_neg.2 h1), sign_neg (by linarith)]
    · rw [h, hfg]
      simp
    · have h1 : f x < y := by
        rw [← hfg y]
        exact hf h
      rw [sign_pos (sub_pos.2 h1), sign_pos (by linarith)]

/-- **A graph picture of monotone graphs, read over the second coordinate.**  Let `D` be a
graph picture of the graphs `y = f i x` in a window of a plane chart, each `f i` a strictly
monotone bijection of the line with smooth inverse `g i`; let `σ i` be `1` if `f i` is
increasing and `-1` if it is decreasing.  Then in the chart with the two coordinates exchanged
`D` is the graph picture of the graphs `x = g i y`, in every window contained in the exchanged
window in which these graphs stay strictly inside the range of heights; the sign of two graphs
at a common point is multiplied by `σ i * σ j`. -/
theorem IsGraphPicture.transSwap [IsManifold (𝓡∂ 2) ∞ F]
    {n : ℕ} {f g : Fin n → ℝ → ℝ} {δ δ' : Fin n → Fin n → ℝ → ℝ}
    {σ : Fin n → ℝ} {D : SurfaceDiagram B} (hD : IsGraphPicture e z₀ r₁ r₂ f δ D)
    (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hσ : ∀ i, (σ i = 1 ∧ StrictMono (f i)) ∨ (σ i = -1 ∧ StrictAnti (f i)))
    (hgf : ∀ i x, g i (f i x) = x) (hfg : ∀ i y, f i (g i y) = y) (hw₀ : w₀ 0 = z₀ 1)
    (hw₁ : w₀ 1 = z₀ 0) {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ≤ r₂) (hρ₂ : ρ₂ ≤ r₁)
    (hgW : ∀ i y, |y - w₀ 0| ≤ ρ₁ → |g i y - w₀ 1| < ρ₂)
    (hδ : ∀ i j, i < j → ∀ y, |y - w₀ 0| < ρ₁ → g i y = g j y →
      δ' i j y = σ i * σ j * δ i j (g i y)) :
    IsGraphPicture (e.transHomeomorph (swapSub 0 0)) w₀ ρ₁ ρ₂ g δ' D := by
  have hiff : ∀ i (x y : ℝ), y = f i x ↔ x = g i y := fun i x y =>
    ⟨fun h => by rw [h, hgf], fun h => by rw [h, hfg]⟩
  refine ⟨hg, hgW, fun q hq h1 h2 => ?_, fun i j hij y hy hgy => ?_⟩
  · rw [OpenPartialHomeomorph.transHomeomorph_source] at hq
    rw [transSwap_apply_zero, hw₀] at h1
    rw [transSwap_apply_one, hw₁] at h2
    rw [hD.mem_iff q hq (h2.trans hρ₂) (h1.trans hρ₁)]
    refine exists_congr fun i => ?_
    rw [transSwap_apply_zero, transSwap_apply_one]
    exact hiff i _ _
  · set x : ℝ := g i y with hx
    have hxj : g j y = x := hgy.symm
    have hfi : f i x = y := hfg i y
    have hfj : f j x = y := by rw [← hxj, hfg]
    have hxr : |x - z₀ 0| < r₁ := by
      rw [← hw₁]
      exact (hgW i y hy.le).trans_le hρ₂
    have hm := hD.mark_eq i j hij x hxr (hfi.trans hfj.symm)
    have hpt : (e.transHomeomorph (swapSub 0 0)).symm !₂[y, x] = e.symm !₂[x, f i x] := by
      rw [transSwap_symm_apply, hfi]
    have hset : (fun q => 0 < δ' i j y *
          ((e.transHomeomorph (swapSub 0 0) q 1 - g i (e.transHomeomorph (swapSub 0 0) q 0)) *
            (e.transHomeomorph (swapSub 0 0) q 1 -
              g j (e.transHomeomorph (swapSub 0 0) q 0))) : F → Prop) =
        fun q => 0 < δ i j x * ((e q 1 - f i (e q 0)) * (e q 1 - f j (e q 0))) := by
      funext q
      have hi := sign_sub_eq_of_inverse (hfg i) (hσ i) (e q 0) (e q 1)
      have hj := sign_sub_eq_of_inverse (hfg j) (hσ j) (e q 0) (e q 1)
      have e1 : δ' i j y * ((e q 0 - g i (e q 1)) * (e q 0 - g j (e q 1))) =
          δ i j x * ((-σ i * (e q 0 - g i (e q 1))) * (-σ j * (e q 0 - g j (e q 1)))) := by
        rw [hδ i j hij y hy hgy]
        ring
      rw [transSwap_apply_zero, transSwap_apply_one, e1, ← sign_eq_one_iff, ← sign_eq_one_iff,
        sign_mul, sign_mul (-σ i * _), ← hi, ← hj, sign_mul (δ i j x), sign_mul (e q 1 - _)]
    rw [hset, hpt]
    exact hm

/-- Diagrams which agree outside a window of a chart agree outside the exchanged window of the
chart with the coordinates exchanged. -/
theorem AgreeOff.transSwap [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (h : AgreeOff e z₀ r₁ r₂ D D')
    (hw₀ : w₀ 0 = z₀ 1) (hw₁ : w₀ 1 = z₀ 0) :
    AgreeOff (e.transHomeomorph (swapSub 0 0)) w₀ r₂ r₁ D D' := by
  intro q hq
  refine h q fun hqs hq' => hq hqs ?_
  rw [transSwap_apply_zero, transSwap_apply_one, hw₀, hw₁]
  exact ⟨hq'.2, hq'.1⟩

end SurfaceDiagram

end Skein
