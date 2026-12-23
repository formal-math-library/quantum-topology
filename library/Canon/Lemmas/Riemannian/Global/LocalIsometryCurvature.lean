/-
The Laplacian and the Ricci tensor under an isometry between open sets.
-/
import Canon.Lemmas.Riemannian.Global.LocalIsometry
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedCurvature

/-!
# Second order quantities under isometries between open sets

Let the partial homeomorphism `Φ` be smooth and carry `g` to `h`.

* `Riemannian.Global.lap_comp_eq`, `ricNormSq_comp_eq`: the Laplacian and `|Ric|²` correspond.
* `Riemannian.Global.ricciTensor_pos_of_comp`: positivity of the Ricci tensor is inherited.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

namespace Riemannian.Global

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}
  {Φ : OpenPartialHomeomorph M N}

/-- The Laplacian is preserved by isometries between open sets. -/
theorem lap_comp_eq (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w) {x : M} (hx : x ∈ Φ.source)
    {f : M → ℝ} {f' : N → ℝ} (hf' : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f')
    (hf : f =ᶠ[𝓝 x] f' ∘ Φ) : lap g f x = lap h f' (Φ x) := by
  obtain ⟨h1, h2, h3⟩ := localIsometry_chart_data hΦ hiso hx
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  set c' := chartAt (EuclideanSpace ℝ (Fin n)) (Φ x)
  have hy : chartPt x ∈ c.target := chartPt_mem x
  have hl : c.symm (chartPt x) = x := c.left_inv (mem_chart_source _ x)
  have hev : f ∘ c.symm =ᶠ[𝓝 (chartPt x)] (f' ∘ c'.symm) ∘ (c' ∘ Φ ∘ c.symm) := by
    have hc : ContinuousAt c.symm (chartPt x) := c.symm.continuousAt hy
    have hP : ∀ᶠ z in 𝓝 x, f z = f' (Φ z) ∧ Φ z ∈ c'.source :=
      hf.and ((Φ.continuousAt hx).preimage_mem_nhds
        (c'.open_source.mem_nhds (mem_chart_source _ _)))
    rw [← hl] at hP
    filter_upwards [hc.eventually hP] with z hz
    simp only [Function.comp_apply]
    rw [hz.1, c'.left_inv hz.2]
  have e := Coord.lap_pullback (isMetricOn_chartG g x) (isMetricOn_chartG h (Φ x)) hy
    (τ := c' ∘ Φ ∘ c.symm) (by rw [h1]; exact chartPt_mem _)
    (h2.of_le (WithTop.coe_le_coe.2 le_top)) h3
    (by
      rw [h1]
      exact ((contDiffOn_comp_symm (chart_mem_atlas _ (Φ x)) hf').contDiffAt
        (c'.open_target.mem_nhds (chartPt_mem _))).of_le (WithTop.coe_le_coe.2 le_top)) hev
  rw [h1] at e
  exact e

/-- The squared norm of the Ricci tensor is preserved by isometries between open sets. -/
theorem ricNormSq_comp_eq (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w) {x : M} (hx : x ∈ Φ.source) :
    ricNormSq g x = ricNormSq h (Φ x) := by
  obtain ⟨h1, h2, h3⟩ := localIsometry_chart_data hΦ hiso hx
  have e := Coord.tensorInner_ric_pullback (isMetricOn_chartG g x) (isMetricOn_chartG h (Φ x))
    (chartPt_mem x) (by rw [h1]; exact chartPt_mem _) (h2.of_le (WithTop.coe_le_coe.2 le_top)) h3
  rw [h1] at e
  exact e

/-- Where the Ricci tensor of the image is positive, so is that of the source. -/
theorem ricciTensor_pos_of_comp (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w) {x : M} (hx : x ∈ Φ.source)
    (hpos : ∀ w : TangentSpace (𝓡 n) (Φ x), w ≠ 0 → 0 < ricciTensor h (Φ x) w w)
    (v : TangentSpace (𝓡 n) x) (hv : v ≠ 0) : 0 < ricciTensor g x v v := by
  obtain ⟨h1, h2, h3⟩ := localIsometry_chart_data hΦ hiso hx
  have e := ricci_pullback (isMetricOn_chartG g x) (isMetricOn_chartG h (Φ x))
    (chartPt_mem x) (by rw [h1]; exact chartPt_mem _) (h2.of_le (WithTop.coe_le_coe.2 le_top)) h3
    v v
  rw [h1] at e
  refine (hpos _ fun h0 => hv ?_).trans_eq e
  exact injective_fderiv_of_pullsBack (isMetricOn_chartG g x) (chartPt_mem x) h3
    (h0.trans (map_zero _).symm)

end Riemannian.Global
