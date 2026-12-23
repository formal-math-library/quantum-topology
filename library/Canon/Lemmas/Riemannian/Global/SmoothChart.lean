/-
Metrics and flows in charts of the maximal atlas.
-/
import Canon.Lemmas.Manifold.EllipticPatch.Volume
import Canon.Lemmas.Riemannian.PositiveRicci.ChartInvariance

/-!
# Metrics and flows in charts of the maximal atlas

The facts about coordinate expressions of a metric that are stated for charts of the atlas hold
as well in every chart of the maximal atlas, such as normal coordinates.

* `Riemannian.chartData_of_mem_maximalAtlas`: the transition to a chart of the atlas.
* `Riemannian.ricciTensor_mfderiv_symm`: the Ricci tensor in such a chart.
* `Riemannian.IsRicciFlowOn.isFlowOn_of_mem_maximalAtlas`: a Ricci flow read in such a chart is a
  flow in coordinates.
* `Riemannian.Global.derivSq_eq_of_mem_maximalAtlas`: `|∇^k Rm|²` in such a chart.
-/

open Bundle Filter Set
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {e c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- In a chart of the maximal atlas a metric is a metric in coordinates. -/
theorem isMetricOn_chartMetric_of_mem_maximalAtlas (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) :
    IsMetricOn (chartMetric g.inner e) e.target :=
  isMetricOn_chartMetric_of_smooth g (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he)

/-- The transition from a chart of the maximal atlas to a chart of the atlas pulls the one
coordinate expression back to the other. -/
theorem chartData_of_mem_maximalAtlas (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ e.target) (hy' : e.symm y ∈ c.source) :
    ContDiffAt ℝ ∞ (c ∘ e.symm) y ∧
      PullsBackNear (chartMetric g.inner e) (chartMetric g.inner c) (c ∘ e.symm) y := by
  refine ⟨contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas hc) hy').comp y
      ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hy))), ?_⟩
  filter_upwards [e.open_target.mem_nhds hy,
    (e.symm.continuousAt (by simpa using hy)).preimage_mem_nhds (c.open_source.mem_nhds hy')]
    with z hz hz'
  intro u v
  rw [chartMetric_eq_bilinearComp g (contMDiffOn_symm_of_mem_maximalAtlas he) hc hz hz']
  rfl

/-- **The Ricci tensor in a chart of the maximal atlas.** -/
theorem ricciTensor_mfderiv_symm (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ e.target) (u v : EuclideanSpace ℝ (Fin n)) :
    ricciTensor g (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y u) (mfderiv (𝓡 n) (𝓡 n) e.symm y v) =
      ricci (chartMetric g.inner e) y u v := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) (e.symm y)
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ _
  have hx : e.symm y ∈ c.source := mem_chart_source _ _
  obtain ⟨hτ, hp⟩ := chartData_of_mem_maximalAtlas g he hc hy hx
  have hd : ∀ w : EuclideanSpace ℝ (Fin n), fderiv ℝ (c ∘ e.symm) y w =
      mfderiv (𝓡 n) (𝓡 n) c (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y w) := fun w => by
    rw [← mfderiv_eq_fderiv, mfderiv_comp y (mdifferentiableAt_atlas hc hx)
      (((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
        (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp))]
    rfl
  rw [ricciTensor_eq_ricci g hc hx]
  refine Eq.trans ?_ (ricci_pullback (isMetricOn_chartMetric_of_mem_maximalAtlas g he)
    (isMetricOn_chartMetric g hc) hy (c.map_source hx) (hτ.of_le (WithTop.coe_le_coe.2 le_top))
    hp u v)
  rw [hd, hd]
  rfl

/-- In a chart of the maximal atlas a Ricci flow is a Ricci flow in coordinates. -/
theorem IsRicciFlowOn.isFlowOn_of_mem_maximalAtlas
    {G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ} (h : IsRicciFlowOn G I)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) :
    Coord.IsFlowOn (fun t => chartMetric (G t).inner e) I e.target where
  isMetricOn t := isMetricOn_chartMetric_of_mem_maximalAtlas (G t) he
  contDiffOn := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    set c := chartAt (EuclideanSpace ℝ (Fin n)) (e.symm y)
    have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ _
    set W := e.target ∩ e.symm ⁻¹' c.source
    have hW : IsOpen W := e.symm.isOpen_inter_preimage c.open_source
    have hτ : ContDiffOn ℝ ∞ (c ∘ e.symm) W := fun z hz =>
      (chartData_of_mem_maximalAtlas (G t) he hc hz.1 hz.2).1.contDiffWithinAt
    set τ := c ∘ e.symm
    have hmap : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => (p.1, τ p.2)) (I ×ˢ W) :=
      ContDiffOn.prodMk contDiffOn_fst
        (ContDiffOn.comp (g := τ) (t := W) hτ contDiffOn_snd fun p hp => hp.2)
    have h0 := h.contDiffOn_chartMetric c hc
    have hm : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin n) => (p.1, τ p.2)) (I ×ˢ W)
        (I ×ˢ c.target) := fun p hp => ⟨hp.1, c.map_source hp.2.2⟩
    have hG := h0.comp hmap hm
    simp only [Function.comp_def] at hG
    have hA : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => fderiv ℝ τ p.2)
        (I ×ˢ W) :=
      ContDiffOn.comp (g := fderiv ℝ τ) (t := W) (hτ.fderiv_of_isOpen hW (m := ∞) (by simp))
        contDiffOn_snd fun p hp => hp.2
    have hB : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        (chartMetric (G p.1).inner c (τ p.2)).bilinearComp
          (fderiv ℝ τ p.2) (fderiv ℝ τ p.2)) (I ×ˢ W) :=
      contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v =>
        (hG.clm_apply (hA.clm_apply (g := fun _ => u) contDiffOn_const)).clm_apply
          (hA.clm_apply (g := fun _ => v) contDiffOn_const)
    refine ((hB.congr fun p hp => ?_) (t, y) ⟨ht, hy, mem_chart_source _ _⟩).mono_of_mem_nhdsWithin
      ?_
    · exact chartMetric_eq_bilinearComp (G p.1) (contMDiffOn_symm_of_mem_maximalAtlas he) hc
        hp.2.1 hp.2.2
    · rw [nhdsWithin_prod_eq]
      exact prod_mem_prod self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds ⟨hy, mem_chart_source _ _⟩))
  hasDerivWithinAt t ht y hy i j := by
    have hd := h.hasDerivWithinAt_inner t ht (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y (Coord.vec i))
      (mfderiv (𝓡 n) (𝓡 n) e.symm y (Coord.vec j))
    rw [show ricciTensor (G t) (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y (Coord.vec i))
      (mfderiv (𝓡 n) (𝓡 n) e.symm y (Coord.vec j)) = Coord.ric (chartMetric (G t).inner e) i j y
      from (ricciTensor_mfderiv_symm (G t) he hy _ _).trans rfl] at hd
    exact hd

namespace Global

/-- **The function `|∇^k Rm|²` may be computed in any chart of the maximal atlas.** -/
theorem derivSq_eq_of_mem_maximalAtlas (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {x : M}
    (hx : x ∈ e.source) (k : ℕ) :
    derivSq g k x = Coord.derivSq (chartMetric g.inner e) k (e x) := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ _
  have hy := e.map_source hx
  have hxc : e.symm (e x) ∈ c.source := by
    rw [e.left_inv hx]
    exact mem_chart_source _ x
  obtain ⟨hτ, hp⟩ := chartData_of_mem_maximalAtlas g he hc hy hxc
  have h := Coord.derivSq_pullback (isMetricOn_chartMetric_of_mem_maximalAtlas g he)
    (isMetricOn_chartMetric g hc) hy (c.map_source hxc) (hτ.of_le (WithTop.coe_le_coe.2 le_top))
    hp k
  rw [h, Function.comp_apply, e.left_inv hx]
  rfl

end Global

end Riemannian
