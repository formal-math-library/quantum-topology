/-
Marked shadows and flat lifts of diffeomorphisms of the surface.
-/
import Canon.Lemmas.Skein.SignedHeight.FlatLift
import Canon.Lemmas.Skein.SignedHeight.Disc
import Canon.Lemmas.Diagram.MarkedRealization.Shadow
import Canon.Lemmas.Skein.MarkedReidemeister.ShadowMarks

/-!
# Marked shadows and flat lifts

The flat lift of a diffeomorphism of the surface carries curves with a marked shadow to curves
with a marked shadow: the heights of the two branches over a vertex are both kept or both
reversed, according to the sign of the determinant of the diffeomorphism in the charts, and so
is the sense in which the marked corner is swept.

* `Skein.SignedHeight.markedDir_map_eq_fderiv`: the direction of the marked half-branch of the
  image of a marked diagram.
* `Skein.SignedHeight.IsSqHeight.isMarkedShadow_flatLift`: the image of a marked shadow under
  the flat lift of a diffeomorphism of the surface.
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace Skein.SignedHeight

open Skein.Fibred Diagram Diagram.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {o : Manifold.Orientation I M} {p : M → F} {Q : M → ℝ} {W : Set F}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-- The direction of the marked half-branch of the image of a marked diagram under a smooth map
of the surface, read in a smooth chart around the image point, is the image of the direction of
the marked half-branch of the diagram under the differential of the map read in the charts. -/
theorem markedDir_map_eq_fderiv {D D₂ : MarkedDiagram J F n} (he : IsSmoothChart J e)
    (he' : IsSmoothChart J e') {Φ : F → F} {i : Fin n} {s : ℝ}
    (hΦ : ContMDiffAt J J ∞ Φ (D i s)) (hD₂ : ∀ u, D₂ i u = Φ (D i u))
    (hA : D₂.IsAhead i s ↔ D.IsAhead i s) (hy : D i s ∈ e.source)
    (hy' : Φ (D i s) ∈ e'.source) :
    D₂.markedDir e' i s =
      fderiv ℝ (fun v => e' (Φ (e.symm v))) (e (D i s)) (D.markedDir e i s) := by
  have hc : ContinuousAt (D i) s := (D.contMDiff' i).continuous.continuousAt
  have h1 : (fun u => e' (D₂ i u)) =ᶠ[𝓝 s]
      (fun v => e' (Φ (e.symm v))) ∘ fun u => e (D i u) := by
    filter_upwards [hc.preimage_mem_nhds (e.open_source.mem_nhds hy)] with u hu
    simp only [Function.comp_apply]
    rw [e.left_inv hu, hD₂]
  have h2 : DifferentiableAt ℝ (fun u => e (D i u)) s := by
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun u => e (D i u)) s :=
      (he.1.contMDiffAt (e.open_source.mem_nhds hy)).comp s (D.contMDiff' i).contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.1 h3).differentiableAt (by simp)
  have h4 : HasFDerivAt (fun v => e' (Φ (e.symm v)))
      (fderiv ℝ (fun v => e' (Φ (e.symm v))) (e (D i s))) (e (D i s)) :=
    ((he.contDiffAt_map he' hΦ hy hy').differentiableAt (by simp)).hasFDerivAt
  have h5 := (h4.comp_hasDerivAt s h2.hasDerivAt).deriv
  rw [MarkedDiagram.markedDir, MarkedDiagram.markedDir, h1.deriv_eq, h5, map_smul,
    aheadSign_eq_of_iff hA]

/-- **Marked shadows and flat lifts.**  Let the marked diagram `D` be a marked shadow of embedded
curves `c i` in the interior of `M`, and let `D₂` be the image of `D` under a diffeomorphism
`Φ` of the surface, with the marks carried along.  If `Q` is a squared height over an open set
`W` which contains the curves of `D` and of `D₂`, then `D₂` is a marked shadow of the images of
the curves `c i` under the flat lift of `Φ`. -/
theorem IsSqHeight.isMarkedShadow_flatLift (hQ : IsSqHeight J o p W Q) (Φ : F ≃ₘ⟮J, J⟯ F)
    {D D₂ : MarkedDiagram J F n} {c : Fin n → ℝ → M} (hD : D.IsMarkedShadow o p c)
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c i)) (hint : ∀ i u, I.IsInteriorPoint (c i u))
    (hinj : ∀ i j u t, c i u = c j t → SameParam i j u t) (hW : ∀ i u, D i u ∈ W)
    (hW₂ : ∀ i u, Φ (D i u) ∈ W) (hD₂ : ∀ i u, D₂ i u = Φ (D i u))
    (hA : ∀ i u, D₂.IsAhead i u ↔ D.IsAhead i u) :
    D₂.IsMarkedShadow o p fun i u => flatLift J o p Q Φ (c i u) := by
  have hpc : ∀ i u, p (c i u) = D i u := hD.1
  have hpW : ∀ i u, p (c i u) ∈ W := fun i u => by rw [hpc]; exact hW i u
  have hΦW : ∀ i u, Φ (p (c i u)) ∈ W := fun i u => by rw [hpc]; exact hW₂ i u
  refine isMarkedShadow_of_forall_exists_chart (fun i u => ?_) (fun i u => ?_) (fun i u => ?_)
    fun i j s t hst hne => ?_
  · exact (hQ.contMDiffAt_flatLift_diffeomorph Φ (hint i u) (hpW i u) (hΦW i u)).comp u (hc i u)
  · exact hQ.isInteriorPoint_flatLift Φ.contMDiff.contMDiffAt (hint i u) (hpW i u) (hΦW i u)
  · rw [hQ.proj_flatLift Φ.contMDiff.contMDiffAt (hint i u) (hpW i u) (hΦW i u), hpc, hD₂]
  · have hst' : D i s = D j t := by
      have h0 : Φ (D i s) = Φ (D j t) := by rw [← hD₂, ← hD₂, hst]
      exact Φ.injective h0
    obtain ⟨e, χ, h, hsrc, -⟩ := hQ.exists_chart_at _ (hW i s)
    obtain ⟨e', χ', h', hsrc', -⟩ := hQ.exists_chart_at _ (hW₂ i s)
    have key := hD.planeDet_mul_chartHeight_sub_pos hint hinj h.isFibreChart hst' hne hsrc
    refine ⟨e', χ', h'.isFibreChart, by rw [hD₂]; exact hsrc', ?_⟩
    set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fderiv ℝ (fun v => e' (Φ (e.symm v))) (e (D i s)) with hL
    have hdi : D₂.markedDir e' i s = L (D.markedDir e i s) :=
      markedDir_map_eq_fderiv h.isSmoothChart h'.isSmoothChart Φ.contMDiff.contMDiffAt
        (hD₂ i) (hA i s) hsrc hsrc'
    have hdj : D₂.markedDir e' j t = L (D.markedDir e j t) := by
      have := markedDir_map_eq_fderiv h.isSmoothChart h'.isSmoothChart
        (Φ := Φ) (D := D) (D₂ := D₂) (i := j) (s := t) Φ.contMDiff.contMDiffAt
        (hD₂ j) (hA j t) (hst' ▸ hsrc) (hst' ▸ hsrc')
      rw [this, hL, hst']
    -- the heights of the two branches are multiplied by the same sign
    have hheight : ∀ (k : Fin n) (u : ℝ), D k u = D i s →
        chartHeight χ' (flatLift J o p Q Φ (c k u)) =
          mapSign e e' Φ (D i s) * chartHeight χ (c k u) := by
      intro k u hku
      have hke : p (c k u) ∈ e.source := by rw [hpc, hku]; exact hsrc
      have hke' : Φ (p (c k u)) ∈ e'.source := by rw [hpc, hku]; exact hsrc'
      have hr : c k u ∈ range χ := h.isFibreChart.mem_range _ (hint k u) hke
      rw [h.flatLift_apply h' Φ.contMDiff.contMDiffAt (hint k u) hke hke',
        h'.isFibreChart.chartHeight_eq (mem_range_self _), h'.isFibreChart.fibreInv_apply,
        planeLift_add_heightLift_apply_two, h.isFibreChart.chartHeight_eq hr, hpc, hku]
    rw [hheight i s rfl, hheight j t hst'.symm, hdi, hdj, planeDet_map, ← det_eq_planeDet]
    have hσ : mapSign e e' Φ (D i s) = Real.sign L.det := rfl
    have hne0 : L.det ≠ 0 :=
      det_fderiv_map_ne_zero h.isSmoothChart h'.isSmoothChart Φ hsrc hsrc'
    rw [hσ]
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · rw [Real.sign_of_neg hneg]
      nlinarith
    · rw [Real.sign_of_pos hpos]
      nlinarith

end Skein.SignedHeight
