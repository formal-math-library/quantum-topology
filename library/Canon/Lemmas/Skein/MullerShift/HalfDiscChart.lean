/-
A small oriented half-disc at a boundary point of a surface.
-/
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Skein.Relative.EndNormal.Chart
import Canon.Lemmas.Skein.StatedInsertion
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.PlaneMaps

/-!
# Oriented half-discs at boundary points

Every boundary point `x₀` of an oriented surface is the centre of an oriented half-disc with
values in a given neighbourhood of `x₀`: compose the inverse of a chart at `x₀` with a small
compression of the half-plane, and, if this reverses the orientation, with the reflection
`(x₀, x₁) ↦ (x₀, -x₁)` of the half-plane.  The image of the open square of half-side `2` is then
open.

## Main statements

* `Skein.exists_isOrientedHalfDisc_extChartAt`: the oriented half-disc, in the chart at the point;
* `Skein.exists_isOrientedHalfDisc_subset`: the oriented half-disc.
-/

open scoped Manifold ContDiff Topology
open Set Module

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **An oriented half-disc in the chart at a boundary point.**  At a boundary point `x₀` of an
oriented surface and for a neighbourhood `W` of `x₀` there is an oriented half-disc with centre `x₀`
and values in `W` which carries the open square of half-side `2` onto an open set.  On this square
it is the inverse of the chart at `x₀` after a dilation, or after a dilation and the reflection of
the half-plane. -/
theorem exists_isOrientedHalfDisc_extChartAt (o : Manifold.Orientation (𝓡∂ 2) S) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) {W : Set S} (hW : W ∈ 𝓝 x₀) :
    ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ ∧ ψ 0 = x₀ ∧ range ψ ⊆ W ∧
      IsOpen (ψ '' {x | ∀ k, |x.val k| < 2}) ∧
      ∃ δ ε : ℝ, 0 < δ ∧ |ε| = 1 ∧ ∀ x : EuclideanHalfSpace 2, (∀ k, |x.val k| < 2) →
        extChartAt (𝓡∂ 2) x₀ (ψ x) - extChartAt (𝓡∂ 2) x₀ x₀ =
          δ • !₂[x.val 0, ε * x.val 1] := by
  set c := chartAt (EuclideanHalfSpace 2) x₀ with hc
  have hmem : x₀ ∈ c.source := mem_chart_source _ _
  have hfront : ∀ y : EuclideanHalfSpace 2, y ∈ c.target →
      (c.symm y ∈ (𝓡∂ 2).boundary S ↔ y.val 0 = 0) := fun y hy => by
    rw [mem_boundary_iff_extChartAt (x₀ := x₀) (c.map_target hy)]
    show (𝓡∂ 2) (c (c.symm y)) ∉ _ ↔ _
    rw [c.right_inv hy, interior_range_modelWithCornersEuclideanHalfSpace]
    show ¬0 < y.val 0 ↔ y.val 0 = 0
    exact ⟨fun h => le_antisymm (not_lt.1 h) y.2, fun h => h.not_gt⟩
  set v₀ := (c x₀).val with hv₀
  have hv0 : v₀ 0 = 0 := (hfront _ (c.map_source hmem)).1 (by rwa [c.left_inv hmem])
  have hnh : c.target ∩ c.symm ⁻¹' W ∈ 𝓝 (c x₀) := by
    refine Filter.inter_mem (c.open_target.mem_nhds (c.map_source hmem))
      ((c.continuousAt_symm (c.map_source hmem)).preimage_mem_nhds ?_)
    rwa [c.left_inv hmem]
  obtain ⟨t, ht, hts⟩ := (mem_nhds_subtype _ (c x₀) _).1 hnh
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
  set δ := ε / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  let g : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun x =>
    ⟨v₀ + δ • planeCompress x.1, by
      show 0 ≤ v₀ 0 + δ * (halfDiscCompress x).val 0
      rw [hv0, zero_add]
      exact mul_nonneg hδ0.le (halfDiscCompress x).2⟩
  have hgval : ∀ x k, (g x).val k = v₀ k + δ * (halfDiscCompress x).val k := fun x k => rfl
  have hgmem : ∀ x, g x ∈ c.target ∩ c.symm ⁻¹' W := by
    intro x
    refine hts (hεt ?_)
    rw [Metric.mem_ball, dist_eq_norm]
    show ‖v₀ + δ • planeCompress x.1 - v₀‖ < ε
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    have h := halfDiscCompress_mem_standardHalfDisc x
    have h0 := abs_le.1 (h 0)
    have h1 := abs_le.1 (h 1)
    simp only [halfDiscCompress] at h0 h1
    have hn : √(‖planeCompress x.1 0‖ ^ 2 + ‖planeCompress x.1 1‖ ^ 2) < 8 := by
      rw [Real.sqrt_lt' (by norm_num), Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith
    calc δ * _ < δ * 8 := mul_lt_mul_of_pos_left hn hδ0
      _ = ε := by rw [hδ]; ring
  have hgc : Continuous g :=
    (continuous_const.add ((contDiff_planeCompress.continuous.comp
      continuous_subtype_val).const_smul δ)).subtype_mk _
  have hgdiff : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => v₀ + δ • planeCompress y :=
    contDiff_const.add (contDiff_planeCompress.const_smul δ)
  have hgmodel : ∀ y ∈ range (𝓡∂ 2), (𝓡∂ 2) (g ((𝓡∂ 2).symm y)) = v₀ + δ • planeCompress y := by
    rintro _ ⟨x, rfl⟩
    rw [(𝓡∂ 2).left_inv]
    rfl
  have hgs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ g := by
    rw [Manifold.contMDiff_modelSpace_iff]
    exact hgdiff.contDiffOn.congr fun y hy => hgmodel y hy
  have hgpres : halfPlaneOrientation.Preserves halfPlaneOrientation g := by
    refine (Manifold.Orientation.preserves_ofModel_iff _ hgc (hgdiff.differentiable (by simp))
      hgmodel).2 fun x => ?_
    rw [fderiv_const_add, show (fun y => δ • planeCompress y) = δ • planeCompress from rfl,
      fderiv_const_smul ((contDiff_planeCompress.differentiable (by simp)) _),
      ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace_fin]
    exact mul_pos (pow_pos hδ0 _) (det_fderiv_planeCompress_pos _)
  have hginj : Function.Injective g := fun x y h => injective_halfDiscCompress
    (PuncturedHalfPlane.ext_val (mul_left_cancel₀ hδ0.ne' (add_left_cancel
      (congrArg (fun z => z.val 0) h))) (mul_left_cancel₀ hδ0.ne' (add_left_cancel
      (congrArg (fun z => z.val 1) h))))
  let φ : EuclideanHalfSpace 2 → S := fun x => c.symm (g x)
  have hφs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ φ :=
    contMDiffOn_chart_symm.comp_contMDiff hgs fun x => (hgmem x).1
  have hφd : ∀ x, Function.Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x) := fun x => by
    have hcd := mdifferentiable_chart (I := 𝓡∂ 2) x₀
    rw [show φ = c.symm ∘ g from rfl, mfderiv_comp x (hcd.mdifferentiableAt_symm (hgmem x).1)
      (hgs.mdifferentiableAt (by simp))]
    exact (hcd.symm.mfderiv_bijective (hgmem x).1).comp
      (Surface.AnnulusExtension.bijective_mfderiv_of_preserves hgpres x)
  have hφb : ∀ x, φ x ∈ (𝓡∂ 2).boundary S ↔ x.val 0 = 0 := by
    intro x
    rw [hfront _ (hgmem x).1, hgval, hv0, zero_add, mul_eq_zero, or_iff_right hδ0.ne',
      halfDiscCompress_val]
    have h00 : scaledCompress 0 (2 / 3) 1 0 = 0 :=
      scaledCompress_of_abs_le (by norm_num) one_pos (by norm_num)
    exact ⟨fun h => (strictMono_scaledCompress (m := 0) (w := 2 / 3) (ε := 1) (by norm_num)
      one_pos).injective (h.trans h00.symm), fun h => by rw [h, h00]⟩
  have hφi : Function.Injective φ := fun x y h =>
    hginj (c.symm.injOn (hgmem x).1 (hgmem y).1 h)
  have hφ0 : φ 0 = x₀ := by
    have h0 : g 0 = c x₀ := by
      refine Subtype.ext ?_
      ext k
      have hz : ∀ k, (0 : EuclideanHalfSpace 2).val k = 0 := fun k => rfl
      rw [hgval, halfDiscCompress_of_abs_le fun k => by rw [hz]; norm_num, hz]
      simp [hv₀]
    simp only [φ, h0, c.left_inv hmem]
  have hφo : IsOpen (φ '' {x | ∀ k, |x.val k| < 2}) := by
    have himg : g '' {x | ∀ k, |x.val k| < 2} = {y | ∀ k, |y.val k - v₀ k| < 2 * δ} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩ k
        rw [hgval, halfDiscCompress_of_abs_le fun k => (hx k).le, add_sub_cancel_left, abs_mul,
          abs_of_pos hδ0, mul_comm]
        exact mul_lt_mul_of_pos_right (hx k) hδ0
      · intro hy
        have hz : ∀ k, |δ⁻¹ * (y.val k - v₀ k)| < 2 := fun k => by
          rw [abs_mul, abs_of_pos (inv_pos.2 hδ0), inv_mul_lt_iff₀ hδ0, mul_comm]
          exact hy k
        refine ⟨⟨δ⁻¹ • (y.val - v₀), ?_⟩, hz, Subtype.ext ?_⟩
        · simp only [PiLp.smul_apply, PiLp.sub_apply, hv0, sub_zero, smul_eq_mul]
          exact mul_nonneg (inv_pos.2 hδ0).le y.2
        · ext k
          rw [hgval, halfDiscCompress_of_abs_le fun k => (hz k).le]
          show v₀ k + δ * (δ⁻¹ * (y.val k - v₀ k)) = _
          field_simp
          ring
    rw [show φ = c.symm ∘ g from rfl, image_comp, himg]
    refine c.isOpen_image_symm_of_subset_target ?_ ?_
    · simp only [ofPred_forall]
      refine isOpen_iInter_of_finite fun k => isOpen_lt ?_ continuous_const
      exact continuous_abs.comp (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) k).comp
        continuous_subtype_val).sub continuous_const)
    · rw [← himg]
      rintro _ ⟨x, -, rfl⟩
      exact (hgmem x).1
  let R : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun x =>
    ⟨WithLp.toLp 2 fun k => if k = 0 then x.val 0 else -x.val k, x.2⟩
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y => WithLp.toLp 2 fun k => if k = 0 then y 0 else -y k
        map_add' := fun y z => by ext k; fin_cases k <;> simp [add_comm]
        map_smul' := fun r y => by ext k; fin_cases k <;> simp }
  have hRmodel : ∀ y ∈ range (𝓡∂ 2), (𝓡∂ 2) (R ((𝓡∂ 2).symm y)) = L y := by
    rintro _ ⟨x, rfl⟩
    rw [(𝓡∂ 2).left_inv]
    rfl
  have hRs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ R := by
    rw [Manifold.contMDiff_modelSpace_iff]
    exact L.contDiff.contDiffOn.congr fun y hy => hRmodel y hy
  have hRpres : ∀ x, halfPlaneOrientation.PreservesAt (-halfPlaneOrientation) R x := fun x => by
    refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
      ((Manifold.mfderiv_modelSpace_of_eqOn hRs.continuous.continuousAt L.differentiableAt
        hRmodel).2.trans L.fderiv) ?_
    rw [HalfPlaneBoundary.det_eq]
    simp [L]
  have hRR : ∀ x, R (R x) = x := fun x =>
    PuncturedHalfPlane.ext_val (by simp [R]) (by simp [R])
  have hRbox : R '' {x | ∀ k, |x.val k| < 2} = {x | ∀ k, |x.val k| < 2} := by
    have h : ∀ x k, |(R x).val k| = |x.val k| := fun x k => by
      fin_cases k <;> simp [R]
    ext y
    exact ⟨fun ⟨x, hx, he⟩ k => by rw [← he, h]; exact hx k,
      fun hy => ⟨R y, fun k => by rw [h]; exact hy k, hRR y⟩⟩
  have hpc : IsPreconnected (univ : Set (EuclideanHalfSpace 2)) := by
    have : Convex ℝ (range (𝓡∂ 2)) := (𝓡∂ 2).convex_range
    exact (𝓡∂ 2).isClosedEmbedding.isInducing.isPreconnected_image.1
      (by rw [image_univ]; exact this.isPreconnected)
  have hrange : range φ ⊆ W := by
    rintro _ ⟨x, rfl⟩
    exact (hgmem x).2
  have hφc : ∀ x : EuclideanHalfSpace 2, (∀ k, |x.val k| < 2) →
      extChartAt (𝓡∂ 2) x₀ (φ x) - extChartAt (𝓡∂ 2) x₀ x₀ = δ • x.val := fun x hx => by
    show (c (c.symm (g x))).val - v₀ = _
    rw [c.right_inv (hgmem x).1]
    ext k
    rw [PiLp.sub_apply, hgval, halfDiscCompress_of_abs_le fun k => (hx k).le, add_sub_cancel_left]
    rfl
  rcases Manifold.Orientation.preservesAt_or_neg halfPlaneOrientation o (hφd 0) with h | h
  · exact ⟨φ, ⟨hφs, fun x => h.of_isPreconnected hpc (fun y _ => hφs.contMDiffAt.of_le (by simp))
      (fun y _ => hφd y) (mem_univ _) (mem_univ x), hφi.injOn, hφb⟩, hφ0, hrange, hφo, δ, 1, hδ0,
      abs_one, fun x hx => (hφc x hx).trans <| congrArg (δ • ·) <| show x.val = _ by
        ext k
        fin_cases k <;> simp⟩
  · have hneg : ∀ x, (-halfPlaneOrientation).PreservesAt o φ x := fun x =>
      (h.of_isPreconnected hpc (fun y _ => hφs.contMDiffAt.of_le (by simp))
        (fun y _ => hφd y) (mem_univ _) (mem_univ x)).of_neg_right
    refine ⟨φ ∘ R, ⟨hφs.comp hRs, fun x => (hneg (R x)).comp (hRpres x)
      (hφs.mdifferentiableAt (by simp)) (hRs.mdifferentiableAt (by simp)),
      (hφi.comp fun a b e => by rw [← hRR a, e, hRR]).injOn, fun x => (hφb (R x)).trans
        (by simp [R])⟩, ?_, (range_comp_subset_range R φ).trans hrange, ?_, δ, -1, hδ0,
        by simp, fun x hx => (hφc (R x) (hRbox.subset ⟨x, hx, rfl⟩)).trans <|
          congrArg (δ • ·) <| show (R x).val = _ by
            ext k
            fin_cases k <;> simp [R]⟩
    · rw [Function.comp_apply, show R 0 = 0 from PuncturedHalfPlane.ext_val rfl
        (show -(0 : ℝ) = 0 from neg_zero), hφ0]
    · rwa [image_comp, hRbox]

/-- **An oriented half-disc at a boundary point.**  At a boundary point `x₀` of an oriented
surface and for a neighbourhood `W` of `x₀` there is an oriented half-disc with centre `x₀` and
values in `W` which carries the open square of half-side `2` onto an open set. -/
theorem exists_isOrientedHalfDisc_subset (o : Manifold.Orientation (𝓡∂ 2) S) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) {W : Set S} (hW : W ∈ 𝓝 x₀) :
    ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ ∧ ψ 0 = x₀ ∧ range ψ ⊆ W ∧
      IsOpen (ψ '' {x | ∀ k, |x.val k| < 2}) := by
  obtain ⟨ψ, hψ, h0, hr, ho, -⟩ := exists_isOrientedHalfDisc_extChartAt o hx₀ hW
  exact ⟨ψ, hψ, h0, hr, ho⟩

end Skein

end
