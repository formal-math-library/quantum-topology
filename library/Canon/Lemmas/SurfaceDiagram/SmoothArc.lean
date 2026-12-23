/-
Local models of smooth embedded arcs on a surface with boundary.
-/
import Canon.Lemmas.Diagram.MarkedImage
import Canon.Lemmas.SurfaceDiagram.HalfPlane
import Canon.Lemmas.Manifold.PointsInto
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.Skein.EndNormal.Coords
import Canon.Lemmas.Tangle.MorsePieces.Real

/-!
# Local models of smooth embedded arcs

A link diagram on a surface is recorded by its image, which near each of its points is a smooth
arc, a crossing, or the end of an arc on the boundary (`Skein.SurfaceDiagram.IsArcAt`,
`IsCrossingAt`, `IsEndAt`).  This file shows that the image of a smooth embedded parametrised
arc has these local models: it is an arc near each of its points in the interior of the surface,
and the end of an arc at an end point on the boundary at which it is transverse to the boundary.

## Main results

* `Skein.SurfaceDiagram.hasDerivWithinAt_extChartAt_comp`: the velocity of a curve on a
  manifold, read in the chart around its point.
* `Skein.SurfaceDiagram.isArcAt_image_Icc`: the image of a segment under a smooth injective map
  is an arc near each point of non-zero velocity which has its parameter inside the segment and
  is an interior point of the surface.
* `Skein.SurfaceDiagram.isEndAt_of_hasDerivWithinAt`: a curve which leaves the boundary
  transversally is the end of an arc at its starting point.
* `Skein.SurfaceDiagram.isEndAt_image_Icc`: the image of a segment under a smooth injective map
  is the end of an arc at each of its two end points which lies on the boundary and at which the
  velocity is not tangent to the boundary.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The velocity within a set of a curve on a manifold, read in the chart around its point. -/
theorem hasDerivWithinAt_extChartAt_comp {γ : ℝ → F} {s : Set ℝ} {t : ℝ}
    (h : MDifferentiableWithinAt 𝓘(ℝ, ℝ) J γ s t) :
    HasDerivWithinAt (fun τ => (extChartAt J (γ t) (γ τ) : E))
      ((mfderivWithin 𝓘(ℝ, ℝ) J γ s t : ℝ →L[ℝ] E) (1 : ℝ)) s t := by
  have h1 := h.hasMFDerivWithinAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, ModelWithCorners.range_eq_univ, id_eq,
    preimage_id, inter_univ] at h1
  have h2 : HasFDerivWithinAt (fun τ : ℝ => (extChartAt J (γ t) (γ τ) : E))
      (mfderivWithin 𝓘(ℝ, ℝ) J γ s t : ℝ →L[ℝ] E) s t := h1
  exact HasFDerivWithinAt.hasDerivWithinAt (𝕜 := ℝ) (F := E) h2

end Chart

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The image of a compact set of parameters away from a parameter `t` under a map which is
continuous and injective on a segment is a closed set that does not contain the point of
parameter `t`. -/
theorem isClosed_image_diff_and_notMem [T2Space F] {γ : ℝ → F} {a b : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b)
    {U : Set ℝ} (hU : IsOpen U) (htU : t ∈ U) :
    IsClosed (γ '' (Icc a b \ U)) ∧ γ t ∉ γ '' (Icc a b \ U) := by
  have hc : IsCompact (Icc a b \ U) := isCompact_Icc.diff hU
  refine ⟨(hc.image_of_continuousOn (hγ.mono sdiff_subset)).isClosed, ?_⟩
  rintro ⟨τ, hτ, hτt⟩
  exact hτ.2 (hinj hτ.1 ht hτt ▸ htU)

/-- **The local form of an embedded arc at an interior point.**  Let `γ` be a curve on a
Hausdorff surface which is smooth and injective on a segment.  At a parameter `t` inside the
segment at which the velocity does not vanish and whose point is an interior point of the
surface, the image of the segment is an arc near the point `γ t`. -/
theorem isArcAt_image_Icc [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] {γ : ℝ → F} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc a b)) (hinj : InjOn γ (Icc a b)) {t : ℝ}
    (ht : t ∈ Ioo a b) (hd : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc a b) t ≠ 0)
    (hint : (𝓡∂ 2).IsInteriorPoint (γ t)) : IsArcAt (γ '' Icc a b) (γ t) := by
  have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hmem : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  set c := chartAt (EuclideanHalfSpace 2) (γ t) with hc
  -- a symmetric interval of parameters whose points lie in the chart
  have hcont : ContinuousAt γ t := (hγ.continuousOn t htI).continuousAt hmem
  have hnhds : Ioo a b ∩ γ ⁻¹' c.source ∈ 𝓝 t :=
    Filter.inter_mem (Ioo_mem_nhds ht.1 ht.2)
      (hcont.preimage_mem_nhds (c.open_source.mem_nhds (mem_chart_source _ (γ t))))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hsub : ∀ τ ∈ Ioo (-ε) ε, t + τ ∈ Ioo a b ∩ γ ⁻¹' c.source := by
    intro τ hτ
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
    exact abs_lt.2 hτ
  -- the curve read in the chart
  set α : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ => extChartAt (𝓡∂ 2) (γ t) (γ (t + τ)) with hα
  have h1 : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (extChartAt (𝓡∂ 2) (γ t))
      c.source := contMDiffOn_extChartAt
  have h2 : ContDiffOn ℝ ∞ (extChartAt (𝓡∂ 2) (γ t) ∘ γ) (Icc a b ∩ γ ⁻¹' c.source) :=
    (h1.comp (hγ.mono inter_subset_left) fun x hx => hx.2).contDiffOn
  have hαs : ContDiffOn ℝ ∞ α (Ioo (-ε) ε) :=
    h2.comp (contDiff_const.add contDiff_id).contDiffOn fun τ hτ =>
      ⟨Ioo_subset_Icc_self (hsub τ hτ).1, (hsub τ hτ).2⟩
  -- its velocity
  set v : EuclideanSpace ℝ (Fin 2) :=
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc a b) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (1 : ℝ)
    with hv
  have hv0 : v ≠ 0 := fun h0 => hd (ContinuousLinearMap.ext_ring h0)
  have hdα : HasDerivAt α v 0 := by
    have h3 := (hasDerivWithinAt_extChartAt_comp
      ((hγ t htI).mdifferentiableWithinAt (by simp))).hasDerivAt hmem
    have h4 : HasDerivAt (fun τ => extChartAt (𝓡∂ 2) (γ t) (γ τ)) v (t + 0) := by
      rw [add_zero]
      exact h3
    exact h4.comp_const_add t 0
  have hβ : ContDiffOn ℝ ∞ (fun τ : ℝ => τ • (!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2)))
      (Ioo (-ε) ε) := (contDiff_id.smul contDiff_const).contDiffOn
  have hdβ : deriv (fun τ : ℝ => τ • (!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2))) 0 =
      !₂[-v 1, v 0] := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2))).deriv
    rwa [one_smul] at this
  have hα0 : α 0 = extChartAt (𝓡∂ 2) (γ t) (γ t) := by
    show extChartAt (𝓡∂ 2) (γ t) (γ (t + 0)) = _
    rw [add_zero]
  have hli : LinearIndependent ℝ
      ![deriv α 0, deriv (fun τ : ℝ => τ • (!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2))) 0] := by
    rw [hdα.deriv, hdβ]
    exact Diagram.MarkedDiagram.linearIndependent_rotate hv0
  obtain ⟨e, δ, hδ, hδε, he, hch⟩ := exists_isSmoothChart_of_transversal hint hε hαs hβ hα0
    (zero_smul ℝ _) hli
  have ha : ∀ τ, |τ| < δ → γ (t + τ) ∈ γ '' Icc a b ∧ γ (t + τ) ∈ e.source ∧
      e (γ (t + τ)) = !₂[τ, 0] := by
    intro τ hτ
    have hτ' : τ ∈ Ioo (-ε) ε :=
      ⟨by linarith [(abs_lt.1 hτ).1], lt_of_lt_of_le (abs_lt.1 hτ).2 hδε⟩
    refine ⟨mem_image_of_mem γ (Ioo_subset_Icc_self (hsub τ hτ').1), ?_⟩
    refine hch _ (hsub τ hτ').2 τ 0 hτ (by simpa using hδ) ?_
    show _ = _ + (0 : ℝ) • (!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2))
    rw [zero_smul, add_zero]
  -- near the point the arc is the piece of parameters near `t`
  obtain ⟨hcl, hnot⟩ := isClosed_image_diff_and_notMem hγ.continuousOn hinj htI
    (isOpen_Ioo (a := t - δ) (b := t + δ)) ⟨by linarith, by linarith⟩
  refine isArcAt_of_chart he hδ (a := fun τ => γ (t + τ)) ?_ ha hcl.isOpen_compl hnot ?_
  · show γ (t + 0) = γ t
    rw [add_zero]
  · rintro q ⟨⟨τ, hτ, rfl⟩, hqN⟩
    have hτ' : τ ∈ Ioo (t - δ) (t + δ) := by
      by_contra hcon
      exact hqN (mem_image_of_mem γ ⟨hτ, hcon⟩)
    refine ⟨τ - t, abs_lt.2 ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩, ?_⟩
    show γ τ = γ (t + (τ - t))
    rw [add_sub_cancel]

/-- **The local form of a curve that leaves the boundary transversally.**  Let `a` be a curve on
a surface which is smooth on a segment `[0, ε]` and starts at a boundary point `p`, where its
velocity `v`, read in the chart around `p`, is not tangent to the boundary: `v 0 ≠ 0`.  A set `K`
which contains the curve and which near `p` consists of points `a τ` with `τ` as small as we
please is the end of an arc near `p`. -/
theorem isEndAt_of_hasDerivWithinAt [IsManifold (𝓡∂ 2) ∞ F] {a : ℝ → F} {ε : ℝ} (hε : 0 < ε)
    (ha : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ a (Icc 0 ε)) {p : F} (hp : a 0 = p)
    (hb : (𝓡∂ 2).IsBoundaryPoint p) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : HasDerivWithinAt (fun τ => extChartAt (𝓡∂ 2) p (a τ)) v (Icc 0 ε) 0) (hv0 : v 0 ≠ 0)
    {K : Set F} (hK : a '' Icc 0 ε ⊆ K)
    (hKN : ∀ η > 0, ∃ N : Set F, IsOpen N ∧ p ∈ N ∧ K ∩ N ⊆ a '' Ico 0 η) :
    IsEndAt K p := by
  subst hp
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) ε := ⟨le_rfl, hε.le⟩
  set c := chartAt (EuclideanHalfSpace 2) (a 0) with hc
  -- a segment of parameters whose points lie in the chart
  have hev : ∀ᶠ τ in 𝓝[Icc (0 : ℝ) ε] 0, a τ ∈ c.source :=
    (ha.continuousOn 0 h00).eventually (c.open_source.mem_nhds (mem_chart_source _ (a 0)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  set ε₁ : ℝ := min (ρ / 2) ε with hε₁def
  have hε₁ : 0 < ε₁ := lt_min (by positivity) hε
  have hsub : Icc (0 : ℝ) ε₁ ⊆ Icc (0 : ℝ) ε := Icc_subset_Icc le_rfl (min_le_right _ _)
  have hsrc : ∀ τ ∈ Icc (0 : ℝ) ε₁, a τ ∈ c.source := by
    intro τ hτ
    refine hball ?_ (hsub hτ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
    linarith [hτ.2, min_le_left (ρ / 2) ε]
  have h0ε₁ : (0 : ℝ) ∈ Icc (0 : ℝ) ε₁ := ⟨le_rfl, hε₁.le⟩
  -- the curve read in the chart
  set α : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ => extChartAt (𝓡∂ 2) (a 0) (a τ) with hα
  have hαs : ContDiffOn ℝ ∞ α (Icc 0 ε₁) :=
    ((contMDiffOn_extChartAt (I := 𝓡∂ 2) (x := a 0) (n := ∞)).comp (ha.mono hsub)
      hsrc).contDiffOn
  obtain ⟨X, hX, hXe⟩ := KRel.exists_contDiff_extension_Icc hε₁
    ((contDiff_euclideanCoord 0).comp_contDiffOn hαs)
  obtain ⟨Y, hY, hYe⟩ := KRel.exists_contDiff_extension_Icc hε₁
    ((contDiff_euclideanCoord 1).comp_contDiffOn hαs)
  have hXα : ∀ τ ∈ Icc (0 : ℝ) ε₁, X τ = α τ 0 := hXe
  have hYα : ∀ τ ∈ Icc (0 : ℝ) ε₁, Y τ = α τ 1 := hYe
  have hX0 : X 0 = 0 := by
    rw [hXα 0 h0ε₁]
    exact (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
      (mem_chart_source _ (a 0))).1 hb
  have hαnn : ∀ q : F, 0 ≤ extChartAt (𝓡∂ 2) (a 0) q 0 := by
    intro q
    have h : extChartAt (𝓡∂ 2) (a 0) q ∈ Set.range (𝓡∂ 2) := Set.mem_range_self _
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    exact h
  have hXnn : ∀ τ ∈ Icc (0 : ℝ) ε₁, 0 ≤ X τ := fun τ hτ => by
    rw [hXα τ hτ]
    exact hαnn _
  have hdX : deriv X 0 = v 0 := by
    have h1 : HasDerivWithinAt α v (Icc 0 ε₁) 0 := hv.mono hsub
    have h2 : HasDerivWithinAt (fun τ => α τ 0) (v 0) (Icc 0 ε₁) 0 :=
      (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 h1
    have h3 : HasDerivWithinAt X (v 0) (Icc 0 ε₁) 0 :=
      h2.congr (fun τ hτ => hXα τ hτ) (hXα 0 h0ε₁)
    exact ((uniqueDiffOn_Icc hε₁ 0 h0ε₁).eq_deriv _
      (hX.differentiable (by simp) 0).hasDerivAt.hasDerivWithinAt h3)
  -- an interval on which the first coordinate has no critical point
  have hcont : Continuous (deriv X) := hX.continuous_deriv (by simp)
  have hne : ∀ᶠ x in 𝓝 (0 : ℝ), deriv X x ≠ 0 :=
    hcont.continuousAt.eventually_ne (by rw [hdX]; exact hv0)
  obtain ⟨ρ', hρ', hball'⟩ := Metric.eventually_nhds_iff.1 hne
  set r : ℝ := min ρ' ε₁ with hrdef
  have hr : 0 < r := lt_min hρ' hε₁
  have hrε₁ : r ≤ ε₁ := min_le_right _ _
  have hreg : ∀ x ∈ Ioo (-r) r, deriv X x ≠ 0 := by
    intro x hx
    apply hball'
    rw [Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le (abs_lt.2 hx) (min_le_left _ _)
  have hrI : r ∈ Icc (0 : ℝ) ε₁ := ⟨hr.le, hrε₁⟩
  have hmono : StrictMonoOn X (Icc (-r) r) := by
    rcases MorsePieces.strictMonoOn_or_strictAntiOn hX hreg with hm | hm
    · exact hm
    · exfalso
      have h1 : X r < X 0 := hm ⟨by linarith, hr.le⟩ ⟨by linarith, le_rfl⟩ hr
      linarith [hXnn r hrI]
  have hXneg : X (-r) < 0 := by
    rw [← hX0]
    exact hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, hr.le⟩ (by linarith)
  have hXpos : 0 < X r := by
    rw [← hX0]
    exact hmono ⟨by linarith, hr.le⟩ ⟨by linarith, le_rfl⟩ hr
  have hmin : min (X (-r)) (X r) = X (-r) := min_eq_left (by linarith)
  have hmax : max (X (-r)) (X r) = X r := max_eq_right (by linarith)
  -- the inverse of the first coordinate
  set h : ℝ → ℝ := Function.invFunOn X (Ioo (-r) r) with hh
  have hhs : ContDiffOn ℝ ∞ h (Ioo (X (-r)) (X r)) := by
    have := MorsePieces.contDiffOn_invFunOn hX (by linarith : -r < r) hreg
    rwa [hmin, hmax] at this
  have hhX : ∀ τ ∈ Ioo (-r) r, h (X τ) = τ := fun τ hτ => MorsePieces.invFunOn_apply hX hreg hτ
  have hex : ∀ x ∈ Ioo (X (-r)) (X r), ∃ τ ∈ Ioo (-r) r, X τ = x := by
    intro x hx
    refine MorsePieces.exists_mem_Ioo_eq hX (by linarith : -r < r) hreg ?_
    rwa [hmin, hmax]
  have hhW : ∀ x ∈ Ioo (X (-r)) (X r), h x ∈ Ioo (-r) r := by
    intro x hx
    obtain ⟨τ, hτ, rfl⟩ := hex x hx
    rwa [hhX τ hτ]
  -- the shear that straightens the curve
  have hf : ContDiffOn ℝ ∞ (Y ∘ h) (Ioo (X (-r)) (X r)) :=
    hY.comp_contDiffOn hhs
  have hU : IsOpen {u : EuclideanSpace ℝ (Fin 2) | u 0 ∈ Ioo (X (-r)) (X r)} :=
    isOpen_Ioo.preimage (by fun_prop)
  set g := graphChart 0 (Y ∘ h) 0 isOpen_Ioo hf hU (fun x hx => hx) with hg
  have hg0 : ∀ y ∈ g.source, g y 0 = y 0 := by
    intro y _
    simp [hg]
  obtain ⟨N, hN, h0N, hKN'⟩ := hKN r hr
  have hcs : IsSmoothChart (𝓡∂ 2) c := ⟨contMDiffOn_chart, contMDiffOn_chart_symm⟩
  have hbs : IsSmoothChart (𝓡∂ 2) (boundaryChart g hg0) :=
    isSmoothChart_boundaryChart g hg0
      (contDiffOn_graphChart 0 (Y ∘ h) 0 isOpen_Ioo hf hU fun x hx => hx)
      (contDiffOn_graphChart_symm 0 (Y ∘ h) 0 isOpen_Ioo hf hU fun x hx => hx)
  have hes : IsSmoothChart (𝓡∂ 2) (c.restrOpen N hN ≫ₕ boundaryChart g hg0) :=
    (hcs.restrOpen N hN).trans hbs.1 hbs.2
  have hsource : ∀ q, q ∈ (c.restrOpen N hN ≫ₕ boundaryChart g hg0).source ↔
      q ∈ c.source ∧ q ∈ N ∧ extChartAt (𝓡∂ 2) (a 0) q 0 ∈ Ioo (X (-r)) (X r) := by
    intro q
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  have hval : ∀ q, q ∈ (c.restrOpen N hN ≫ₕ boundaryChart g hg0).source →
      ((c.restrOpen N hN ≫ₕ boundaryChart g hg0) q).1 =
        !₂[extChartAt (𝓡∂ 2) (a 0) q 0,
          extChartAt (𝓡∂ 2) (a 0) q 1 - Y (h (extChartAt (𝓡∂ 2) (a 0) q 0))] := by
    intro q hq
    have h3 : (c q).1 ∈ g.source := ((hsource q).1 hq).2.2
    have h4 : ((c.restrOpen N hN ≫ₕ boundaryChart g hg0) q).1 = g (c q).1 :=
      coe_boundaryChart_apply g hg0 h3
    rw [h4, hg, graphChart_apply]
    ext i
    fin_cases i
    · show (c q).1 0 - 0 = extChartAt (𝓡∂ 2) (a 0) q 0
      rw [sub_zero]
      rfl
    · rfl
  have hα0 : α 0 = !₂[0, Y 0] := by
    ext i
    fin_cases i
    · exact (hXα 0 h0ε₁).symm.trans hX0
    · exact (hYα 0 h0ε₁).symm
  have h0W : (0 : ℝ) ∈ Ioo (X (-r)) (X r) := ⟨hXneg, hXpos⟩
  have h0r : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hp : a 0 ∈ (c.restrOpen N hN ≫ₕ boundaryChart g hg0).source := by
    refine (hsource _).2 ⟨mem_chart_source _ (a 0), h0N, ?_⟩
    show α 0 0 ∈ _
    rw [hα0]
    exact h0W
  refine isEndAt_iff.2 ⟨c.restrOpen N hN ≫ₕ boundaryChart g hg0, hes, hp, ?_, fun q hq => ?_⟩
  · apply Subtype.ext
    rw [hval _ hp]
    show !₂[α 0 0, α 0 1 - Y (h (α 0 0))] = (0 : EuclideanSpace ℝ (Fin 2))
    rw [hα0]
    ext i
    fin_cases i
    · rfl
    · have hh0 : h 0 = 0 := by
        have := hhX 0 h0r
        rwa [hX0] at this
      show Y 0 - Y (h 0) = 0
      rw [hh0, sub_self]
  · obtain ⟨hqc, hqN, hqW⟩ := (hsource q).1 hq
    rw [hval q hq]
    show q ∈ K ↔ extChartAt (𝓡∂ 2) (a 0) q 1 - Y (h (extChartAt (𝓡∂ 2) (a 0) q 0)) = 0
    constructor
    · intro hqK
      obtain ⟨τ, hτ, rfl⟩ := hKN' ⟨hqK, hqN⟩
      have hτI : τ ∈ Icc (0 : ℝ) ε₁ := ⟨hτ.1, (hτ.2.trans_le hrε₁).le⟩
      have hτr : τ ∈ Ioo (-r) r := ⟨by linarith [hτ.1], hτ.2⟩
      show α τ 1 - Y (h (α τ 0)) = 0
      rw [← hXα τ hτI, hhX τ hτr, hYα τ hτI, sub_self]
    · intro hq0
      obtain ⟨τ, hτ, hτX⟩ := hex _ hqW
      have hτ0 : 0 ≤ τ := by
        by_contra hcon
        push Not at hcon
        have h1 : X τ < X 0 := hmono (Ioo_subset_Icc_self hτ) (Ioo_subset_Icc_self h0r) hcon
        rw [hτX, hX0] at h1
        linarith [hαnn q]
      have hτI : τ ∈ Icc (0 : ℝ) ε₁ := ⟨hτ0, (hτ.2.trans_le hrε₁).le⟩
      have heq : extChartAt (𝓡∂ 2) (a 0) (a τ) = extChartAt (𝓡∂ 2) (a 0) q := by
        ext i
        fin_cases i
        · show α τ 0 = _
          rw [← hXα τ hτI, hτX]
          rfl
        · show α τ 1 = extChartAt (𝓡∂ 2) (a 0) q 1
          rw [← hYα τ hτI]
          rw [← hτX, hhX τ hτ] at hq0
          linarith
      have hinj := (extChartAt (𝓡∂ 2) (a 0)).injOn
      rw [extChartAt_source] at hinj
      rw [← hinj (hsrc τ hτI) hqc heq]
      exact hK (mem_image_of_mem a (hsub hτI))

/-- **The local form of an embedded arc at an end on the boundary.**  Let `γ` be a curve on a
Hausdorff surface which is smooth and injective on a segment `[a, b]`.  At an end `t` of the
segment whose point is a boundary point of the surface, and at which the velocity is not tangent
to the boundary, the image of the segment is the end of an arc near the point `γ t`. -/
theorem isEndAt_image_Icc [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] {γ : ℝ → F} {a b : ℝ}
    (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc a b)) (hinj : InjOn γ (Icc a b))
    {t : ℝ} (ht : t = a ∨ t = b) (hb : (𝓡∂ 2).IsBoundaryPoint (γ t))
    (hd : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc a b) t (1 : ℝ) ∉
      Manifold.boundaryTangentSpace (𝓡∂ 2) (γ t)) :
    IsEndAt (γ '' Icc a b) (γ t) := by
  have htI : t ∈ Icc a b := by
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
  -- the direction in which the segment leaves the end
  obtain ⟨s, hs, hmaps, hnn⟩ : ∃ s : ℝ, s * s = 1 ∧
      (∀ τ ∈ Icc 0 (b - a), t + s * τ ∈ Icc a b) ∧ ∀ u ∈ Icc a b, 0 ≤ s * (u - t) := by
    rcases ht with rfl | rfl
    · refine ⟨1, by norm_num, fun τ hτ => ?_, fun u hu => ?_⟩
      · exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      · linarith [hu.1]
    · refine ⟨-1, by norm_num, fun τ hτ => ?_, fun u hu => ?_⟩
      · exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      · linarith [hu.2]
  have hba : 0 < b - a := by linarith
  set v : EuclideanSpace ℝ (Fin 2) :=
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc a b) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (1 : ℝ)
    with hv
  have hv0 : v 0 ≠ 0 := fun h0 => hd ((Manifold.mem_boundaryTangentSpace_iff hb v).2 h0)
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
  refine isEndAt_of_hasDerivWithinAt (a := fun τ => γ (t + s * τ)) (v := s • v) hba ?_ ?_ hb ?_ ?_
    ?_ fun η hη => ?_
  · exact hγ.comp (contMDiff_const.add (contMDiff_const.mul contMDiff_id)).contMDiffOn hmaps
  · show γ (t + s * 0) = γ t
    rw [mul_zero, add_zero]
  · have h1 := hasDerivWithinAt_extChartAt_comp ((hγ t htI).mdifferentiableWithinAt (by simp))
    have h2 : HasDerivWithinAt (fun τ : ℝ => t + s * τ) s (Icc 0 (b - a)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul s).const_add t
      rw [mul_one] at this
      exact this.hasDerivWithinAt
    exact h1.scomp_of_eq 0 h2 hmaps (by rw [mul_zero, add_zero])
  · show s * v 0 ≠ 0
    exact mul_ne_zero hs0 hv0
  · rintro _ ⟨τ, hτ, rfl⟩
    exact mem_image_of_mem γ (hmaps τ hτ)
  · obtain ⟨hcl, hnot⟩ := isClosed_image_diff_and_notMem hγ.continuousOn hinj htI
      (isOpen_Ioo (a := t - η) (b := t + η)) ⟨by linarith, by linarith⟩
    refine ⟨_, hcl.isOpen_compl, hnot, ?_⟩
    rintro q ⟨⟨u, hu, rfl⟩, hqN⟩
    have hu' : u ∈ Ioo (t - η) (t + η) := by
      by_contra hcon
      exact hqN (mem_image_of_mem γ ⟨hu, hcon⟩)
    have habs : |s * (u - t)| < η := by
      have h1 : |s| = 1 := by
        have : |s| * |s| = 1 := by rw [← abs_mul, hs, abs_one]
        nlinarith [abs_nonneg s]
      rw [abs_mul, h1, one_mul]
      exact abs_lt.2 ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    refine ⟨s * (u - t), ⟨hnn u hu, (abs_lt.1 habs).2⟩, ?_⟩
    show γ (t + s * (s * (u - t))) = γ u
    rw [← mul_assoc, hs, one_mul, add_sub_cancel]

end SurfaceDiagram

end Skein
