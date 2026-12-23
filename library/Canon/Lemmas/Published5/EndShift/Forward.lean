/-
Isotopies that move the marked points of a surface forward along the boundary.
-/
import Canon.Lemmas.Published5.EndShift.Edges
import Canon.Lemmas.Skein.BoundaryEdgeOrder
import Canon.Lemmas.Skein.Wall.IsotopicTrans

/-!
# Moving the marked points forward

Two isotopies of a marked surface that move the marked points forward along the boundary, in the
same direction, carry isotopic tangles to isotopic tangles of the punctured surface.  For short
times the first isotopy, followed by the second one, moves a marked point to points after it,
however the time is divided between the two; so the one motion turns into the other.

## Main definitions

* `Published5.EndShift.MovesForward o P Φ`: the isotopy `Φ` moves the marked points `P` forward.

## Main results

* `Published5.EndShift.eventually_after`: the points after a marked point in two half-discs agree
  near it.
* `Published5.EndShift.eventually_mixed`: for short times two isotopies move a marked point to
  points after it.
* `Published5.EndShift.MovesForward.isotopicB`: they carry isotopic tangles to isotopic ones.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.RelFibred Skein.HalfPlaneBoundary MixedLemmas.Skein

noncomputable section

namespace Published5.EndShift

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {P : Set S}
  {U : TopologicalSpace.Opens S} {r : ℕ}
  {κ : Fin r → OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
  {Φ Ψ : (ℝ × S) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S)}

/-- The boundary points of the half-plane in the two notations. -/
theorem bpt_eq_halfPoint (u : ℝ) : bpt u = halfPoint 0 u := by
  have h := eq_bpt (x := halfPoint 0 u) (by rw [halfPoint_val_zero, max_self])
  rw [h, halfPoint_val_one]

/-- Near a marked point, the points that come after it in an oriented half-disc come after it in the
end chart. -/
theorem eventually_after (hκ : IsEndCharts o P κ) (i : Fin r) {ψ : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc o ψ) (h0 : ψ 0 = (κ i).symm (halfPoint 0 0)) :
    ∀ᶠ x in 𝓝 ((κ i).symm (halfPoint 0 0)), ∀ y ∈ standardHalfDisc, y.1 0 = 0 → y.1 1 < 0 →
      ψ y = x → ∃ s > 0, x = (κ i).symm (halfPoint 0 s) := by
  have h00 : halfPoint 0 0 = 0 := halfPoint_eta 0
  have hm := BoundaryDirection.image_union_mem_nhdsWithin_boundary (hκ.isOrientedHalfDisc i) hψ
    (a := 0) (a' := -1) (d := 0) (d' := 1) (by norm_num) one_pos
    (by rw [bpt_eq_halfPoint, flipChart_halfPoint, h00, h0, neg_zero, h00])
  simp only [bpt_eq_halfPoint, flipChart_halfPoint, neg_zero, mem_nhdsWithin_iff_eventually] at hm
  filter_upwards [hm] with x hx y hy hy0 hy1 hyx
  have hz : ∀ z : ℝ, |z| ≤ 3 → halfPoint 0 z ∈ standardHalfDisc := fun z hz =>
    bpt_eq_halfPoint z ▸ bpt_mem_standardHalfDisc hz
  have hi : ∀ z : ℝ, |z| ≤ 3 → ψ (halfPoint 0 z) = x → z < 0 := fun z hz' h => by
    rwa [← hψ.2.2.1 (hz z hz') hy (h.trans hyx.symm), halfPoint_val_one] at hy1
  rcases hx (hyx ▸ (hψ.2.2.2 y).2 hy0) with ⟨s, hs, hsx⟩ | ⟨s, hs, hsx⟩
  · refine ⟨-s, neg_pos.2 (hs.2.lt_of_ne ?_), hsx.symm⟩
    rintro rfl
    refine lt_irrefl _ (hi 0 (by simp) ?_)
    rw [h00, h0, ← hsx]
    beta_reduce
    rw [neg_zero]
  · refine absurd hs.1 (hi s ?_ hsx).not_ge
    rw [abs_of_nonneg hs.1]
    exact hs.2.trans (by norm_num)

/-- The isotopy `Φ` of the surface, given as a diffeomorphism of `ℝ × S` over the time, starts at
the identity and moves the marked points `P` **forward along the boundary**: for short times to
points after them, in the direction that the orientation `o` induces, and never to a marked point
again. -/
structure MovesForward (o : Manifold.Orientation (𝓡∂ 2) S) (P : Set S)
    (Φ : (ℝ × S) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S)) : Prop where
  /-- The diffeomorphism preserves the time. -/
  fst_eq : ∀ x, (Φ x).1 = x.1
  /-- The isotopy starts at the identity. -/
  zero : ∀ x, Φ (0, x) = (0, x)
  /-- The marked points never come to a marked point again. -/
  notMem : ∀ b ∈ P, ∀ t ∈ Ioc (0 : ℝ) 1, (Φ (t, b)).2 ∉ P
  /-- For short times they are after their first place. -/
  after : ∀ b ∈ P, ∃ ψ, IsOrientedHalfDisc o ψ ∧ ψ 0 = b ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
    ∃ y ∈ standardHalfDisc, y.1 0 = 0 ∧ y.1 1 < 0 ∧ ψ y = (Φ (t, b)).2

/-- For short times a marked point is after its first place in the end chart. -/
theorem eventually_forward (hκ : IsEndCharts o P κ) (hΦ : MovesForward o P Φ) (i : Fin r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ s > 0,
      (Φ (t, (κ i).symm (halfPoint 0 0))).2 = (κ i).symm (halfPoint 0 s) := by
  obtain ⟨ψ, hψ, hψ0, hev⟩ := hΦ.after _ (symm_halfPoint_zero_mem hκ i)
  have hc : Tendsto (fun t => (Φ (t, (κ i).symm (halfPoint 0 0))).2) (𝓝[>] (0 : ℝ))
      (𝓝 ((κ i).symm (halfPoint 0 0))) := by
    have h : Continuous fun t : ℝ => (Φ (t, (κ i).symm (halfPoint 0 0))).2 :=
      continuous_snd.comp (Φ.continuous.comp (by fun_prop))
    have h1 := h.tendsto 0
    rw [hΦ.zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  filter_upwards [hc.eventually (eventually_after hκ i hψ hψ0), hev] with t ht
  rintro ⟨y, hy, hy0, hy1, hyt⟩
  exact ht y hy hy0 hy1 hyt

/-- For short times one isotopy, followed by another one, moves a marked point to points after it,
however the time is divided between the two. -/
theorem eventually_mixed (hκ : IsEndCharts o P κ) (hΦ : MovesForward o P Φ)
    (hΨ : MovesForward o P Ψ) (i : Fin r) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∃ v > 0,
      (Ψ (s * δ, (Φ ((1 - s) * δ, (κ i).symm (halfPoint 0 0))).2)).2 =
        (κ i).symm (halfPoint 0 v) := by
  set m := (κ i).symm (halfPoint 0 0) with hm
  set F : ℝ × ℝ → S := fun p => (Ψ (p.1, (Φ (p.2, m)).2)).2 with hF
  have hFc : Continuous F := continuous_snd.comp (Ψ.continuous.comp (continuous_fst.prodMk
    (continuous_snd.comp (Φ.continuous.comp (continuous_snd.prodMk continuous_const)))))
  have hF0 : ∀ t, F (t, 0) = (Ψ (t, m)).2 := fun t => by simp only [hF, hΦ.zero]
  have hF0' : ∀ t, F (0, t) = (Φ (t, m)).2 := fun t => by simp only [hF, hΨ.zero]
  have hFb : ∀ p, F p ∈ (𝓡∂ 2).boundary S := fun p =>
    (SurfaceDiagram.isBoundaryPoint_homeomorph_iff
      (SurfaceDiagram.timeDiffeo Ψ hΨ.fst_eq p.1).toHomeomorph _).2
      ((SurfaceDiagram.isBoundaryPoint_homeomorph_iff
        (SurfaceDiagram.timeDiffeo Φ hΦ.fst_eq p.2).toHomeomorph _).2 (hκ.isBoundaryPoint i 0))
  -- for small times everything happens in the chart
  have hS : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), F p ∈ (κ i).source := by
    refine hFc.continuousAt.eventually ((κ i).open_source.mem_nhds ?_)
    rw [hF0, hΨ.zero]
    exact hκ.symm_mem i _
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hS
  obtain ⟨ε₁, hε₁, h₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_forward hκ hΦ i)
  obtain ⟨ε₂, hε₂, h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_forward hκ hΨ i)
  filter_upwards [Ioo_mem_nhdsGT hε, Ioo_mem_nhdsGT hε₁, Ioo_mem_nhdsGT hε₂] with δ hδ hδ₁ hδ₂
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F (s * δ, t * δ) ∈ (κ i).source := by
    intro s hs t ht
    refine hball ?_
    rw [Prod.dist_eq, Real.dist_0_eq_abs, Real.dist_0_eq_abs]
    refine max_lt ?_ ?_ <;> rw [abs_of_nonneg (mul_nonneg (by simp_all) hδ.1.le)]
    · exact (mul_le_of_le_one_left hδ.1.le hs.2).trans_lt hδ.2
    · exact (mul_le_of_le_one_left hδ.1.le ht.2).trans_lt hδ.2
  have hgc : ContinuousOn (fun x => (κ i x).1 1) (κ i).source :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn (κ i).continuousOn)
  have hg : ∀ v, (κ i ((κ i).symm (halfPoint 0 v))).1 1 = v := fun v => by
    rw [hκ.apply_symm, halfPoint_val_one]
  have hpΦ : ∀ t ∈ Ioc (0 : ℝ) δ, 0 < (κ i (F (0, t))).1 1 := fun t ht => by
    obtain ⟨v, hv, h⟩ := h₁ ⟨ht.1, ht.2.trans_lt hδ₁.2⟩
    rw [hF0', h, hg]
    exact hv
  have hpΨ : ∀ t ∈ Ioc (0 : ℝ) δ, 0 < (κ i (F (t, 0))).1 1 := fun t ht => by
    obtain ⟨v, hv, h⟩ := h₂ ⟨ht.1, ht.2.trans_lt hδ₂.2⟩
    rw [hF0, h, hg]
    exact hv
  have h00 : (κ i (F (0, 0))).1 1 = 0 := by rw [hF0, hΨ.zero, hg]
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (κ i (F (s * δ, (1 - s) * δ))).1 1 := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hs1
    · rw [sub_self, zero_mul, one_mul]
      exact hpΨ δ ⟨hδ.1, le_rfl⟩
    by_contra! hle
    have hw : 0 ≤ (κ i (F (s * δ, 0))).1 1 := by
      rcases hs.1.eq_or_lt with rfl | hs0
      · rw [zero_mul, h00]
      · exact (hpΨ _ ⟨mul_pos hs0 hδ.1, mul_le_of_le_one_left hδ.1.le hs.2⟩).le
    have hsub : ∀ s' ∈ Icc 0 s, s' ∈ Icc (0 : ℝ) 1 ∧ 1 - s' ∈ Icc (0 : ℝ) 1 := fun s' h =>
      ⟨⟨h.1, h.2.trans hs.2⟩, sub_nonneg.2 (h.2.trans hs.2), sub_le_self _ h.1⟩
    obtain ⟨s', hs', he⟩ := intermediate_value_Icc' hs.1 (f := fun s' =>
        (κ i (F (s' * δ, (1 - s') * δ))).1 1 - (κ i (F (s' * δ, 0))).1 1)
      ((hgc.comp (hFc.comp (by fun_prop)).continuousOn fun s' h =>
        hin s' (hsub s' h).1 _ (hsub s' h).2).sub
        (hgc.comp (hFc.comp (by fun_prop)).continuousOn fun s' h => by
          have := hin s' (hsub s' h).1 0 ⟨le_rfl, zero_le_one⟩
          rwa [zero_mul] at this))
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by beta_reduce; linarith, by
        beta_reduce
        rw [zero_mul, sub_zero, one_mul, h00, sub_zero]
        exact (hpΦ δ ⟨hδ.1, le_rfl⟩).le⟩)
    have hs1' : 0 < (1 - s') * δ := mul_pos (sub_pos.2 (hs'.2.trans_lt hs1)) hδ.1
    have h1 := hin s' (hsub s' hs').1 _ (hsub s' hs').2
    have h2 := hin s' (hsub s' hs').1 0 ⟨le_rfl, zero_le_one⟩
    rw [zero_mul] at h2
    have h3 : F (s' * δ, (1 - s') * δ) = F (s' * δ, 0) := by
      rw [← symm_halfPoint_of_mem_boundary h1 (hFb _), ← symm_halfPoint_of_mem_boundary h2 (hFb _),
        sub_eq_zero.1 he]
    have h4 : (Φ ((1 - s') * δ, m)).2 = (Φ (0, m)).2 :=
      (SurfaceDiagram.timeDiffeo Ψ hΨ.fst_eq (s' * δ)).injective h3
    have h5 := hpΦ _ ⟨hs1', mul_le_of_le_one_left hδ.1.le (hsub s' hs').2.2⟩
    rw [hF0', h4, hΦ.zero, hg] at h5
    exact lt_irrefl _ h5
  intro s hs
  refine ⟨_, hu s hs, (symm_halfPoint_of_mem_boundary (hin s hs _ ?_) (hFb _)).symm⟩
  exact ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩

/-- Each marked point stays on the edge after it. -/
theorem forward_mem_edgeAfter (hU : IsPunctured P U) (hκ : IsEndCharts o P κ)
    (hΦ : MovesForward o P Φ) (i : Fin r) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (Φ (t, (κ i).symm (halfPoint 0 0))).2 ∈ edgeAfter U κ i := by
  set m := (κ i).symm (halfPoint 0 0) with hm
  have hmP : m ∈ P := symm_halfPoint_zero_mem hκ i
  obtain ⟨t₀, ⟨v, hv, h₀⟩, ht₀⟩ :=
    ((eventually_forward hκ hΦ i).and (Ioc_mem_nhdsGT one_pos)).exists
  have hc : Continuous fun t : ℝ => (Φ (t, m)).2 :=
    continuous_snd.comp (Φ.continuous.comp (by fun_prop))
  have h1 := symm_halfPoint_mem_edgeAfter hU hκ i hv
  rw [edgeAfter, connectedComponentIn_eq h1, ← h₀]
  refine (isPreconnected_Ioc.image _ hc.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ ht₀) ?_ (mem_image_of_mem _ ht)
  have hb : ∀ t, (Φ (t, m)).2 ∈ (𝓡∂ 2).boundary S := fun t =>
    (SurfaceDiagram.isBoundaryPoint_homeomorph_iff
      (SurfaceDiagram.timeDiffeo Φ hΦ.fst_eq t).toHomeomorph _).2 (hκ.isBoundaryPoint i 0)
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨by_contra fun hn => ?_, hb t⟩
  refine disjoint_left.1 (hU.disjoint _ hn (hΦ.notMem m hmP t ht)) hmP ?_
  refine (isPreconnected_univ.image _ hc.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ (mem_univ t)) ?_ ⟨0, mem_univ _, congrArg Prod.snd (hΦ.zero m)⟩
  rintro _ ⟨t, -, rfl⟩
  exact hb t

/-- The maps of the isotopy preserve the orientation. -/
theorem MovesForward.preserves (hΦ : MovesForward o P Φ) (t : ℝ) :
    o.Preserves o (SurfaceDiagram.timeDiffeo Φ hΦ.fst_eq t) :=
  o.preserves_of_diffeomorph_family (fun t => SurfaceDiagram.timeDiffeo Φ hΦ.fst_eq t)
    (contMDiff_snd.comp Φ.contMDiff) (Diffeomorph.ext fun p => congrArg Prod.snd (hΦ.zero p)) t

/-- Two isotopies, one after the other, for times for which every marked point comes to the edge
after it. -/
theorem isEndMove_forward (hΦ : MovesForward o P Φ) (hΨ : MovesForward o P Ψ) (s t : ℝ)
    (h : ∀ i, (Ψ (s, (Φ (t, (κ i).symm (halfPoint 0 0))).2)).2 ∈ edgeAfter U κ i) :
    IsEndMove o U κ fun x => (Ψ (s, (Φ (t, x)).2)).2 :=
  ⟨(SurfaceDiagram.timeDiffeo Ψ hΨ.fst_eq s).injective.comp
    (SurfaceDiagram.timeDiffeo Φ hΦ.fst_eq t).injective, fun x =>
    (hΨ.preserves s _).comp (hΦ.preserves t x)
      ((SurfaceDiagram.timeDiffeo Ψ hΨ.fst_eq s).contMDiff.mdifferentiableAt (by simp))
      ((SurfaceDiagram.timeDiffeo Φ hΦ.fst_eq t).contMDiff.mdifferentiableAt (by simp)), h⟩

variable [T2Space S]

/-- Two isotopies, one after the other, for varying times. -/
theorem isotopicB_of_forward (hU : IsPunctured P U) (hκ : IsEndCharts o P κ)
    (hΦ : MovesForward o P Φ) (hΨ : MovesForward o P Ψ) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i,
      (Ψ (f u, (Φ (g u, (κ i).symm (halfPoint 0 0))).2)).2 ∈ edgeAfter U κ i)
    {T₀ T₁ : MarkedTangle (𝓡∂ 2) P} (hT : T₀.IsotopicB T₁)
    {T₀' T₁' : StatedSurfaceTangle (𝓡∂ 2) U} (h₀ : Export.IsPlusStated T₀')
    (h₁ : Export.IsPlusStated T₁')
    (e₀ : (fun p : U × ℝ => ((p.1 : S), p.2)) '' T₀'.1.1 =
      (fun p : S × ℝ => ((Ψ (f 0, (Φ (g 0, p.1)).2)).2, p.2)) '' T₀.1.1)
    (e₁ : (fun p : U × ℝ => ((p.1 : S), p.2)) '' T₁'.1.1 =
      (fun p : S × ℝ => ((Ψ (f 1, (Φ (g 1, p.1)).2)).2, p.2)) '' T₁.1.1) : T₀'.IsotopicB T₁' :=
  isotopicB_of_family hU hκ (χ := fun u x => (Ψ (f u, (Φ (g u, x)).2)).2)
    (contMDiff_snd.comp (Ψ.contMDiff.comp ((hf.contMDiff.comp contMDiff_fst).prodMk
      (contMDiff_snd.comp (Φ.contMDiff.comp ((hg.contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd))))))
    (fun u hu => isEndMove_forward hΦ hΨ _ _ (h u hu)) hT h₀ h₁ e₀ e₁

/-- The tangle to which two isotopies, one after the other, carry a given one. -/
theorem exists_isPlusStated_forward (hU : IsPunctured P U) (hκ : IsEndCharts o P κ)
    (hΦ : MovesForward o P Φ) (hΨ : MovesForward o P Ψ) (s t : ℝ)
    (h : ∀ i, (Ψ (s, (Φ (t, (κ i).symm (halfPoint 0 0))).2)).2 ∈ edgeAfter U κ i)
    (T : MarkedTangle (𝓡∂ 2) P) :
    ∃ T' : StatedSurfaceTangle (𝓡∂ 2) U, Export.IsPlusStated T' ∧
      (fun p : U × ℝ => ((p.1 : S), p.2)) '' T'.1.1 =
        (fun p : S × ℝ => ((Ψ (s, (Φ (t, p.1)).2)).2, p.2)) '' T.1.1 :=
  exists_isPlusStated hU hκ (contMDiff_snd.comp (Ψ.contMDiff.comp (contMDiff_const.prodMk
    (contMDiff_snd.comp (Φ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))))))
    (isEndMove_forward hΦ hΨ _ _ h) T

/-- **Two isotopies that move the marked points forward** carry isotopic tangles to isotopic
ones. -/
theorem MovesForward.isotopicB (hU : IsPunctured P U) (hΦ : MovesForward o P Φ)
    (hΨ : MovesForward o P Ψ) {T₀ T₁ : MarkedTangle (𝓡∂ 2) P} (hT : T₀.IsotopicB T₁)
    {T₀' T₁' : StatedSurfaceTangle (𝓡∂ 2) U} (h₀ : Export.IsPlusStated T₀')
    (h₁ : Export.IsPlusStated T₁')
    (e₀ : (fun p : U × ℝ => ((p.1 : S), p.2)) '' T₀'.1.1 =
      (fun p : S × ℝ => ((Φ (1, p.1)).2, p.2)) '' T₀.1.1)
    (e₁ : (fun p : U × ℝ => ((p.1 : S), p.2)) '' T₁'.1.1 =
      (fun p : S × ℝ => ((Ψ (1, p.1)).2, p.2)) '' T₁.1.1) : T₀'.IsotopicB T₁' := by
  obtain ⟨r, κ, hκ⟩ := exists_isEndCharts o hU.finite fun x hx => hU.mem_boundary x (hU.notMem x hx)
  have z : ∀ x, Ψ (0, x) = (0, x) := hΨ.zero
  have z' : ∀ x, Φ (0, x) = (0, x) := hΦ.zero
  obtain ⟨δ, hδ, hδ0, hδ1⟩ := ((eventually_all.2 (eventually_mixed hκ hΦ hΨ)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  have hm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, (Ψ (u * δ, (Φ ((1 - u) * δ,
      (κ i).symm (halfPoint 0 0))).2)).2 ∈ edgeAfter U κ i := fun u hu i => by
    obtain ⟨v, hv, h⟩ := hδ i u hu
    rw [h]
    exact symm_halfPoint_mem_edgeAfter hU hκ i hv
  have hi : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u * (1 - δ) ∈ Ioc (0 : ℝ) 1 := fun u hu =>
    ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  obtain ⟨V₀, hV₀, v₀⟩ := exists_isPlusStated_forward hU hκ hΦ hΨ 0 δ
    (fun i => by simpa using hm 0 ⟨le_rfl, zero_le_one⟩ i) T₀
  obtain ⟨V₁, hV₁, v₁⟩ := exists_isPlusStated_forward hU hκ hΦ hΨ δ 0
    (fun i => by simpa using hm 1 ⟨zero_le_one, le_rfl⟩ i) T₁
  have s₀ : T₀'.IsotopicB V₀ := isotopicB_of_forward hU hκ hΦ hΨ (f := fun _ => 0)
    (g := fun u => 1 - u * (1 - δ)) contDiff_const (by fun_prop) (fun u hu i => by
      rw [z]
      exact forward_mem_edgeAfter hU hκ hΦ i (hi u hu)) (.refl T₀) h₀ hV₀ (by simpa [z] using e₀)
    (by simpa using v₀)
  have s₁ : V₀.IsotopicB V₁ := isotopicB_of_forward hU hκ hΦ hΨ (f := fun u => u * δ)
    (g := fun u => (1 - u) * δ) (by fun_prop) (by fun_prop) hm hT hV₀ hV₁ (by simpa using v₀)
    (by simpa using v₁)
  have s₂ : T₁'.IsotopicB V₁ := isotopicB_of_forward hU hκ hΦ hΨ (f := fun u => 1 - u * (1 - δ))
    (g := fun _ => 0) (by fun_prop) contDiff_const (fun u hu i => by
      rw [z']
      exact forward_mem_edgeAfter hU hκ hΨ i (hi u hu)) (.refl T₁) h₁ hV₁ (by simpa [z'] using e₁)
    (by simpa using v₁)
  exact (s₀.trans s₁).trans s₂.symm

end Published5.EndShift
