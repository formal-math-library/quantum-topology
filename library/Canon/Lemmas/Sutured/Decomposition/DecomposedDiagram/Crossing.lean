/-
The crossing of trajectories with an adapted surface, on the closed region.
-/
import Canon.Lemmas.Sutured.Decomposition.Adapted
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.CrossingBound
import Canon.Lemmas.Sutured.Decomposition.SurfaceCarrier
import Canon.Lemmas.Sutured.DiagramCircles

/-!
# Crossings over the closed region

Let a surface be in normal position over a region of a balanced diagram.  A trajectory from the
level zero crosses it at most once, and one from a point of the closure of the region exactly
once, at a time that is bounded and depends continuously on the point.

## Main results

* `Sutured.BalancedDiagram.IsAdaptedTo.crossing_unique`
* `Sutured.BalancedDiagram.IsAdaptedTo.exists_time_bound`
* `Sutured.BalancedDiagram.IsAdaptedTo.exists_crossing_of_mem_closure`
* `Sutured.BalancedDiagram.IsAdaptedTo.tendsto_crossing`
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace DecomposingSurface

variable (S : DecomposingSurface γ)

/-- The points of the surface interior to the manifold are dense in it. -/
theorem carrier_subset_closure_interior :
    S.carrier ⊆ closure (S.carrier ∩ (𝓡∂ 3).interior M) := by
  rw [carrier_eq_range]
  rintro _ ⟨x, rfl⟩
  have hc : Continuous fun x : S.Surface => S.tube (x, (0 : ℝ)) :=
    S.isDecomposingTube.1.continuous.comp (continuous_id.prodMk continuous_const)
  refine map_mem_closure (f := fun x : S.Surface => S.tube (x, (0 : ℝ))) hc
    (((𝓡∂ 2).dense_interior (M := S.Surface)) x) fun y hy => ⟨⟨y, rfl⟩, ?_⟩
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, S.isDecomposingTube.2.2.2.1 (y, 0)]
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint y).1 hy

/-- The boundary points of the surface are not isolated in the boundary. -/
theorem mem_closure_boundary {y : M} (hy : y ∈ S.carrier ∩ (𝓡∂ 3).boundary M) :
    y ∈ closure ((S.carrier ∩ (𝓡∂ 3).boundary M) \ {y}) := by
  obtain ⟨hyS, hyb⟩ := hy
  rw [carrier_eq_range] at hyS
  obtain ⟨x, rfl⟩ := hyS
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S.Surface) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S.Surface
  set x₀ : (𝓡∂ 2).boundary S.Surface := ⟨x, (S.isDecomposingTube.2.2.2.1 (x, 0)).1 hyb⟩
  have hnot : ¬ IsOpen ({x₀} : Set ((𝓡∂ 2).boundary S.Surface)) := fun hopen => by
    set e := chartAt (EuclideanSpace ℝ (Fin 1)) x₀
    have h := e.isOpen_image_of_subset_source hopen (by simp [e])
    rw [image_singleton] at h
    exact not_isOpen_singleton _ h
  have hmem : x₀ ∈ closure ({x₀}ᶜ : Set ((𝓡∂ 2).boundary S.Surface)) := by
    rw [closure_compl, mem_compl_iff]
    intro h
    exact hnot (interior_eq_iff_isOpen.1
      (subset_antisymm interior_subset (singleton_subset_iff.2 h)))
  have hc : Continuous fun z : (𝓡∂ 2).boundary S.Surface => S.tube ((z : S.Surface), (0 : ℝ)) :=
    S.isDecomposingTube.1.continuous.comp (continuous_subtype_val.prodMk continuous_const)
  refine map_mem_closure
    (f := fun z : (𝓡∂ 2).boundary S.Surface => S.tube ((z : S.Surface), (0 : ℝ)))
    hc hmem fun z (hz : z ≠ x₀) =>
    ⟨⟨⟨((z : S.Surface), 0), rfl, rfl⟩, (S.isDecomposingTube.2.2.2.1 _).2 z.2⟩, fun he => hz ?_⟩
  exact Subtype.ext (congrArg Prod.fst (S.isDecomposingTube.2.1.injective he))

end DecomposingSurface

namespace BalancedDiagram

variable {D : BalancedDiagram γ} {C : SurfaceCut D.Surface} {S : DecomposingSurface γ}

/-- A height flow that keeps the field below a level which the zeros of both kinds do not
reach. -/
theorem exists_centralFlow (D : BalancedDiagram γ) :
    ∃ (s : ℝ) (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Θ : ℝ → M → M), s < 1 ∧
      IsHeightFlow v D.height Θ ∧ (∀ q, |D.height q| ≤ s → v q = D.field q) ∧
      (∀ p, D.field p = 0 → |D.height p| < s) ∧ IsOpen {q | |D.height q| < s} := by
  have hgl := D.isGradientLike
  set T := {p | D.field p = 0}
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 ≤ s ∧ ∀ q ∈ T, |D.height q| < s :=
    Filter.Eventually.and (nhdsWithin_le_nhds (Ici_mem_nhds one_pos))
      (hgl.finite_zeros.eventually_all.2 fun q hq =>
        nhdsWithin_le_nhds (eventually_gt_nhds (hgl.abs_lt_one_of_zero hq)))
  obtain ⟨s, ⟨hs0, hs⟩, hs1⟩ := (hev.and eventually_mem_nhdsWithin).exists
  obtain ⟨v, Θ, h, hvw, -⟩ :=
    hgl.exists_heightFlow D.tori_eq_empty hs0 hs1 fun q => hgl.abs_lt_one_of_zero
  exact ⟨s, v, Θ, hs1, h, hvw, hs, isOpen_lt hgl.2.1.continuous.abs continuous_const⟩

namespace IsAdaptedTo

variable (ha : D.IsAdaptedTo C S)

include ha

/-- A trajectory crosses the surface at one time at most. -/
theorem crossing_unique {q : M} {t t' : ℝ} {y y' : M} (hy : y ∈ S.carrier) (hy' : y' ∈ S.carrier)
    (h : CurveReaches D.field q t y) (h' : CurveReaches D.field q t' y') : t = t' ∧ y = y' := by
  have key : ∀ {y y' : M} {τ : ℝ}, 0 ≤ τ → y ∈ S.carrier → y' ∈ S.carrier →
      CurveReaches D.field y τ y' → τ = 0 := fun {y y' τ} hτ hy hy' hr => by
    obtain ⟨c, hc, rfl, rfl⟩ := hr
    rw [uIcc_of_le hτ] at hc
    exact (ha.eq_of_mem_carrier c 0 τ hτ hc hy hy').symm
  have hr := h.symm.trans D.isGradientLike.1 h'
  have ht : t = t' := by
    rcases le_total 0 (-t + t') with h0 | h0
    · linarith [key h0 hy hy' hr]
    · linarith [key (neg_nonneg.2 h0) hy' hy hr.symm]
  exact ⟨ht, (ht ▸ h).eq D.isGradientLike.1 h'⟩

/-- The closure of the region is that of its interior. -/
theorem closure_image_interior :
    closure (D.inclusion '' interior C.region) = closure (D.inclusion '' C.region) := by
  refine subset_antisymm (closure_mono (image_mono interior_subset))
    (closure_minimal ?_ isClosed_closure)
  conv_lhs => rw [← ha.closure_interior]
  exact image_closure_subset_closure_image D.contMDiff.continuous

omit ha in
/-- An interior point of the closure of a closed subset of the diagram surface is in it. -/
theorem mem_image_of_mem_closure {T : Set D.Surface} (hT : IsClosed T) {q : M}
    (hq : q ∈ closure (D.inclusion '' T)) (hqi : q ∈ (𝓡∂ 3).interior M) :
    q ∈ D.inclusion '' T := by
  have hq0 : D.height q = 0 := closure_minimal
    (by rintro _ ⟨p, -, rfl⟩; exact (D.range_inclusion.subset ⟨p, rfl⟩).2)
    (isClosed_eq D.isGradientLike.2.1.continuous continuous_const) hq
  obtain ⟨p, rfl⟩ := D.range_inclusion.superset ⟨hqi, hq0⟩
  exact ⟨p, hT.closure_subset ((D.isEmbedding.isInducing.closure_eq_preimage_closure_image T).ge
    hq), rfl⟩

/-- The data that bound the crossing times above. -/
theorem isCrossingSide : IsCrossingSide D.field D.height (D.inclusion '' interior C.region)
    (D.inclusion '' C.edgeA) (D.inclusion '' ⋃ k, range (D.upper k)) S.carrier := by
  have hgl := D.isGradientLike
  have hT := D.tori_eq_empty
  obtain ⟨hsm, hf, -, hzero, hlz, huz, ⟨hb, -, -, -⟩, -, -⟩ := id hgl
  obtain ⟨s, v, Θ, hs, h, hvw, hzs, hband⟩ := D.exists_centralFlow
  have hint : ∀ p, D.field p = 0 → p ∈ (𝓡∂ 3).interior M := fun p hp => by
    rcases (hzero p).1 hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
    exacts [(hlz i).1.1, (huz j).1.1]
  refine ⟨hsm, hf.continuous, fun c a b => hgl.height_lt hT, fun c a b => hgl.height_lt_neg hT,
    fun c a b => hgl.mem_interior_iff_of_abs_lt hT, hgl.finite_zeros,
    fun p hp => ⟨hint p hp, hgl.abs_lt_one_of_zero hp, ?_, ?_⟩, fun p hp hgp => ?_,
    fun c p hc hc0 hci hp hlim => ?_, ?_, S.isClosed_carrier, S.carrier_subset_closure_interior,
    fun y => S.mem_closure_boundary, fun y hy => ?_,
    fun q t t' y hy y' hy' h h' => (ha.crossing_unique hy hy' h h').1, ?_, fun q hq hqi => ?_,
    fun q hq => mem_image_of_mem_closure C.isClosed_edgeA hq.1 hq.2, ?_⟩
  · rcases (hzero p).1 hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
    exacts [(hlz i).2.ne, (huz j).2.ne']
  · intro hy
    obtain ⟨q, hq, t, c, hc, hc0, hct⟩ := ha.exists_trajectory p ⟨hy, hint p hp⟩
    have he := apply_eq_of_field_eq_zero hsm ordConnected_uIcc hc right_mem_uIcc left_mem_uIcc
      (show D.field (c t) = 0 by rw [hct]; exact hp)
    rw [hc0, hct] at he
    have h0 := (D.range_inclusion.subset ⟨q, rfl⟩).2
    rw [he] at h0
    rcases (hzero p).1 hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
    exacts [(hlz i).2.ne h0, (huz j).2.ne' h0]
  · obtain ⟨j, rfl⟩ : p ∈ range D.upperZero := by
      rcases (hzero p).1 hp with ⟨i, rfl⟩ | hp'
      exacts [absurd hgp (hlz i).2.le.not_gt, hp']
    obtain ⟨Φ, hΦ, -⟩ := (huz j).1.exists_isSaddleChart_neg (v := fun q => -v q) hband
      (hzs _ hp) fun q hq => congrArg Neg.neg (hvw q hq.le)
    exact h.finite_feet hsm (fun c a b => hgl.height_lt hT) (fun c a b => hgl.height_lt_neg hT)
      (fun c a b => hgl.mem_interior_iff_of_abs_lt hT) (fun q => abs_le.2 (hb q)) hvw hs
      (huz j).1.1 (by rw [hvw _ (hzs _ hp).le]; exact hp) hgp
      (lt_of_abs_lt (hzs _ hp)) hΦ
  · obtain ⟨q, hq⟩ := D.range_inclusion.superset ⟨hci, hc0⟩
    obtain ⟨j, rfl⟩ : p ∈ range D.upperZero := by
      rcases (hzero p).1 hp with ⟨i, rfl⟩ | hp'
      · obtain ⟨p', hp', hlt, hlim'⟩ := hgl.exists_tendsto_atTop hT hc fun h0 => by
          rcases (hzero _).1 h0 with ⟨k, hk⟩ | ⟨k, hk⟩
          exacts [(hlz k).2.ne (hk ▸ hc0), (huz k).2.ne' (hk ▸ hc0)]
        rw [tendsto_nhds_unique hlim' hlim, hc0] at hlt
        exact absurd hlt (hlz i).2.le.not_gt
      · exact hp'
    have hmem : c 0 ∈ D.inclusion '' range (D.upper j) :=
      (D.range_upper j).superset ⟨⟨q, hq⟩, c, hc, rfl, hlim⟩
    exact image_mono (subset_iUnion (fun k => range (D.upper k)) j) hmem
  · rintro _ ⟨p, -, rfl⟩
    exact (D.range_inclusion.subset ⟨p, rfl⟩).2
  · obtain ⟨p, hp, t, ht⟩ := ha.exists_trajectory y hy
    exact ⟨_, mem_image_of_mem _ hp, t, ht⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨⟨t, y⟩, ⟨hr, hy⟩, -⟩ := ha.existsUnique_crossing p hp
    exact ⟨t, y, hy, hr⟩
  · rw [ha.closure_image_interior] at hq
    obtain ⟨p, hp, rfl⟩ := mem_image_of_mem_closure C.isClosed_region hq hqi
    by_cases hpi : p ∈ interior C.region
    · exact Or.inl (mem_image_of_mem _ hpi)
    rcases ha.frontier_eq.subset ⟨subset_closure hp, hpi⟩ with hA | hB
    · exact Or.inr (Or.inl (mem_image_of_mem _ hA))
    · obtain ⟨⟨t, y⟩, hr, ht, hy, -⟩ := ha.begins_edgeB p hB
      exact Or.inr (Or.inr ⟨t, ht, y, hy, hr⟩)
  · refine disjoint_image_of_injective D.isEmbedding.injective ?_
    exact disjoint_iUnion_left.2 ha.disjoint_upper

/-- The data that bound the crossing times below, for the opposite field. -/
theorem isCrossingSide_neg : IsCrossingSide (fun q => -D.field q) (fun q => -D.height q)
    (D.inclusion '' interior C.region) (D.inclusion '' C.edgeB)
    (D.inclusion '' ⋃ k, range (D.lower k)) S.carrier := by
  have hgl := D.isGradientLike
  have hT := D.tori_eq_empty
  obtain ⟨hsm, hf, -, hzero, hlz, huz, ⟨hb, -, -, -⟩, -, -⟩ := id hgl
  obtain ⟨s, v, Θ, hs, h, hvw, hzs, hband⟩ := D.exists_centralFlow
  have hu := ha.isCrossingSide
  have hlt' : ∀ (c : ℝ → M) (a b : ℝ), a < b →
      IsMIntegralCurveOn c (fun q => - -D.field q) (Icc a b) → - -D.field (c a) ≠ 0 →
        - -D.height (c a) < - -D.height (c b) := fun c a b hab hc h0 => by
    simpa using hgl.height_lt hT hab (by simpa using hc) (by simpa using h0)
  have hint' : ∀ (c : ℝ → M) (a b : ℝ), a ≤ b →
      IsMIntegralCurveOn c (fun q => -D.field q) (Icc a b) → |(-D.height (c a))| < 1 →
      |(-D.height (c b))| < 1 → (c a ∈ (𝓡∂ 3).interior M ↔ c b ∈ (𝓡∂ 3).interior M) :=
    fun c a b hab hc h1 h2 => by
      have h3 : CurveReaches D.field (c b) (b - a) (c a) := by
        have := (CurveReaches.of_curve hc ordConnected_Icc (left_mem_Icc.2 hab)
          (right_mem_Icc.2 hab)).neg.symm
        simpa using this
      obtain ⟨c', hc', h0', h1'⟩ := h3
      rw [uIcc_of_le (sub_nonneg.2 hab)] at hc'
      rw [abs_neg] at h1 h2
      have h4 := hgl.mem_interior_iff_of_abs_lt hT (sub_nonneg.2 hab) hc'
      rw [h0', h1'] at h4
      exact (h4 h2 h1).symm
  refine ⟨hu.contMDiff_neg, hf.continuous.neg, fun c a b => hgl.height_lt_neg hT, hlt', hint',
    by simpa using hgl.finite_zeros, fun p hp => ?_, fun p hp hgp => ?_,
    fun c p hc hc0 hci hp hlim => ?_, fun q hq => by simpa using hu.height_eq_zero q hq,
    hu.isClosed, hu.subset_closure_interior, hu.mem_closure_boundary, fun y hy => ?_,
    fun q t t' y hy y' hy' h h' => neg_injective
      (ha.crossing_unique hy hy' (by simpa using h.neg) (by simpa using h'.neg)).1,
    fun q hq => ?_, fun q hq hqi => ?_,
    fun q hq => mem_image_of_mem_closure C.isClosed_edgeB hq.1 hq.2, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hu.of_zero p (neg_eq_zero.1 hp)
    exact ⟨h1, by rwa [abs_neg], neg_ne_zero.2 h3, h4⟩
  · obtain ⟨i, rfl⟩ : p ∈ range D.lowerZero := by
      rcases (hzero p).1 (neg_eq_zero.1 hp) with hp' | ⟨j, rfl⟩
      exacts [hp', absurd (neg_pos.1 hgp) (huz j).2.le.not_gt]
    have hp' := neg_eq_zero.1 hp
    obtain ⟨Φ, hΦ, -⟩ := (hlz i).1.exists_isSaddleChart (v := fun q => - -v q) hband
      (hzs _ hp') fun q hq => by rw [neg_neg]; exact hvw q hq.le
    exact h.neg.finite_feet hu.contMDiff_neg (fun c a b => hgl.height_lt_neg hT) hlt' hint'
      (fun q => by rw [abs_neg]; exact abs_le.2 (hb q))
      (fun q hq => by rw [hvw q (by simpa using hq)]) hs (hlz i).1.1
      (by rw [neg_eq_zero, hvw _ (hzs _ hp').le]; exact hp') hgp
      (lt_of_abs_lt (by rw [abs_neg]; exact hzs _ hp')) hΦ
  · rw [neg_eq_zero] at hc0 hp
    obtain ⟨q, hq⟩ := D.range_inclusion.superset ⟨hci, hc0⟩
    have hc' : IsMIntegralCurveOn (c ∘ fun r => r * (-1)) D.field (Iic 0) := by
      refine (show IsMIntegralCurveOn (c ∘ fun r => r * (-1)) D.field
          {r | r * (-1) ∈ Ici (0 : ℝ)} by
        simpa [Pi.smul_def, Pi.neg_def] using hc.comp_mul (-1)).mono fun r (hr : r ≤ 0) => ?_
      show 0 ≤ r * (-1)
      linarith
    have hc0' : (c ∘ fun r => r * (-1)) 0 = c 0 := by simp
    have hlim' : Tendsto (c ∘ fun r => r * (-1)) atBot (𝓝 p) :=
      hlim.comp (by simpa [mul_neg, mul_one] using tendsto_neg_atBot_atTop (G := ℝ))
    obtain ⟨i, rfl⟩ : p ∈ range D.lowerZero := by
      rcases (hzero p).1 hp with hp' | ⟨j, rfl⟩
      · exact hp'
      · obtain ⟨p', hp', hlt, hlim''⟩ := hgl.exists_tendsto_atBot hT hc' (by
          rw [hc0']
          intro h0
          rcases (hzero _).1 h0 with ⟨k, hk⟩ | ⟨k, hk⟩
          exacts [(hlz k).2.ne (hk ▸ hc0), (huz k).2.ne' (hk ▸ hc0)])
        rw [tendsto_nhds_unique hlim'' hlim', hc0', hc0] at hlt
        exact absurd hlt (huz j).2.le.not_gt
    have hmem : c 0 ∈ D.inclusion '' range (D.lower i) :=
      (D.range_lower i).superset ⟨⟨q, hq⟩, _, hc', hc0', hlim'⟩
    exact image_mono (subset_iUnion (fun k => range (D.lower k)) i) hmem
  · obtain ⟨q, hq, t, ht⟩ := hu.exists_start y hy
    exact ⟨q, hq, -t, ht.neg⟩
  · obtain ⟨t, y, hy, ht⟩ := hu.exists_crossing q hq
    exact ⟨-t, y, hy, ht.neg⟩
  · rw [ha.closure_image_interior] at hq
    obtain ⟨p, hp, rfl⟩ := mem_image_of_mem_closure C.isClosed_region hq hqi
    by_cases hpi : p ∈ interior C.region
    · exact Or.inl (mem_image_of_mem _ hpi)
    rcases ha.frontier_eq.subset ⟨subset_closure hp, hpi⟩ with hA | hB
    · obtain ⟨⟨t, y⟩, hr, ht, hy, -⟩ := ha.ends_edgeA p hA
      exact Or.inr (Or.inr ⟨-t, neg_neg_of_pos ht, y, hy, CurveReaches.neg hr⟩)
    · exact Or.inr (Or.inl (mem_image_of_mem _ hB))
  · refine disjoint_image_of_injective D.isEmbedding.injective ?_
    exact disjoint_iUnion_left.2 ha.disjoint_lower

/-- **The crossing times are bounded.** -/
theorem exists_time_bound :
    ∃ B : ℝ, ∀ q ∈ D.inclusion '' interior C.region, ∀ t, ∀ y ∈ S.carrier,
    CurveReaches D.field q t y → t ∈ Icc (-B) B := by
  obtain ⟨B₁, h₁⟩ := ha.isCrossingSide.exists_bound
  obtain ⟨B₂, h₂⟩ := ha.isCrossingSide_neg.exists_bound
  refine ⟨max B₁ B₂, fun q hq t y hy h => ⟨?_, (h₁ q hq t y hy h).trans (le_max_left _ _)⟩⟩
  linarith [h₂ q hq (-t) y hy h.neg, le_max_right B₁ B₂]

/-- A trajectory from a point of the closed region crosses the surface within a bounded time. -/
theorem exists_crossing_of_mem_closure : ∃ B : ℝ, ∀ q ∈ closure (D.inclusion '' C.region),
    ∃ t ∈ Icc (-B) B, ∃ y ∈ S.carrier, CurveReaches D.field q t y := by
  classical
  obtain ⟨B, hB⟩ := ha.exists_time_bound
  refine ⟨B, fun q hq => ?_⟩
  rw [← ha.closure_image_interior] at hq
  have : (𝓝[D.inclusion '' interior C.region] q).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 hq
  let l : Ultrafilter M := Ultrafilter.of (𝓝[D.inclusion '' interior C.region] q)
  have hl : (l : Filter M) ≤ 𝓝[D.inclusion '' interior C.region] q := Ultrafilter.of_le _
  choose! ts ys hys hr using ha.isCrossingSide.exists_crossing
  have hev : ∀ᶠ x in (l : Filter M), ts x ∈ Icc (-B) B ∧ ys x ∈ S.carrier ∧
      CurveReaches D.field x (ts x) (ys x) := by
    filter_upwards [hl eventually_mem_nhdsWithin] with x hx
    exact ⟨hB x hx _ _ (hys x hx).1 (hr x hx), (hys x hx).1, hr x hx⟩
  obtain ⟨τ, hτ, hτl⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map ts)
    (le_principal_iff.2 (hev.mono fun x hx => hx.1))
  obtain ⟨y, hy, hyl⟩ := exists_curveReaches_of_tendsto D.isGradientLike.1
    (hev.mono fun x hx => hx.2.2) (hl.trans nhdsWithin_le_nhds) hτl
  exact ⟨τ, hτ, y, S.isClosed_carrier.mem_of_tendsto hyl (hev.mono fun x hx => hx.2.1), hy⟩

/-- The crossing depends continuously on the point of the closed region. -/
theorem tendsto_crossing {ι : Type*} {l : Filter ι} {qs ys : ι → M} {ts : ι → ℝ} {q y : M}
    {t : ℝ} (hs : ∀ᶠ i in l, qs i ∈ closure (D.inclusion '' C.region) ∧ ys i ∈ S.carrier ∧
      CurveReaches D.field (qs i) (ts i) (ys i))
    (hq : Tendsto qs l (𝓝 q)) (hy : y ∈ S.carrier) (h : CurveReaches D.field q t y) :
    Tendsto ts l (𝓝 t) ∧ Tendsto ys l (𝓝 y) := by
  obtain ⟨B, hB⟩ := ha.exists_crossing_of_mem_closure
  have hts : ∀ᶠ i in l, ts i ∈ Icc (-B) B := hs.mono fun i ⟨hi, hyi, hri⟩ => by
    obtain ⟨t', ht', y', hy', hr'⟩ := hB _ hi
    rwa [(ha.crossing_unique hyi hy' hri hr').1]
  have key : ∀ g : Ultrafilter ι, (g : Filter ι) ≤ l →
      Tendsto ts g (𝓝 t) ∧ Tendsto ys g (𝓝 y) := fun g hg => by
    obtain ⟨τ, -, hτl⟩ := isCompact_Icc.ultrafilter_le_nhds (g.map ts)
      (le_principal_iff.2 (hg hts))
    obtain ⟨y₀, hy₀, hyl⟩ := exists_curveReaches_of_tendsto D.isGradientLike.1
      ((hs.filter_mono hg).mono fun i hi => hi.2.2) (hq.mono_left hg) hτl
    have hy₀S := S.isClosed_carrier.mem_of_tendsto hyl
      ((hs.filter_mono hg).mono fun i hi => hi.2.1)
    obtain ⟨rfl, rfl⟩ := ha.crossing_unique hy hy₀S h hy₀
    exact ⟨hτl, hyl⟩
  exact ⟨(tendsto_iff_ultrafilter _ _ _).2 fun g hg => (key g hg).1,
    (tendsto_iff_ultrafilter _ _ _).2 fun g hg => (key g hg).2⟩

end IsAdaptedTo

end BalancedDiagram

end Sutured
