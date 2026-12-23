import Canon.Lemmas.Supergeometry.Line.CoreBoundary

/-!
# The sides of an object are half lines

In a chart that meets the core the sides of an object are the parts of positive and of negative
time, so that the core of a bordism is, locally and on each fibre, an interval.

## Main results

* `Supermanifold.LineObject.exists_mem_side_iff`: the sides of an object in a chart.
* `Supermanifold.LineObject.exists_convex_image`: the complement of the image of a side is, locally
  and on each fibre, an interval.
-/

open TopologicalSpace Set Filter Topology

noncomputable section

universe u

namespace Supermanifold

variable {S : Supermanifold.{u}}

/-- Near a point of the core the sides of an object are given by the sign of the time. -/
theorem LineObject.exists_mem_side_iff (Y : LineObject S) {c : LineChart Y.total} (hc : c ∈ Y.atlas)
    {y : c.domain} (hy : y.1 ∈ range Y.incl) :
    ∃ σ : ℝ, ∀ᶠ x in 𝓝 y, (x.1 ∈ Y.plus ↔ 0 < σ * (c.position Y.proj x).2) ∧
      (x.1 ∈ Y.minus ↔ σ * (c.position Y.proj x).2 < 0) := by
  let := S.chartedSpace
  have : LocallyConnectedSpace S.space :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin S.evenDim)) S.space
  obtain ⟨W, hWc, hyW, hW⟩ := Y.exists_mem_core_iff hc hy y.2
  let f := c.position Y.proj
  have hf : IsOpenEmbedding f := (Y.isOpenEmbedding c hc).1
  have hfy : f y = (Y.proj y.1, 0) := Prod.ext rfl ((hW ⟨y.1, hyW⟩).1 hy)
  have hfo := hf.isOpenMap.image_mem_nhds (x := y)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (W.2.mem_nhds hyW))
  rw [hfy, mem_nhds_prod_iff] at hfo
  obtain ⟨V, hV, D, hD, hVD⟩ := hfo
  obtain ⟨N, hNV, hN, hyN, hNc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 this (Y.proj y.1) V hV
  obtain ⟨ε, hε, hεD⟩ := Metric.mem_nhds_iff.1 hD
  have hmem {x : c.domain} (hx : f x ∈ N ×ˢ Metric.ball (0 : ℝ) ε) : x.1 ∈ W := by
    obtain ⟨z, hz, e⟩ := hVD (prod_mono hNV hεD hx)
    exact hf.injective e ▸ hz
  have key (s : ℝ) : ∃ U : Opens Y.total.space, (U = Y.plus ∨ U = Y.minus) ∧
      ∀ x : c.domain, f x ∈ N ×ˢ Metric.ball (0 : ℝ) ε → 0 < s * (f x).2 → x.1 ∈ U := by
    have hB : IsPreconnected (Metric.ball (0 : ℝ) ε ∩ {w | 0 < s * w}) :=
      ((convex_ball _ _).inter (convex_halfSpace_gt (s • LinearMap.id).isLinear 0)).isPreconnected
    have hP := ((hNc.isPreconnected.prod hB).preimage_of_isOpenMap hf.injective hf.isOpenMap
      fun z hz => image_subset_range _ _ (hVD ⟨hNV hz.1, hεD hz.2.1⟩)).image _
        continuous_subtype_val.continuousOn
    have hs : Subtype.val '' (f ⁻¹' (N ×ˢ (Metric.ball (0 : ℝ) ε ∩ {w | 0 < s * w}))) ⊆
        (Y.plus : Set Y.total.space) ∪ Y.minus := by
      rintro _ ⟨x, ⟨hx, hx', h⟩, rfl⟩
      refine Y.compl_core.subset fun hx₀ => ?_
      have h₀ : (f x).2 = 0 := (hW ⟨x.1, hmem ⟨hx, hx'⟩⟩).1 hx₀
      rw [mem_ofPred, h₀, mul_zero] at h
      exact h.false
    rcases hP.subset_or_subset Y.plus.2 Y.minus.2 Y.disjoint_sides hs with h | h
    · exact ⟨_, .inl rfl, fun x hx hs => h ⟨x, ⟨hx.1, hx.2, hs⟩, rfl⟩⟩
    · exact ⟨_, .inr rfl, fun x hx hs => h ⟨x, ⟨hx.1, hx.2, hs⟩, rfl⟩⟩
  obtain ⟨U₁, hU₁, h₁⟩ := key 1
  obtain ⟨U₂, hU₂, h₂⟩ := key (-1)
  have hc₀ {x : Y.total.space} (hx : x ∈ range Y.incl) : x ∉ Y.plus ∧ x ∉ Y.minus :=
    ⟨fun h => Y.compl_core.superset (.inl h) hx, fun h => Y.compl_core.superset (.inr h) hx⟩
  have hpm {x : Y.total.space} (hx : x ∈ Y.plus) : x ∉ Y.minus :=
    disjoint_left.1 Y.disjoint_sides hx
  have h : ∀ᶠ x in 𝓝 y, (0 < (f x).2 → x.1 ∈ U₁) ∧ ((f x).2 < 0 → x.1 ∈ U₂) ∧
      ((f x).2 = 0 → x.1 ∈ range Y.incl) := by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
      (hfy.symm ▸ prod_mem_nhds (hN.mem_nhds hyN) (Metric.ball_mem_nhds _ hε))] with x hx
    exact ⟨fun h => h₁ x hx (by rwa [one_mul]), fun h => h₂ x hx (by rwa [neg_one_mul, neg_pos]),
      (hW ⟨x.1, hmem hx⟩).2⟩
  have hcl (U : Opens Y.total.space) (hU : y.1 ∈ closure (U : Set Y.total.space)) :
      ∃ᶠ x in 𝓝 y, x.1 ∈ U := by
    rw [mem_closure_iff_frequently, ← c.domain.isOpenEmbedding'.map_nhds_eq y] at hU
    exact hU
  have hne (U U' : Opens Y.total.space) (hU : y.1 ∈ closure (U' : Set Y.total.space))
      (hd : ∀ {x}, x ∈ U' → x ∉ U) (hd' : ∀ {x}, x ∈ U' → x ∉ range Y.incl) (h₁ : U₁ = U) :
      U₂ ≠ U := by
    rintro rfl
    subst h₁
    obtain ⟨x, hx, h, h', h₀⟩ := ((hcl U' hU).and_eventually h).exists
    rcases lt_trichotomy (f x).2 0 with hlt | heq | hgt
    exacts [hd hx (h' hlt), hd' hx (h₀ heq), hd hx (h hgt)]
  have hp := hne Y.plus Y.minus (Y.core_subset_closure hy).2 (fun h h' => hpm h' h)
    fun h h' => (hc₀ h').2 h
  have hm := hne Y.minus Y.plus (Y.core_subset_closure hy).1 hpm fun h h' => (hc₀ h').1 h
  rcases hU₁ with rfl | rfl <;> rcases hU₂ with rfl | rfl
  · exact (hp rfl rfl).elim
  · refine ⟨1, h.mono fun x ⟨h₁, h₂, h₃⟩ => ?_⟩
    rw [one_mul]
    refine ⟨⟨fun hx => ?_, h₁⟩, fun hx => ?_, h₂⟩ <;>
      rcases lt_trichotomy (f x).2 0 with h | h | h
    exacts [(hpm hx (h₂ h)).elim, ((hc₀ (h₃ h)).1 hx).elim, h, h, ((hc₀ (h₃ h)).2 hx).elim,
      (hpm (h₁ h) hx).elim]
  · refine ⟨-1, h.mono fun x ⟨h₁, h₂, h₃⟩ => ?_⟩
    rw [neg_one_mul, neg_pos, neg_lt_zero]
    refine ⟨⟨fun hx => ?_, h₂⟩, fun hx => ?_, h₁⟩ <;>
      rcases lt_trichotomy (f x).2 0 with h | h | h
    exacts [h, ((hc₀ (h₃ h)).1 hx).elim, (hpm hx (h₁ h)).elim, (hpm (h₂ h) hx).elim,
      ((hc₀ (h₃ h)).2 hx).elim, h]
  · exact (hm rfl rfl).elim

/-- Near each point an isometry adds a function of the parameters to the time. -/
theorem LineFamily.IsIsometry.exists_shift {S' : Supermanifold.{u}} {f : Hom S' S}
    {Y' : LineFamily S'} {Y : LineFamily S} {φ : LocalHom Y'.total Y.total}
    (h : IsIsometry f Y' Y φ) {c' : LineChart Y'.total} (hc' : c' ∈ Y'.atlas)
    {c : LineChart Y.total} (hc : c ∈ Y.atlas) {y : φ.domain} (hy : y.1 ∈ c'.domain)
    (hy' : φ.map y ∈ c.domain) : ∃ a : S'.space → ℝ, ∀ᶠ x in 𝓝 y,
      ∃ (h : x.1 ∈ c'.domain) (h' : φ.map x ∈ c.domain), (c.position Y.proj ⟨φ.map x, h'⟩).2 =
        a (Y'.proj x.1) + (c'.position Y'.proj ⟨x.1, h⟩).2 := by
  obtain ⟨V, g, W, h₁, h₂, hV, hyW, e⟩ := h.2 c' hc' c hc y hy hy'
  classical
  let a (t : S'.space) : ℝ := if ht : t ∈ V then S'.evalAt ⟨t, ht⟩ g.shift else 0
  have ha (t : V) : S'.evalAt t g.shift = a t := (dif_pos t.2 : a t = _).symm
  refine ⟨a, ?_⟩
  filter_upwards [W.2.mem_nhds hyW] with x hx
  refine ⟨h₁ hx, h₂ hx, ?_⟩
  let M := Y'.total.sub φ.domain
  have e₁ := (evalAt_restrict (M := M) h₂ ⟨x, hx⟩ (c.pullback φ.map).coords.time).symm.trans
    (congrArg (fun m => M.evalAt (⟨x, hx⟩ : W) (SuperCommAlgebra.LinePoint.time m)) e)
  rw [evalAt_time_apply] at e₁
  exact (evalAt_pullback φ.map c.coords.time ⟨x, h₂ hx⟩).symm.trans (e₁.trans (congrArg₂ (· + ·)
    ((Hom.evalAt_pullTo _ hV g.shift ⟨x, hx⟩).trans (ha ⟨_, hV hx⟩))
      ((evalAt_restrict h₁ ⟨x, hx⟩ _).trans
        (evalAt_pullback (Y'.total.incl φ.domain) c'.coords.time ⟨x, h₁ hx⟩))))

/-- Near the image of a point of the core an isometry maps each side of an object, on each fibre, to
the complement of an interval. -/
theorem LineObject.exists_image_side_iff (Y : LineObject S) {Z : LineFamily S}
    {φ : LocalHom Y.total Z.total} (hφ : LineFamily.IsIsometry (.id S) Y.toLineFamily Z φ)
    {y : φ.domain} (hy : y.1 ∈ range Y.incl) {c : LineChart Z.total} (hc : c ∈ Z.atlas)
    (hyc : φ.map y ∈ c.domain) {U : Opens Y.total.space} (hU : U = Y.plus ∨ U = Y.minus) :
    ∃ A : Opens φ.domain, y ∈ A ∧ ∃ H : S.space → Set ℝ, (∀ t, Convex ℝ (H t)) ∧
      ∀ᶠ q in 𝓝 (⟨φ.map y, hyc⟩ : c.domain), (q.1 ∈ φ.map '' (A ∩ Subtype.val ⁻¹' (U : Set _)) ↔
        (c.position Z.proj q).2 ∉ H (Z.proj q.1)) := by
  obtain ⟨c', hc', hyc'⟩ := Y.exists_chart y.1
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ᶠ x in 𝓝 (⟨y.1, hyc'⟩ : c'.domain),
      (x.1 ∈ U ↔ 0 < σ * (c'.position Y.proj x).2) := by
    obtain ⟨σ, hσ⟩ := Y.exists_mem_side_iff hc' (y := ⟨y.1, hyc'⟩) hy
    rcases hU with rfl | rfl
    · exact ⟨σ, hσ.mono fun x h => h.1⟩
    · exact ⟨-σ, hσ.mono fun x h => by rw [neg_mul, neg_pos, h.2]⟩
  obtain ⟨a, ha⟩ := hφ.exists_shift hc' hc hyc' hyc
  have hσ' : ∀ᶠ z in 𝓝 y.1, ∀ h : z ∈ c'.domain,
      (z ∈ U ↔ 0 < σ * (c'.position Y.proj ⟨z, h⟩).2) := by
    rw [← c'.domain.isOpenEmbedding'.map_nhds_eq ⟨y.1, hyc'⟩]
    exact hσ.mono fun x hx _ => hx
  obtain ⟨A, hA, hAo, hyA⟩ :=
    mem_nhds_iff.1 (inter_mem ha (continuous_subtype_val.continuousAt.eventually hσ'))
  have hp (x : φ.domain) : Z.proj (φ.map x) = Y.proj x.1 := hφ.proj_apply x
  have hinj : InjOn φ.map A := fun x hx x' hx' e => by
    obtain ⟨⟨h, h₁, h₂⟩, -⟩ := hA hx
    obtain ⟨⟨h', h₁', h₂'⟩, -⟩ := hA hx'
    have hpe : Y.proj x.1 = Y.proj x'.1 := (hp x).symm.trans ((congrArg Z.proj e).trans (hp x'))
    have h₃ : (c.position Z.proj ⟨φ.map x, h₁⟩).2 = (c.position Z.proj ⟨φ.map x', h₁'⟩).2 := by
      simp only [e]
    rw [h₂, h₂', hpe, add_right_inj] at h₃
    have h₄ := (Y.isOpenEmbedding c' hc').1.injective
      (Prod.ext hpe h₃ : c'.position Y.proj ⟨x.1, h⟩ = c'.position Y.proj ⟨x'.1, h'⟩)
    exact Subtype.ext (congrArg (fun z : c'.domain => z.1) h₄)
  refine ⟨⟨A, hAo⟩, hyA, fun t => {w | σ * w ≤ σ * a t}, fun t =>
    convex_halfSpace_le (LinearMap.mulLeft ℝ σ).isLinear _, ?_⟩
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (hφ.isOpenMap.image_mem_nhds (hAo.mem_nhds hyA))] with q hq
  obtain ⟨x, hxA, hxq⟩ := hq
  obtain ⟨⟨h, h₁, h₂⟩, h₃⟩ := hA hxA
  obtain rfl : (⟨φ.map x, h₁⟩ : c.domain) = q := Subtype.ext hxq
  have hU' : φ.map x ∈ φ.map '' (A ∩ Subtype.val ⁻¹' (U : Set Y.total.space)) ↔ x.1 ∈ U :=
    ⟨fun ⟨x', hx', e⟩ => hinj hx'.1 hxA e ▸ hx'.2, fun h => ⟨x, ⟨hxA, h⟩, rfl⟩⟩
  refine hU'.trans ((h₃ h).trans ?_)
  rw [h₂, not_le, hp, mul_add, lt_add_iff_pos_right]

/-- On each fibre the complement of what an isometry, defined near the core, makes of a side of an
object is, locally, an interval. -/
theorem LineObject.exists_convex_image (Y : LineObject S) {Z : LineFamily S}
    {φ : LocalHom Y.total Z.total} (hφ : LineFamily.IsIsometry (.id S) Y.toLineFamily Z φ)
    (h : range Y.incl ⊆ φ.domain) {c : LineChart Z.total} (hc : c ∈ Z.atlas) (x : c.domain)
    {U : Opens Y.total.space} (hU : U = Y.plus ∨ U = Y.minus) :
    ∃ V : Opens Y.total.space, range Y.incl ⊆ V ∧ ∃ H : S.space → Set ℝ, (∀ t, Convex ℝ (H t)) ∧
      ∀ᶠ q in 𝓝 x, (q.1 ∈ φ.image (V ∩ U) ↔ (c.position Z.proj q).2 ∉ H (Z.proj q.1)) := by
  let i (y : Y.core.space) : φ.domain := ⟨Y.incl y, h ⟨y, rfl⟩⟩
  have hg : IsProperMap fun y => φ.map (i y) := Y.isProperMap_image hφ h
  let K : Set Y.core.space := {y | φ.map (i y) = x}
  have hK : K.Finite := by
    refine (hg.isCompact_preimage (isCompact_singleton (x := x.1))).finite
      (isDiscrete_iff_forall_mem_exists_isOpen.2 fun y hy => ?_)
    obtain ⟨N, hN, hNi⟩ :=
      isLocallyInjective_iff_nhds.1 Y.isLocalHomeomorph_core.isLocallyInjective y
    obtain ⟨O, hON, hO, hyO⟩ := mem_nhds_iff.1 hN
    refine ⟨O, hO, eq_singleton_iff_unique_mem.2
      ⟨⟨hyO, hy⟩, fun z hz => hNi (hON hz.1) (hON hyO) ?_⟩⟩
    exact (hφ.proj_apply (i z)).symm.trans
      ((congrArg Z.proj (hz.2.trans hy.symm)).trans (hφ.proj_apply (i y)))
  choose! A hA H hH hAH using fun y (hy : y ∈ K) => Y.exists_image_side_iff hφ (y := i y)
    ⟨y, rfl⟩ hc (show φ.map (i y) ∈ c.domain from (show _ = x.1 from hy).symm ▸ x.2) hU
  let W : Opens φ.domain := ⨆ y ∈ K, A y
  have hW {z : φ.domain} : z ∈ W ↔ ∃ y ∈ K, z ∈ A y := by simp [W]
  have hT : IsClosed ((fun y => φ.map (i y)) '' {y | i y ∉ W}) := hg.isClosedMap _
    (W.2.isClosed_compl.preimage (Y.incl.toContinuousMap.continuous.subtype_mk _))
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.disjoint_iff.1 (RegularSpace.regular hT (a := x.1) (by
    rintro ⟨y, hy, h⟩
    exact hy (hW.2 ⟨y, h, hA y h⟩)))
  obtain ⟨O, hO, hTO, hOs⟩ := mem_nhdsSet_iff_exists.1 hs
  refine ⟨subImage (W ⊔ Opens.comap φ.map.toContinuousMap ⟨O, hO⟩), ?_,
    fun t => ⋂ y ∈ K, H y t, fun t => convex_iInter₂ fun y hy => hH y hy t, ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨i y, ?_, rfl⟩
    by_cases h : i y ∈ W
    · exact .inl h
    · exact .inr (hTO ⟨y, h, rfl⟩)
  have h' := (eventually_all_finite hK).2 fun y (hy : y ∈ K) => show ∀ᶠ q in 𝓝 x, _ from
    (Subtype.ext hy : (⟨φ.map (i y), _⟩ : c.domain) = x) ▸ hAH y hy
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds ht, h'] with q hq h'
  simp only [mem_iInter, not_forall]
  constructor
  · rintro ⟨z, ⟨⟨z', hz, e⟩, hzU⟩, hzq⟩
    obtain rfl := Subtype.ext e
    rcases hz with hz | hz
    · obtain ⟨y, hy, hzA⟩ := hW.1 hz
      exact ⟨y, hy, (h' y hy).1 ⟨z', ⟨hzA, hzU⟩, hzq⟩⟩
    · exact (disjoint_left.1 hst (hOs hz) (hzq ▸ hq)).elim
  · rintro ⟨y, hy, hq'⟩
    obtain ⟨z, ⟨hzA, hzU⟩, hzq⟩ := (h' y hy).2 hq'
    exact ⟨z, ⟨⟨z, .inl (hW.2 ⟨y, hy, hzA⟩), rfl⟩, hzU⟩, hzq⟩

end Supermanifold

end
