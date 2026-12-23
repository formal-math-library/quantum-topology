import Canon.Lemmas.Supergeometry.Line.CoreBoundary
import Canon.Lemmas.Supergeometry.Line.OverPoint
import Canon.Lemmas.Supergeometry.Line.Rigidity
import Canon.Lemmas.Supergeometry.OddCoefficient

/-!
# Spinors on the core of an object over a point

The core of an object over a point consists of finitely many points, near each of which the spinors
are the multiples of the odd coordinate of a chart.

## Main results

* `Supermanifold.LineObject.existsUnique_isMultipleAt`: the coefficient of a spinor at a point of
  the core.
* `Supermanifold.LineObject.exists_sign`: the sign of the time on the positive side near a point of
  the core.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint)

variable {M N S : Supermanifold.{u}}

theorem chartDomain_eq_singleton (h : M.evenDim = 0) (x : M.space) :
    (M.chartDomain x : Set M.space) = {x} := by
  have : IsEmpty (Fin M.evenDim) := h ▸ Fin.isEmpty
  refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 (M.mem_chartDomain x))
  have e : M.chartMap x ⟨y, hy⟩ = M.chartMap x ⟨x, M.mem_chartDomain x⟩ :=
    Subtype.ext (Subsingleton.elim _ _)
  exact congrArg Subtype.val ((M.chartMap x).injective e)

/-- Without even coordinates, functions on a point are equal if their values are. -/
theorem eq_of_chartEval_eq (h : M.evenDim = 0) {x : M.space} {U : Opens M.space}
    (hU : ∀ y ∈ U, y = x) {a b : M.functions U} (hab : ∀ hx : x ∈ U,
      M.chartEval x (M.mem_chartDomain x) hx a = M.chartEval x (M.mem_chartDomain x) hx b) :
    a = b := M.ext_chartEval fun x₀ y hy hyU => by
  obtain rfl := hU y hyU
  obtain rfl : y = x₀ := (M.chartDomain_eq_singleton h x₀).subset hy
  exact hab hyU

/-- There are functions near a point with any given value in the exterior algebra. -/
theorem exists_chartEval_eq (x : M.space) (w : ExteriorAlgebra ℝ (Fin M.oddDim → ℝ)) :
    ∃ (V : Opens M.space) (hV : x ∈ V) (a : M.functions V),
      M.chartEval x (M.mem_chartDomain x) hV a = w := by
  refine ⟨chartPreimage (M.chartMap x) (M.chartImage x), ⟨⟨x, M.mem_chartDomain x⟩,
    (M.chartMap x ⟨x, M.mem_chartDomain x⟩).2, rfl⟩,
    (M.chartTriv x _ le_rfl).symm (ofGrassmann _ w), ?_⟩
  refine (M.chartTriv_restrict x _ _ (M.chartCoords_le x _) le_rfl _ _).trans ?_
  rw [AlgEquiv.apply_symm_apply]
  rfl

/-- The odd elements of the exterior algebra of a line are the multiples of any of them that is not
zero. -/
theorem exists_eq_smul_of_involute {n : ℕ} (hn : n = 1) {w θ : ExteriorAlgebra ℝ (Fin n → ℝ)}
    (hw : CliffordAlgebra.involute w = -w) (hθ : CliffordAlgebra.involute θ = -θ) (h : θ ≠ 0) :
    ∃ r : ℝ, w = r • θ := by
  subst hn
  have key : ∀ {w : ExteriorAlgebra ℝ (Fin 1 → ℝ)}, CliffordAlgebra.involute w = -w →
      ∃ s : ℝ, w = s • ExteriorAlgebra.ι ℝ (Pi.single 0 1) := fun {w} hw => by
    obtain ⟨r, s, rfl⟩ := exists_eq_add_smul_ι w
    have hι : CliffordAlgebra.involute (ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 1 → ℝ)) =
        -ExteriorAlgebra.ι ℝ (Pi.single 0 1) := CliffordAlgebra.involute_ι _
    rw [map_add, AlgHom.commutes, map_smul, hι, smul_neg, neg_add, add_left_inj] at hw
    have hr : r = 0 := self_eq_neg.1 (by
      have := congrArg ExteriorAlgebra.algebraMapInv hw
      rwa [map_neg, AlgHom.commutes] at this)
    exact ⟨s, by rw [hr, map_zero, zero_add]⟩
  obtain ⟨s, rfl⟩ := key hw
  obtain ⟨t, rfl⟩ := key hθ
  have ht : t ≠ 0 := by rintro rfl; exact h (zero_smul ℝ _)
  exact ⟨s / t, by rw [smul_smul, div_mul_cancel₀ s ht]⟩

/-- Two morphisms to a point are equal. -/
theorem hom_ext_of_isPoint (hS : S.IsPoint) (f g : Hom M S) : f = g := by
  obtain ⟨-, ho, ⟨hu⟩⟩ := hS
  refine Hom.ext_of_pullback (ContinuousMap.ext fun _ => Subsingleton.elim _ _) fun V a => ?_
  obtain ⟨r, rfl⟩ := exists_eq_algebraMap ho a
  exact ((f.pullback V).toAlgHom.commutes r).trans (((M.restrict _).toAlgHom.commutes r).symm.trans
    (congrArg _ ((g.pullback V).toAlgHom.commutes r).symm))

theorem IsMultipleAt.chartEval_eq {U V : Opens M.space} {a : M.functions U} {b : M.functions V}
    {x : M.space} {r : ℝ} (h : IsMultipleAt a b x r) (x₀ : M.space) (hx : x ∈ M.chartDomain x₀)
    (hU : x ∈ U) (hV : x ∈ V) : M.chartEval x₀ hx hU a = r • M.chartEval x₀ hx hV b := by
  obtain ⟨W, h₁, h₂, hW, e⟩ := h
  rw [← M.chartEval_restrict x₀ h₁ hx hW, e, map_smul, M.chartEval_restrict]

theorem IsMultipleAt.pullback {U V : Opens M.space} {a : M.functions U} {b : M.functions V}
    (f : Hom N M) {y : N.space} {r : ℝ} (h : IsMultipleAt a b (f y) r) :
    IsMultipleAt (f.pullback U a) (f.pullback V b) y r := by
  obtain ⟨W, h, h', hy, e⟩ := h
  refine ⟨Opens.comap f.toContinuousMap W, fun _ hx => h hx, fun _ hx => h' hx, hy, ?_⟩
  exact (f.pullback_restrict h a).symm.trans ((congrArg (f.pullback W) e).trans
    ((map_smul _ _ _).trans (congrArg _ (f.pullback_restrict h' b))))

/-- The coefficient of a multiple of the odd coordinate is determined. -/
theorem LineChart.IsOpenEmbedding.eq_of_isMultipleAt {M S : Supermanifold.{0}} {p : Hom M S}
    {c : LineChart M} (hc : c.IsOpenEmbedding p) {U : Opens M.space} {a : M.functions U}
    {y : M.space} {r s : ℝ}
    (h : IsMultipleAt a c.coords.odd y r) (h' : IsMultipleAt a c.coords.odd y s) : r = s := by
  obtain ⟨W, hW, hW', hy, e⟩ := h
  obtain ⟨V, hV, hV', hy', e'⟩ := h'
  have e₁ := congrArg (M.restrict (inf_le_left : W ⊓ V ≤ W)) e
  have e₂ := congrArg (M.restrict (inf_le_right : W ⊓ V ≤ V)) e'
  rw [map_smul, M.restrict_restrict, M.restrict_restrict] at e₁ e₂
  have h := e₁.symm.trans e₂
  rw [← sub_eq_zero, ← sub_smul] at h
  by_contra hrs
  exact hc.restrict_odd_ne_zero (W := W ⊓ V) _ ⟨hy, hy'⟩
    ((smul_eq_zero_iff_right (sub_ne_zero.2 hrs)).1 h)

namespace LineObject

variable (Y : LineObject S)

/-- The odd coordinate of a chart does not vanish on the core. -/
theorem chartEval_odd_ne_zero (hS : S.IsPoint) {c : LineChart Y.total} (hc : c ∈ Y.atlas)
    {y : Y.core.space} (hy : y ∈ Opens.comap Y.incl.toContinuousMap c.domain) :
    Y.core.chartEval y (Y.core.mem_chartDomain y) hy (Y.incl.pullback c.domain c.coords.odd) ≠
      0 := by
  intro h0
  have he : Y.core.evenDim = 0 := Y.evenDim_core.trans hS.1
  have ho : Y.core.oddDim = 1 := Y.oddDim_core.trans (congrArg (· + 1) hS.2.1)
  let O : Opens Y.core.space := Y.core.chartDomain y
  have hO : ∀ t ∈ O, t = y := fun t ht => (Y.core.chartDomain_eq_singleton he y).subset ht
  let K := Y.core.sub O
  let f : Hom K Y.total := Y.incl.comp (Y.core.incl O)
  have hf : ⊤ ≤ Opens.comap f.toContinuousMap c.domain := fun t _ =>
    show Y.incl t.1 ∈ c.domain from hO t.1 t.2 ▸ hy
  have hz : f.pullback c.domain c.coords.odd = 0 := by
    refine Y.core.eq_of_chartEval_eq he (x := y) ?_ fun hy' =>
      (Y.core.chartEval_restrict _ _ _ _ _).trans (h0.trans (map_zero _).symm)
    rintro _ ⟨t, -, rfl⟩
    exact hO t.1 t.2
  let f' : Hom K Y.total := f.comp (parityHom K)
  have hff' : f = f' := by
    refine (Y.isOpenEmbedding c hc).hom_ext (fun _ => hf trivial) (fun _ => hf trivial)
      (hom_ext_of_isPoint hS _ _)
      (congrArg (LinePoint.map (K.restrict hf)) (a₁ := c.coords.map (f.pullback c.domain))
        (a₂ := c.coords.map (f'.pullback c.domain)) (LinePoint.ext ?_ ?_))
    · exact (congrArg (f.pullback c.domain) c.coords.parity_time).symm.trans
        ((f.pullback c.domain).map_parity _)
    · exact hz.trans ((congrArg (K.functions _).parity hz).trans (map_zero _)).symm
  let w : ExteriorAlgebra ℝ (Fin Y.core.oddDim → ℝ) := ExteriorAlgebra.ι ℝ fun _ => 1
  obtain ⟨V, hV, b, hb⟩ := Y.core.exists_chartEval_eq y w
  obtain ⟨W, hWV, a, hyW, ha⟩ := Y.isEmbedding_incl.2 V b y hV
  have e := congrArg (fun k : SuperCommAlgebra.Hom _ _ => k a) (Hom.pullTo_congr hff' (V := W)
    (W := Opens.comap f.toContinuousMap W) le_rfl le_rfl)
  have hyy : y ∈ subImage (Opens.comap f.toContinuousMap W) :=
    ⟨⟨y, Y.core.mem_chartDomain y⟩, hyW, rfl⟩
  have hb' : Y.core.chartEval y (Y.core.mem_chartDomain y) hyy (f.pullback W a) = w := by
    refine (Y.core.chartEval_restrict _ _ _ _ _).trans ((congrArg (Y.core.chartEval y
      (Y.core.mem_chartDomain y) hyW) ha).trans ?_)
    exact (Y.core.chartEval_restrict _ _ _ _ _).trans hb
  have e' := (K.restrict_refl _ _).symm.trans (e.trans (K.restrict_refl _ _))
  have := hb'.symm.trans ((congrArg (Y.core.chartEval y (Y.core.mem_chartDomain y) hyy) e').trans
    ((Y.core.chartEval_parity _ _ _ _).trans (congrArg CliffordAlgebra.involute hb')))
  have hw := (this.trans (CliffordAlgebra.involute_ι _)).trans (map_neg _ _).symm
  have := congrFun (ExteriorAlgebra.ι_inj ℝ _ _ |>.1 hw) (Fin.cast ho.symm 0)
  norm_num at this

theorem parity_pullback_odd (c : LineChart Y.total) : (Y.core.functions _).parity
    (Y.incl.pullback c.domain c.coords.odd) = -Y.incl.pullback c.domain c.coords.odd :=
  ((Y.incl.pullback c.domain).map_parity _).symm.trans
    ((congrArg _ c.coords.parity_odd).trans (map_neg _ _))

/-- The coefficient of a spinor at a point of the core. -/
theorem existsUnique_isMultipleAt (hS : S.IsPoint) {c : LineChart Y.total} (hc : c ∈ Y.atlas)
    {y : Y.core.space} (hy : Y.incl y ∈ c.domain) (a : Y.core.oddFunctions ⊤) :
    ∃! r, IsMultipleAt a.1 (Y.incl.pullback c.domain c.coords.odd) y r := by
  have he : Y.core.evenDim = 0 := Y.evenDim_core.trans hS.1
  have ho : Y.core.oddDim = 1 := Y.oddDim_core.trans (congrArg (· + 1) hS.2.1)
  have hy' : y ∈ Opens.comap Y.incl.toContinuousMap c.domain := hy
  have h0 := Y.chartEval_odd_ne_zero hS hc hy'
  obtain ⟨r, hr⟩ := exists_eq_smul_of_involute ho
    ((Y.core.chartEval_parity y (Y.core.mem_chartDomain y) (Opens.mem_top y) a.1).symm.trans
      ((congrArg _ a.2).trans (map_neg _ _)))
    ((Y.core.chartEval_parity y (Y.core.mem_chartDomain y) hy' _).symm.trans
      ((congrArg _ (Y.parity_pullback_odd c)).trans (map_neg _ _))) h0
  let O := Y.core.chartDomain y ⊓ Opens.comap Y.incl.toContinuousMap c.domain
  have hO : ∀ z ∈ O, z = y := fun z hz => (Y.core.chartDomain_eq_singleton he y).subset hz.1
  refine ⟨r, ⟨O, le_top, inf_le_right, ⟨Y.core.mem_chartDomain y, hy'⟩,
    Y.core.eq_of_chartEval_eq he hO fun h => ?_⟩, fun r' ⟨W, h, h', hyW, e⟩ => ?_⟩
  · rw [map_smul, Y.core.chartEval_restrict, Y.core.chartEval_restrict, hr]
  · have := congrArg (Y.core.chartEval y (Y.core.mem_chartDomain y) hyW) e
    rw [map_smul, Y.core.chartEval_restrict, Y.core.chartEval_restrict, hr] at this
    exact (smul_left_injective ℝ h0 this).symm

/-- Over a point the time in a chart identifies its domain with an open set of times. -/
theorem isOpenEmbedding_time (hS : S.IsPoint) {c : LineChart Y.total} (hc : c ∈ Y.atlas) :
    IsOpenEmbedding fun z : c.domain => Y.total.evalAt z c.coords.time := by
  obtain ⟨-, -, ⟨hu⟩⟩ := hS
  exact (Homeomorph.uniqueProd S.space ℝ).isOpenEmbedding.comp (Y.isOpenEmbedding c hc).1

/-- Near a point of the core, the positive side is that of positive or that of negative time, and
the negative side is the other one. -/
theorem exists_sign (hS : S.IsPoint) {c : LineChart Y.total} (hc : c ∈ Y.atlas)
    {y : Y.core.space} (hy : Y.incl y ∈ c.domain) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ᶠ z : c.domain in 𝓝 ⟨Y.incl y, hy⟩,
        (z.1 ∈ Y.plus → 0 < ε * Y.total.evalAt z c.coords.time) ∧
          (z.1 ∈ Y.minus → ε * Y.total.evalAt z c.coords.time < 0) := by
  let τ : c.domain → ℝ := fun z => Y.total.evalAt z c.coords.time
  have hτ : IsOpenEmbedding τ := Y.isOpenEmbedding_time hS hc
  let x : c.domain := ⟨Y.incl y, hy⟩
  have hx : τ x = 0 := Y.evalAt_time hc hy
  obtain ⟨δ, hδ, hr⟩ := Metric.isOpen_iff.1 hτ.isOpen_range 0 ⟨x, hx⟩
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hr
  have hI : Ioo (-δ) δ ∈ 𝓝 (τ x) := isOpen_Ioo.mem_nhds (hx ▸ ⟨neg_neg_iff_pos.2 hδ, hδ⟩)
  have h₀ (z : c.domain) : z.1 ∈ range Y.incl ↔ τ z = 0 := by
    refine ⟨?_, fun h => ⟨y, congrArg Subtype.val (hτ.injective (hx.trans h.symm))⟩⟩
    obtain ⟨_, hz⟩ := z
    rintro ⟨y', rfl⟩
    exact Y.evalAt_time hc hz
  have hlt (z : c.domain) (hz : z.1 ∈ (range Y.incl)ᶜ) : τ z < 0 ∨ 0 < τ z :=
    lt_or_gt_of_ne (mt (h₀ z).2 hz)
  have hd (z : c.domain) (hp : z.1 ∈ Y.plus) (hm : z.1 ∈ Y.minus) : False :=
    disjoint_left.1 Y.disjoint_sides hp hm
  have side (I : Set ℝ) (hI : IsPreconnected I) (hIr : I ⊆ Ioo (-δ) δ) (h0 : 0 ∉ I) :
      τ ⁻¹' I ⊆ Subtype.val ⁻¹' (Y.plus : Set Y.total.space) ∨
        τ ⁻¹' I ⊆ Subtype.val ⁻¹' (Y.minus : Set Y.total.space) :=
    (hI.preimage_of_isOpenMap hτ.injective hτ.isOpenMap (hIr.trans hr)).subset_or_subset
      (Y.plus.2.preimage continuous_subtype_val) (Y.minus.2.preimage continuous_subtype_val)
      (Y.disjoint_sides.preimage _) fun z hz =>
        Y.compl_core.subset fun h => h0 ((h₀ z).1 h ▸ hz)
  have near (P : Set Y.total.space) (hP : x.1 ∈ closure P) (hP' : P ⊆ (range Y.incl)ᶜ) :
      ∃ z : c.domain, z.1 ∈ P ∧ (τ z ∈ Ioo (-δ) 0 ∨ τ z ∈ Ioo 0 δ) := by
    obtain ⟨_, ⟨z, hz, rfl⟩, hzP⟩ := mem_closure_iff.1 hP _ (c.domain.2.isOpenMap_subtype_val _
      (isOpen_Ioo.preimage hτ.continuous)) ⟨x, (mem_of_mem_nhds hI : τ x ∈ _), rfl⟩
    exact ⟨z, hzP, (hlt z (hP' hzP)).imp (fun h => ⟨hz.1, h⟩) fun h => ⟨h, hz.2⟩⟩
  have hp : (Y.plus : Set Y.total.space) ⊆ (range Y.incl)ᶜ := Y.compl_core ▸ subset_union_left
  have hm : (Y.minus : Set Y.total.space) ⊆ (range Y.incl)ᶜ := Y.compl_core ▸ subset_union_right
  have hev := hτ.continuous.continuousAt.eventually_mem hI
  rcases side (Ioo 0 δ) isPreconnected_Ioo (Ioo_subset_Ioo_left (neg_neg_iff_pos.2 hδ).le)
    (fun h => h.1.false) with s₁ | s₁ <;>
  rcases side (Ioo (-δ) 0) isPreconnected_Ioo (Ioo_subset_Ioo_right hδ.le)
    (fun h => h.2.false) with s₂ | s₂
  · obtain ⟨z, hz, h | h⟩ := near _ (Y.core_subset_closure ⟨y, rfl⟩).2 hm
    exacts [(hd z (s₂ h) hz).elim, (hd z (s₁ h) hz).elim]
  · refine ⟨1, .inl rfl, hev.mono fun z hz => ?_⟩
    rw [one_mul]
    exact ⟨fun h => (hlt z (hp h)).resolve_left fun h' => hd z h (s₂ ⟨hz.1, h'⟩),
      fun h => (hlt z (hm h)).resolve_right fun h' => hd z (s₁ ⟨h', hz.2⟩) h⟩
  · refine ⟨-1, .inr rfl, hev.mono fun z hz => ?_⟩
    rw [neg_one_mul, neg_pos, neg_lt_zero]
    exact ⟨fun h => (hlt z (hp h)).resolve_right fun h' => hd z h (s₁ ⟨h', hz.2⟩),
      fun h => (hlt z (hm h)).resolve_left fun h' => hd z (s₂ ⟨hz.1, h'⟩) h⟩
  · obtain ⟨z, hz, h | h⟩ := near _ (Y.core_subset_closure ⟨y, rfl⟩).1 hp
    exacts [(hd z hz (s₂ h)).elim, (hd z hz (s₁ h)).elim]

/-- The sign of the time on the positive side is determined. -/
theorem sign_unique {c : LineChart Y.total} {y : Y.core.space} (hy : Y.incl y ∈ c.domain) {ε ε' : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (h : ∀ᶠ z : c.domain in 𝓝 ⟨Y.incl y, hy⟩, z.1 ∈ Y.plus →
      0 < ε * Y.total.evalAt z c.coords.time)
    (h' : ∀ᶠ z : c.domain in 𝓝 ⟨Y.incl y, hy⟩, z.1 ∈ Y.plus →
      0 < ε' * Y.total.evalAt z c.coords.time) : ε = ε' := by
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 (h.and h')
  obtain ⟨_, ⟨z, hz, rfl⟩, hzp⟩ := mem_closure_iff.1 (Y.core_subset_closure ⟨y, rfl⟩).1 _
    (c.domain.2.isOpenMap_subtype_val _ hOo) ⟨_, hyO, rfl⟩
  have h₁ := mul_pos ((hO z hz).1 hzp) ((hO z hz).2 hzp)
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> nlinarith [h₁, sq_nonneg
    (Y.total.evalAt z c.coords.time)]

/-- The sign of the time on the positive side is the same in all charts. -/
theorem eventually_of_eventually (hS : S.IsPoint) {c c' : LineChart Y.total} (hc : c ∈ Y.atlas)
    (hc' : c' ∈ Y.atlas) {y : Y.core.space} (hy : Y.incl y ∈ c.domain)
    (hy' : Y.incl y ∈ c'.domain) {ε : ℝ}
    (h : ∀ᶠ z : c.domain in 𝓝 ⟨Y.incl y, hy⟩, z.1 ∈ Y.plus →
      0 < ε * Y.total.evalAt z c.coords.time) :
    ∀ᶠ z : c'.domain in 𝓝 ⟨Y.incl y, hy'⟩, z.1 ∈ Y.plus →
      0 < ε * Y.total.evalAt z c'.coords.time := by
  obtain ⟨-, -, ⟨hu⟩⟩ := hS
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 h
  obtain ⟨V, g, W, k, k', hV, hyW, e⟩ := Y.isometricAt c hc c' hc' _ hy hy'
  have key (z : Y.total.space) (hz : z ∈ W) : Y.total.evalAt ⟨z, k' hz⟩ c'.coords.time =
      S.evalAt ⟨Y.proj z, hV hz⟩ g.shift + Y.total.evalAt ⟨z, k hz⟩ c.coords.time := by
    have h := congrArg (fun m : LinePoint _ => Y.total.evalAt ⟨z, hz⟩ m.time) e
    refine (evalAt_restrict k' ⟨z, hz⟩ _).symm.trans (h.trans ((evalAt_time_apply _ _ _).trans ?_))
    exact congrArg₂ _ (Y.proj.evalAt_pullTo hV g.shift ⟨z, hz⟩) (evalAt_restrict k ⟨z, hz⟩ _)
  filter_upwards [(((c.domain.2.isOpenMap_subtype_val O hOo).inter W.2).preimage
    continuous_subtype_val).mem_nhds ⟨⟨_, hyO, rfl⟩, hyW⟩]
  rintro ⟨_, hz'⟩ ⟨⟨⟨z, hz⟩, hzO, rfl⟩, hzW⟩ hp
  have h₀ := key _ hyW
  rw [Y.evalAt_time hc hy, Y.evalAt_time hc' hy', add_zero] at h₀
  refine lt_of_lt_of_eq (hO _ hzO hp) (congrArg (ε * ·) ?_)
  rw [key z hzW, show (⟨Y.proj z, hV hzW⟩ : V) = ⟨Y.proj (Y.incl y), hV hyW⟩ from
    Subtype.ext (Subsingleton.elim _ _), ← h₀, zero_add]

/-- The core of an object over a point is finite. -/
theorem finite_core (hS : S.IsPoint) : Finite Y.core.space := by
  have he : Y.core.evenDim = 0 := Y.evenDim_core.trans hS.1
  obtain ⟨-, -, ⟨hu⟩⟩ := hS
  have h := Y.isProperMap_core.isCompact_preimage (isCompact_univ_iff.2 inferInstance)
  rw [preimage_univ] at h
  have : CompactSpace Y.core.space := isCompact_univ_iff.1 h
  have : DiscreteTopology Y.core.space := discreteTopology_iff_isOpen_singleton.2 fun y =>
    Y.core.chartDomain_eq_singleton he y ▸ (Y.core.chartDomain y).2
  exact finite_of_compact_of_discrete

end LineObject

end Supermanifold

end
