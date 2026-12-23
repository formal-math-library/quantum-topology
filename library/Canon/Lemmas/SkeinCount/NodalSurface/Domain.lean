/-
The domain of a nodal map is a nodal surface.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicRestrict
import Canon.Lemmas.SkeinCount.NodalSurface.Basic
import Canon.Lemmas.SkeinCount.Smoothing.Domain
import Canon.Lemmas.SkeinCount.Tangency.HalfDisc
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.CompactChart

/-!
# The domain of a nodal map

The surface of a nodal map, with the points over each node identified, is a nodal surface: the
points over a node are the ends of its two branches, and holomorphic coordinates at these points are
together a chart of the node.

## Main result

* `SkeinsOnBranes.NodalMap.isNodalSurface`.
-/

open EuclideanHalfSpace Filter Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace SkeinsOnBranes

section Disc

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The complex coordinate of the point near `p` with the coordinate `t` on the scale `r`. -/
def discCoord (p : S) (r : ℝ) (t : ℂ) : ℂ :=
  toComplex (chartAt (EuclideanHalfSpace 2) p p) + r * t

/-- The point near `p` with the coordinate `t` on the scale `r`. -/
def discPoint (p : S) (r : ℝ) (t : ℂ) : S :=
  (chartAt (EuclideanHalfSpace 2) p).symm (ofComplex (discCoord p r t))

/-- The coordinate of the point `q` near `p` on the scale `r`. -/
def discInv (p : S) (r : ℝ) (q : S) : ℂ :=
  (toComplex (chartAt (EuclideanHalfSpace 2) p q) -
    toComplex (chartAt (EuclideanHalfSpace 2) p p)) / r

/-- The points near `p` have coordinates. -/
theorem discPoint_discInv {p q : S} {r : ℝ} (hr : 0 < r)
    (hq : q ∈ (chartAt (EuclideanHalfSpace 2) p).source) : discPoint p r (discInv p r q) = q := by
  rw [discPoint, discCoord, discInv, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'),
    add_sub_cancel, ofComplex_toComplex, OpenPartialHomeomorph.left_inv _ hq]

/-- The scale `r` is small for the neighbourhood `V` of `p`: there are points of `V` with all
coordinates in the unit disc, or in its upper half if `p` is on the boundary. -/
structure IsDiscScale (p : S) (V : Set S) (r : ℝ) : Prop where
  pos : 0 < r
  mem_target : ∀ t : ℂ, (p ∈ (𝓡∂ 2).boundary S → 0 ≤ t.im) → ‖t‖ ≤ 1 →
    ofComplex (discCoord p r t) ∈ (chartAt (EuclideanHalfSpace 2) p).target
  mem : ∀ t : ℂ, (p ∈ (𝓡∂ 2).boundary S → 0 ≤ t.im) → ‖t‖ ≤ 1 → discPoint p r t ∈ V
  im_pos : ∀ t : ℂ, p ∉ (𝓡∂ 2).boundary S → ‖t‖ ≤ 1 → 0 < (discCoord p r t).im

variable [BorderedRiemannSurface S] {p : S} {V : Set S}

/-- Small scales. -/
theorem eventually_isDiscScale (hV : V ∈ 𝓝 p) : ∀ᶠ r : ℝ in 𝓝[>] 0, IsDiscScale p V r := by
  set e := chartAt (EuclideanHalfSpace 2) p
  set a := toComplex (e p) with ha
  have hp : p ∈ e.source := mem_chart_source _ p
  have hea : ofComplex a = e p := ofComplex_toComplex _
  have h1 : ∀ᶠ z in 𝓝 a, ofComplex z ∈ e.target ∧ e.symm (ofComplex z) ∈ V ∧
      (p ∉ (𝓡∂ 2).boundary S → 0 < z.im) := by
    have h2 : ofComplex a ∈ e.target := hea ▸ e.map_source hp
    refine (continuous_ofComplex.continuousAt.eventually_mem (e.open_target.mem_nhds h2)).and
      ((((e.continuousAt_symm h2).comp continuous_ofComplex.continuousAt).eventually_mem
        (by rwa [Function.comp_apply, hea, e.left_inv hp])).and ?_)
    by_cases h : p ∈ (𝓡∂ 2).boundary S
    · exact .of_forall fun _ h' => (h' h).elim
    · have h3 : 0 < a.im := lt_of_le_of_ne (e p).2 fun h' =>
        h ((mem_boundary_iff_chart (chart_mem_atlas _ p) hp).2 h'.symm)
      filter_upwards [Complex.continuous_im.continuousAt.eventually_const_lt h3] with z hz _
        using hz
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hδ)] with r hr hrδ
  have hr : 0 < r := hr
  have h3 (t : ℂ) (ht : ‖t‖ ≤ 1) := h2 (a + r * t) (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    nlinarith [norm_nonneg t])
  exact ⟨hr, fun t _ ht => (h3 t ht).1, fun t _ ht => (h3 t ht).2.1, fun t h ht => (h3 t ht).2.2 h⟩

namespace IsDiscScale

variable {r : ℝ} (h : IsDiscScale p V r) {t : ℂ}
include h

/-- The coordinates are those of points of the closed half-plane. -/
theorem im_nonneg (ht : p ∈ (𝓡∂ 2).boundary S → 0 ≤ t.im) (ht1 : ‖t‖ ≤ 1) :
    0 ≤ (discCoord p r t).im := by
  by_cases hp : p ∈ (𝓡∂ 2).boundary S
  · rw [discCoord, Complex.add_im, (mem_boundary_iff_chart (chart_mem_atlas _ p)
      (mem_chart_source _ p)).1 hp, zero_add, Complex.im_ofReal_mul]
    exact mul_nonneg h.pos.le (ht hp)
  · exact (h.im_pos t hp ht1).le

/-- The coordinate of the point with a given coordinate. -/
theorem toComplex_discPoint (ht : p ∈ (𝓡∂ 2).boundary S → 0 ≤ t.im) (ht1 : ‖t‖ ≤ 1) :
    toComplex (chartAt (EuclideanHalfSpace 2) p (discPoint p r t)) = discCoord p r t := by
  rw [discPoint, OpenPartialHomeomorph.right_inv _ (h.mem_target t ht ht1),
    toComplex_ofComplex (h.im_nonneg ht ht1)]

/-- The coordinate of the point with a given coordinate, on the same scale. -/
theorem discInv_discPoint (ht : p ∈ (𝓡∂ 2).boundary S → 0 ≤ t.im) (ht1 : ‖t‖ ≤ 1) :
    discInv p r (discPoint p r t) = t := by
  rw [discInv, h.toComplex_discPoint ht ht1, discCoord, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 h.pos.ne')]

/-- Points with different coordinates are different. -/
theorem injOn_discPoint : InjOn (discPoint p r)
    {t | (p ∈ (𝓡∂ 2).boundary S → 0 ≤ t.im) ∧ ‖t‖ ≤ 1} := fun s hs t ht hst => by
  rw [← h.discInv_discPoint hs.1 hs.2, hst, h.discInv_discPoint ht.1 ht.2]

omit [BorderedRiemannSurface S] in
/-- The point with a given coordinate depends continuously on it. -/
theorem continuousOn_discPoint : ContinuousOn (discPoint p r)
    {t | (p ∈ (𝓡∂ 2).boundary S → 0 ≤ t.im) ∧ ‖t‖ ≤ 1} := fun t ht => by
  have h1 : Continuous (discCoord p r) := by
    unfold discCoord
    fun_prop
  exact (ContinuousAt.comp (f := ofComplex ∘ discCoord p r) (OpenPartialHomeomorph.continuousAt_symm
    _ (h.mem_target t ht.1 ht.2)) (continuous_ofComplex.comp h1).continuousAt).continuousWithinAt

/-- The point with a given coordinate depends smoothly on it. -/
theorem contMDiffOn_discPoint : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (discPoint p r)
    {t | (p ∈ (𝓡∂ 2).boundary S → 0 ≤ t.im) ∧ ‖t‖ ≤ 1} := fun t ht => by
  have h1 : ContDiff ℝ ∞ (discCoord p r) := by
    unfold discCoord
    fun_prop
  exact (contMDiffWithinAt_symm_ofComplex (chart_mem_atlas _ p) (h.im_nonneg ht.1 ht.2)
    (h.mem_target t ht.1 ht.2)).comp t h1.contMDiff.contMDiffAt.contMDiffWithinAt
      fun s hs => h.im_nonneg hs.1 hs.2

omit h in
/-- The coordinates respect the boundary. -/
theorem im_discInv (h : 0 < r) (hp : p ∈ (𝓡∂ 2).boundary S) (q : S) : 0 ≤ (discInv p r q).im := by
  rw [discInv, Complex.div_ofReal_im, Complex.sub_im, (mem_boundary_iff_chart (chart_mem_atlas _ p)
    (mem_chart_source _ p)).1 hp, sub_zero]
  exact div_nonneg (chartAt (EuclideanHalfSpace 2) p q).2 h.le

end IsDiscScale

end Disc

namespace NodalMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] (u : NodalMap E X)

/-- The surface of a nodal map without the points over the nodes. -/
def smoothPart : Opens u.carrier :=
  ⟨u.overNodesᶜ, u.finite_overNodes.isClosed.isOpen_compl⟩

/-- A nodal map as a map of its nodal domain. -/
def ofDomain : u.Domain → X :=
  Quot.lift u.toFun fun p q h => (u.isNodeSet p q h).1

instance : T2Space u.Domain :=
  GluedSpace.t2Space_of_isClosedMap_of_surjective u.isQuotientMap_toDomain.continuous
    u.isClosedMap_toDomain u.isQuotientMap_toDomain.surjective

/-- The kind of a node. -/
theorem exists_nodeKind {p q : u.carrier} (h : s(p, q) ∈ u.nodes) : ∃ k : NodeKind,
    (k = .hyperbolic ↔ p ∈ (𝓡∂ 2).boundary u.carrier) ∧ (k = .elliptic ↔ p = q) := by
  have h1 : p ∈ (𝓡∂ 2).boundary u.carrier ↔ p ∉ (𝓡∂ 2).interior u.carrier := by
    rw [← (𝓡∂ 2).compl_interior, mem_compl_iff]
  by_cases hpq : p = q
  · exact ⟨.elliptic, by simpa [h1] using (u.isNodeSet p q h).2.2.1 hpq, by simpa using hpq⟩
  by_cases hp : p ∈ (𝓡∂ 2).interior u.carrier
  · exact ⟨.interior, by simpa [h1] using hp, by simpa using hpq⟩
  · exact ⟨.hyperbolic, by simpa [h1] using hp, by simpa using hpq⟩

/-- The nodes of the domain of a nodal map have charts. -/
theorem exists_isNodeChart {p q : u.carrier} (h : s(p, q) ∈ u.nodes) :
    ∃ k ξ, IsNodeChart E (fun p : u.smoothPart => u.toDomain p) u.ofDomain (u.toDomain p) k ξ := by
  obtain ⟨k, hk, hk'⟩ := u.exists_nodeKind h
  let b : Bool → u.carrier := fun i => bif i then q else p
  have hb (i) : s(b i, b (!i)) ∈ u.nodes := by
    cases i
    exacts [h, Sym2.eq_swap ▸ h]
  have hbo (i) : b i ∈ u.overNodes := ⟨_, hb i, Sym2.mem_mk_left _ _⟩
  have hbk (i) : b i ∈ (𝓡∂ 2).boundary u.carrier ↔ k = .hyperbolic := by
    rw [hk]
    cases i
    · rfl
    · exact ⟨u.mem_boundary_of_mem_nodes h (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _),
        u.mem_boundary_of_mem_nodes h (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)⟩
  have hbi {i j} : b i = b j ↔ k = .elliptic ∨ i = j := by
    rw [hk']
    cases i <;> cases j <;> simp [b, eq_comm]
  -- discs about the two points over the node
  obtain ⟨V, hV, hVd⟩ := u.finite_overNodes.t2_separation
  obtain ⟨r, hr⟩ := (eventually_all.2 fun i =>
    eventually_isDiscScale ((hV (b i)).2.mem_nhds (hV (b i)).1)).exists
  set α : Bool → ℂ → u.carrier := fun i => discPoint (b i) r with hα
  have hcond {i} {t : ℂ} (ht : t ∈ k.half) : b i ∈ (𝓡∂ 2).boundary u.carrier → 0 ≤ t.im :=
    fun h => ht ((hbk i).1 h)
  have h0 : (0 : ℂ) ∈ k.half := fun _ => le_rfl
  have hα0 (i) : α i 0 = b i := by
    simp [hα, discPoint, discCoord, ofComplex_toComplex]
  have hzero {i} {t : ℂ} (ht : t ∈ k.half) (ht1 : ‖t‖ ≤ 1) (h : α i t ∈ u.overNodes) : t = 0 := by
    refine (hr i).injOn_discPoint ⟨hcond ht, ht1⟩ ⟨hcond h0, by simp⟩ ?_
    exact (hVd.elim_set h (hbo i) _ (hV _).1 ((hr i).mem t (hcond ht) ht1)).trans (hα0 i).symm
  have key {i j} {s t : ℂ} (hs : s ∈ k.half) (hs1 : ‖s‖ ≤ 1) (ht : t ∈ k.half) (ht1 : ‖t‖ ≤ 1) :
      u.toDomain (α i s) = u.toDomain (α j t) ↔ s • k.dir i = t • k.dir j := by
    rw [u.toDomain_eq_iff, NodeKind.smul_dir_eq_iff]
    constructor
    · rintro (h1 | h1)
      · have h2 : b i = b j := hVd.elim_set (hbo i) (hbo j) (α i s) ((hr i).mem s (hcond hs) hs1)
          (by rw [h1]; exact (hr j).mem t (hcond ht) ht1)
        refine ⟨(hr i).injOn_discPoint ⟨hcond hs, hs1⟩ ⟨hcond ht, ht1⟩ (h1.trans ?_),
          .inr (hbi.1 h2)⟩
        simp only [hα, h2]
      · obtain rfl := hzero hs hs1 ⟨_, h1, Sym2.mem_mk_left _ _⟩
        obtain rfl := hzero ht ht1 ⟨_, h1, Sym2.mem_mk_right _ _⟩
        exact ⟨rfl, .inl rfl⟩
    · rintro ⟨rfl, rfl | h1⟩
      · rw [hα0, hα0]
        by_cases hij : i = j
        · exact .inl (by rw [hij])
        · obtain rfl : j = !i := by cases i <;> cases j <;> simp_all
          exact .inr (hb i)
      · have h2 := hbi.2 h1
        exact .inl (by simp only [hα, h2])
  -- the inverse of the chart
  choose br co hco hbr using fun w : k.model => NodeKind.mem_model_iff.1 w.2
  let ψ : k.model → u.Domain := fun w => u.toDomain (α (br w) (co w))
  have hcoord (w : k.model) : k.coord w = co w := by
    rw [← hbr w, NodeKind.coord_smul_dir]
  have hψ {i} {t : ℂ} (ht : t ∈ k.half) (ht1 : ‖t‖ ≤ 1) {w : k.model}
      (hw : (w : ℂ × ℂ) = t • k.dir i) : ψ w = u.toDomain (α i t) := by
    have h1 : co w = t := by rw [← hcoord, hw, NodeKind.coord_smul_dir]
    exact (key (hco w) (h1 ▸ ht1) ht ht1).2 ((hbr w).trans hw)
  let K : Set k.model := {w | ‖k.coord w‖ ≤ 1 / 2}
  have hK1 {w} (hw : w ∈ K) : ‖co w‖ ≤ 1 := by
    rw [← hcoord]
    exact le_trans hw (by norm_num)
  have hcK {w : k.model} (hw : w ∈ K) : k.coord w ∈ k.half ∧ ‖k.coord w‖ ≤ 1 :=
    hcoord w ▸ ⟨hco w, hK1 hw⟩
  have hcc : Continuous fun w : k.model => k.coord w := by fun_prop
  have hK : IsCompact K := k.isCompact_setOf_norm_coord_le _
  have hKc : ContinuousOn ψ K := by
    refine NodeKind.continuousOn_of_branches hK.isClosed fun i => ?_
    refine (u.isQuotientMap_toDomain.continuous.comp_continuousOn
      ((hr i).continuousOn_discPoint.comp hcc.continuousOn fun w hw => ?_)).congr fun w hw => ?_
    · exact ⟨hcond (hcK hw.1).1, (hcK hw.1).2⟩
    · exact hψ (hcK hw.1).1 (hcK hw.1).2 hw.2.symm
  have hKi : InjOn ψ K := fun w hw w' hw' h => Subtype.ext <| by
    rw [← hbr w, ← hbr w']
    exact (key (hco w) (hK1 hw) (hco w') (hK1 hw')).1 h
  let w₀ : k.model := ⟨0, NodeKind.mem_model_iff.2 ⟨false, 0, h0, zero_smul _ _⟩⟩
  have hw₀ : ψ w₀ = u.toDomain p := by
    rw [hψ (i := false) h0 (by simp) (by simp [w₀]), hα0]
    rfl
  have hK0 : K ∈ 𝓝 w₀ := by
    have h1 : ‖k.coord w₀‖ < 1 / 2 := by simp [w₀]
    filter_upwards [hcc.norm.continuousAt.eventually_lt_const h1] with w hw using hw.le
  have hn : ψ '' K ∈ 𝓝 (ψ w₀) := by
    have h1 (i : Bool) : ∀ᶠ x in 𝓝 (b i), u.toDomain x ∈ ψ '' K := by
      have h2 : ContinuousAt (discInv (b i) r) (b i) := by
        refine ContinuousAt.div_const (ContinuousAt.sub ?_ continuousAt_const) _
        exact continuous_toComplex.continuousAt.comp
          ((chartAt (EuclideanHalfSpace 2) (b i)).continuousAt (mem_chart_source _ _))
      have h3 : ‖discInv (b i) r (b i)‖ < 1 / 2 := by simp [discInv]
      filter_upwards [h2.norm.eventually_lt_const h3, chart_source_mem_nhds
        (EuclideanHalfSpace 2) (b i)] with x hx hxs
      have h4 : discInv (b i) r x ∈ k.half := fun h =>
        IsDiscScale.im_discInv (hr i).pos ((hbk i).2 h) x
      refine ⟨⟨_, NodeKind.mem_model_iff.2 ⟨i, _, h4, rfl⟩⟩, ?_, ?_⟩
      · exact (congrArg norm (k.coord_smul_dir _ _)).trans_le hx.le
      · exact (hψ h4 (hx.le.trans (by norm_num)) rfl).trans
          (congrArg u.toDomain (discPoint_discInv (hr i).pos hxs))
    rw [hw₀]
    have h2 := u.isClosedMap_toDomain.eventually_nhds_fiber (p := fun x => u.toDomain x ∈ ψ '' K)
      (u.toDomain p) fun x hx => by
        rcases u.toDomain_eq_iff.1 hx with rfl | hx
        · exact h1 false
        · obtain rfl := (u.isNodeSet p q h).2.2.2 x (Sym2.eq_swap ▸ hx)
          exact h1 true
    filter_upwards [h2] with z hz
    obtain ⟨x, rfl⟩ := u.isQuotientMap_toDomain.surjective z
    exact hz x rfl
  obtain ⟨φ, hφ0, hφK, hφ⟩ := SimplePolyhedron.exists_openPartialHomeomorph hK hKc hKi hK0 hn
  -- the chart in the coordinates near the two points
  have hξ {x i} {t : ℂ} (hs : u.toDomain x ∈ φ.target) (ht : t ∈ k.half) (ht1 : ‖t‖ ≤ 1)
      (hx : α i t = x) : (φ.symm (u.toDomain x) : ℂ × ℂ) = t • k.dir i := by
    have h1 : ψ (φ.symm (u.toDomain x)) = u.toDomain (α i t) := by rw [← hφ, φ.right_inv hs, hx]
    exact (hbr _).symm.trans ((key (hco _) (hK1 (hφK (φ.map_target hs))) ht ht1).1 h1)
  have hex {x : u.carrier} (hx : x ∉ u.overNodes) (hs : u.toDomain x ∈ φ.target) :
      ∃ i, ∃ t ∈ k.half, ‖t‖ ≤ 1 / 2 ∧ α i t = x := by
    set w := φ.symm (u.toDomain x)
    have h1 : ψ w = u.toDomain x := by rw [← hφ, φ.right_inv hs]
    refine ⟨br w, co w, hco w, hcoord w ▸ hφK (φ.map_target hs), ?_⟩
    exact (u.toDomain_eq_iff.1 h1).resolve_right fun h => hx ⟨_, h, Sym2.mem_mk_right _ _⟩
  refine ⟨k, φ.symm, ?_, ?_, fun c hc => ?_, fun x hx hxs => ?_, fun i => ?_⟩
  · rw [← hw₀, ← hφ]
    exact φ.map_source hφ0
  · rw [← hw₀, ← hφ, φ.left_inv hφ0]
  · rintro z₀ ⟨hz0, hzc, hzs⟩
    obtain ⟨i, t, ht, ht1, hit⟩ := hex (c.symm (ofComplex z₀)).2 hzs
    have h1 : ‖t‖ < 1 := ht1.trans_lt (by norm_num)
    set e := chartAt (EuclideanHalfSpace 2) (b i)
    have hol : BorderedRiemannSurface.IsHolomorphic (Subtype.val : u.smoothPart → u.carrier) :=
      SkeinCount.isHolomorphic_comp_coe ⟨continuous_id, fun e he e' he' =>
        BorderedRiemannSurface.isHolomorphicInside e he e' he'⟩ _
    have hO : {z | 0 < z.im ∧ ofComplex z ∈ c.target ∩ c.symm ⁻¹' (Subtype.val ⁻¹' e.source)} ∈
        𝓝 z₀ := by
      refine ((isOpen_lt continuous_const Complex.continuous_im).inter
        ((c.symm.isOpen_inter_preimage (e.open_source.preimage hol.1)).preimage
          continuous_ofComplex)).mem_nhds ⟨hz0, hzc, ?_⟩
      rw [mem_preimage, mem_preimage, ← hit]
      exact e.map_target ((hr i).mem_target t (hcond ht) h1.le)
    have h2 : DifferentiableAt ℂ (fun z => discInv (b i) r (c.symm (ofComplex z))) z₀ :=
      (((hol.2 c hc e (chart_mem_atlas _ _)).differentiableAt hO).sub_const _).div_const _
    have h3 : ‖discInv (b i) r (c.symm (ofComplex z₀))‖ < 1 := by
      rwa [← hit, (hr i).discInv_discPoint (hcond ht) h1.le]
    have h4 {z : ℂ} (hz : ofComplex z ∈ c.target ∩ c.symm ⁻¹' (Subtype.val ⁻¹' e.source))
        (hz1 : ‖discInv (b i) r (c.symm (ofComplex z))‖ < 1)
        (hzs : u.toDomain (c.symm (ofComplex z)) ∈ φ.target) :=
      hξ hzs (fun h => IsDiscScale.im_discInv (hr i).pos ((hbk i).2 h) _) hz1.le
        (discPoint_discInv (hr i).pos hz.2)
    refine (h2.smul_const (k.dir i)).differentiableWithinAt.congr_of_eventuallyEq ?_
      (h4 (mem_of_mem_nhds hO).2 h3 hzs)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hO, nhdsWithin_le_nhds
      (h2.continuousAt.norm.eventually_lt_const h3)] with z hz hzO hz1 using h4 hzO.2 hz1 hz.2.2
  · obtain ⟨i, t, ht, ht1, hit⟩ := hex x.2 hxs
    have ht1 : ‖t‖ ≤ 1 := ht1.trans (by norm_num)
    rw [ModelWithCorners.boundary_open, mem_preimage, ← hit] at hx
    have h1 : (discCoord (b i) r t).im = 0 :=
      (congrArg Complex.im ((hr i).toComplex_discPoint (hcond ht) ht1)).symm.trans
        ((mem_boundary_iff_chart (chart_mem_atlas _ (b i)) (OpenPartialHomeomorph.map_target _
          ((hr i).mem_target t (hcond ht) ht1))).1 hx)
    have h2 : b i ∈ (𝓡∂ 2).boundary u.carrier := by
      by_contra h2
      exact ((hr i).im_pos t h2 ht1).ne' h1
    rw [discCoord, Complex.add_im, (mem_boundary_iff_chart (chart_mem_atlas _ (b i))
      (mem_chart_source _ (b i))).1 h2, zero_add, Complex.im_ofReal_mul, mul_eq_zero,
      or_iff_right (hr i).pos.ne'] at h1
    obtain rfl := (hbk i).1 h2
    refine ⟨rfl, ?_⟩
    rw [hξ hxs ht ht1 hit]
    cases i <;> simpa [NodeKind.dir] using h1
  · refine ⟨fun t => u.toFun (α i t), u.contMDiff_toFun.contMDiffAt.comp_contMDiffWithinAt 0
      (((hr i).contMDiffOn_discPoint 0 ⟨hcond h0, by simp⟩).mono_of_mem_nhdsWithin ?_),
      fun z hz t ht h1 => ?_⟩
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds 0 one_pos)]
        with t ht ht1 using ⟨hcond ht, mem_closedBall_zero_iff.1 ht1⟩
    · have h2 := hK1 (hφK (φ.map_target hz))
      rw [← hcoord, h1, NodeKind.coord_smul_dir] at h2
      rw [← φ.right_inv hz, hφ, hψ ht h2 h1]
      rfl

/-- **The domain of a nodal map is a nodal surface**, on which the map is smooth. -/
theorem isNodalSurface : IsNodalSurface E (fun p : u.smoothPart => u.toDomain p) u.ofDomain := by
  have h0 {p : u.smoothPart} {q : u.carrier} (h : u.toDomain p = u.toDomain q) : p = q :=
    (u.toDomain_eq_iff.1 h).resolve_right fun h => p.2 ⟨_, h, Sym2.mem_mk_left _ _⟩
  have h1 : (range fun p : u.smoothPart => u.toDomain p)ᶜ = u.toDomain '' u.overNodes := by
    refine Subset.antisymm (fun z hz => ?_) ?_
    · obtain ⟨q, rfl⟩ := u.isQuotientMap_toDomain.surjective z
      exact ⟨q, by_contra fun h => hz ⟨⟨q, h⟩, rfl⟩, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩ ⟨p, hp⟩
      exact p.2 (h0 hp ▸ hq)
  refine ⟨.of_continuous_injective_isOpenMap
    (u.isQuotientMap_toDomain.continuous.comp continuous_subtype_val)
    (fun p q h => Subtype.ext (h0 h)) fun U hU => u.isQuotientMap_toDomain.isOpen_preimage.1 ?_,
    ?_, u.contMDiff_toFun.comp contMDiff_subtype_val, fun d hd => ?_⟩
  · convert u.smoothPart.isOpen.isOpenMap_subtype_val U hU using 1
    ext q
    constructor
    · rintro ⟨p, hp, h⟩
      exact ⟨p, hp, h0 h⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
  · rw [h1]
    exact u.finite_overNodes.image _
  · rw [← mem_compl_iff, h1] at hd
    obtain ⟨p, ⟨n, hn, q, rfl⟩, rfl⟩ := hd
    exact u.exists_isNodeChart hn

end NodalMap

end SkeinsOnBranes
