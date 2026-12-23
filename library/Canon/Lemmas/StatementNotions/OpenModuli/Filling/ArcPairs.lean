/-
Classes of arcs between boundary parts of a surface as pairs of cusps.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.FareySet.LiftedArc
import Canon.Lemmas.StatementNotions.OpenModuli.ArcClass
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.BoundaryCollapse

/-!
# Classes of arcs and pairs of cusps

Let `P` be a closed set of boundary points of a compact surface with finitely many components, and
let an ideal triangulation on a Farey set live in the universal cover of the complement of `P`. Two
arcs with their ends in `P` have the same class, the ends sliding in `P`, exactly when they lift to
paths between the same two cusps up to a deck transformation.

## Main results

* `StatementNotions.OpenModuli.mk_eq_mk_iff_exists_smul_eq`.
-/

open Set Filter Topology FareySet
open scoped Manifold unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- The point of the segment from `a` to `b` at the parameter `t`. -/
private def seg (a b t : I) : I :=
  ⟨(1 - t : ℝ) • (a : ℝ) + (t : ℝ) • (b : ℝ),
    convex_Icc 0 1 a.2 b.2 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)⟩

private theorem continuous_seg {X : Type*} [TopologicalSpace X] {a b t : X → I} (ha : Continuous a)
    (hb : Continuous b) (ht : Continuous t) : Continuous fun x => seg (a x) (b x) (t x) := by
  unfold seg
  fun_prop

private theorem seg_zero (a b : I) : seg a b 0 = a := Subtype.ext (by simp [seg])

private theorem seg_one (a b : I) : seg a b 1 = b := Subtype.ext (by simp [seg])

private theorem seg_zero_one (t : I) : seg 0 1 t = t := Subtype.ext (by simp [seg])

/-- The middle of the unit interval. -/
private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem trans_seg_left {X : Type*} [TopologicalSpace X] {x y z : X} (p : Path x y)
    (q : Path y z) (t : I) : (p.trans q) (seg 0 half t) = p t := by
  have h : ((seg 0 half t : I) : ℝ) = t / 2 := by simp [seg, half]; ring
  rw [Path.trans_apply, dif_pos (by rw [h]; linarith [t.2.2])]
  exact congrArg p (Subtype.ext (by
    show 2 * ((seg 0 half t : I) : ℝ) = t
    rw [h]
    ring))

private theorem trans_seg_right {X : Type*} [TopologicalSpace X] {x y z : X} (p : Path x y)
    (q : Path y z) (t : I) : (p.trans q) (seg half 1 t) = q t := by
  have h : ((seg half 1 t : I) : ℝ) = (1 + t) / 2 := by simp [seg, half]; ring
  rw [Path.trans_apply]
  split_ifs with h'
  · have h0 : t = 0 := Subtype.ext (le_antisymm (by
      rw [h] at h'
      show (t : ℝ) ≤ 0
      linarith) t.2.1)
    subst h0
    rw [q.source]
    exact (congrArg p (Subtype.ext (by
      show 2 * ((seg half 1 0 : I) : ℝ) = 1
      rw [h]
      norm_num))).trans p.target
  · exact congrArg q (Subtype.ext (by
      show 2 * ((seg half 1 t : I) : ℝ) - 1 = t
      rw [h]
      ring))

private theorem exists_seg_left {t : I} (h : t ≤ half) : ∃ t', seg 0 half t' = t := by
  have h' : (t : ℝ) ≤ 1 / 2 := h
  exact ⟨⟨2 * t, by linarith [t.2.1], by linarith⟩, Subtype.ext (by simp [seg, half]; ring)⟩

private theorem exists_seg_right {t : I} (h : half ≤ t) : ∃ t', seg half 1 t' = t := by
  have h' : 1 / 2 ≤ (t : ℝ) := h
  exact ⟨⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩, Subtype.ext (by simp [seg, half]; ring)⟩

namespace ArcClass

variable {S : Type*} [TopologicalSpace S] {B : Set S}

/-- An arc that starts and ends with pieces in `B` has the class of its middle part. -/
private theorem mk_eq_mk_comp_seg (γ : Arcs B) {a b : I} (ha : ∀ t ≤ a, γ.1 t ∈ B)
    (hb : ∀ t, b ≤ t → γ.1 t ∈ B) {γ' : Arcs B} (h : ∀ t, γ'.1 t = γ.1 (seg a b t)) :
    (.mk γ : ArcClass B) = .mk γ' := by
  refine mk_eq_mk_of_homotopy ⟨fun q => γ.1 (seg (seg 0 a q.1) (seg 1 b q.1) q.2),
    γ.1.continuous.comp (continuous_seg (continuous_seg continuous_const continuous_const
      continuous_fst) (continuous_seg continuous_const continuous_const continuous_fst)
      continuous_snd)⟩ (fun s => ?_) (fun s => ?_) fun t => ⟨?_, ?_⟩
  · show γ.1 (seg (seg 0 a 0) (seg 1 b 0) s) = _
    rw [seg_zero, seg_zero, seg_zero_one]
  · show γ.1 (seg (seg 0 a 1) (seg 1 b 1) s) = _
    rw [seg_one, seg_one, h]
  · show γ.1 (seg (seg 0 a t) (seg 1 b t) 0) ∈ B
    rw [seg_zero]
    refine ha _ (Subtype.coe_le_coe.1 ?_)
    simpa [seg] using mul_le_of_le_one_left a.2.1 t.2.2
  · show γ.1 (seg (seg 0 a t) (seg 1 b t) 1) ∈ B
    rw [seg_one]
    refine hb _ (Subtype.coe_le_coe.1 ?_)
    have := mul_le_of_le_one_left (sub_nonneg.2 b.2.2) t.2.2
    simp only [seg, smul_eq_mul, Set.Icc.coe_one, mul_one]
    linarith

/-- In a simply connected space the class of an arc depends on the path components in `B` of its
ends. -/
theorem mk_eq_mk_of_joinedIn [SimplyConnectedSpace S] {γ γ' : Arcs B}
    (h0 : JoinedIn B (γ.1 0) (γ'.1 0)) (h1 : JoinedIn B (γ.1 1) (γ'.1 1)) :
    (.mk γ : ArcClass B) = .mk γ' := by
  obtain ⟨p, hp⟩ := h0
  obtain ⟨q, hq⟩ := h1
  let v : Path (γ.1 0) (γ.1 1) := ⟨γ.1, rfl, rfl⟩
  let v' : Path (γ'.1 0) (γ'.1 1) := ⟨γ'.1, rfl, rfl⟩
  let w' : Path (γ'.1 0) (γ.1 1) := v'.trans q.symm
  let w : Path (γ.1 0) (γ.1 1) := p.trans w'
  obtain ⟨K⟩ : v.Homotopic w := SimplyConnectedSpace.paths_homotopic v w
  have hw : w 0 ∈ B ∧ w 1 ∈ B := ⟨w.source.symm ▸ γ.2.1, w.target.symm ▸ γ.2.2⟩
  have hw' : w' 0 ∈ B ∧ w' 1 ∈ B := ⟨w'.source.symm ▸ γ'.2.1, w'.target.symm ▸ γ.2.2⟩
  calc (.mk γ : ArcClass B) = .mk ⟨w, hw⟩ :=
        mk_eq_mk_of_homotopy K.toContinuousMap K.apply_zero K.apply_one fun t =>
          ⟨(K.source t).symm ▸ γ.2.1, (K.target t).symm ▸ γ.2.2⟩
    _ = .mk ⟨w', hw'⟩ := mk_eq_mk_comp_seg _ (a := half) (b := 1) (fun t ht => ?_) (fun t ht => ?_)
        fun t => (trans_seg_right p w' t).symm
    _ = .mk γ' := mk_eq_mk_comp_seg _ (a := 0) (b := half) (fun t ht => ?_) (fun t ht => ?_)
        fun t => (trans_seg_left v' q.symm t).symm
  · obtain ⟨t', rfl⟩ := exists_seg_left ht
    exact (trans_seg_left p w' t').symm ▸ hp t'
  · rw [le_antisymm unitInterval.le_one' ht]
    exact hw.2
  · rw [le_antisymm ht unitInterval.nonneg']
    exact hw'.1
  · obtain ⟨t', rfl⟩ := exists_seg_right ht
    exact (trans_seg_right v' q.symm t').symm ▸ hq _

end ArcClass

variable {W : Type*} [TopologicalSpace W] {P : Set W} {E : Type*} [TopologicalSpace E]
  {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → {x : W // x ∉ P}} {cusp : C → Filter E}

/-- A filter on the complement of `P` leaves every compact set if it runs into `P`. -/
private theorem tendsto_cocompact_of_forall [T2Space W] {α : Type*} {l : Filter α}
    {f : α → {x : W // x ∉ P}}
    (h : ∀ K : Set W, IsCompact K → Disjoint K P → ∀ᶠ a in l, (f a).1 ∉ K) :
    Tendsto f l (cocompact {x : W // x ∉ P}) := by
  refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK => ?_
  filter_upwards [h _ (hK.image continuous_subtype_val) (Set.disjoint_left.2 (by
    rintro _ ⟨x, -, rfl⟩
    exact x.2))] with a ha haK
  exact ha ⟨f a, haK, rfl⟩

/-- **An end that slides in `P` stays in one cusp**: if a lifted homotopy of paths, whose ends stay
in `P`, runs into a cusp at one time, then it does so at all times. -/
theorem tendsto_cusp_of_homotopy [T2Space W] (T : IdealTriangulation G p cusp ι)
    {l : Filter (Ioo (0 : ℝ) 1)} [l.NeBot] (hl : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) {e : I}
    (hle : Tendsto toUnitInterval l (𝓝 e)) {H : I × I → W} (hH : Continuous H)
    (he : ∀ s, H (s, e) ∈ P) {U : I × Ioo (0 : ℝ) 1 → E} (hU : Continuous U)
    (hpU : ∀ q, (p (U q)).1 = H (q.1, toUnitInterval q.2)) {s₀ : I} {a : C}
    (ha : Tendsto (fun t => U (s₀, t)) l (cusp a)) (s : I) :
    Tendsto (fun t => U (s, t)) l (cusp a) := by
  have hco : Tendsto (fun q => p (U q)) ((⊤ : Filter I) ×ˢ l) (cocompact {x : W // x ∉ P}) := by
    refine tendsto_cocompact_of_forall fun K hK hKP => ?_
    have h : ∀ᶠ t in 𝓝 e, ∀ s ∈ (univ : Set I), H (s, t) ∉ K :=
      isCompact_univ.eventually_forall_of_forall_eventually fun s _ =>
        ((hK.isClosed.isOpen_compl.preimage (hH.comp continuous_swap)).mem_nhds
          (Set.disjoint_right.1 hKP (he s)))
    exact ((hle.eventually h).prod_inr _).mono fun q hq => by
      rw [hpU]
      exact hq _ (mem_univ _)
  obtain ⟨c, hc, -⟩ := T.existsUnique_tendsto_cusp (l := (⊤ : Filter I) ×ˢ l) (fun A hA => by
    obtain ⟨B₁, hB₁, B₂, hB₂, h⟩ := mem_prod_iff.1 hA
    obtain ⟨B, hB, hBB, hBc⟩ := hl B₂ hB₂
    rw [mem_top] at hB₁
    subst hB₁
    exact ⟨univ ×ˢ B, prod_mem_prod univ_mem hB, (prod_mono subset_rfl hBB).trans h,
      isPreconnected_univ.prod hBc⟩) hU hco
  have hslice : ∀ s, Tendsto (fun t : Ioo (0 : ℝ) 1 => (s, t)) l ((⊤ : Filter I) ×ˢ l) := fun s =>
    tendsto_top.prodMk tendsto_id
  rw [T.eq_of_tendsto_cusp ha (hc.comp (hslice s₀))]
  exact hc.comp (hslice s)

/-- A homotopy of paths off `P` lifts, and its stages run into the same cusp at an end that slides
in `P`. -/
theorem exists_lift_homotopy [T2Space W] (T : IdealTriangulation G p cusp ι) {H : I × I → W}
    (hH : Continuous H) (hHP : ∀ s (t : Ioo (0 : ℝ) 1), H (s, toUnitInterval t) ∉ P)
    {u : Ioo (0 : ℝ) 1 → E} (hu : Continuous u)
    (hpu : ∀ t, (p (u t)).1 = H (0, toUnitInterval t)) :
    ∃ v : Ioo (0 : ℝ) 1 → E, Continuous v ∧ (∀ t, (p (v t)).1 = H (1, toUnitInterval t)) ∧
      (∀ a, (∀ s, H (s, 0) ∈ P) → Tendsto u (comap Subtype.val (𝓝 0)) (cusp a) →
        Tendsto v (comap Subtype.val (𝓝 0)) (cusp a)) ∧
      ∀ a, (∀ s, H (s, 1) ∈ P) → Tendsto u (comap Subtype.val (𝓝 1)) (cusp a) →
        Tendsto v (comap Subtype.val (𝓝 1)) (cusp a) := by
  have := neBot_comap_zero
  have := neBot_comap_one
  have hp := T.isQuotientCoveringMap.isCoveringMap
  let F : C(I × Ioo (0 : ℝ) 1, {x : W // x ∉ P}) :=
    ⟨fun q => ⟨H (q.1, toUnitInterval q.2), hHP _ _⟩, (hH.comp (continuous_fst.prodMk
      (continuous_toUnitInterval.comp continuous_snd))).subtype_mk _⟩
  have hF0 : ∀ t, F (0, t) = p ((⟨u, hu⟩ : C(Ioo (0 : ℝ) 1, E)) t) := fun t =>
    Subtype.ext (hpu t).symm
  set L := hp.liftHomotopy F ⟨u, hu⟩ hF0
  have hL : ∀ q, (p (L q)).1 = H (q.1, toUnitInterval q.2) := fun q =>
    congrArg Subtype.val (congrFun (hp.liftHomotopy_lifts F _ hF0) q)
  have hL0 : ∀ t, L (0, t) = u t := hp.liftHomotopy_zero F _ hF0
  refine ⟨fun t => L (1, t), by fun_prop, fun t => hL _, fun a he ha => ?_, fun a he ha => ?_⟩
  · exact tendsto_cusp_of_homotopy T (fun _ => exists_isPreconnected_comap_zero)
      tendsto_toUnitInterval_zero hH he L.continuous hL (s₀ := 0) (by simpa only [hL0] using ha) 1
  · exact tendsto_cusp_of_homotopy T (fun _ => exists_isPreconnected_comap_one)
      tendsto_toUnitInterval_one hH he L.continuous hL (s₀ := 0) (by simpa only [hL0] using ha) 1

/-- Arcs of one class lift to paths between the same cusps, up to a deck transformation. -/
private theorem exists_smul_eq_of_mk_eq [T2Space W] (T : IdealTriangulation G p cusp ι)
    {R : C(W × I, W)} (hR0 : ∀ x, R (x, 0) = x) (hR : ∀ x s, R (x, s) ∈ P → s = 0) {γ γ' : Arcs P}
    {u u' : Ioo (0 : ℝ) 1 → E} {a b a' b' : C} (hu : IsLiftedArc p cusp γ.1 u a b)
    (hu' : IsLiftedArc p cusp γ'.1 u' a' b') (h : (.mk γ : ArcClass P) = .mk γ') :
    ∃ g : G, g • a = a' ∧ g • b = b' := by
  obtain ⟨Γ⟩ : Joined γ γ' := Quotient.exact h
  let H : I × I → W := fun q => R ((Γ q.1).1 q.2, q.1 * σ q.1 * (q.2 * σ q.2))
  have hH : Continuous H := by fun_prop
  have hdepth : ∀ s t : I, s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1 → H (s, t) = (Γ s).1 t := fun s t h => by
    have : s * σ s * (t * σ t) = 0 := by
      rcases h with rfl | rfl | rfl | rfl <;> simp
    show R (_, s * σ s * (t * σ t)) = _
    rw [this, hR0]
  have hends : ∀ s, H (s, 0) ∈ P ∧ H (s, 1) ∈ P := fun s => by
    rw [hdepth s 0 (by simp), hdepth s 1 (by simp)]
    exact (Γ s).2
  have h0 : ∀ t, H (0, t) = γ.1 t := fun t => by rw [hdepth 0 t (by simp), Γ.source]
  have h1 : ∀ t, H (1, t) = γ'.1 t := fun t => by rw [hdepth 1 t (by simp), Γ.target]
  obtain ⟨v, hv, hpv, hva, hvb⟩ := exists_lift_homotopy T hH (fun s t hP => by
    rcases mul_eq_zero.1 (hR _ _ hP) with h | h
    · rcases mul_eq_zero.1 h with h | h
      · have h : s = 0 := h
        subst h
        rw [h0, ← hu.proj_eq] at hP
        exact (p (u t)).2 hP
      · have h : s = 1 := unitInterval.symm_eq_zero.1 h
        subst h
        rw [h1, ← hu'.proj_eq] at hP
        exact (p (u' t)).2 hP
    · rcases mul_eq_zero.1 h with h | h
      · exact toUnitInterval_ne_zero t h
      · exact toUnitInterval_ne_one t (unitInterval.symm_eq_zero.1 h)) hu.continuous
    fun t => (hu.proj_eq t).trans (h0 _).symm
  obtain ⟨g, -, hg⟩ := T.exists_smul_eq_of_isLiftedArc (γ := γ'.1)
    ⟨hv, fun t => (hpv t).trans (h1 _), hva a (fun s => (hends s).1) hu.tendsto_zero,
      hvb b (fun s => (hends s).2) hu.tendsto_one⟩ hu'
  exact ⟨g, hg⟩

/-- Points of a connected part of an open set are joined in the open set. -/
private theorem joinedIn_of_isPreconnected {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {O B : Set X} (hO : IsOpen O) (hB : IsPreconnected B)
    (hBO : B ⊆ O) {x y : X} (hx : x ∈ B) (hy : y ∈ B) : JoinedIn O x y := by
  refine hB.induction₂ (JoinedIn O) (fun x hx => nhdsWithin_le_nhds ?_)
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hx hy
  obtain ⟨V, hV, hVO⟩ := (LocallyPathConnectedSpace.path_connected_basis x).mem_iff.1
    (hO.mem_nhds (hBO hx))
  filter_upwards [hV.1] with y hy
  exact (hV.2.joinedIn x (mem_of_mem_nhds hV.1) y hy).mono hVO

/-- The points of the universal cover over a neighbourhood of `P` form a neighbourhood of every
cusp. -/
private theorem eventually_mem_cusp [CompactSpace W] (T : IdealTriangulation G p cusp ι)
    {N : Set W} (hN : IsOpen N) (hPN : P ⊆ N) (c : C) : ∀ᶠ e in cusp c, (p e).1 ∈ N := by
  have h : IsCompact (Subtype.val ⁻¹' Nᶜ : Set {x : W // x ∉ P}) := by
    refine (IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 hN.isClosed_compl.isCompact
    rw [Subtype.range_coe_subtype]
    exact compl_subset_compl.2 hPN
  exact ((T.tendsto_cusp c).eventually h.compl_mem_cocompact).mono fun e he => not_not.1 he

private theorem exists_forall_le {Q : Ioo (0 : ℝ) 1 → Prop}
    (h : ∀ᶠ t in comap Subtype.val (𝓝 0), Q t) : ∃ t₀, ∀ t ≤ t₀, Q t := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (eventually_comap.1 h)
  refine ⟨⟨min (1 / 2) (ε / 2), lt_min (by norm_num) (half_pos hε),
    (min_le_left _ _).trans_lt (by norm_num)⟩, fun t ht => h (y := t) ?_ t rfl⟩
  have : (t : ℝ) ≤ min (1 / 2) (ε / 2) := ht
  rw [Real.dist_eq, sub_zero, abs_of_pos t.2.1]
  linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]

private theorem exists_forall_ge {Q : Ioo (0 : ℝ) 1 → Prop}
    (h : ∀ᶠ t in comap Subtype.val (𝓝 1), Q t) : ∃ t₁, ∀ t, t₁ ≤ t → Q t := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (eventually_comap.1 h)
  refine ⟨⟨max (1 / 2) (1 - ε / 2), lt_max_of_lt_left (by norm_num),
    max_lt (by norm_num) (by linarith)⟩, fun t ht => h (y := t) ?_ t rfl⟩
  have : max (1 / 2) (1 - ε / 2) ≤ (t : ℝ) := ht
  rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.2 t.2.2)]
  linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]

omit [CircularOrder C] [SimplyConnectedSpace E] in
/-- The class, with ends near `P`, of an arc whose lift has its ends near the cusps. -/
private theorem exists_mk_eq_map_mk (q : C(E, W)) (hq : ∀ e, q e = (p e).1) {N : Set W}
    (hPN : P ⊆ N) {γ : Arcs P} {u : Ioo (0 : ℝ) 1 → E} {a b : C} (hu : IsLiftedArc p cusp γ.1 u a b)
    {t₀ t₁ : Ioo (0 : ℝ) 1} (h0 : ∀ t ≤ t₀, u t ∈ q ⁻¹' N) (h1 : ∀ t, t₁ ≤ t → u t ∈ q ⁻¹' N) :
    ∃ v : Arcs (q ⁻¹' N), v.1 0 = u t₀ ∧ v.1 1 = u t₁ ∧
      (.mk ⟨γ.1, hPN γ.2.1, hPN γ.2.2⟩ : ArcClass N) =
        ArcClass.map q (mapsTo_preimage q N) (.mk v) := by
  let r : C(I, Ioo (0 : ℝ) 1) := ⟨fun t => ⟨seg (toUnitInterval t₀) (toUnitInterval t₁) t,
    convex_Ioo 0 1 t₀.2 t₁.2 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)⟩,
    (continuous_subtype_val.comp (continuous_seg continuous_const continuous_const
      continuous_id)).subtype_mk _⟩
  have hr0 : r 0 = t₀ := Subtype.ext (by
    show ((seg (toUnitInterval t₀) (toUnitInterval t₁) 0 : I) : ℝ) = t₀
    rw [seg_zero]
    rfl)
  have hr1 : r 1 = t₁ := Subtype.ext (by
    show ((seg (toUnitInterval t₀) (toUnitInterval t₁) 1 : I) : ℝ) = t₁
    rw [seg_one]
    rfl)
  let v : C(I, E) := ⟨fun t => u (r t), hu.continuous.comp r.continuous⟩
  have hv0 : v 0 = u t₀ := congrArg u hr0
  have hv1 : v 1 = u t₁ := congrArg u hr1
  refine ⟨⟨v, hv0.symm ▸ h0 _ le_rfl, hv1.symm ▸ h1 _ le_rfl⟩, hv0, hv1, ?_⟩
  refine ArcClass.mk_eq_mk_comp_seg _ (a := toUnitInterval t₀) (b := toUnitInterval t₁)
    (fun t ht => ?_) (fun t ht => ?_) fun t => (hq _).trans (hu.proj_eq _)
  · rcases eq_or_ne t 0 with rfl | ht0
    · exact hPN γ.2.1
    · obtain ⟨t, rfl⟩ := exists_toUnitInterval_eq ht0 fun h => by
        rw [h] at ht
        exact t₀.2.2.not_ge ht
      show γ.1 _ ∈ N
      rw [← hu.proj_eq, ← hq]
      exact h0 t ht
  · rcases eq_or_ne t 1 with rfl | ht1
    · exact hPN γ.2.2
    · obtain ⟨t, rfl⟩ := exists_toUnitInterval_eq (fun h => by
        rw [h] at ht
        exact t₁.2.1.not_ge ht) ht1
      show γ.1 _ ∈ N
      rw [← hu.proj_eq, ← hq]
      exact h1 t ht

/-- Arcs that lift to paths between the same cusps have one class. -/
private theorem mk_eq_mk_of_isLiftedArc [T2Space W] [CompactSpace W] [LocallyPathConnectedSpace W]
    (hP : IsClosed P) (T : IdealTriangulation G p cusp ι) {F : C(I × W, W)}
    (hF0 : ∀ y, F (0, y) = y) (hFP : ∀ s, ∀ y ∈ P, F (s, y) ∈ P)
    (hF1 : ∀ x ∈ P, ∀ᶠ y in 𝓝 x, F (1, y) ∈ P) {γ γ' : Arcs P}
    {u u' : Ioo (0 : ℝ) 1 → E} {a b : C} (hu : IsLiftedArc p cusp γ.1 u a b)
    (hu' : IsLiftedArc p cusp γ'.1 u' a b) : (.mk γ : ArcClass P) = .mk γ' := by
  have := neBot_comap_zero
  have := neBot_comap_one
  have hp := T.isQuotientCoveringMap.isCoveringMap
  have : LocallyPathConnectedSpace {x : W // x ∉ P} :=
    hP.isOpen_compl.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace E := hp.isLocalHomeomorph.locallyPathConnectedSpace
  set N : Set W := {x | ∀ᶠ y in 𝓝 x, F (1, y) ∈ P} with hN
  have hNo : IsOpen N := isOpen_setOfPred_eventually_nhds
  have hPN : P ⊆ N := hF1
  have hNP : ∀ x ∈ N, F (1, x) ∈ P := fun x hx => hx.self_of_nhds
  let q : C(E, W) := ⟨fun e => (p e).1, continuous_subtype_val.comp hp.continuous⟩
  set O : Set E := q ⁻¹' N with hO
  have hOo : IsOpen O := hNo.preimage q.continuous
  obtain ⟨A, hA, hAO, hAc⟩ := T.exists_isPreconnected_cusp a O (eventually_mem_cusp T hNo hPN a)
  obtain ⟨B, hB, hBO, hBc⟩ := T.exists_isPreconnected_cusp b O (eventually_mem_cusp T hNo hPN b)
  obtain ⟨t₀, h0⟩ := exists_forall_le ((hu.tendsto_zero.eventually hA).and
    (hu'.tendsto_zero.eventually hA))
  obtain ⟨t₁, h1⟩ := exists_forall_ge ((hu.tendsto_one.eventually hB).and
    (hu'.tendsto_one.eventually hB))
  obtain ⟨v, hv0, hv1, hv⟩ := exists_mk_eq_map_mk q (fun _ => rfl) hPN hu
    (fun t ht => hAO (h0 t ht).1) fun t ht => hBO (h1 t ht).1
  obtain ⟨v', hv0', hv1', hv'⟩ := exists_mk_eq_map_mk q (fun _ => rfl) hPN hu'
    (fun t ht => hAO (h0 t ht).2) fun t ht => hBO (h1 t ht).2
  have hvv : (.mk v : ArcClass O) = .mk v' := ArcClass.mk_eq_mk_of_joinedIn
    (by
      rw [hv0, hv0']
      exact joinedIn_of_isPreconnected hOo hAc hAO (h0 _ le_rfl).1 (h0 _ le_rfl).2)
    (by
      rw [hv1, hv1']
      exact joinedIn_of_isPreconnected hOo hBc hBO (h1 _ le_rfl).1 (h1 _ le_rfl).2)
  let f : C(W, W) := ⟨fun x => F (1, x), by fun_prop⟩
  have key : ∀ α : Arcs P, (.mk α : ArcClass P) =
      ArcClass.map f hNP (.mk ⟨α.1, hPN α.2.1, hPN α.2.2⟩) := fun α =>
    (ArcClass.map_id _).symm.trans
      (ArcClass.map_eq_map_of_homotopy (hg := fun x hx => hFP 1 x hx) F hF0 (fun _ => rfl) hFP _)
  rw [key γ, key γ', hv, hv', hvv]

/-- A half-open interval inside the closed one. -/
private def ofIco (s : Ico (0 : ℝ) 1) : I := ⟨s, Ico_subset_Icc_self s.2⟩

private theorem continuous_ofIco : Continuous ofIco := continuous_subtype_val.subtype_mk _

/-- A deformation of the surface that keeps the complement of `P` before its end lifts to the
universal cover. -/
private theorem exists_lift_deformation (T : IdealTriangulation G p cusp ι) {F : C(I × W, W)}
    (hF0 : ∀ y, F (0, y) = y) (hFn : ∀ s, s ≠ 1 → ∀ y ∉ P, F (s, y) ∉ P) :
    ∃ h : E × Ico (0 : ℝ) 1 → E, Continuous h ∧ (∀ e s, (p (h (e, s))).1 = F (ofIco s, (p e).1)) ∧
      ∀ e, h (e, ⟨0, le_rfl, one_pos⟩) = e := by
  have hp := T.isQuotientCoveringMap.isCoveringMap
  have hne : ∀ (r : I) (s : Ico (0 : ℝ) 1), r * ofIco s ≠ 1 := fun r s h =>
    ((mul_le_of_le_one_left s.2.1 r.2.2).trans_lt s.2.2).ne (congrArg Subtype.val h)
  let H : C(I × (E × Ico (0 : ℝ) 1), {x : W // x ∉ P}) :=
    ⟨fun q => ⟨F (q.1 * ofIco q.2.2, (p q.2.1).1), hFn _ (hne _ _) _ (p q.2.1).2⟩, by
      have h1 := continuous_ofIco
      have h2 := hp.continuous
      fun_prop⟩
  have hH0 : ∀ a, H (0, a) = p ((⟨Prod.fst, continuous_fst⟩ : C(E × Ico (0 : ℝ) 1, E)) a) :=
    fun a => Subtype.ext (by
      show F (0 * _, _) = _
      rw [zero_mul, hF0]
      rfl)
  set L := hp.liftHomotopy H _ hH0
  have hL : ∀ q, p (L q) = H q := congrFun (hp.liftHomotopy_lifts H _ hH0)
  refine ⟨fun a => L (1, a), by fun_prop, fun e s => ?_, fun e => ?_⟩
  · rw [hL]
    show F (1 * _, _) = _
    rw [one_mul]
  · have h : (fun r => L (r, (e, ⟨0, le_rfl, one_pos⟩))) = fun _ => e :=
      hp.eq_of_comp_eq (by fun_prop) continuous_const (funext fun r => by
        show p (L _) = p e
        rw [hL]
        refine Subtype.ext ?_
        show F (r * _, _) = _
        rw [show ofIco ⟨0, le_rfl, one_pos⟩ = 0 from rfl, mul_zero, hF0]) 0
        (hp.liftHomotopy_zero H _ hH0 _)
    exact congrFun h 1

/-- A lifted deformation along `P` moves points near a cusp to points near the cusp. -/
private theorem tendsto_lift_deformation [T2Space W] [CompactSpace W]
    (T : IdealTriangulation G p cusp ι) {F : C(I × W, W)} (hFP : ∀ s, ∀ y ∈ P, F (s, y) ∈ P)
    {h : E × Ico (0 : ℝ) 1 → E} (hh : Continuous h)
    (hph : ∀ e s, (p (h (e, s))).1 = F (ofIco s, (p e).1))
    (hh0 : ∀ e, h (e, ⟨0, le_rfl, one_pos⟩) = e) (c : C) {A : Set E} (hA : A ∈ cusp c) :
    ∀ᶠ e in cusp c, ∀ s, h (e, s) ∈ A := by
  have := T.cusp_neBot c
  have hco : Tendsto (fun q => p (h q)) (cusp c ×ˢ (⊤ : Filter (Ico (0 : ℝ) 1)))
      (cocompact {x : W // x ∉ P}) := by
    refine tendsto_cocompact_of_forall fun K hK hKP => ?_
    set N : Set W := {x | ∀ s ∈ (univ : Set I), F (s, x) ∉ K} with hN
    have hNo : IsOpen N := isOpen_iff_mem_nhds.2 fun x hx =>
      isCompact_univ.eventually_forall_of_forall_eventually fun s hs =>
        (hK.isClosed.isOpen_compl.preimage (F.continuous.comp continuous_swap)).mem_nhds (hx s hs)
    exact ((eventually_mem_cusp T hNo (fun x hx s _ => Set.disjoint_right.1 hKP (hFP s x hx))
      c).prod_inl _).mono fun q hq => by
        rw [hph]
        exact hq _ (mem_univ _)
  have : PreconnectedSpace (Ico (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ico
  obtain ⟨d, hd, -⟩ := T.existsUnique_tendsto_cusp (fun D hD => by
    obtain ⟨B₁, hB₁, B₂, hB₂, h⟩ := mem_prod_iff.1 hD
    obtain ⟨B, hB, hBB, hBc⟩ := T.exists_isPreconnected_cusp c B₁ hB₁
    rw [mem_top] at hB₂
    subst hB₂
    exact ⟨B ×ˢ univ, prod_mem_prod hB univ_mem, (prod_mono hBB subset_rfl).trans h,
      hBc.prod isPreconnected_univ⟩) hh hco
  have hdc : d = c := by
    have h1 : Tendsto (fun e => h (e, ⟨0, le_rfl, one_pos⟩)) (cusp c) (cusp d) :=
      hd.comp (tendsto_id.prodMk tendsto_top)
    simp only [hh0] at h1
    exact T.eq_of_tendsto_cusp h1 tendsto_id
  subst hdc
  obtain ⟨B₁, hB₁, B₂, hB₂, hB⟩ := mem_prod_iff.1 (hd hA)
  rw [mem_top] at hB₂
  subst hB₂
  filter_upwards [hB₁] with e he s using hB ⟨he, mem_univ s⟩

/-- Every cusp is the end of a lifted path that ends at a point of `P`. -/
private theorem exists_path_of_cusp [T2Space W] [CompactSpace W] [LocallyPathConnectedSpace W]
    (hP : IsClosed P) (T : IdealTriangulation G p cusp ι) {F : C(I × W, W)}
    (hF0 : ∀ y, F (0, y) = y) (hFP : ∀ s, ∀ y ∈ P, F (s, y) ∈ P)
    (hFn : ∀ s, s ≠ 1 → ∀ y ∉ P, F (s, y) ∉ P) (hF1 : ∀ x ∈ P, ∀ᶠ y in 𝓝 x, F (1, y) ∈ P) (c : C) :
    ∃ (γ : C(I, W)) (u : Ioo (0 : ℝ) 1 → E), γ 0 ∈ P ∧ (∀ t, t ≠ 0 → γ t ∉ P) ∧ Continuous u ∧
      (∀ t, (p (u t)).1 = γ (toUnitInterval t)) ∧
      Tendsto u (comap Subtype.val (𝓝 0)) (cusp c) := by
  have := neBot_comap_zero
  have := T.cusp_neBot c
  have hp := T.isQuotientCoveringMap.isCoveringMap
  have : LocallyPathConnectedSpace {x : W // x ∉ P} := hP.isOpen_compl.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace E := hp.isLocalHomeomorph.locallyPathConnectedSpace
  obtain ⟨h, hh, hph, hh0⟩ := exists_lift_deformation T hF0 hFn
  set N : Set W := {x | ∀ᶠ y in 𝓝 x, F (1, y) ∈ P} with hN
  have hNo : IsOpen N := isOpen_setOfPred_eventually_nhds
  have hNP : ∀ x ∈ N, F (1, x) ∈ P := fun x hx => hx.self_of_nhds
  have hpc : Continuous fun e => (p e).1 := continuous_subtype_val.comp hp.continuous
  have hOo : IsOpen {e | (p e).1 ∈ N} := hNo.preimage hpc
  obtain ⟨B, hB, hBO, hBc⟩ := T.exists_isPreconnected_cusp c _ (eventually_mem_cusp T hNo hF1 c)
  -- the paths that the deformation gives
  let r : Ioo (0 : ℝ) 1 → Ico (0 : ℝ) 1 := fun t =>
    ⟨1 - t, sub_nonneg.2 t.2.2.le, sub_lt_self _ t.2.1⟩
  have hr : Continuous r := (continuous_const.sub continuous_subtype_val).subtype_mk _
  have hpu : ∀ e t, (p (h (e, r t))).1 = F (σ (toUnitInterval t), (p e).1) := fun e t => hph e (r t)
  obtain ⟨e₀, he₀⟩ := (‹(cusp c).NeBot›).nonempty_of_mem hB
  obtain ⟨d, hd, -⟩ := T.existsUnique_tendsto_cusp (fun _ => exists_isPreconnected_comap_zero)
    (L := fun t => h (e₀, r t)) (by fun_prop) (tendsto_cocompact_of_tendsto (hNP _ (hBO he₀)) (by
      have hc : Continuous fun t : I => F (σ t, (p e₀).1) := by fun_prop
      have := (hc.tendsto 0).comp tendsto_toUnitInterval_zero
      rw [unitInterval.symm_zero] at this
      exact this.congr fun t => (hpu e₀ t).symm))
  have hall : ∀ e ∈ B, Tendsto (fun t => h (e, r t)) (comap Subtype.val (𝓝 0)) (cusp d) := by
    intro e he
    obtain ⟨β, hβ⟩ := joinedIn_of_isPreconnected hOo hBc hBO he₀ he
    have := tendsto_cusp_of_homotopy T (fun _ => exists_isPreconnected_comap_zero)
      tendsto_toUnitInterval_zero (H := fun q => F (σ q.2, (p (β q.1)).1))
      (F.continuous.comp ((unitInterval.continuous_symm.comp continuous_snd).prodMk
        (hpc.comp (β.continuous.comp continuous_fst))))
      (fun s => by
        rw [unitInterval.symm_zero]
        exact hNP _ (hβ s)) (U := fun q => h (β q.1, r q.2)) (by fun_prop) (fun q => hpu _ _)
      (s₀ := 0) (a := d) (by simpa only [β.source] using hd) 1
    simpa only [β.target] using this
  have hdc : d = c := by
    by_contra hne
    obtain ⟨A, hA, A', hA', hAA⟩ := Filter.disjoint_iff.1 (T.disjoint_cusp d c hne)
    obtain ⟨e, heB, he⟩ := ((eventually_mem_set.2 hB).and
      (tendsto_lift_deformation T hFP hh hph hh0 c hA')).exists
    obtain ⟨t, ht⟩ := ((hall e heB).eventually hA).exists
    exact Set.disjoint_left.1 hAA ht (he _)
  subst hdc
  refine ⟨⟨fun t => F (σ t, (p e₀).1), by fun_prop⟩, fun t => h (e₀, r t), ?_, fun t ht => ?_,
    by fun_prop, hpu e₀, hd⟩
  · show F (σ 0, _) ∈ P
    rw [unitInterval.symm_zero]
    exact hNP _ (hBO he₀)
  · exact hFn _ (fun h => ht (unitInterval.symm_eq_one.1 h)) _ (p e₀).2

/-- The end in `P` of a path that lifts to a path into a cusp can be moved in `P`, and the path can
be pushed off a larger set `B`. -/
private theorem exists_path_of_joinedIn [T2Space W] (T : IdealTriangulation G p cusp ι)
    {R : C(W × I, W)} (hR0 : ∀ x, R (x, 0) = x) {B : Set W} (hPB : P ⊆ B)
    (hR : ∀ x s, R (x, s) ∈ B → s = 0) {γ : C(I, W)}
    {u : Ioo (0 : ℝ) 1 → E} {c : C} (hγ : ∀ t, t ≠ 0 → γ t ∉ P) (hu : Continuous u)
    (hpu : ∀ t, (p (u t)).1 = γ (toUnitInterval t))
    (hc : Tendsto u (comap Subtype.val (𝓝 0)) (cusp c))
    {y : W} (hy : JoinedIn P (γ 0) y) :
    ∃ (γ' : C(I, W)) (u' : Ioo (0 : ℝ) 1 → E), γ' 0 = y ∧ (∀ t, t ≠ 0 → γ' t ∉ B) ∧ Continuous u' ∧
      (∀ t, (p (u' t)).1 = γ' (toUnitInterval t)) ∧
      Tendsto u' (comap Subtype.val (𝓝 0)) (cusp c) := by
  obtain ⟨β, hβ⟩ := hy
  let δ : Path (γ 0) (γ 1) := ⟨γ, rfl, rfl⟩
  let w := β.symm.trans δ
  let H : I × I → W := fun q => R (w (seg (seg half 0 q.1) 1 q.2), q.1 * q.2)
  have hH : Continuous H := R.continuous.comp ((w.continuous.comp (continuous_seg (continuous_seg
    continuous_const continuous_const continuous_fst) continuous_const continuous_snd)).prodMk
    (continuous_fst.mul continuous_snd))
  have h0 : ∀ t, H (0, t) = γ t := fun t => by
    show R (w (seg (seg half 0 0) 1 t), 0 * t) = _
    rw [zero_mul, hR0, seg_zero, trans_seg_right]
    rfl
  have hend : ∀ s, H (s, 0) ∈ P := fun s => by
    show R (w (seg (seg half 0 s) 1 0), s * 0) ∈ P
    rw [mul_zero, hR0, seg_zero]
    obtain ⟨t', ht'⟩ := exists_seg_left (t := seg half 0 s) (Subtype.coe_le_coe.1 (by
      simpa [seg] using mul_le_of_le_one_left half.2.1 (sub_le_self 1 s.2.1)))
    rw [← ht', trans_seg_left]
    exact hβ _
  have hHP : ∀ s t, t ≠ 0 → H (s, t) ∉ P := fun s t ht hP => by
    have h : s = 0 := (mul_eq_zero.1 (hR _ _ (hPB hP))).resolve_right ht
    subst h
    exact hγ t ht (h0 t ▸ hP)
  obtain ⟨v, hv, hpv, hvc, -⟩ := exists_lift_homotopy T hH
    (fun s t => hHP s _ (toUnitInterval_ne_zero t)) hu fun t => (hpu t).trans (h0 _).symm
  refine ⟨⟨fun t => H (1, t), by fun_prop⟩, v, ?_,
    fun t ht hB => ht ((one_mul t).symm.trans (hR _ _ hB)), hv, hpv, hvc c hend hc⟩
  show R (w (seg (seg half 0 1) 1 0), 1 * 0) = y
  rw [mul_zero, hR0, seg_one, seg_zero]
  exact w.source

variable [T2Space W] [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
  [Finite (ConnectedComponents P)]

/-- **Classes of arcs are pairs of cusps**: two arcs have the same class exactly when they lift to
paths between the same cusps, up to a deck transformation. -/
theorem mk_eq_mk_iff_exists_smul_eq (hP : IsClosed P) (hPb : P ⊆ (𝓡∂ 2).boundary W)
    (T : IdealTriangulation G p cusp ι) {γ γ' : Arcs P} {u u' : Ioo (0 : ℝ) 1 → E} {a b a' b' : C}
    (hu : IsLiftedArc p cusp γ.1 u a b) (hu' : IsLiftedArc p cusp γ'.1 u' a' b') :
    (.mk γ : ArcClass P) = .mk γ' ↔ ∃ g : G, g • a = a' ∧ g • b = b' := by
  rw [← TopManifold.boundary_eq_modelBoundary] at hPb
  refine ⟨fun h => ?_, fun ⟨g, ha, hb⟩ => ?_⟩
  · obtain ⟨R, hR0, hR⟩ := exists_push_off hPb
    exact exists_smul_eq_of_mk_eq T hR0 hR hu hu' h
  · have : LocallyPathConnectedSpace W :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) W
    obtain ⟨F, hF0, hFP, -, hF1⟩ := exists_collapse hP hPb
    subst ha hb
    exact mk_eq_mk_of_isLiftedArc hP T hF0 hFP hF1 (T.isLiftedArc_smul hu g) hu'

end StatementNotions.OpenModuli
