/-
Lemmas only: weights of the maps over a path of an adequate scheme.
-/
import Canon.Geometry.SkeinCount.Scheme
import Canon.Lemmas.SkeinCount.Path.Fold

/-!
# The weights along a path

Over a path of parameters the maps from smooth domains lie on weighted arcs.  At isolated times the
weight of a map says nothing, and then the one of the maps near it is taken instead.  With these
weights the maps near a given one have a constant sum of weights, which is the weight of that map
unless it is a critical point.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.PerturbationScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {A : B.RelativeClass}
  {S : PerturbationScheme B A} {w : S.Param → S.Point → ℤ} {γ : ℝ → S.Param}

open Classical in
/-- The weight of a map over a path is the one of the maps near it, when these have one. -/
def limitWeight (S : PerturbationScheme B A) (w : S.Param → S.Point → ℤ) (γ : ℝ → S.Param)
    (q : S.over γ) : ℤ :=
  if h : (𝓝[≠] q).NeBot ∧ ∃ v, ∀ᶠ q' in 𝓝[≠] q, w (γ q'.1.1) q'.1.2 = v then h.2.choose
  else w (γ q.1.1) q.1.2

theorem limitWeight_eq {q : S.over γ} {v : ℤ} (hq : (𝓝[≠] q).NeBot)
    (h : ∀ᶠ q' in 𝓝[≠] q, w (γ q'.1.1) q'.1.2 = v) : S.limitWeight w γ q = v := by
  have h' : (𝓝[≠] q).NeBot ∧ ∃ v, ∀ᶠ q' in 𝓝[≠] q, w (γ q'.1.1) q'.1.2 = v := ⟨hq, v, h⟩
  rw [limitWeight, dif_pos h']
  obtain ⟨q', hq', hq''⟩ := (h'.2.choose_spec.and h).exists
  exact hq'.symm.trans hq''

theorem limitWeight_eq_of_eventually {q : S.over γ} {v : ℤ}
    (h : ∀ᶠ q' in 𝓝 q, w (γ q'.1.1) q'.1.2 = v) : S.limitWeight w γ q = v := by
  by_cases hq : (𝓝[≠] q).NeBot
  · exact limitWeight_eq hq (h.filter_mono nhdsWithin_le_nhds)
  · rw [limitWeight, dif_neg fun h' => hq h'.1]
    exact h.self_of_nhds

open Classical in
/-- The weight of a map at a time of a path. -/
def weightAt (S : PerturbationScheme B A) (w : S.Param → S.Point → ℤ) (γ : ℝ → S.Param) (t : ℝ)
    (c : S.Point) : ℤ :=
  if h : c ∈ S.moduli (γ t) then S.limitWeight w γ ⟨(t, c), h⟩ else 0

theorem weightAt_eq (q : S.over γ) : S.weightAt w γ q.1.1 q.1.2 = S.limitWeight w γ q :=
  dif_pos q.2

/-- Near a weighted arc the weights of the maps at one time have one sum, at all times but that of
the point.  Unless the point is critical, it is also the weight of the other points near it. -/
theorem IsWeightedArc.exists_sum {q₀ : S.over γ} (h : S.IsWeightedArc w γ q₀) :
    ∃ v : ℤ, (∀ V ∈ 𝓝 q₀.1.2, ∃ U, IsOpen U ∧ q₀.1.2 ∈ U ∧ U ⊆ V ∧
      U ∩ S.moduli (γ q₀.1.1) ⊆ {q₀.1.2} ∧ ∀ᶠ t in 𝓝[≠] q₀.1.1, (U ∩ S.moduli (γ t)).Finite ∧
        ∑ᶠ c ∈ U ∩ S.moduli (γ t), S.weightAt w γ t c = v) ∧
      (IsLocalHomeomorphOn (fun q : S.over γ => q.1.1) {q₀} →
        (𝓝[≠] q₀).NeBot ∧ ∀ᶠ q in 𝓝[≠] q₀, w (γ q.1.1) q.1.2 = v) := by
  obtain ⟨δ, W, hδ, rfl, -, hside⟩ := h
  obtain ⟨e₁, h₁, hw₁⟩ := hside _ (Or.inl rfl)
  obtain ⟨e₂, h₂, hw₂⟩ := hside _ (Or.inr rfl)
  let p : ℝ → ℝ := fun x => (δ x).1.1
  have hp : Continuous p := continuous_fst.comp (continuous_subtype_val.comp hδ.continuous)
  have L₁ : ∀ x < 0, S.limitWeight w γ (δ x) = e₁ * W := fun x hx => by
    refine limitWeight_eq_of_eventually ?_
    rw [← hδ.map_nhds_eq]
    exact eventually_map.2 (mem_of_superset (Iio_mem_nhds hx) fun x' hx' =>
      hw₁ x' ⟨mem_Iic.2 (le_of_lt hx'), ne_of_lt hx'⟩)
  have L₂ : ∀ x > 0, S.limitWeight w γ (δ x) = e₂ * W := fun x hx => by
    refine limitWeight_eq_of_eventually ?_
    rw [← hδ.map_nhds_eq]
    exact eventually_map.2 (mem_of_superset (Ioi_mem_nhds hx) fun x' hx' =>
      hw₂ x' ⟨mem_Ici.2 (le_of_lt hx'), ne_of_gt hx'⟩)
  have hfib : ∀ V ∈ 𝓝 (δ 0).1.2, ∃ U, IsOpen U ∧ (δ 0).1.2 ∈ U ∧ U ⊆ V ∧ ∀ᶠ t in 𝓝 (p 0),
      U ∩ S.moduli (γ t) ⊆ (fun x => (δ x).1.2) '' (p ⁻¹' {t}) := by
    intro V hV
    obtain ⟨O, hO, hOδ⟩ := isOpen_induced_iff.1 hδ.isOpen_range
    have h0 : (δ 0).1 ∈ O := (Set.ext_iff.1 hOδ (δ 0)).2 ⟨0, rfl⟩
    obtain ⟨I, U₀, hI, h0I, hU₀, h0U₀, hIU⟩ := mem_nhds_prod_iff'.1 (hO.mem_nhds h0)
    refine ⟨U₀ ∩ interior V, hU₀.inter isOpen_interior, ⟨h0U₀, mem_interior_iff_mem_nhds.2 hV⟩,
      inter_subset_right.trans interior_subset, ?_⟩
    filter_upwards [hI.mem_nhds h0I] with t ht c hc
    obtain ⟨x, hx⟩ := (Set.ext_iff.1 hOδ ⟨(t, c), hc.2⟩).1 (hIU ⟨ht, hc.1.1⟩)
    exact ⟨x, congrArg (fun q : S.over γ => q.1.1) hx, congrArg (fun q : S.over γ => q.1.2) hx⟩
  have hmem : ∀ x, (δ x).1.2 ∈ S.moduli (γ (p x)) := fun x => (δ x).2
  have hat : ∀ x, S.weightAt w γ (p x) (δ x).1.2 = S.limitWeight w γ (δ x) := fun x =>
    weightAt_eq (δ x)
  have h0 : ∀ x, p x = p 0 → x = 0 := fun x hx => (le_total x 0).elim
    (fun h => (h₁.elim (fun h => h.2.injOn) fun h => h.2.injOn) h self_mem_Iic hx)
    fun h => (h₂.elim (fun h => h.2.injOn) fun h => h.2.injOn) h self_mem_Ici hx
  have hpre : ∀ U, IsOpen U → (δ 0).1.2 ∈ U → {x | (δ x).1.2 ∈ U} ∈ 𝓝 (0 : ℝ) := fun U hU h =>
    (continuous_snd.comp (continuous_subtype_val.comp hδ.continuous)).continuousAt.preimage_mem_nhds
      (hU.mem_nhds h)
  have hne : map δ (𝓝[≠] 0) = 𝓝[≠] (δ 0) := by
    rw [hδ.isEmbedding.map_nhdsWithin_eq]
    refine nhdsWithin_eq_nhdsWithin (mem_range_self 0) hδ.isOpen_range ?_
    rw [inter_eq_left.2 (image_subset_range _ _), ← image_preimage_eq_inter_range]
    exact congrArg _ (Set.ext fun x => hδ.injective.ne_iff.symm)
  by_cases he : e₁ = e₂
  · subst he
    have hmono : StrictMono p ∨ StrictAnti p := by
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact Or.inl (h₁.2.Iic_union_Ici h₂.2)
      · exact absurd (h₁.1.symm.trans h₂.1) (by norm_num)
      · exact absurd (h₁.1.symm.trans h₂.1) (by norm_num)
      · exact Or.inr (h₁.2.Iic_union_Ici h₂.2)
    refine ⟨e₁ * W, fun V hV => ?_, fun _ => ⟨?_, ?_⟩⟩
    · obtain ⟨U, hU, h0U, hUV, hev⟩ := hfib V hV
      refine ⟨U, hU, h0U, hUV, fun c hc => ?_, ?_⟩
      · obtain ⟨x, hx, rfl⟩ := hev.self_of_nhds hc
        rw [h0 x hx]
        rfl
      · filter_upwards [mem_nhdsWithin_of_mem_nhds hev, self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (eventually_existsUnique_of_strictMono hp hmono
            (hpre U hU h0U))] with t ht ht0 hx
        obtain ⟨x, hxU, hx⟩ := hx
        obtain rfl : p x = t := (hx x).2 rfl
        have heq : U ∩ S.moduli (γ (p x)) = {(δ x).1.2} := by
          refine Subset.antisymm (fun c hc => ?_) (singleton_subset_iff.2 ⟨hxU, hmem x⟩)
          obtain ⟨x', hx', rfl⟩ := ht hc
          rw [(hx x').1 hx']
          rfl
        rw [heq, finsum_mem_singleton, hat]
        refine ⟨finite_singleton _, ?_⟩
        rcases lt_or_gt_of_ne (fun h => ht0 (h ▸ rfl) : x ≠ 0) with h | h
        exacts [L₁ x h, L₂ x h]
    · rw [← hne]
      infer_instance
    · rw [← hne]
      refine eventually_map.2 (eventually_nhdsWithin_of_forall fun x hx => ?_)
      rcases lt_or_gt_of_ne hx with h | h
      exacts [hw₁ x ⟨h.le, h.ne⟩, hw₂ x ⟨h.le, h.ne'⟩]
  · have hfold : StrictAntiOn p (Iic 0) ∧ StrictMonoOn p (Ici 0) ∨
        StrictMonoOn p (Iic 0) ∧ StrictAntiOn p (Ici 0) := by
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact absurd (h₁.1.trans h₂.1.symm) he
      · exact Or.inr ⟨h₁.2, h₂.2⟩
      · exact Or.inl ⟨h₁.2, h₂.2⟩
      · exact absurd (h₁.1.trans h₂.1.symm) he
    have hsum : e₁ * W + e₂ * W = 0 := by
      rcases h₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases h₂ with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd rfl he
      · ring
      · ring
      · exact absurd rfl he
    refine ⟨0, fun V hV => ?_, fun hloc => ?_⟩
    · obtain ⟨U, hU, h0U, hUV, hev⟩ := hfib V hV
      refine ⟨U, hU, h0U, hUV, fun c hc => ?_, ?_⟩
      · obtain ⟨x, hx, rfl⟩ := hev.self_of_nhds hc
        rw [h0 x hx]
        rfl
      · filter_upwards [mem_nhdsWithin_of_mem_nhds hev,
          eventually_pair_of_fold hp hfold (hpre U hU h0U)] with t ht hx
        rcases hx with hx | ⟨x, hxU, y, hyU, hx0, hy0, hxy⟩
        · have heq : U ∩ S.moduli (γ t) = ∅ := by
            refine eq_empty_of_forall_notMem fun c hc => ?_
            obtain ⟨x', hx', -⟩ := ht hc
            exact hx x' hx'
          rw [heq]
          exact ⟨finite_empty, finsum_mem_empty⟩
        · obtain rfl : p x = t := (hxy x).2 (Or.inl rfl)
          have hyx : p y = p x := (hxy y).2 (Or.inr rfl)
          have heq : U ∩ S.moduli (γ (p x)) = {(δ x).1.2, (δ y).1.2} := by
            refine Subset.antisymm (fun c hc => ?_) (insert_subset ⟨hxU, hmem x⟩
              (singleton_subset_iff.2 ⟨hyU, hyx ▸ hmem y⟩))
            obtain ⟨x', hx', rfl⟩ := ht hc
            rcases (hxy x').1 hx' with rfl | rfl
            exacts [Or.inl rfl, Or.inr rfl]
          have hd : (δ x).1.2 ≠ (δ y).1.2 := fun h =>
            (hx0.trans hy0).ne (hδ.injective (Subtype.ext (Prod.ext hyx.symm h)))
          rw [heq, finsum_mem_pair hd, hat, L₁ x hx0, ← hyx, hat, L₂ y hy0]
          exact ⟨toFinite _, hsum⟩
    · obtain ⟨e, he0, heq⟩ := hloc (δ 0) rfl
      have ht : Tendsto p (𝓝[≠] 0) (𝓝[≠] (p 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hp.continuousAt.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun x hx h => hx (h0 x h))
      obtain ⟨x, hx⟩ := (ht.eventually (eventually_pair_of_fold hp hfold
        (hδ.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he0)))).exists
      obtain ⟨x₁, hx₁, y, hy, hx₁0, hy0, hxy⟩ := hx.resolve_left fun h => h x rfl
      have h : p x₁ = p y := ((hxy x₁).2 (Or.inl rfl)).trans ((hxy y).2 (Or.inr rfl)).symm
      exact absurd (hδ.injective (e.injOn hx₁ hy (by rw [← heq]; exact h))) (hx₁0.trans hy0).ne

/-- Where a point of a path has near it one map at some times, as it has near a regular end of the
path, the projection of an arc is a local homeomorphism. -/
theorem IsWeightedArc.isLocalHomeomorphOn {q₀ : S.over γ} (h : S.IsWeightedArc w γ q₀)
    {O : Set S.Point} (hO : O ∈ 𝓝 q₀.1.2)
    (h1 : ∃ᶠ t in 𝓝[≠] q₀.1.1, O ∩ S.moduli (γ t) = {q₀.1.2}) :
    IsLocalHomeomorphOn (fun q : S.over γ => q.1.1) {q₀} := by
  obtain ⟨δ, W, hδ, rfl, -, hside⟩ := h
  obtain ⟨e₁, h₁, -⟩ := hside _ (Or.inl rfl)
  obtain ⟨e₂, h₂, -⟩ := hside _ (Or.inr rfl)
  let p : ℝ → ℝ := fun x => (δ x).1.1
  have hp : Continuous p := continuous_fst.comp (continuous_subtype_val.comp hδ.continuous)
  by_cases he : StrictMono p ∨ StrictAnti p
  · have hop : IsOpenEmbedding p := by
      refine .of_continuous_injective_isOpenMap hp
        (he.elim StrictMono.injective StrictAnti.injective) (isOpenMap_iff_nhds_le.2 fun x N hN =>
        ?_)
      have hc : Continuous fun s : ℝ => s + x := continuous_add_const x
      have h := eventually_existsUnique_of_strictMono (hp.comp hc)
        (he.imp (fun h => h.comp (strictMono_id.add_const x))
          fun h => h.comp_strictMono (strictMono_id.add_const x))
        (hc.continuousAt.preimage_mem_nhds (by simpa using hN))
      simp only [Function.comp_apply, zero_add] at h
      filter_upwards [h] with t ht
      obtain ⟨s, hs, hst⟩ := ht
      exact (hst s).2 rfl ▸ hs
    refine (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).2 ?_
    rintro _ rfl
    refine ⟨range δ, hδ.isOpen_range.mem_nhds (mem_range_self 0), ?_⟩
    have := hop.comp hδ.isEmbedding.toHomeomorph.symm.isOpenEmbedding
    convert this using 1
    refine funext fun r => ?_
    obtain ⟨x, rfl⟩ := hδ.isEmbedding.toHomeomorph.surjective r
    rw [Function.comp_apply, Homeomorph.symm_apply_apply]
    rfl
  · exfalso
    have hfold : StrictAntiOn p (Iic 0) ∧ StrictMonoOn p (Ici 0) ∨
        StrictMonoOn p (Iic 0) ∧ StrictAntiOn p (Ici 0) := by
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact absurd (Or.inl (h₁.2.Iic_union_Ici h₂.2)) he
      · exact Or.inr ⟨h₁.2, h₂.2⟩
      · exact Or.inl ⟨h₁.2, h₂.2⟩
      · exact absurd (Or.inr (h₁.2.Iic_union_Ici h₂.2)) he
    have hN : {x | (δ x).1.2 ∈ O} ∈ 𝓝 (0 : ℝ) :=
      (continuous_snd.comp (continuous_subtype_val.comp hδ.continuous)).continuousAt hO
    have hR : ∀ᶠ t in 𝓝 (p 0), ∀ h : (δ 0).1.2 ∈ S.moduli (γ t),
        (⟨(t, (δ 0).1.2), h⟩ : S.over γ) ∈ range δ := by
      obtain ⟨V, hV, hVδ⟩ := isOpen_induced_iff.1 hδ.isOpen_range
      have h0 : (δ 0).1 ∈ V := (Set.ext_iff.1 hVδ (δ 0)).2 ⟨0, rfl⟩
      filter_upwards [(Continuous.prodMk_left (δ 0).1.2).continuousAt.preimage_mem_nhds
        (hV.mem_nhds h0)] with t ht h
      exact (Set.ext_iff.1 hVδ ⟨(t, (δ 0).1.2), h⟩).1 ht
    obtain ⟨t, ht, ht1, ht2⟩ := (h1.and_eventually ((eventually_pair_of_fold hp hfold hN).and
      (mem_nhdsWithin_of_mem_nhds hR))).exists
    rcases ht1 with hx | ⟨x, hx, y, hy, hx0, hy0, hxy⟩
    · have h := (Set.ext_iff.1 ht (δ 0).1.2).2 rfl
      obtain ⟨x, hx'⟩ := ht2 h.2
      exact hx x (congrArg (fun q : S.over γ => q.1.1) hx')
    · have hpx : p x = t := (hxy x).2 (Or.inl rfl)
      have hpy : p y = t := (hxy y).2 (Or.inr rfl)
      have hx' := (Set.ext_iff.1 ht (δ x).1.2).1 ⟨hx, hpx ▸ (δ x).2⟩
      have hy' := (Set.ext_iff.1 ht (δ y).1.2).1 ⟨hy, hpy ▸ (δ y).2⟩
      exact (hx0.trans hy0).ne (hδ.injective (Subtype.ext (Prod.ext (hpx.trans hpy.symm)
        ((mem_singleton_iff.1 hx').trans (mem_singleton_iff.1 hy').symm))))

/-- Where the path stays at a parameter whose maps are isolated, as it does near its ends, the
weight of a map over it is that of the parameter, and the map is not critical. -/
theorem IsWeightedArc.weightAt_eq_self {q₀ : S.over γ} (h : S.IsWeightedArc w γ q₀)
    (hd : IsDiscrete (S.moduli (γ q₀.1.1))) (hγ : ∃ᶠ t in 𝓝[≠] q₀.1.1, γ t = γ q₀.1.1) :
    IsLocalHomeomorphOn (fun q : S.over γ => q.1.1) {q₀} ∧
      S.weightAt w γ q₀.1.1 q₀.1.2 = w (γ q₀.1.1) q₀.1.2 := by
  obtain ⟨O, hO, hOc⟩ := nhds_inter_eq_singleton_of_mem_discrete hd q₀.2
  have hloc := h.isLocalHomeomorphOn hO (hγ.mono fun t ht => by rw [ht]; exact hOc)
  obtain ⟨v, -, hv⟩ := h.exists_sum
  obtain ⟨hv₁, hv₂⟩ := hv hloc
  refine ⟨hloc, (weightAt_eq q₀).trans ((limitWeight_eq hv₁ hv₂).trans ?_)⟩
  obtain ⟨N, hN, hNv⟩ := mem_nhdsWithin.1 hv₂
  obtain ⟨N', hN', rfl⟩ := isOpen_induced_iff.1 hN
  have hN₀ : ∀ᶠ t in 𝓝[≠] q₀.1.1, (t, q₀.1.2) ∈ N' ∧ t ≠ q₀.1.1 :=
    (eventually_nhdsWithin_of_eventually_nhds ((Continuous.prodMk_left q₀.1.2).continuousAt
      (hN'.mem_nhds hNv.1))).and self_mem_nhdsWithin
  obtain ⟨t, ht, htN, htq⟩ := (hγ.and_eventually hN₀).exists
  have hm : q₀.1.2 ∈ S.moduli (γ t) := ht ▸ q₀.2
  rw [← ht]
  exact (hNv.2 (show (⟨(t, q₀.1.2), hm⟩ : S.over γ) ∈ _ from
    ⟨htN, fun h => htq (congrArg (fun q : S.over γ => q.1.1) h)⟩)).symm

end SkeinsOnBranes.PerturbationScheme
