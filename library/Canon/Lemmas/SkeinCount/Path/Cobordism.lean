/-
Lemmas only: codimension one transversality, on the maps over the closed unit interval.
-/
import Canon.Lemmas.SkeinCount.Path.RegularArc
import Canon.Lemmas.SkeinCount.Path.SmoothDomain
import Canon.Lemmas.SkeinCount.Path.Weight

/-!
# Codimension one transversality over the closed interval

Codimension one transversality of a path between regular parameters is a condition on the maps over
the closed unit interval, which form a cobordism near each map from a smooth domain.

## Main results

* `SkeinsOnBranes.PerturbationScheme.isGenericPath_iff`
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
  {S : PerturbationScheme B A} {w : S.IntegralWeights} {a b : S.Param} {γ : Path a b}

/-- A weighted arc over a prolonged path, at a time between its ends, is one over the path. -/
theorem IsWeightedArc.exists_isOpenEmbedding {q : S.over γ}
    (h : S.IsWeightedArc w γ.extend (prolong q)) (h0 : 0 < q.1.1) (h1 : q.1.1 < 1) :
    ∃ (δ : ℝ → S.over γ) (W : ℤ), IsOpenEmbedding δ ∧ δ 0 = q ∧
      (∀ x, 0 < (δ x).1.1 ∧ (δ x).1.1 < 1) ∧
      IsProperMap (rangeFactorization fun x => (δ x).1.1) ∧
      ∀ I, I = Iic 0 ∨ I = Ici 0 → ∃ ε : ℤ, (ε = 1 ∧ StrictMonoOn (fun x => (δ x).1.1) I ∨
        ε = -1 ∧ StrictAntiOn (fun x => (δ x).1.1) I) ∧
        ∀ x ∈ I \ {0}, w (γ (δ x).1.1) (δ x).1.2 = ε * W := by
  obtain ⟨δ, W, hδ, hδ0, -, hside⟩ := h
  have hl := hside _ (.inl rfl)
  have hr := hside _ (.inr rfl)
  have hmono : ∀ I : Set ℝ, (∃ ε : ℤ, (ε = 1 ∧ StrictMonoOn (fun x => (δ x).1.1) I ∨
      ε = -1 ∧ StrictAntiOn (fun x => (δ x).1.1) I) ∧
      ∀ x ∈ I \ {0}, w (γ.extend (δ x).1.1) (δ x).1.2 = ε * W) →
      StrictMonoOn (fun x : univ => (δ x).1.1) (Subtype.val ⁻¹' I) ∨
        StrictAntiOn (fun x : univ => (δ x).1.1) (Subtype.val ⁻¹' I) := fun I ⟨ε, h, _⟩ =>
    h.imp (fun h x hx y hy hxy => h.2 hx hy hxy) fun h x hx y hy hxy => h.2 hx hy hxy
  have hN : {z : S.over γ.extend | z.1.1 ∈ Ioo (0 : ℝ) 1} ∈ 𝓝 (δ 0) :=
    continuous_time_over.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (hδ0 ▸ (⟨h0, h1⟩ : ((prolong q).1.1 ∈ Ioo (0 : ℝ) 1))))
  obtain ⟨η, hη, hη0, hηN, hηo, hηp⟩ := exists_strictMono_isOpenEmbedding (Y := S.over γ.extend)
    (f := fun q => q.1.1) continuous_time_over ordConnected_univ
    (δ := fun x : univ => δ x) (hδ.comp (Homeomorph.Set.univ ℝ).isOpenEmbedding)
    (a := ⟨-1, trivial⟩) (x₀ := ⟨0, trivial⟩) (b := ⟨1, trivial⟩)
    (Subtype.mk_lt_mk.2 (by norm_num)) (Subtype.mk_lt_mk.2 (by norm_num)) (hmono _ hl) (hmono _ hr)
    hN
  obtain ⟨δ', hδ', hδδ'⟩ := exists_isOpenEmbedding_prolong_eq hηo
    fun x => Ioo_subset_Icc_self (hηN x)
  have ht : ∀ x, ((δ' x).1.1 : ℝ) = (δ (η x)).1.1 := fun x =>
    congrArg (fun z : S.over γ.extend => z.1.1) (hδδ' x)
  have hηI : ∀ I, I = Iic 0 ∨ I = Ici 0 → ∀ x ∈ I, (η x : ℝ) ∈ I := by
    rintro I (rfl | rfl) x hx
    · exact (hη.monotone hx).trans_eq hη0
    · exact hη0.symm.trans_le (hη.monotone hx)
  refine ⟨δ', W, hδ', isEmbedding_prolong.injective ((hδδ' 0).trans ?_), fun x => ?_, ?_,
    fun I hI => ?_⟩
  · rw [hη0, hδ0]
  · have h : ((δ' x).1.1 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      rw [ht x]
      exact hηN x
    exact ⟨h.1, h.2⟩
  · refine isProperMap_of_comp_of_inj (g := fun t : range fun x => (δ' x).1.1 =>
      (⟨t, t.2.imp fun x hx => (ht x).symm.trans (congrArg Subtype.val hx)⟩ :
        range fun x => (δ (η x)).1.1))
      ((continuous_time_over.comp hδ'.continuous).subtype_mk _)
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _) ?_
      fun s t h => Subtype.ext (Subtype.ext (show ((s : unitInterval) : ℝ) = (t : unitInterval)
        from congrArg (fun u : range fun x => (δ (η x)).1.1 => (u : ℝ)) h))
    convert hηp using 1
    exact funext fun x => Subtype.ext (ht x)
  · obtain ⟨ε, h, hw⟩ := hside I hI
    have hlt : ∀ x ∈ I, ∀ y ∈ I, x < y → _ := fun x hx y hy hxy => hη hxy
    refine ⟨ε, h.imp (fun h => ⟨h.1, fun x hx y hy hxy => ?_⟩)
      fun h => ⟨h.1, fun x hx y hy hxy => ?_⟩, fun x hx => ?_⟩
    · show ((δ' x).1.1 : ℝ) < (δ' y).1.1
      rw [ht, ht]
      exact h.2 (hηI I hI x hx) (hηI I hI y hy) (hη hxy)
    · show ((δ' y).1.1 : ℝ) < (δ' x).1.1
      rw [ht, ht]
      exact h.2 (hηI I hI x hx) (hηI I hI y hy) (hη hxy)
    · have h1 := hw (η x) ⟨hηI I hI x hx.1, fun h => hx.2 (hη.injective
        (Subtype.ext (h.trans (congrArg Subtype.val hη0.symm))))⟩
      exact (weight_prolong w _).symm.trans (hδδ' x ▸ h1)

/-- Near a map over a path that is not critical the maps over the path are parametrised by the
time. -/
theorem exists_section_of_isLocalHomeomorphOn {q : S.over γ}
    (h : IsLocalHomeomorphOn (fun q : S.over γ => q.1.1) {q})
    (hw : ∀ᶠ q' in 𝓝 q, w (γ q'.1.1) q'.1.2 = w (γ q.1.1) q.1.2) :
    ∃ (r : ℝ) (δ : ℝ → S.over γ), 0 < r ∧
      IsOpenEmbedding ((Icc 0 1 ∩ Ioo (q.1.1 - r : ℝ) (q.1.1 + r)).domRestrict δ) ∧ δ q.1.1 = q ∧
      ∀ x ∈ Icc 0 1 ∩ Ioo (q.1.1 - r : ℝ) (q.1.1 + r), ((δ x).1.1 : ℝ) = x ∧
        w (γ (δ x).1.1) (δ x).1.2 = w (γ q.1.1) q.1.2 := by
  obtain ⟨e, he, heq⟩ := h q rfl
  have heq' : ∀ q : S.over γ, q.1.1 = e q := fun q => congrFun heq q
  let N : Set (S.over γ) := {q' | w (γ q'.1.1) q'.1.2 = w (γ q.1.1) q.1.2}
  have hU : e.target ∩ e.symm ⁻¹' N ∈ 𝓝 (e q) :=
    inter_mem (e.open_target.mem_nhds (e.map_source he))
      ((e.continuousAt_symm (e.map_source he)).preimage_mem_nhds (by rwa [e.left_inv he]))
  obtain ⟨r, hr, hre⟩ := Metric.mem_nhds_iff.1 hU
  have hmem : ∀ x (hx : x ∈ Icc 0 1 ∩ Ioo (q.1.1 - r : ℝ) (q.1.1 + r)),
      (⟨x, hx.1⟩ : unitInterval) ∈ Metric.ball (e q) r := fun x hx => by
    rw [Metric.mem_ball, ← heq', Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hδ : ∀ x (hx : x ∈ Icc 0 1 ∩ Ioo (q.1.1 - r : ℝ) (q.1.1 + r)),
      e.symm (projIcc 0 1 zero_le_one x) = e.symm ⟨x, hx.1⟩ := fun x hx => by
    rw [projIcc_of_mem _ hx.1]
  refine ⟨r, fun x => e.symm (projIcc 0 1 zero_le_one x), hr, ?_, ?_, fun x hx => ?_⟩
  · let j : ↥(Icc 0 1 ∩ Ioo (q.1.1 - r : ℝ) (q.1.1 + r)) → e.symm.source :=
      fun x => ⟨⟨x, x.2.1⟩, (hre (hmem x x.2)).1⟩
    have hj : IsOpenEmbedding j := by
      have hc : Continuous j := (continuous_subtype_val.subtype_mk _).subtype_mk _
      refine ⟨.of_comp hc (continuous_subtype_val.comp continuous_subtype_val)
        (IsEmbedding.subtypeVal (p := (· ∈ Icc 0 1 ∩ Ioo (q.1.1 - r : ℝ) (q.1.1 + r)))), ?_⟩
      convert Metric.isOpen_ball.preimage (continuous_subtype_val (p := (· ∈ e.symm.source)))
        (t := Metric.ball (e q) r) using 1
      refine Set.ext fun t => ⟨?_, fun ht => ?_⟩
      · rintro ⟨x, rfl⟩
        exact hmem x x.2
      · rw [mem_preimage, Metric.mem_ball, ← heq', Subtype.dist_eq, Real.dist_eq, abs_lt] at ht
        exact ⟨⟨t.1, t.1.2, by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    convert e.symm.isOpenEmbedding_restrict.comp hj using 1
    exact funext fun x => hδ x x.2
  · have hq : ((q.1.1 : unitInterval) : ℝ) ∈ Icc 0 1 ∩ Ioo (q.1.1 - r : ℝ) (q.1.1 + r) :=
      ⟨q.1.1.2, by linarith, by linarith⟩
    exact (hδ _ hq).trans ((congrArg e.symm (heq' q)).trans (e.left_inv he))
  · have hx' := hre (hmem x hx)
    have hN : e.symm (projIcc 0 1 zero_le_one x) ∈ N := hδ x hx ▸ hx'.2
    have ht : (e.symm (projIcc 0 1 zero_le_one x)).1.1 = ⟨x, hx.1⟩ := by
      rw [hδ x hx, heq', e.right_inv hx'.1]
    exact ⟨congrArg Subtype.val ht, hN⟩

theorem map_nhdsWithin_of_isOpenEmbedding {Y : Type*} [TopologicalSpace Y] {J : Set ℝ} {δ : ℝ → Y}
    (hδ : IsOpenEmbedding (J.domRestrict δ)) {x : ℝ} (hx : x ∈ J) : map δ (𝓝[J] x) = 𝓝 (δ x) := by
  rw [nhdsWithin_eq_map_subtype_coe hx, Filter.map_map]
  exact hδ.map_nhds_eq ⟨x, hx⟩

/-- Where an oriented arc over a path runs forwards or backwards in time, the map is not critical
and the weights are constant. -/
theorem isLocalHomeomorphOn_of_strictMonoOn {J : Set ℝ} (hJ : J.OrdConnected) (hJ' : J.Nontrivial)
    {δ : ℝ → S.over γ} (hδ : IsOpenEmbedding (J.domRestrict δ)) {W : ℤ}
    (hend : ∀ x ∈ J, IsLeast J x ∨ IsGreatest J x → (δ x).1.1 = 0 ∨ (δ x).1.1 = 1) {x₀ : ℝ}
    (hx₀ : x₀ ∈ J)
    (hs : ∀ x ∈ J, x = x₀ ∨ (δ x).1.1 ≠ (δ x₀).1.1 → ∃ ε : ℤ, ∃ V ∈ 𝓝[J] x,
      (ε = 1 ∧ StrictMonoOn (fun y => (δ y).1.1) V ∨ ε = -1 ∧ StrictAntiOn (fun y => (δ y).1.1) V) ∧
      w (γ (δ x).1.1) (δ x).1.2 = ε * W) :
    IsLocalHomeomorphOn (fun q : S.over γ => q.1.1) {δ x₀} ∧
      ∀ᶠ q in 𝓝 (δ x₀), w (γ q.1.1) q.1.2 = w (γ (δ x₀).1.1) (δ x₀).1.2 := by
  obtain ⟨ε, V, hV, hm, hw⟩ := hs x₀ hx₀ (.inl rfl)
  have hm' := hm.imp And.right And.right
  have hinj : InjOn (fun y => (δ y).1.1) V := hm'.elim (fun h => h.injOn) fun h => h.injOn
  have hU : {x | V ∈ 𝓝[J] x} ∩ V ∩ J ∈ 𝓝[J] x₀ :=
    inter_mem (inter_mem (eventually_eventually_nhdsWithin.2 hV) hV) self_mem_nhdsWithin
  have hcont : ContinuousOn (fun x => (δ x).1.1) J :=
    continuousOn_iff_continuous_domRestrict.2 (continuous_time_over.comp hδ.continuous)
  have hδU := image_mem_map (m := δ) hU
  rw [map_nhdsWithin_of_isOpenEmbedding hδ hx₀] at hδU
  refine ⟨(isLocalHomeomorphOn_singleton_iff continuous_time_over).2 ⟨_, hδU, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    exact congrArg δ (hinj hx.1.2 hy.1.2 h)
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_nhdsWithin_of_isOpenEmbedding hδ hx.2, Filter.map_map]
    exact nhds_le_map_of_strictMonoOn hJ hJ' hcont hx.2 hx.1.1 hm' (hend x hx.2)
  · filter_upwards [hδU]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ε', V', hV', hm', hw'⟩ := hs x hx.2 (or_iff_not_imp_left.2 fun h h' =>
      h (hinj hx.1.2 (mem_of_mem_nhdsWithin hx₀ hV) h'))
    rw [hw, sign_eq_of_strictMonoOn hJ hJ' hx.2 hx.1.1 hV' hm hm']
    exact hw'

/-- An oriented arc over a path, around a map at a time between its ends, is a weighted arc over the
prolonged path, if it is not constant in time anywhere. -/
theorem isWeightedArc_prolong {J : Set ℝ} (hJ : J.OrdConnected) {δ : ℝ → S.over γ}
    (hδ : IsOpenEmbedding (J.domRestrict δ)) {W : ℤ} {c x₀ d : ℝ} (hc : c < x₀) (hd : x₀ < d)
    (hcd : Icc c d ⊆ J) (ht : ∀ x ∈ Icc c d, 0 < (δ x).1.1 ∧ (δ x).1.1 < 1)
    (hs : ∀ x ∈ J, (δ x).1.1 ≠ (δ x₀).1.1 → ∃ ε : ℤ, ∃ V ∈ 𝓝[J] x,
      (ε = 1 ∧ StrictMonoOn (fun y => (δ y).1.1) V ∨ ε = -1 ∧ StrictAntiOn (fun y => (δ y).1.1) V) ∧
      w (γ (δ x).1.1) (δ x).1.2 = ε * W)
    (hconst : ∀ y z, c ≤ y → y < z → z ≤ d → ∃ x ∈ Ioo y z, (δ x).1.1 ≠ (δ x₀).1.1) :
    S.IsWeightedArc w γ.extend (prolong (δ x₀)) := by
  have hJ' : J.Nontrivial := ⟨c, hcd ⟨le_rfl, (hc.trans hd).le⟩, d, hcd ⟨(hc.trans hd).le, le_rfl⟩,
    (hc.trans hd).ne⟩
  let g : ℝ → ℝ := fun x => (δ x).1.1
  have hg : ContinuousOn g (Icc c d) := ContinuousOn.mono (continuousOn_iff_continuous_domRestrict.2
    (continuous_subtype_val.comp (continuous_time_over.comp hδ.continuous))) hcd
  have hnhds : ∀ x ∈ Ioo c d, 𝓝[J] x = 𝓝 x := fun x hx =>
    nhdsWithin_eq_nhds.2 (mem_of_superset (Icc_mem_nhds hx.1 hx.2) hcd)
  have hext : ∀ x ∈ Ioo c d, g x ≠ g x₀ → ¬ IsLocalExtr g x := fun x hx hgx => by
    obtain ⟨ε, V, hV, hm, -⟩ := hs x (hcd (Ioo_subset_Icc_self hx)) fun h =>
      hgx (congrArg Subtype.val h)
    exact not_isLocalExtr_of_strictMonoOn (hnhds x hx ▸ hV)
      (hm.imp (fun h y hy z hz hyz => h.2 hy hz hyz) fun h y hy z hz hyz => h.2 hy hz hyz)
  -- the two sides
  have hr := strictMonoOn_Icc_of_not_isLocalExtr hd (hg.mono (Icc_subset_Icc_left hc.le))
    (fun x hx => hext x ⟨hc.trans hx.1, hx.2⟩) fun y hy => by
      obtain ⟨x, hx, hxg⟩ := hconst x₀ y hc.le hy.1 hy.2
      exact ⟨x, hx, fun h => hxg (Subtype.ext h)⟩
  have hl := strictMonoOn_Icc_of_not_isLocalExtr' hc (hg.mono (Icc_subset_Icc_right hd.le))
    (fun x hx => hext x ⟨hx.1, hx.2.trans hd⟩) fun y hy => by
      obtain ⟨x, hx, hxg⟩ := hconst y x₀ hy.1 hy.2 hd.le
      exact ⟨x, hx, fun h => hxg (Subtype.ext h)⟩
  have hside : ∀ K, StrictMonoOn g K ∨ StrictAntiOn g K → x₀ ∈ K → ∃ ε : ℤ,
      (ε = 1 ∧ StrictMonoOn g K ∨ ε = -1 ∧ StrictAntiOn g K) ∧
      ∀ x ∈ Ioo c d, K ∈ 𝓝 x → x ≠ x₀ → w (γ (δ x).1.1) (δ x).1.2 = ε * W := by
    intro K hK hx₀
    have hε : ∃ ε : ℤ, ε = 1 ∧ StrictMonoOn g K ∨ ε = -1 ∧ StrictAntiOn g K :=
      hK.elim (fun h => ⟨1, .inl ⟨rfl, h⟩⟩) fun h => ⟨-1, .inr ⟨rfl, h⟩⟩
    obtain ⟨ε, hε⟩ := hε
    refine ⟨ε, hε, fun x hx hKx hxx => ?_⟩
    have hxJ := hcd (Ioo_subset_Icc_self hx)
    obtain ⟨ε', V, hV, hm, hw⟩ := hs x hxJ fun h => hxx
      ((hK.elim (fun h => h.injOn) fun h => h.injOn) (mem_of_mem_nhds hKx) hx₀
        (congrArg Subtype.val h))
    rw [hw, sign_eq_of_strictMonoOn hJ hJ' (f := g) hxJ (mem_nhdsWithin_of_mem_nhds hKx) hV hε hm]
  -- a short arc around the point
  have hδ' : IsOpenEmbedding fun x : Ioo c d => prolong (δ x) :=
    isOpenEmbedding_prolong_comp (δ := fun x : Ioo c d => δ x)
      (hδ.comp (.inclusion (Ioo_subset_Icc_self.trans hcd) (isOpen_Ioo.preimage
        continuous_subtype_val))) fun x => ht x (Ioo_subset_Icc_self x.2)
  have hmono : ∀ K, StrictMonoOn g K ∨ StrictAntiOn g K → ∀ K' : Set (Ioo c d),
      (∀ x ∈ K', (x : ℝ) ∈ K) → StrictMonoOn (fun x : Ioo c d => (prolong (δ x)).1.1) K' ∨
        StrictAntiOn (fun x : Ioo c d => (prolong (δ x)).1.1) K' := fun K hK K' hKK' =>
    hK.imp (fun h x hx y hy hxy => h (hKK' x hx) (hKK' y hy) hxy)
      fun h x hx y hy hxy => h (hKK' x hx) (hKK' y hy) hxy
  obtain ⟨η, hη, hη0, -, hηo, hηp⟩ := exists_strictMono_isOpenEmbedding (Y := S.over γ.extend)
    (f := fun q => q.1.1) continuous_time_over ordConnected_Ioo hδ'
    (a := ⟨(c + x₀) / 2, by constructor <;> linarith⟩) (x₀ := ⟨x₀, hc, hd⟩)
    (b := ⟨(x₀ + d) / 2, by constructor <;> linarith⟩)
    (Subtype.mk_lt_mk.2 (by linarith)) (Subtype.mk_lt_mk.2 (by linarith))
    (hmono _ hl _ fun x hx => ⟨x.2.1.le, hx⟩) (hmono _ hr _ fun x hx => ⟨hx, x.2.2.le⟩) univ_mem
  have hη0' : (η 0 : ℝ) = x₀ := congrArg Subtype.val hη0
  have hle : ∀ x y, x ≤ y → (η x : ℝ) ≤ η y := fun x y h => hη.monotone h
  have hlt : ∀ x y, x < y → (η x : ℝ) < η y := fun x y h => hη h
  refine ⟨fun x => prolong (δ (η x)), W, hηo, congrArg (fun x => prolong (δ x)) hη0', hηp, ?_⟩
  rintro I (rfl | rfl)
  · obtain ⟨ε, hε, hw⟩ := hside _ hl ⟨hc.le, le_rfl⟩
    have hmem : ∀ x ∈ Iic (0 : ℝ), (η x : ℝ) ∈ Icc c x₀ := fun x hx =>
      ⟨(η x).2.1.le, (hle x 0 hx).trans_eq hη0'⟩
    refine ⟨ε, hε.imp (fun h => ⟨h.1, fun x hx y hy hxy => h.2 (hmem x hx) (hmem y hy) (hη hxy)⟩)
      (fun h => ⟨h.1, fun x hx y hy hxy => h.2 (hmem x hx) (hmem y hy) (hη hxy)⟩), fun x hx => ?_⟩
    have h := (hlt x 0 (lt_of_le_of_ne hx.1 hx.2)).trans_eq hη0'
    exact (weight_prolong w _).trans (hw _ (η x).2 (Icc_mem_nhds (η x).2.1 h) h.ne)
  · obtain ⟨ε, hε, hw⟩ := hside _ hr ⟨le_rfl, hd.le⟩
    have hmem : ∀ x ∈ Ici (0 : ℝ), (η x : ℝ) ∈ Icc x₀ d := fun x hx =>
      ⟨hη0'.symm.trans_le (hle 0 x hx), (η x).2.2.le⟩
    refine ⟨ε, hε.imp (fun h => ⟨h.1, fun x hx y hy hxy => h.2 (hmem x hx) (hmem y hy) (hη hxy)⟩)
      (fun h => ⟨h.1, fun x hx y hy hxy => h.2 (hmem x hx) (hmem y hy) (hη hxy)⟩), fun x hx => ?_⟩
    have h := hη0'.symm.trans_lt (hlt 0 x (lt_of_le_of_ne hx.1 (Ne.symm hx.2)))
    exact (weight_prolong w _).trans (hw _ (η x).2 (Icc_mem_nhds h (η x).2.2) h.ne')

/-- An open arc of maps over a path is not constant in time, if no two critical points have one
time. -/
theorem exists_time_ne {J : Set ℝ} {δ : ℝ → S.over γ} (hδ : IsOpenEmbedding (J.domRestrict δ))
    {C : Set (S.over γ)} (hC : InjOn (fun q => q.1.1) C) {y z : ℝ} (hyz : y < z) (hJ : Ioo y z ⊆ J)
    (h : ∀ x ∈ Ioo y z, ¬ IsLocalHomeomorphOn (fun q : S.over γ => q.1.1) {δ x} → δ x ∈ C)
    (t : unitInterval) : ∃ x ∈ Ioo y z, (δ x).1.1 ≠ t := by
  by_contra hcon
  push Not at hcon
  have hinj : ∀ x ∈ J, ∀ x' ∈ J, δ x = δ x' → x = x' := fun x hx x' hx' h =>
    congrArg Subtype.val (hδ.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨x', hx'⟩) h)
  have hcrit : ∀ x ∈ Ioo y z, δ x ∈ C := fun x hx => h x hx fun hloc => by
    obtain ⟨U, hU, hinjU, -⟩ := (isLocalHomeomorphOn_singleton_iff continuous_time_over).1 hloc
    have hxU := mem_of_mem_nhds hU
    rw [← map_nhdsWithin_of_isOpenEmbedding hδ (hJ hx),
      nhdsWithin_eq_nhds.2 (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) hJ), Filter.mem_map] at hU
    obtain ⟨x', hx', hx'U, hx'I⟩ :=
      (Filter.Eventually.and hU (Ioo_mem_nhds hx.1 hx.2)).exists_gt
    exact hx'.ne (hinj x (hJ hx) x' (hJ hx'I) (hinjU hxU hx'U
      ((hcon x hx).trans (hcon x' hx'I).symm)))
  have h1 : (2 * y + z) / 3 ∈ Ioo y z := by constructor <;> linarith
  have h2 : (y + 2 * z) / 3 ∈ Ioo y z := by constructor <;> linarith
  have h12 := hC (hcrit _ h1) (hcrit _ h2) ((hcon _ h1).trans (hcon _ h2).symm)
  linarith [hinj _ (hJ h1) _ (hJ h2) h12]

/-- A part of the unit interval near one of its points ends where the unit interval does. -/
theorem isLeast_or_isGreatest_Icc_inter_Ioo {t r x : ℝ}
    (hx : x ∈ Icc 0 1 ∩ Ioo (t - r) (t + r)) :
    IsLeast (Icc 0 1 ∩ Ioo (t - r) (t + r)) x ∨ IsGreatest (Icc 0 1 ∩ Ioo (t - r) (t + r)) x ↔
      x = 0 ∨ x = 1 := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hx
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · refine .inl (le_antisymm (not_lt.1 fun h' => ?_) h0)
      have hy : max (x / 2) ((x + (t - r)) / 2) ∈ Icc 0 1 ∩ Ioo (t - r) (t + r) :=
        ⟨⟨le_max_of_le_left (by linarith), max_le (by linarith) (by linarith)⟩,
          lt_max_of_lt_right (by linarith), max_lt (by linarith) (by linarith)⟩
      exact (max_lt (by linarith) (by linarith)).not_ge (h.2 hy)
    · refine .inr (le_antisymm h1 (not_lt.1 fun h' => ?_))
      have hy : min ((x + 1) / 2) ((x + (t + r)) / 2) ∈ Icc 0 1 ∩ Ioo (t - r) (t + r) :=
        ⟨⟨le_min (by linarith) (by linarith), min_le_of_left_le (by linarith)⟩,
          lt_min (by linarith) (by linarith), min_lt_of_right_lt (by linarith)⟩
      exact (lt_min (by linarith) (by linarith)).not_ge (h.2 hy)
  · rintro (rfl | rfl)
    · exact .inl ⟨⟨⟨h0, h1⟩, h2, h3⟩, fun y hy => hy.1.1⟩
    · exact .inr ⟨⟨⟨h0, h1⟩, h2, h3⟩, fun y hy => hy.1.2⟩

/-- **Codimension one transversality over the closed interval.**  Let the maps at both ends of a
path be isolated, embedded and transverse to the brane.  Then the path has codimension one
transversality if and only if the space of the maps over the times in `[0, 1]`, with its critical
points `C` and crossings `K`, has the following properties.

* The maps of a topological type form a compact set.
* Around each map from a smooth domain there is an oriented 1-manifold with a weight `W`, an
  interval `J` that ends over 0 and 1 only.  Its projection to the time is proper over its image.
  Away from the time of the map, and at the ends, it runs forwards or backwards in time, and the
  weights of the maps are `W` up to the sign of that direction; of the map itself a weight is asked
  only over 0 and 1.
* At each time there is at most one critical point or crossing, and none is both.
* The times of those of a topological type have no accumulation point.
* Each crossing is of one of the three kinds, with gluing in the first two. -/
theorem isGenericPath_iff (ha : IsDiscrete (S.moduli a)) (hb : IsDiscrete (S.moduli b))
    (hab : ∀ l, l = a ∨ l = b → ∀ c ∈ S.moduli l,
      (S.curve c).IsEmbedded ∧ (S.curve c).IsTransverse B (S.time l))
    {C K : Set (S.over γ)}
    (hC : C = {q | (S.curve q.1.2).nodes = ∅ ∧
      ¬ IsLocalHomeomorphOn (fun q : S.over γ => q.1.1) {q}})
    (hK : K = {q | (S.curve q.1.2).nodes = ∅ ∧
      ¬ ((S.curve q.1.2).IsEmbedded ∧ (S.curve q.1.2).IsTransverse B
      (S.time (γ q.1.1)))}) :
    S.IsGenericPath w γ ↔
      IsCompactByType (S.over γ) (fun q => S.curve q.2) ∧
      (∀ q : S.over γ, (S.curve q.1.2).nodes = ∅ → ∃ (J : Set ℝ) (δ : ℝ → S.over γ) (W : ℤ),
        J.OrdConnected ∧ J.Nontrivial ∧ IsOpenEmbedding (J.domRestrict δ) ∧ q ∈ δ '' J ∧
        IsProperMap (rangeFactorization fun x : J => (δ x).1.1) ∧
        ∀ x ∈ J, (IsLeast J x ∨ IsGreatest J x ↔ (δ x).1.1 = 0 ∨ (δ x).1.1 = 1) ∧
          (IsLeast J x ∨ IsGreatest J x ∨ (δ x).1.1 ≠ q.1.1 → ∃ ε : ℤ, ∃ V ∈ 𝓝[J] x,
            (ε = 1 ∧ StrictMonoOn (fun y => (δ y).1.1) V ∨
              ε = -1 ∧ StrictAntiOn (fun y => (δ y).1.1) V) ∧
            w (γ (δ x).1.1) (δ x).1.2 = ε * W)) ∧
      InjOn (fun q => q.1.1) (C ∪ K) ∧ Disjoint C K ∧
      (∀ p t, ¬ AccPt t (𝓟 ((fun q => q.1.1) '' {q ∈ C ∪ K |
        (S.curve q.1.2).topologicalType = p}))) ∧
      ∀ q ∈ K, IsHyperbolicCrossing B S.time S.curve S.moduli w γ.extend q.1.1 q.1.2 ∨
        IsEllipticCrossing B S.time S.curve S.moduli w γ.extend q.1.1 q.1.2 ∨
        IsFramingChange B S.time S.curve S.moduli γ.extend q.1.1 q.1.2 ∨
        IsReturnCrossing B S.time S.curve γ.extend q.1.1 q.1.2 := by
  have hcrit : ∀ q : S.over γ, prolong q ∈ S.criticalPoints γ.extend ↔ q ∈ C := fun q => by
    rw [hC]
    exact and_congr_right fun _ => not_congr (isLocalHomeomorphOn_prolong_iff ha hb q)
  have hcross : ∀ q : S.over γ, prolong q ∈ S.crossings γ.extend ↔ q ∈ K := fun q => by
    rw [hK]
    exact and_congr_right fun _ => not_congr (and_congr_right fun _ => iff_of_eq
      (congrArg (fun l => (S.curve q.1.2).IsTransverse B (S.time l))
      (γ.extend_apply q.1.1.2)))
  have hout : ∀ z ∈ S.criticalPoints γ.extend ∪ S.crossings γ.extend, ∃ q : S.over γ,
      prolong q = z ∧ q ∈ C ∪ K := fun z hz => by
    have hI : z.1.1 ∈ Icc (0 : ℝ) 1 := by
      by_contra hI
      rcases hz with hz | hz
      · exact hz.2 (isWeightedArc_of_notMem w ha hb hI).1
      · have hl : γ.extend z.1.1 = a ∨ γ.extend z.1.1 = b := by
          by_cases h : z.1.1 < 0
          · exact .inl (γ.extend_of_le_zero h.le)
          · exact .inr (γ.extend_of_one_le (not_le.1 fun h' => hI ⟨not_lt.1 h, h'⟩).le)
        exact hz.2 (hab _ hl _ z.2)
    obtain ⟨q, rfl⟩ := exists_prolong_eq hI
    exact ⟨q, rfl, hz.imp (hcrit q).1 (hcross q).1⟩
  have himage : ∀ p, (fun z : S.over γ.extend => z.1.1) '' {z ∈ S.criticalPoints γ.extend ∪
      S.crossings γ.extend | (S.curve z.1.2).topologicalType = p} =
      Subtype.val '' ((fun q : S.over γ => q.1.1) '' {q ∈ C ∪ K |
        (S.curve q.1.2).topologicalType = p}) := fun p => by
    refine Set.ext fun t => ⟨?_, ?_⟩
    · rintro ⟨z, ⟨hz, hp⟩, rfl⟩
      obtain ⟨q, rfl, hq⟩ := hout z hz
      exact ⟨_, ⟨q, ⟨hq, hp⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, ⟨hq, hp⟩, rfl⟩, rfl⟩
      exact ⟨prolong q, ⟨hq.imp (hcrit q).2 (hcross q).2, hp⟩, rfl⟩
  have hfin : ∀ F : Set unitInterval, (Subtype.val '' F).Finite ↔ ∀ t, ¬ AccPt t (𝓟 F) := by
    intro F
    rw [finite_image_iff Subtype.val_injective.injOn]
    refine ⟨fun h t ht => Set.Infinite.of_accPt ht h, fun h => ?_⟩
    by_contra hF
    obtain ⟨t, ht⟩ := Set.Infinite.exists_accPt_principal hF
    exact h t ht
  constructor
  · intro h
    refine ⟨h.isCompact, fun q hq => ?_, fun q hq r hr hqr => ?_, ?_, fun p => ?_, fun q hq => ?_⟩
    · have harc := h.isWeightedArc (prolong q) hq
      by_cases hI : 0 < q.1.1 ∧ q.1.1 < 1
      · obtain ⟨δ, W, hδ, hδ0, hδI, hp, hs⟩ := harc.exists_isOpenEmbedding hI.1 hI.2
        refine ⟨univ, δ, W, ordConnected_univ, nontrivial_univ,
          hδ.comp (Homeomorph.Set.univ ℝ).isOpenEmbedding, ⟨0, trivial, hδ0⟩, ?_, fun x _ => ?_⟩
        · have hsub : (range fun x : (univ : Set ℝ) => (δ x).1.1) ⊆ range fun x => (δ x).1.1 := by
            rintro _ ⟨x, rfl⟩
            exact ⟨x.1, rfl⟩
          exact isProperMap_of_comp_of_inj (g := inclusion hsub)
            (((continuous_time_over.comp hδ.continuous).comp continuous_subtype_val).subtype_mk _)
            (continuous_inclusion hsub) (hp.comp (Homeomorph.Set.univ ℝ).isProperMap)
            (inclusion_injective hsub)
        · have hl : ¬ IsLeast univ x := fun h => (sub_one_lt x).not_ge (h.2 (mem_univ _))
          have hg : ¬ IsGreatest univ x := fun h => (lt_add_one x).not_ge (h.2 (mem_univ _))
          refine ⟨iff_of_false (not_or.2 ⟨hl, hg⟩) fun h => h.elim (hδI x).1.ne' (hδI x).2.ne,
            fun hx => ?_⟩
          have hx0 : x ≠ 0 := fun h =>
            (hx.resolve_left hl).resolve_left hg (by rw [h, hδ0])
          rcases lt_or_gt_of_ne hx0 with hlt | hlt
          · obtain ⟨ε, hε, hw⟩ := hs _ (.inl rfl)
            exact ⟨ε, Iio 0, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt),
              hε.imp (fun h => ⟨h.1, h.2.mono Iio_subset_Iic_self⟩)
                fun h => ⟨h.1, h.2.mono Iio_subset_Iic_self⟩, hw x ⟨hlt.le, hlt.ne⟩⟩
          · obtain ⟨ε, hε, hw⟩ := hs _ (.inr rfl)
            exact ⟨ε, Ioi 0, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt),
              hε.imp (fun h => ⟨h.1, h.2.mono Ioi_subset_Ici_self⟩)
                fun h => ⟨h.1, h.2.mono Ioi_subset_Ici_self⟩, hw x ⟨hlt.le, hlt.ne'⟩⟩
      · have hq01 : q.1.1 = 0 ∨ q.1.1 = 1 := (not_and_or.1 hI).imp
          (fun h => le_antisymm (not_lt.1 h) unitInterval.nonneg')
          fun h => le_antisymm unitInterval.le_one' (not_lt.1 h)
        have hend : IsDiscrete (S.moduli (γ.extend (prolong q).1.1)) ∧
            ∃ᶠ t in 𝓝[≠] (prolong q).1.1, γ.extend t = γ.extend (prolong q).1.1 := by
          rcases hq01 with hq | hq
          · have h0 : (prolong q).1.1 = 0 := congrArg Subtype.val hq
            rw [h0, γ.extend_zero]
            have hfr : ∃ᶠ t in 𝓝[<] (0 : ℝ), γ.extend t = a :=
              (eventually_nhdsWithin_of_forall fun z hz => by
                exact γ.extend_of_le_zero (le_of_lt hz)).frequently
            exact ⟨ha, hfr.filter_mono (nhdsWithin_mono _ fun z hz => ne_of_lt hz)⟩
          · have h1 : (prolong q).1.1 = 1 := congrArg Subtype.val hq
            rw [h1, γ.extend_one]
            have hfr : ∃ᶠ t in 𝓝[>] (1 : ℝ), γ.extend t = b :=
              (eventually_nhdsWithin_of_forall fun z hz => by
                exact γ.extend_of_one_le (le_of_lt hz)).frequently
            exact ⟨hb, hfr.filter_mono (nhdsWithin_mono _ fun z hz => ne_of_gt hz)⟩
        obtain ⟨hloc, hwt⟩ := harc.weightAt_eq_self hend.1 hend.2
        obtain ⟨v, -, hv⟩ := harc.exists_sum
        obtain ⟨hv₁, hv₂⟩ := hv hloc
        have hvw : v = w (γ q.1.1) q.1.2 := (limitWeight_eq hv₁ hv₂).symm.trans
          ((weightAt_eq (prolong q)).symm.trans (hwt.trans (weight_prolong w q)))
        have hw : ∀ᶠ z in 𝓝 (prolong q), w (γ.extend z.1.1) z.1.2 = w (γ q.1.1) q.1.2 := by
          filter_upwards [eventually_nhdsWithin_iff.1 hv₂] with z hz
          by_cases h : z = prolong q
          · exact h ▸ weight_prolong w q
          · exact (hz h).trans hvw
        obtain ⟨r, δ, hr, hδ, hδq, hδw⟩ := exists_section_of_isLocalHomeomorphOn
          ((isLocalHomeomorphOn_prolong_iff ha hb q).1 hloc)
          ((eventually_weight_prolong_iff w ha hb q).1 hw)
        have hq : ((q.1.1 : unitInterval) : ℝ) ∈ Icc 0 1 ∩ Ioo (q.1.1 - r : ℝ) (q.1.1 + r) :=
          ⟨q.1.1.2, by linarith, by linarith⟩
        have hmono : StrictMonoOn (fun x => (δ x).1.1)
            (Icc 0 1 ∩ Ioo (q.1.1 - r : ℝ) (q.1.1 + r)) := fun x hx y hy hxy => by
          show ((δ x).1.1 : ℝ) < (δ y).1.1
          rwa [(hδw x hx).1, (hδw y hy).1]
        refine ⟨_, δ, w (γ q.1.1) q.1.2, ordConnected_Icc.inter ordConnected_Ioo, ?_, hδ,
          ⟨_, hq, hδq⟩, ?_, fun x hx => ⟨?_, fun _ => ⟨1, _, self_mem_nhdsWithin,
            .inl ⟨rfl, hmono⟩, (hδw x hx).2.trans (one_mul _).symm⟩⟩⟩
        · rcases hq01 with h | h
          · have h0 : ((q.1.1 : unitInterval) : ℝ) = 0 := congrArg Subtype.val h
            exact ⟨_, hq, min 1 (r / 2), ⟨⟨le_min (by linarith) (by linarith), min_le_left _ _⟩,
              by linarith [lt_min zero_lt_one (half_pos hr)], by linarith [min_le_right 1 (r / 2)]⟩,
              h0.trans_ne (lt_min zero_lt_one (half_pos hr)).ne⟩
          · have h1 : ((q.1.1 : unitInterval) : ℝ) = 1 := congrArg Subtype.val h
            have hlt : max 0 (1 - r / 2) < 1 := max_lt zero_lt_one (by linarith)
            exact ⟨_, hq, max 0 (1 - r / 2), ⟨⟨le_max_left _ _, hlt.le⟩,
              by linarith [le_max_right 0 (1 - r / 2)], by linarith⟩, h1.trans_ne hlt.ne'⟩
        · have he : IsEmbedding fun x : ↥(Icc 0 1 ∩ Ioo (q.1.1 - r : ℝ) (q.1.1 + r)) =>
              (δ x).1.1 := by
            refine .of_comp (continuous_time_over.comp hδ.continuous) continuous_subtype_val ?_
            convert IsEmbedding.subtypeVal using 1
            exact funext fun x => (hδw x x.2).1
          exact he.toHomeomorph.isProperMap
        · rw [isLeast_or_isGreatest_Icc_inter_Ioo hx, Subtype.ext_iff, Subtype.ext_iff,
            (hδw x hx).1]
          rfl
    · exact isEmbedding_prolong.injective (h.injOn (hq.imp (hcrit q).2 (hcross q).2)
        (hr.imp (hcrit r).2 (hcross r).2) (congrArg Subtype.val hqr))
    · exact Set.disjoint_left.2 fun q hq hq' =>
        Set.disjoint_left.1 h.disjoint ((hcrit q).2 hq) ((hcross q).2 hq')
    · exact (hfin _).1 (himage p ▸ h.finite p)
    · exact h.crossing (prolong q) ((hcross q).2 hq)
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, fun z hz => ?_, fun y hy z hz hyz => ?_, ?_, fun p => ?_, fun z hz => ?_⟩
    · by_cases hI : z.1.1 ∈ Icc (0 : ℝ) 1
      swap
      · exact (isWeightedArc_of_notMem w ha hb hI).2
      obtain ⟨q, rfl⟩ := exists_prolong_eq hI
      obtain ⟨J, δ, W, hJ, hJ', hδ, ⟨x₀, hx₀, rfl⟩, -, hx⟩ := h2 q hz
      by_cases he : IsLeast J x₀ ∨ IsGreatest J x₀
      · obtain ⟨hloc, hw⟩ := isLocalHomeomorphOn_of_strictMonoOn hJ hJ' hδ
          (fun x hxJ => (hx x hxJ).1.1) hx₀ fun x hxJ h => (hx x hxJ).2 (by
            rcases h with rfl | h
            exacts [he.imp_right .inl, .inr (.inr h)])
        refine isWeightedArc_of_isLocalHomeomorphOn
          ((isLocalHomeomorphOn_prolong_iff ha hb _).2 hloc) ?_
        filter_upwards [(eventually_weight_prolong_iff w ha hb _).2 hw] with z hz
        exact hz.trans (weight_prolong w _).symm
      · have h01 := not_or.1 (mt (hx x₀ hx₀).1.2 he)
        have hN : ∀ᶠ q in 𝓝 (δ x₀), (S.curve q.1.2).nodes = ∅ ∧ 0 < q.1.1 ∧ q.1.1 < 1 := by
          have hc : ContinuousAt (fun q : S.over γ => q.1.2) (δ x₀) :=
            (continuous_snd.comp continuous_subtype_val).continuousAt
          have ht : ContinuousAt (fun q : S.over γ => q.1.1) (δ x₀) :=
            continuous_time_over.continuousAt
          exact (hc.eventually (S.hasCurveTopology.eventually_nodes_eq_empty hz)).and
            ((ht.eventually_const_lt (unitInterval.pos_iff_ne_zero.2 h01.1)).and
              (ht.eventually_lt_const (unitInterval.lt_one_iff_ne_one.2 h01.2)))
        rw [← map_nhdsWithin_of_isOpenEmbedding hδ hx₀] at hN
        obtain ⟨e, he', heN⟩ := Metric.mem_nhdsWithin_iff.1 hN
        rw [Real.ball_eq_Ioo] at heN
        obtain ⟨y, hy, hyx⟩ : ∃ y ∈ J, y < x₀ := by
          by_contra hcon
          push Not at hcon
          exact he (.inl ⟨hx₀, hcon⟩)
        obtain ⟨z, hz, hxz⟩ : ∃ z ∈ J, x₀ < z := by
          by_contra hcon
          push Not at hcon
          exact he (.inr ⟨hx₀, hcon⟩)
        have hcd : Icc (max y (x₀ - e / 2)) (min z (x₀ + e / 2)) ⊆ Ioo (x₀ - e) (x₀ + e) ∩ J :=
          fun x hx => ⟨⟨by linarith [(le_max_right _ _).trans hx.1],
            by linarith [hx.2.trans (min_le_right _ _)]⟩,
            hJ.out hy hz ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩⟩
        exact isWeightedArc_prolong hJ hδ (max_lt hyx (by linarith)) (lt_min hxz (by linarith))
          (hcd.trans inter_subset_right) (fun x hx => (heN (hcd hx)).2)
          (fun x hxJ h => (hx x hxJ).2 (.inr (.inr h)))
          fun s t hs hst ht => exists_time_ne hδ (h3.mono subset_union_left) hst
            (fun x hx => (hcd ⟨hs.trans hx.1.le, hx.2.le.trans ht⟩).2)
            (fun x hx hloc => hC ▸ ⟨(heN (hcd ⟨hs.trans hx.1.le, hx.2.le.trans ht⟩)).1, hloc⟩) _
    · obtain ⟨q, rfl, hq⟩ := hout y hy
      obtain ⟨r, rfl, hr⟩ := hout z hz
      exact congrArg prolong (h3 hq hr (Subtype.ext hyz))
    · refine Set.disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨q, rfl, -⟩ := hout z (.inl hz)
      exact Set.disjoint_left.1 h4 ((hcrit q).1 hz) ((hcross q).1 hz')
    · exact himage p ▸ (hfin _).2 (h5 p)
    · obtain ⟨q, rfl, -⟩ := hout z (.inr hz)
      exact h6 q ((hcross q).1 hz)

end SkeinsOnBranes.PerturbationScheme

end
