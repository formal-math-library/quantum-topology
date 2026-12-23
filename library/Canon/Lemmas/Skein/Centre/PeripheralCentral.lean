/-
Peripheral loops of a punctured surface go around one puncture, and their classes are central.
-/
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Skein.Centre.WildSets
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureClass
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.CircleImmersion
import Canon.Lemmas.Surface.PeripheralLoop
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.PeripheralAround

/-!
# Peripheral loops are central

A peripheral loop of a space `S` is the boundary circle of a closed embedded copy of the
punctured closed disc (`Surface.IsPeripheralLoop`); the space alone is the datum.  When `S` is
presented as a compact Hausdorff space `Sbar` with finitely many points removed, the embedded
punctured disc runs into exactly one of the removed points: its end is connected and leaves
every compact subset of `S`.  So the loop is a peripheral loop around that point in the sense
of `Surface.IsPeripheralLoopAround`, the notion with the closed surface and the puncture named.

For a surface of type `(g, 0, p)` this makes the class in the skein algebra of every peripheral
loop central, for every ring and every parameter: the class is the unit if the loop is not a
smooth curve, and a smooth loop around a puncture is isotopic to loops that miss any given
compact set.

## Main results

* `Surface.IsPeripheralLoop.exists_isPeripheralLoopAround`: a peripheral loop of a finitely
  punctured compact Hausdorff space is a peripheral loop around one of the punctures.
* `Surface.IsOfType.exists_isPuncturedSurface`: a surface of type `(g, 0, p)` is presented as
  the standard closed surface of genus `g` with `p` points removed.
* `Skein.curveClass_mem_center_of_isPeripheralLoop`: the class of a peripheral loop is central.
-/

open scoped Manifold ContDiff
open Set Topology Filter

noncomputable section

namespace Surface

/-- The punctured open disc of radius `r` is preconnected. -/
theorem isPreconnected_setOf_norm_pos_and_lt (r : ℝ) :
    IsPreconnected {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < r} := by
  have h1 : IsPreconnected (Ioo (0 : ℝ) r ×ˢ (univ : Set ℝ)) :=
    isPreconnected_Ioo.prod isPreconnected_univ
  have hcont : Continuous fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I) := by
    fun_prop
  have h2 := h1.image _ hcont.continuousOn
  convert h2 using 1
  ext z
  constructor
  · rintro ⟨h0, hr⟩
    refine ⟨(‖z‖, Complex.arg z), ⟨⟨h0, hr⟩, mem_univ _⟩, ?_⟩
    simp
  · rintro ⟨q, ⟨⟨h0, hr⟩, -⟩, rfl⟩
    have h3 : ‖(q.1 : ℂ) * Complex.exp (q.2 * Complex.I)‖ = q.1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg h0.le]
    exact ⟨h3.symm ▸ h0, h3.symm ▸ hr⟩

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-- The points of norm less than `r` of the punctured closed unit disc form a preconnected
set, for `r ≤ 1`. -/
theorem isPreconnected_setOf_norm_lt {r : ℝ} (hr : r ≤ 1) :
    IsPreconnected {z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) | ‖(z : ℂ)‖ < r} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  convert isPreconnected_setOf_norm_pos_and_lt r using 1
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨norm_pos_iff.2 w.2.2, hw⟩
  · rintro ⟨h0, hlt⟩
    exact ⟨⟨z, mem_closedBall_zero_iff.2 (hlt.le.trans hr), norm_pos_iff.1 h0⟩, hlt, rfl⟩

/-- **The end of a closed punctured disc leaves every compact set.**  If `f` is a closed
embedding of the punctured closed unit disc, the points near the puncture are sent outside any
given compact set. -/
theorem exists_forall_norm_lt_notMem {f : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) → S}
    (hf : IsClosedEmbedding f) {K : Set S} (hK : IsCompact K) :
    ∃ r > 0, r ≤ 1 ∧ ∀ z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}), ‖(z : ℂ)‖ < r → f z ∉ K := by
  have h1 : IsCompact (Subtype.val '' (f ⁻¹' K)) :=
    (hf.isProperMap.isCompact_preimage hK).image continuous_subtype_val
  have h2 : (0 : ℂ) ∉ Subtype.val '' (f ⁻¹' K) := by
    rintro ⟨z, -, hz⟩
    exact z.2.2 hz
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 h1.isClosed.isOpen_compl 0 h2
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun z hz hzK => ?_⟩
  exact hεs (mem_ball_zero_iff.2 (hz.trans_le (min_le_left _ _))) ⟨z, hzK, rfl⟩

/-- **The end of a closed punctured disc converges to a puncture.**  Let `ι` embed `S` as an
open subset of a compact Hausdorff space with finite complement, and let `f` be a closed
embedding of the punctured closed unit disc in `S`.  Then there is a point `v` outside the
image of `ι` such that `ι (f z)` tends to `v` as `z` tends to the puncture of the disc. -/
theorem exists_forall_mem_nhds_exists_forall_norm_lt [CompactSpace Sbar] [T2Space Sbar]
    {ι : S → Sbar} (hι : IsOpenEmbedding ι) (hfin : (range ι)ᶜ.Finite)
    {f : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) → S} (hf : IsClosedEmbedding f) :
    ∃ v, v ∉ range ι ∧ ∀ U ∈ 𝓝 v, ∃ r > 0,
      ∀ z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}), ‖(z : ℂ)‖ < r → ι (f z) ∈ U := by
  -- the filter of the neighbourhoods of the puncture
  have hne : (comap (Subtype.val : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) → ℂ) (𝓝 0)).NeBot := by
    rw [← mem_closure_iff_comap_neBot, Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((min (ε / 2) 1 : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_real,
        Real.norm_of_nonneg (le_min (half_pos hε).le zero_le_one)]
      exact min_le_right _ _
    · rw [mem_singleton_iff, Complex.ofReal_eq_zero]
      exact (lt_min (half_pos hε) one_pos).ne'
    · rw [dist_comm, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (le_min (half_pos hε).le zero_le_one)]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hmem : ∀ r > 0, {z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) | ‖(z : ℂ)‖ < r} ∈
      comap (Subtype.val : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) → ℂ) (𝓝 0) := fun r hr =>
    ⟨Metric.ball 0 r, Metric.ball_mem_nhds 0 hr, fun z hz => mem_ball_zero_iff.1 hz⟩
  -- the images of the points near the puncture meet every neighbourhood of a cluster point
  obtain ⟨v, hv⟩ := exists_clusterPt_of_compactSpace
    (map (fun z => ι (f z)) (comap (Subtype.val : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) → ℂ)
      (𝓝 0)))
  have hfreq : ∀ U ∈ 𝓝 v, ∀ r > 0,
      ∃ z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}), ‖(z : ℂ)‖ < r ∧ ι (f z) ∈ U := by
    intro U hU r hr
    obtain ⟨y, hyU, z, hz, rfl⟩ := (clusterPt_iff_nonempty.1 hv) hU (image_mem_map (hmem r hr))
    exact ⟨z, hz, hyU⟩
  have hcompact : ∀ K : Set Sbar, IsCompact K → K ⊆ range ι → ∃ r > 0, r ≤ 1 ∧
      ∀ z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}), ‖(z : ℂ)‖ < r → ι (f z) ∉ K := fun K hK hsub =>
    exists_forall_norm_lt_notMem hf ((hι.isInducing.isCompact_preimage_iff hsub).2 hK)
  -- the cluster point is a puncture
  have hvι : v ∉ range ι := by
    intro hvr
    obtain ⟨N, hN, hvN, hNsub⟩ := exists_compact_subset hι.isOpen_range hvr
    obtain ⟨r, hr, -, hrN⟩ := hcompact N hN hNsub
    obtain ⟨z, hz, hzN⟩ := hfreq (interior N) (isOpen_interior.mem_nhds hvN) r hr
    exact hrN z hz (interior_subset hzN)
  refine ⟨v, hvι, fun U hU => ?_⟩
  -- a neighbourhood of the puncture with frontier in the image of `ι`
  have hU₂ : interior U ∩ ((range ι)ᶜ \ {v})ᶜ ∈ 𝓝 v :=
    inter_mem (interior_mem_nhds.2 hU)
      ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  obtain ⟨t, ht, htc, htsub⟩ := exists_mem_nhds_isClosed_subset hU₂
  have hfront : frontier (interior t) ⊆ range ι := by
    intro y hy
    by_contra hyι
    have h1 : y ∈ t := htc.closure_subset_iff.2 interior_subset (frontier_subset_closure hy)
    have h2 : y = v := by
      by_contra hyv
      exact (htsub h1).2 ⟨hyι, hyv⟩
    rw [h2] at hy
    exact hy.2 (by rw [interior_interior]; exact mem_interior_iff_mem_nhds.2 ht)
  have hvt : v ∈ interior t := mem_interior_iff_mem_nhds.2 ht
  obtain ⟨r, hr, hr1, hrF⟩ := hcompact (frontier (interior t)) isClosed_frontier.isCompact hfront
  refine ⟨r, hr, ?_⟩
  -- the image of a small punctured disc is preconnected, misses the frontier and meets the
  -- neighbourhood
  have hpre : IsPreconnected ((fun z => ι (f z)) ''
      {z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) | ‖(z : ℂ)‖ < r}) :=
    (isPreconnected_setOf_norm_lt hr1).image _ (hι.continuous.comp hf.continuous).continuousOn
  have hsub : (fun z => ι (f z)) '' {z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) | ‖(z : ℂ)‖ < r} ⊆
      interior t ∪ (closure (interior t))ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases h : ι (f z) ∈ closure (interior t)
    · left
      by_contra h'
      exact hrF z hz ⟨h, by rwa [interior_interior]⟩
    · exact Or.inr h
  obtain ⟨z₀, hz₀, hz₀t⟩ := hfreq (interior t) (isOpen_interior.mem_nhds hvt) r hr
  have hin := IsPreconnected.subset_left_of_subset_union isOpen_interior
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hsub
    ⟨_, ⟨z₀, hz₀, rfl⟩, hz₀t⟩ hpre
  intro z hz
  exact interior_subset (htsub (interior_subset (hin ⟨z, hz, rfl⟩))).1

/-- **A peripheral loop goes around one puncture.**  Let `ι` embed `S` as an open subset of a
compact Hausdorff space with finite complement, the set of punctures.  Every peripheral loop of
`S` is a peripheral loop around one of the punctures: the closed punctured disc which it bounds
in `S` becomes a closed disc when that puncture is put back. -/
theorem IsPeripheralLoop.exists_isPeripheralLoopAround [CompactSpace Sbar] [T2Space Sbar]
    {ι : S → Sbar} (hι : IsOpenEmbedding ι) (hfin : (range ι)ᶜ.Finite) {C : Set S}
    (hC : IsPeripheralLoop C) :
    ∃ v, v ∉ range ι ∧ IsPeripheralLoopAround (range ι)ᶜ v (ι '' C) := by
  classical
  obtain ⟨f, hf, hfC⟩ := hC
  obtain ⟨v, hv, hconv⟩ := exists_forall_mem_nhds_exists_forall_norm_lt hι hfin hf
  refine ⟨v, hv, Surface.isPeripheralLoopAround_iff.2 ⟨fun h => hv (image_subset_range _ _ h), ?_⟩⟩
  -- the extension of the punctured disc by the puncture
  let F : ↥(Metric.closedBall (0 : ℂ) 1) → Sbar := fun z =>
    if h : (z : ℂ) = 0 then v else ι (f ⟨z, z.2, h⟩)
  have hF0 : ∀ z : ↥(Metric.closedBall (0 : ℂ) 1), (z : ℂ) = 0 → F z = v := fun z h =>
    dif_pos h
  have hFne : ∀ (z : ↥(Metric.closedBall (0 : ℂ) 1)) (h : (z : ℂ) ≠ 0),
      F z = ι (f ⟨z, z.2, h⟩) := fun z h => dif_neg h
  have hsub : Metric.closedBall (0 : ℂ) 1 \ {0} ⊆ Metric.closedBall 0 1 := sdiff_subset
  have hincl : IsOpenEmbedding (inclusion hsub) := by
    refine IsOpenEmbedding.inclusion hsub ?_
    have h1 : (Subtype.val ⁻¹' (Metric.closedBall (0 : ℂ) 1 \ {0}) :
        Set ↥(Metric.closedBall (0 : ℂ) 1)) = Subtype.val ⁻¹' {0}ᶜ := by
      ext z
      exact ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
    rw [h1]
    exact isOpen_compl_singleton.preimage continuous_subtype_val
  have hcomp : F ∘ inclusion hsub = fun z => ι (f z) := by
    funext z
    exact hFne (inclusion hsub z) fun h => z.2.2 h
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : (z : ℂ) = 0
    · rw [ContinuousAt, hF0 z hz]
      intro U hU
      obtain ⟨r, hr, hrU⟩ := hconv U hU
      have hopen : IsOpen {w : ↥(Metric.closedBall (0 : ℂ) 1) | ‖(w : ℂ)‖ < r} :=
        isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
      have hzr : z ∈ {w : ↥(Metric.closedBall (0 : ℂ) 1) | ‖(w : ℂ)‖ < r} := by
        change ‖(z : ℂ)‖ < r
        rw [hz, norm_zero]
        exact hr
      refine mem_map.2 (mem_of_superset (hopen.mem_nhds hzr) fun w hw => ?_)
      change F w ∈ U
      by_cases hw0 : (w : ℂ) = 0
      · rw [hF0 w hw0]
        exact mem_of_mem_nhds hU
      · rw [hFne w hw0]
        exact hrU _ hw
    · have h1 : z = inclusion hsub ⟨z, z.2, hz⟩ := rfl
      rw [h1, ← hincl.continuousAt_iff, hcomp]
      exact (hι.continuous.comp hf.continuous).continuousAt
  have hinj : Function.Injective F := by
    intro z w hzw
    by_cases hz : (z : ℂ) = 0 <;> by_cases hw : (w : ℂ) = 0
    · exact Subtype.ext (hz.trans hw.symm)
    · rw [hF0 z hz, hFne w hw] at hzw
      exact absurd ⟨_, hzw.symm⟩ hv
    · rw [hFne z hz, hF0 w hw] at hzw
      exact absurd ⟨_, hzw⟩ hv
    · rw [hFne z hz, hFne w hw] at hzw
      have h1 := hf.injective (hι.injective hzw)
      exact Subtype.ext (congrArg (fun q : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) => (q : ℂ)) h1)
  have : CompactSpace ↥(Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨F, (hcont.isClosedEmbedding hinj).isEmbedding, ?_, ?_⟩
  · rw [← hfC, image_image]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz0 : (z : ℂ) ≠ 0 := fun h => by
        have h1 : ‖(z : ℂ)‖ = 1 := hz
        rw [h, norm_zero] at h1
        exact zero_ne_one h1
      exact ⟨⟨z, z.2, hz0⟩, hz, (hFne z hz0).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨inclusion hsub z, hz, hFne (inclusion hsub z) fun h => z.2.2 h⟩
  · ext y
    constructor
    · rintro ⟨⟨z, rfl⟩, hy⟩
      by_cases hz : (z : ℂ) = 0
      · exact hF0 z hz
      · rw [hFne z hz] at hy
        exact absurd (mem_range_self _) hy
    · intro hy
      rw [mem_singleton_iff] at hy
      rw [hy]
      exact ⟨⟨⟨0, by simp⟩, hF0 _ rfl⟩, hv⟩

/-- **A surface of type `(g, 0, p)` is a punctured surface.**  It is presented as the
complement of `p` points of the standard closed surface of genus `g`. -/
theorem IsOfType.exists_isPuncturedSurface {g p : ℕ} (h : IsOfType S g 0 p) :
    ∃ ι : S → standard g, IsPuncturedSurface ι g p := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := h
  have hset : ((⋃ j : Fin 0, D j '' Metric.ball 0 1) ∪ (P : Set (standard g)))ᶜ =
      (P : Set (standard g))ᶜ := by
    simp
  have hrange : range (fun x => (e x : standard g)) = (P : Set (standard g))ᶜ := by
    rw [← hset]
    ext y
    exact ⟨fun ⟨x, hx⟩ => hx ▸ (e x).2, fun hy => ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
  refine ⟨fun x => (e x : standard g), isOfType_of_homeomorph_standard (Homeomorph.refl _),
    ?_, ?_, ?_⟩
  · refine IsOpenEmbedding.comp (IsOpen.isOpenEmbedding_subtypeVal ?_) e.isOpenEmbedding
    rw [hset]
    exact P.finite_toSet.isClosed.isOpen_compl
  · rw [hrange, compl_compl]
    exact P.finite_toSet
  · rw [hrange, compl_compl, ncard_coe_finset, hP]

end Surface

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- **The class of a peripheral loop is central.**  On a surface of type `(g, 0, p)` the class
in the skein algebra of a peripheral loop commutes with every element, for every ring and every
parameter.  If the loop is not a smooth curve its class is the unit; if it is, it is a smooth
loop around one puncture of the closed surface. -/
theorem curveClass_mem_center_of_isPeripheralLoop (o : Manifold.Orientation I F) {g p : ℕ}
    (hF : Surface.IsOfType F g 0 p) (R : Type*) [CommRing R] (A : Rˣ) {C : Set F}
    (hC : Surface.IsPeripheralLoop C) :
    curveClass o R A C ∈ Subalgebra.center R (SkeinModule (thickenedOrientation o) R A) := by
  have hbd : BoundarylessManifold I F := hF.boundarylessManifold I
  obtain ⟨ι, hS⟩ := hF.exists_isPuncturedSurface
  have hcpt : CompactSpace (Surface.standard g) := hS.1.compactSpace
  have hT2' : T2Space (Surface.standard g) := hS.1.t2Space
  rcases curveClass_eq_one_or_exists_link o R A C with h1 | ⟨n, K, hK⟩
  · rw [h1]
    exact Subalgebra.one_mem _
  rw [inwardCopy_of_boundaryless] at hK
  -- the loop is connected, so it is one component of the link
  obtain ⟨c, hc, hcC⟩ := hC.isSimpleClosedCurve
  have hconn : IsConnected C := hcC ▸ isConnected_range hc.continuous
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have hx₀' := hx₀
  rw [← hK] at hx₀'
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hx₀'
  have hsubC : range (K i₀) ⊆ C := hK ▸ subset_iUnion (fun i => range (K i)) i₀
  have hCsub : C ⊆ range (K i₀) := by
    have hcl₁ : IsClosed (range (K i₀)) := (K.isCompact_range i₀).isClosed
    have hcl₂ : IsClosed (⋃ j ∈ ({i₀}ᶜ : Set (Fin n)), range (K j)) :=
      (toFinite ({i₀}ᶜ : Set (Fin n))).isClosed_biUnion fun j _ => (K.isCompact_range j).isClosed
    have hcov : C ⊆ range (K i₀) ∪ ⋃ j ∈ ({i₀}ᶜ : Set (Fin n)), range (K j) := by
      intro x hx
      rw [← hK] at hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      by_cases hji : j = i₀
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (mem_biUnion (mem_compl_singleton_iff.2 hji) hj)
    by_contra hnot
    obtain ⟨x, hx, hxn⟩ := not_subset.1 hnot
    have hx₂ : (C ∩ ⋃ j ∈ ({i₀}ᶜ : Set (Fin n)), range (K j)).Nonempty :=
      ⟨x, hx, (hcov hx).resolve_left hxn⟩
    obtain ⟨y, -, hy₁, hy₂⟩ := isPreconnected_closed_iff.1 hconn.isPreconnected _ _ hcl₁ hcl₂
      hcov ⟨x₀, hx₀, hi₀⟩ hx₂
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy₂
    exact Set.disjoint_left.1 (K.pairwise_disjoint_range (mem_compl_singleton_iff.1 hj).symm)
      hy₁ hyj
  have hCeq : range (K i₀) = C := subset_antisymm hsubC hCsub
  -- the component as an injective smooth immersion of the circle
  obtain ⟨e, hesm, -, her, heexp⟩ := Surface.CircleImmersion.exists_of_periodic
    (K.contMDiff i₀) (K.periodic i₀) (K.mfderiv_ne_zero i₀)
  have hfun : (fun t : ℝ => e (Circle.exp t)) = K i₀ := funext heexp
  have heinj : Function.Injective e := by
    intro z w hzw
    rw [← Circle.exp_arg z, ← Circle.exp_arg w] at hzw ⊢
    rw [heexp, heexp] at hzw
    obtain ⟨-, k, hk⟩ := K.injective hzw
    rw [Circle.exp_eq_exp]
    exact ⟨k, by linarith⟩
  obtain ⟨v, hv, hγ⟩ := hC.exists_isPeripheralLoopAround hS.2.1 hS.2.2.1
  have h := KCF.curveClass_mem_center_of_isPeripheralLoopAround (R := R) o A ι hS hv
    ⟨e, hesm.continuous⟩ heinj (hfun ▸ K.contMDiff i₀) (hfun ▸ K.mfderiv_ne_zero i₀)
    (fun z => hF.isInteriorPoint I _) (by rw [ContinuousMap.coe_mk, her, hCeq]; exact hγ)
  rwa [ContinuousMap.coe_mk, her, hCeq] at h

end Skein
