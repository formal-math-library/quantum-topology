import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass

/-!
# The two sides of a simple closed curve

A band about a simple closed curve cuts its neighbourhood into two connected sides. So a
component of the complement of the curve, in a component of the surface that it does not fill up
with the curve, holds exactly one of the sides, and adding the curve to it makes it closed.

## Main results

* `Canon.SimpleClosedCurve.exists_band_subset`: bands inside any neighbourhood of the curve;
* `Canon.IsAnnularBand.side_subset_connectedComponentIn`: the side in a component of the
  complement;
* `Canon.SimpleClosedCurve.isClosed_connectedComponentIn_union`: the component with the curve is
  closed.
-/

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {e : ℝ × ℝ → M} {γ : SimpleClosedCurve (𝓡 2) M}

/-- The points of a simple closed curve form a compact set. -/
theorem SimpleClosedCurve.isCompact_range (γ : SimpleClosedCurve (𝓡 2) M) :
    IsCompact γ.range := by
  rw [show γ.range = Set.range γ.toFun from rfl, ← γ.periodic.image_Icc one_pos 0]
  exact isCompact_Icc.image γ.contMDiff_toFun.continuous

namespace IsAnnularBand

/-- The core of a band is the image of the axis. -/
theorem range_core (hcore : ∀ t, e (t, 0) = γ t) : γ.range = e '' (univ ×ˢ {0}) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(t, 0), ⟨trivial, rfl⟩, hcore t⟩
  · rintro ⟨⟨t, s⟩, ⟨-, rfl : s = 0⟩, rfl⟩
    exact ⟨t, (hcore t).symm⟩

/-- Which part of a band a point lies in is read off its second variable. -/
theorem apply_mem_image_prod_iff (he : IsAnnularBand (𝓡 2) e) {S : Set ℝ} {q : ℝ × ℝ} :
    e q ∈ e '' (univ ×ˢ S) ↔ q.2 ∈ S :=
  ⟨fun ⟨r, hr, h⟩ => (he.injective_mod r q h).1 ▸ hr.2, fun h => ⟨q, ⟨trivial, h⟩, rfl⟩⟩

/-- A band over a connected set of heights is connected. -/
theorem isConnected_image_prod (he : IsAnnularBand (𝓡 2) e) {S : Set ℝ} (hS : IsConnected S) :
    IsConnected (e '' (univ ×ˢ S)) :=
  (isConnected_univ.prod hS).image e he.contMDiff.continuous.continuousOn

/-- Each side of a band misses the core. -/
theorem image_prod_subset_compl (he : IsAnnularBand (𝓡 2) e) (hcore : ∀ t, e (t, 0) = γ t)
    {S : Set ℝ} (hS : (0 : ℝ) ∉ S) : e '' (univ ×ˢ S) ⊆ γ.rangeᶜ := by
  rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ h
  rw [range_core hcore, he.apply_mem_image_prod_iff] at h
  exact hS (h ▸ hq)

/-- A band is the union of its two sides and its core. -/
theorem range_subset_sides (hcore : ∀ t, e (t, 0) = γ t) :
    range e ⊆ e '' (univ ×ˢ Ioi 0) ∪ γ.range ∪ e '' (univ ×ˢ Iio 0) := by
  rintro _ ⟨⟨t, s⟩, rfl⟩
  rcases lt_trichotomy s 0 with h | rfl | h
  · exact .inr ⟨(t, s), ⟨trivial, h⟩, rfl⟩
  · exact .inl (.inr ⟨t, (hcore t).symm⟩)
  · exact .inl (.inl ⟨(t, s), ⟨trivial, h⟩, rfl⟩)

/-- The core is in the closure of each side. -/
theorem range_core_subset_closure (he : IsAnnularBand (𝓡 2) e) (hcore : ∀ t, e (t, 0) = γ t)
    {S : Set ℝ} (hS : (0 : ℝ) ∈ closure S) : γ.range ⊆ closure (e '' (univ ×ˢ S)) := by
  rintro _ ⟨t, rfl⟩
  rw [← hcore t]
  refine image_closure_subset_closure_image he.contMDiff.continuous ⟨(t, 0), ?_, rfl⟩
  rw [closure_prod_eq, closure_univ]
  exact ⟨trivial, hS⟩

variable [IsManifold (𝓡 2) ∞ M]

variable [T2Space M] {z : M}

omit [IsManifold (𝓡 2) ∞ M] in
/-- A component of the complement of a curve becomes closed when the curve is added. -/
theorem _root_.Canon.SimpleClosedCurve.isClosed_connectedComponentIn_union
    (γ : SimpleClosedCurve (𝓡 2) M) (z : M) :
    IsClosed (connectedComponentIn γ.rangeᶜ z ∪ γ.range) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  refine isClosed_of_closure_subset fun x hx => ?_
  rw [closure_union, γ.isCompact_range.isClosed.closure_eq] at hx
  refine hx.elim (fun hx => ?_) Or.inr
  by_cases hxγ : x ∈ γ.range
  · exact .inr hxγ
  obtain ⟨y, hyx, hyz⟩ := mem_closure_iff.1 hx _
    γ.isCompact_range.isClosed.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hxγ)
  rw [connectedComponentIn_eq hyz, ← connectedComponentIn_eq hyx]
  exact .inl (mem_connectedComponentIn hxγ)

omit [IsManifold (𝓡 2) ∞ M] in
/-- If the component of a point off the core is not filled up by the component of the point off
the core and the core, the latter holds exactly one side of the band. -/
theorem side_subset_connectedComponentIn (he : IsAnnularBand (𝓡 2) e)
    (hcore : ∀ t, e (t, 0) = γ t) (hz : z ∉ γ.range)
    (h : ¬connectedComponent z ⊆ connectedComponentIn γ.rangeᶜ z ∪ γ.range) :
    (e '' (univ ×ˢ Ioi 0) ⊆ connectedComponentIn γ.rangeᶜ z ∧
      Disjoint (connectedComponentIn γ.rangeᶜ z) (e '' (univ ×ˢ Iio 0))) ∨
    e '' (univ ×ˢ Iio 0) ⊆ connectedComponentIn γ.rangeᶜ z ∧
      Disjoint (connectedComponentIn γ.rangeᶜ z) (e '' (univ ×ˢ Ioi 0)) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  set Q := connectedComponentIn γ.rangeᶜ z with hQdef
  have hQo : IsOpen Q := γ.isCompact_range.isClosed.isOpen_compl.connectedComponentIn
  have hQc : IsClosed (Q ∪ γ.range) := γ.isClosed_connectedComponentIn_union z
  have hside : ∀ S : Set ℝ, IsConnected S → (0 : ℝ) ∉ S →
      e '' (univ ×ˢ S) ⊆ Q ∨ Disjoint Q (e '' (univ ×ˢ S)) := fun S hS h0 => by
    refine or_iff_not_imp_right.2 fun hd => ?_
    obtain ⟨x, hxQ, hx⟩ := not_disjoint_iff.1 hd
    rw [hQdef, connectedComponentIn_eq hxQ]
    exact (he.isConnected_image_prod hS).isPreconnected.subset_connectedComponentIn hx
      (he.image_prod_subset_compl hcore h0)
  have hclopen : ∀ W : Set M, Q ⊆ W → W ⊆ Q ∪ γ.range → IsClopen W → False := fun W hQW hW hc =>
    h ((hc.connectedComponent_subset (hQW (mem_connectedComponentIn hz))).trans hW)
  rcases hside _ isConnected_Ioi (self_notMem_Ioi (a := (0 : ℝ))) with hp | hp <;>
    rcases hside _ isConnected_Iio (self_notMem_Iio (a := (0 : ℝ))) with hn | hn
  · refine (hclopen (Q ∪ γ.range) subset_union_left subset_rfl ⟨hQc, ?_⟩).elim
    have heq : Q ∪ γ.range = Q ∪ range e := by
      refine Subset.antisymm (union_subset_union_right _ ?_)
        (union_subset subset_union_left ((range_subset_sides hcore).trans
          (union_subset (union_subset (hp.trans subset_union_left) subset_union_right)
            (hn.trans subset_union_left))))
      rw [range_core hcore]
      exact image_subset_range _ _
    rw [heq]
    exact hQo.union he.isLocalDiffeomorph.isOpen_range
  · exact .inl ⟨hp, hn⟩
  · exact .inr ⟨hn, hp⟩
  · refine (hclopen Q subset_rfl subset_union_left ⟨?_, hQo⟩).elim
    refine isClosed_of_closure_subset fun x hx => ?_
    rcases hQc.closure_eq ▸ closure_mono subset_union_left hx with h' | h'
    · exact h'
    · rw [range_core hcore] at h'
      obtain ⟨y, hy, hyQ⟩ := mem_closure_iff.1 hx _ he.isLocalDiffeomorph.isOpen_range
        (image_subset_range _ _ h')
      rcases range_subset_sides hcore hy with (h'' | h'') | h''
      · exact (disjoint_left.1 hp hyQ h'').elim
      · exact absurd h'' (connectedComponentIn_subset _ _ hyQ)
      · exact (disjoint_left.1 hn hyQ h'').elim

/-- A component of the complement of a curve in a component of the surface meeting the curve has
the curve in its closure, when the curve has a band. -/
theorem range_subset_closure_connectedComponentIn (he : IsAnnularBand (𝓡 2) e)
    (hcore : ∀ t, e (t, 0) = γ t) (hz : z ∉ γ.range)
    (h : (connectedComponent z ∩ γ.range).Nonempty) :
    γ.range ⊆ closure (connectedComponentIn γ.rangeᶜ z) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  set Q := connectedComponentIn γ.rangeᶜ z with hQdef
  by_cases hfull : connectedComponent z ⊆ Q ∪ γ.range
  · obtain ⟨x, hxz, hxγ⟩ := h
    rw [range_core hcore] at hxγ
    have hopen : IsOpen (connectedComponent z ∩ range e) :=
      isOpen_connectedComponent.inter he.isLocalDiffeomorph.isOpen_range
    obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hxγ
    obtain ⟨t, s⟩ := q
    obtain rfl : s = 0 := hq
    have hev : ∀ᶠ u in 𝓝 (0 : ℝ), e (t, u) ∈ connectedComponent z :=
      ((he.contMDiff.continuous.comp (Continuous.prodMk_right t)).continuousAt
        (x := (0 : ℝ))).eventually_mem (isOpen_connectedComponent.mem_nhds hxz)
    obtain ⟨u, hu, hu0⟩ :=
      (hev.filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    have hmem : e (t, u) ∈ Q := (hfull hu).resolve_right fun hmem => by
      rw [range_core hcore, he.apply_mem_image_prod_iff] at hmem
      exact (ne_of_gt hu0) hmem
    have hsub : e '' (univ ×ˢ Ioi 0) ⊆ Q := by
      rw [hQdef, connectedComponentIn_eq hmem]
      exact (he.isConnected_image_prod isConnected_Ioi).isPreconnected.subset_connectedComponentIn
        ⟨(t, u), ⟨trivial, hu0⟩, rfl⟩ (he.image_prod_subset_compl hcore
          (self_notMem_Ioi (a := (0 : ℝ))))
    exact (range_core_subset_closure he hcore (by simp)).trans (closure_mono hsub)
  · rcases he.side_subset_connectedComponentIn hcore hz hfull with ⟨hs, -⟩ | ⟨hs, -⟩ <;>
      exact (range_core_subset_closure he hcore (by simp)).trans (closure_mono hs)

end IsAnnularBand

variable [IsManifold (𝓡 2) ∞ M] [T2Space M]

/-- A simple closed curve on an oriented surface has a band inside each of its neighbourhoods. -/
theorem SimpleClosedCurve.exists_band_subset (o : ManifoldOrientation (𝓡 2) M)
    (γ : SimpleClosedCurve (𝓡 2) M) {U : Set M} (hU : IsOpen U) (h : γ.range ⊆ U) :
    ∃ e : ℝ × ℝ → M, IsAnnularBand (𝓡 2) e ∧ (∀ t, e (t, 0) = γ t) ∧ Set.range e ⊆ U := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨e, he, hcore, -⟩ := γ.exists_band o (finBasis ℝ (ℝ × ℝ)).orientation
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℝ)))
    (hU.preimage he.contMDiff.continuous) (by
      rintro ⟨t, s⟩ ⟨-, rfl : s = 0⟩
      exact h ⟨t, (hcore t).symm⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  set G : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, ε / 2 * Real.arctan q.2) with hG
  have hGs : ContDiff ℝ ∞ G :=
    contDiff_fst.prodMk (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd))
  have hGd : ∀ q, HasFDerivAt G ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ε / 2 * (1 / (1 + q.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := fun q =>
    hasFDerivAt_fst.prodMk ((((Real.hasDerivAt_arctan q.2).const_mul (ε / 2)).hasFDerivAt.comp q
      hasFDerivAt_snd).congr_fderiv (by ext <;> simp [mul_comm]))
  refine ⟨e ∘ G, he.comp_planeMap hGs (fun q => by ext <;> simp [hG]) (fun a b hab => ?_)
    (fun q => ?_), fun t => by simp [hG, hcore], ?_⟩
  · simp only [hG, Prod.mk.injEq] at hab
    exact Prod.ext hab.1 (Real.arctan_injective (mul_left_cancel₀ (by positivity) hab.2))
  · have hne : ε / 2 * (1 / (1 + q.2 ^ 2)) ≠ 0 := by positivity
    rw [(hGd q).fderiv]
    refine ⟨fun a b hab => ?_, fun b => ⟨(b.1, (ε / 2 * (1 / (1 + q.2 ^ 2)))⁻¹ * b.2), ?_⟩⟩
    · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_snd',
        smul_eq_mul, Prod.mk.injEq] at hab
      exact Prod.ext hab.1 (mul_left_cancel₀ hne hab.2)
    · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
      exact Prod.ext rfl (by field_simp)
  · rintro _ ⟨⟨t, s⟩, rfl⟩
    have hint := he.apply_add_int (Int.fract t) (ε / 2 * Real.arctan s) ⌊t⌋
    rw [Int.fract_add_floor] at hint
    show e (t, ε / 2 * Real.arctan s) ∈ U
    rw [hint]
    refine huv ⟨hu ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hball ?_⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hε)]
    have h1 := Real.arctan_lt_pi_div_two s
    have h2 := Real.neg_pi_div_two_lt_arctan s
    have h3 : |Real.arctan s| < 2 := abs_lt.2
      ⟨by linarith [Real.pi_le_four], by linarith [Real.pi_le_four]⟩
    nlinarith

end Canon
