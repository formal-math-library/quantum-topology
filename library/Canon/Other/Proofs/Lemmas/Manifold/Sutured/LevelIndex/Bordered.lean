import Canon.Other.Proofs.Lemmas.Manifold.Regular.PairArcs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CutLevel

/-!
# Bordered regions of a level

The border of a bordered region is finitely many circles. In a connected level that the region
does not fill, each component of the region reaches the border, so it has finitely many.

## Main results

* `Canon.Sutured.IsBorderedRegion.exists_circle`, `Canon.Sutured.IsBorderedRegion.finite_border`
* `Canon.Sutured.IsBorderedRegion.inter_border_nonempty`,
  `Canon.Sutured.IsBorderedRegion.finite_components`
-/

noncomputable section

open Set Function Topology Filter Complex

namespace Canon.Sutured.IsBorderedRegion

variable {N : Type*} [TopologicalSpace N] [T2Space N] {L X B : Set N}

/-- The border is closed. -/
theorem isClosed_border (h : IsBorderedRegion L X B) : IsClosed B := by
  refine isClosed_of_closure_subset fun x hx => by_contra fun hxB => ?_
  have hxX : x ∈ X := h.isCompact.isClosed.closure_subset_iff.2 h.border_subset hx
  obtain ⟨O, hO, hxO, hsub⟩ := mem_nhdsWithin.1 (h.eventually_mem x ⟨hxX, hxB⟩)
  obtain ⟨y, hyO, hyB⟩ := mem_closure_iff.1 hx O hO hxO
  obtain ⟨g, O', hg, -, hrange, hg0, hiff⟩ := h.chart y hyB
  have hpre : g ⁻¹' O ∈ 𝓝 (0 : ℂ) :=
    hg.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds (hg0.symm ▸ hyO))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have hw : (-(ε / 2) : ℂ) * I ∈ Metric.ball (0 : ℂ) ε := by
    simp [abs_of_pos hε, half_lt_self hε]
  have hX : g ((-(ε / 2) : ℂ) * I) ∈ X :=
    hsub ⟨hball hw, (hrange ▸ mem_range_self _ : g _ ∈ L ∩ O').1⟩
  have := (hiff _).1.1 hX
  simp at this
  linarith

/-- The border is compact. -/
theorem isCompact_border (h : IsBorderedRegion L X B) : IsCompact B :=
  h.isCompact.of_isClosed_subset h.isClosed_border h.border_subset

omit [T2Space N] in
/-- The border has arcs. -/
theorem hasArcs_border (h : IsBorderedRegion L X B) : HasArcs B := fun ⟨x, hx⟩ => by
  obtain ⟨g, O, hg, hO, hrange, hg0, hiff⟩ := h.chart x hx
  refine ⟨fun t : ℝ => ⟨g t, (hiff _).2.2 (ofReal_im t)⟩, ⟨?_, ?_⟩, 0,
    Subtype.ext (by simpa using hg0)⟩
  · exact (hg.comp isometry_ofReal.isEmbedding).codRestrict B _
  · convert hO.preimage continuous_subtype_val using 1
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨t, ht⟩
      have hmem : y ∈ range g := ⟨(t : ℂ), congrArg Subtype.val ht⟩
      exact (hrange ▸ hmem : y ∈ L ∩ O).2
    · intro hyO
      obtain ⟨w, rfl⟩ : y ∈ range g := hrange ▸ ⟨h.subset (h.border_subset hy), hyO⟩
      have hw := (hiff w).2.1 hy
      exact ⟨w.re, Subtype.ext (congrArg g (Complex.ext (ofReal_re _) (by simpa using hw.symm)))⟩

/-- The border has finitely many components. -/
theorem finite_border (h : IsBorderedRegion L X B) : (connectedComponentIn B '' B).Finite :=
  finite_image_connectedComponentIn h.isCompact_border h.hasArcs_border

/-- A component of the border is an embedded circle. -/
theorem exists_circle (h : IsBorderedRegion L X B) {x : N} (hx : x ∈ B) :
    ∃ γ : C(Circle, N), Injective γ ∧ range γ = connectedComponentIn B x :=
  exists_circle_range_eq h.isCompact_border h.hasArcs_border hx

/-- In a connected level that the region does not fill each component reaches the border. -/
theorem inter_border_nonempty (h : IsBorderedRegion L X B) (hL : IsPreconnected L)
    (hne : X ≠ L) {x : N} (hx : x ∈ X) : (connectedComponentIn X x ∩ B).Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  have := isCompact_iff_compactSpace.1 h.isCompact
  set x' : X := ⟨x, hx⟩
  have hB : IsClosed (Subtype.val ⁻¹' B : Set X) :=
    h.isClosed_border.preimage continuous_subtype_val
  have hdis : (Subtype.val ⁻¹' B : Set X) ∩
      ⋂ s : {s : Set X // IsClopen s ∧ x' ∈ s}, (s : Set X) = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen, eq_empty_iff_forall_notMem]
    rintro y ⟨hyB, hy⟩
    refine eq_empty_iff_forall_notMem.1 hcon y.1 ⟨?_, hyB⟩
    rw [connectedComponentIn_eq_image hx]
    exact ⟨y, hy, rfl⟩
  obtain ⟨t, ht⟩ := hB.isCompact.elim_finite_subfamily_closed _ (fun s => s.2.1.isClosed) hdis
  set U : Set X := ⋂ s ∈ t, (s : Set X)
  have hU : IsClopen U := isClopen_biInter_finset fun s _ => s.2.1
  have hxU : x' ∈ U := mem_iInter₂.2 fun s _ => s.2.2
  -- it is open and closed in the level
  set V : Set L := Subtype.val ⁻¹' (Subtype.val '' U)
  have hVc : IsClosed V := (hU.isClosed.isCompact.image continuous_subtype_val).isClosed.preimage
    continuous_subtype_val
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨y, hy⟩ ⟨u, hu, rfl⟩
    have huB : u.1 ∉ B := fun hb => eq_empty_iff_forall_notMem.1 ht u ⟨hb, hu⟩
    obtain ⟨O, hO, hyO, hsub⟩ := mem_nhdsWithin.1 (h.eventually_mem u.1 ⟨u.2, huB⟩)
    obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 hU.isOpen
    have hyW : u.1 ∈ W := (hWU ▸ hu : u ∈ Subtype.val ⁻¹' W)
    refine mem_of_superset ((hO.inter hW).preimage continuous_subtype_val |>.mem_nhds
      ⟨hyO, hyW⟩) ?_
    rintro ⟨v, hv⟩ ⟨hvO, hvW⟩
    exact ⟨⟨v, hsub ⟨hvO, hv⟩⟩, hWU ▸ hvW, rfl⟩
  have := Subtype.preconnectedSpace hL
  refine hne (h.subset.antisymm fun y hy => ?_)
  have hV : (⟨y, hy⟩ : L) ∈ V := IsClopen.eq_univ ⟨hVc, hVo⟩
    ⟨⟨x, h.subset hx⟩, x', hxU, rfl⟩ ▸ mem_univ _
  obtain ⟨u, -, rfl⟩ := hV
  exact u.2

/-- In a connected level that the region does not fill it has finitely many components. -/
theorem finite_components (h : IsBorderedRegion L X B) (hL : IsPreconnected L) (hne : X ≠ L) :
    (connectedComponentIn X '' X).Finite := by
  refine Finite.subset (h.finite_border.biUnion (t := fun C => connectedComponentIn X '' C)
    fun C hC => ?_) ?_
  · obtain ⟨b, hb, rfl⟩ := hC
    refine Subsingleton.finite ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hsub : connectedComponentIn B b ⊆ X :=
      (connectedComponentIn_subset _ _).trans h.border_subset
    exact connectedComponentIn_eq ((isPreconnected_connectedComponentIn.subset_connectedComponentIn
      hu hsub) hv)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨b, hbC, hbB⟩ := h.inter_border_nonempty hL hne hx
    exact mem_biUnion ⟨b, hbB, rfl⟩
      ⟨b, mem_connectedComponentIn hbB, (connectedComponentIn_eq hbC).symm⟩

end Canon.Sutured.IsBorderedRegion

end
