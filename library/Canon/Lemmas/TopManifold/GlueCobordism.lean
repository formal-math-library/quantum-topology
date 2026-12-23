/-
Gluing a cobordism onto the boundary of a compact manifold.
-/
import Canon.Lemmas.Topology.GluedSpaceCollar
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.OpenEmbedding

/-!
# Gluing a cobordism onto the boundary of a manifold

Let `i` embed `M₀` onto the boundary of a compact manifold `W` and let `V` be a compact manifold
of the same dimension whose boundary is the disjoint union of embedded copies `j₀`, `j₁` of `M₀`
and `M₁`.  The space `GluedSpace i j₀` is a compact manifold with boundary the copy of `M₁`.

Route: one-sided collars give a two-sided collar of the seam, which supplies the charts there;
elsewhere the two interiors are open pieces.

## Main results

* `TopManifold.exists_collar_of_isEmbedding`: a collar of an embedded part of the boundary.
* `TopManifold.exists_seamCollars`: the collars of `M₀` in `W` and in `V`.
* `TopManifold.isTopologicalManifold_gluedSpace`, `TopManifold.boundary_gluedSpace`,
  `TopManifold.connectedSpace_gluedSpace`: the glued manifold and its boundary.
-/

open Set Function Topology
open scoped unitInterval NNReal

namespace TopManifold

variable {n : ℕ} {M₀ M₁ W V : Type*} [TopologicalSpace M₀]
  [TopologicalSpace W] [TopologicalSpace V] {i : M₀ → W} {j₀ : M₀ → V} {j₁ : M₁ → V}

/-- An embedded copy of a manifold of dimension `n` in the boundary of a compact manifold of
dimension `n + 1` has an open collar, which meets the boundary only in its bottom. -/
theorem exists_collar_of_isEmbedding [CompactSpace V] (hV : IsTopologicalManifold (n + 1) V)
    (hM : ∀ y : M₀, ∃ φ : OpenPartialHomeomorph M₀ (EuclideanSpace ℝ (Fin n)), y ∈ φ.source)
    (hj : IsEmbedding j₀) (hsub : range j₀ ⊆ boundary (n + 1) V) :
    ∃ c : C(ℝ≥0 × M₀, V), IsOpenEmbedding c ∧ (∀ y, c (0, y) = j₀ y) ∧
      ∀ p, c p ∈ boundary (n + 1) V → p.1 = 0 := by
  obtain ⟨k, hk, hk0, hkb, hop⟩ := exists_boundaryCollar hV
  let j : M₀ → boundary (n + 1) V := fun y => ⟨j₀ y, hsub (mem_range_self y)⟩
  have hje : IsEmbedding j := hj.codRestrict _ _
  have hjo : IsOpenMap j := Brouwer.isOpenMap_of_continuous_of_injective rfl (ι := id)
    continuous_id injective_id hM exists_chart_boundary hje.continuous hje.injective
  let f : ℝ≥0 → ℝ := fun r => (r : ℝ) / (1 + r)
  have hfI : ∀ r, f r ∈ Ico (0 : ℝ) 1 := fun r =>
    ⟨div_nonneg r.coe_nonneg (by positivity), (div_lt_one (by positivity)).2 (lt_one_add _)⟩
  have hfm : StrictMono f := fun r r' h => by
    have h' : (r : ℝ) < r' := h
    simp only [f]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hfr : range f = Ico 0 1 := by
    refine Subset.antisymm (range_subset_iff.2 hfI) fun s hs => ?_
    have h1 : 0 < 1 - s := by linarith [hs.2]
    refine ⟨⟨s / (1 - s), div_nonneg hs.1 h1.le⟩, ?_⟩
    show s / (1 - s) / (1 + s / (1 - s)) = s
    field_simp
    ring
  have hfe : IsEmbedding f := hfm.isEmbedding_of_ordConnected (hfr ▸ ordConnected_Ico)
  let g : ℝ≥0 → I := fun r => ⟨f r, (hfI r).1, (hfI r).2.le⟩
  have hge : IsEmbedding g :=
    hfe.codRestrict (Icc (0 : ℝ) 1) fun r => ⟨(hfI r).1, (hfI r).2.le⟩
  have he : IsEmbedding fun p : ℝ≥0 × M₀ => k (j p.2, g p.1) :=
    hk.isEmbedding.comp ((hje.prodMap hge).comp (Homeomorph.prodComm ℝ≥0 M₀).isEmbedding)
  refine ⟨⟨_, he.continuous⟩, ⟨he, ?_⟩, fun y => ?_, fun p hp => ?_⟩
  · set O : Set (boundary (n + 1) V × I) := range j ×ˢ univ ∩ {q | (q.2 : ℝ) < 1} with hO
    have hOo : IsOpen O := (hjo.isOpen_range.prod isOpen_univ).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    have hrg : range (fun p : ℝ≥0 × M₀ => k (j p.2, g p.1)) = k '' O := by
      ext v
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨_, ⟨⟨mem_range_self p.2, trivial⟩, (hfI p.1).2⟩, rfl⟩
      · rintro ⟨⟨z, t⟩, ⟨⟨⟨y, hy⟩, -⟩, ht⟩, rfl⟩
        obtain ⟨r, hr⟩ : (t : ℝ) ∈ range f := hfr ▸ ⟨t.2.1, ht⟩
        exact ⟨(r, y), congrArg k (Prod.ext hy (Subtype.ext hr))⟩
    obtain ⟨U, hU, hUO⟩ := hk.isInducing.isOpen_iff.1 hOo
    have : k '' O = U ∩ k '' {q | (q.2 : ℝ) < 1} := by
      ext v
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨hUO.symm.subset hq, q, hq.2, rfl⟩
      · rintro ⟨hv, q, -, rfl⟩
        exact ⟨q, hUO.subset hv, rfl⟩
    show IsOpen (range fun p : ℝ≥0 × M₀ => k (j p.2, g p.1))
    rw [hrg, this]
    exact hU.inter hop
  · show k (j y, g 0) = j₀ y
    have : g 0 = 0 := Subtype.ext (by simp [g, f])
    rw [this, hk0]
  · have h0 : f p.1 = f 0 := by
      rw [show f 0 = 0 by simp [f]]
      exact congrArg Subtype.val (hkb _ _ hp)
    exact hfm.injective h0

/-- A space embedded onto the boundary of a manifold of dimension `n + 1` is a manifold of
dimension `n` without boundary. -/
theorem exists_chart_of_range_eq_boundary (hi : IsEmbedding i)
    (hib : range i = boundary (n + 1) W) (y : M₀) :
    ∃ φ : OpenPartialHomeomorph M₀ (EuclideanSpace ℝ (Fin n)), y ∈ φ.source := by
  let e := hi.toHomeomorph.trans (Homeomorph.setCongr hib)
  obtain ⟨Φ, hΦ⟩ := exists_chart_boundary (e y)
  exact ⟨e.transOpenPartialHomeomorph Φ, hΦ⟩

/-- A space embedded onto the boundary of a compact manifold is compact. -/
theorem compactSpace_of_range_eq_boundary [CompactSpace W]
    (hW : IsTopologicalManifold (n + 1) W) (hi : IsEmbedding i)
    (hib : range i = boundary (n + 1) W) : CompactSpace M₀ := by
  refine ⟨hi.isCompact_iff.2 ?_⟩
  rw [image_univ, hib]
  exact (isClosed_boundary_of_forall_exists_chart hW.exists_halfSpace_chart).isCompact

/-- The seam has collars in both pieces, and its collar in `V` misses the other end. -/
theorem exists_seamCollars [CompactSpace W] [CompactSpace V]
    (hW : IsTopologicalManifold (n + 1) W) (hi : IsEmbedding i)
    (hib : range i = boundary (n + 1) W) (hV : IsTopologicalManifold (n + 1) V)
    (h₀ : IsEmbedding j₀) (hdisj : Disjoint (range j₀) (range j₁))
    (hb : range j₀ ∪ range j₁ = boundary (n + 1) V) :
    ∃ (c₁ : C(ℝ≥0 × M₀, W)) (c₂ : C(ℝ≥0 × M₀, V)), IsOpenEmbedding c₁ ∧ IsOpenEmbedding c₂ ∧
      (∀ y, c₁ (0, y) = i y) ∧ (∀ y, c₂ (0, y) = j₀ y) ∧ Disjoint (range c₂) (range j₁) := by
  have hM := exists_chart_of_range_eq_boundary hi hib
  obtain ⟨c₁, hc₁, h₁, -⟩ := exists_collar_of_isEmbedding hW hM hi hib.subset
  obtain ⟨c₂, hc₂, h₂, hbd⟩ :=
    exists_collar_of_isEmbedding hV hM h₀ (subset_union_left.trans hb.subset)
  refine ⟨c₁, c₂, hc₁, hc₂, h₁, h₂, ?_⟩
  rw [disjoint_left]
  rintro _ ⟨⟨r, y⟩, rfl⟩ hv
  obtain rfl : r = 0 := hbd _ (hb.subset (Or.inr hv))
  rw [h₂] at hv
  exact disjoint_left.1 hdisj (mem_range_self y) hv

/-- Gluing a cobordism onto the boundary of a compact manifold gives a manifold whose boundary is
the other end of the cobordism. -/
private theorem isTopologicalManifold_and_boundary [CompactSpace W] [CompactSpace V]
    (hW : IsTopologicalManifold (n + 1) W) (hi : IsEmbedding i)
    (hib : range i = boundary (n + 1) W) (hV : IsTopologicalManifold (n + 1) V)
    (h₀ : IsEmbedding j₀) (hdisj : Disjoint (range j₀) (range j₁))
    (hb : range j₀ ∪ range j₁ = boundary (n + 1) V) :
    IsTopologicalManifold (n + 1) (GluedSpace i j₀) ∧
      boundary (n + 1) (GluedSpace i j₀) = range (GluedSpace.inr i j₀ ∘ j₁) := by
  have := compactSpace_of_range_eq_boundary hW hi hib
  have := hW.t2Space
  have := hV.t2Space
  have := hW.secondCountableTopology
  have : SecondCountableTopology M₀ := hi.secondCountableTopology
  have : T2Space M₀ := hi.t2Space
  have hic : IsClosedEmbedding i := hi.continuous.isClosedEmbedding hi.injective
  have hjc : IsClosedEmbedding j₀ := h₀.continuous.isClosedEmbedding h₀.injective
  have : T2Space (GluedSpace i j₀) := GluedSpace.t2Space hic hjc
  obtain ⟨c₁, c₂, hc₁, hc₂, h₁, h₂, hd⟩ := exists_seamCollars hW hi hib hV h₀ hdisj hb
  have hA := hW.of_isOpen hic.isClosed_range.isOpen_compl
  have hB := hV.of_isOpen hjc.isClosed_range.isOpen_compl
  have eA := GluedSpace.isOpenEmbedding_inl_compl hic hjc
  have eB := GluedSpace.isOpenEmbedding_inr_compl hic hjc
  have eC := (GluedSpace.isOpenEmbedding_bicollar hic.injective hjc.injective hc₁ hc₂ h₁
    h₂).comp (Homeomorph.prodComm M₀ ℝ).isOpenEmbedding
  have hchartC : ∀ q : M₀ × ℝ, ∃ φ : OpenPartialHomeomorph (M₀ × ℝ)
      (EuclideanSpace ℝ (Fin (n + 1))), q ∈ φ.source := fun q =>
    exists_chart_prod (exists_chart_of_range_eq_boundary hi hib q.1)
      ⟨(((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
        (Homeomorph.funUnique (Fin 1) ℝ)).symm).toOpenPartialHomeomorph, mem_univ _⟩
  have hC : IsTopologicalManifold (n + 1) (M₀ × ℝ) :=
    isTopologicalManifold_of_forall_exists_euclidean_chart hchartC
  refine ⟨isTopologicalManifold_of_compactSpace fun x => ?_, ?_⟩
  · rcases GluedSpace.exists_eq_inl_compl_or_bicollar_or_inr_compl (c₂ := c₂) h₁ x with
      ⟨u, rfl⟩ | ⟨⟨s, y⟩, rfl⟩ | ⟨v, rfl⟩
    · exact hA.exists_halfSpace_chart_apply eA u
    · exact hC.exists_halfSpace_chart_apply eC (y, s)
    · exact hB.exists_halfSpace_chart_apply eB v
  · ext x
    rcases GluedSpace.exists_eq_inl_compl_or_bicollar_or_inr_compl (c₂ := c₂) h₁ x with
      ⟨u, rfl⟩ | ⟨⟨s, y⟩, rfl⟩ | ⟨v, rfl⟩
    · refine iff_of_false (fun h => ?_) ?_
      · have h' := (mem_boundary_iff_of_isOpenEmbedding eA u).1 h
        rw [boundary_subtype_of_isOpen hic.isClosed_range.isOpen_compl, mem_preimage, ← hib] at h'
        exact u.2 h'
      · rintro ⟨z, hz⟩
        obtain ⟨y, hy, -⟩ := (GluedSpace.inl_eq_inr_iff hic.injective hjc.injective).1 hz.symm
        exact u.2 ⟨y, hy.symm⟩
    · refine iff_of_false (fun h => ?_) ?_
      · obtain ⟨φ, hφ⟩ := hchartC (y, s)
        exact notMem_boundary_of_mem_source φ hφ
          ((mem_boundary_iff_of_isOpenEmbedding eC (y, s)).1 h)
      · rintro ⟨z, hz⟩
        obtain ⟨-, hzc⟩ := (GluedSpace.inr_eq_bicollar_iff hic.injective hjc.injective
          hc₁.injective h₁ h₂).1 hz
        exact disjoint_left.1 hd (mem_range_self _) ⟨z, hzc⟩
    · refine (mem_boundary_iff_of_isOpenEmbedding eB v).trans ?_
      rw [boundary_subtype_of_isOpen hjc.isClosed_range.isOpen_compl, mem_preimage, ← hb]
      constructor
      · rintro (h | ⟨z, hz⟩)
        · exact absurd h v.2
        · exact ⟨z, congrArg (GluedSpace.inr i j₀) hz⟩
      · rintro ⟨z, hz⟩
        exact Or.inr ⟨z, GluedSpace.inr_injective hic.injective hjc.injective hz⟩

/-- Gluing a cobordism onto the boundary of a compact manifold gives a manifold. -/
theorem isTopologicalManifold_gluedSpace [CompactSpace W] [CompactSpace V]
    (hW : IsTopologicalManifold (n + 1) W) (hi : IsEmbedding i)
    (hib : range i = boundary (n + 1) W) (hV : IsTopologicalManifold (n + 1) V)
    (h₀ : IsEmbedding j₀) (hdisj : Disjoint (range j₀) (range j₁))
    (hb : range j₀ ∪ range j₁ = boundary (n + 1) V) :
    IsTopologicalManifold (n + 1) (GluedSpace i j₀) :=
  (isTopologicalManifold_and_boundary hW hi hib hV h₀ hdisj hb).1

/-- The boundary of the glued manifold is the other end of the cobordism. -/
theorem boundary_gluedSpace [CompactSpace W] [CompactSpace V]
    (hW : IsTopologicalManifold (n + 1) W) (hi : IsEmbedding i)
    (hib : range i = boundary (n + 1) W) (hV : IsTopologicalManifold (n + 1) V)
    (h₀ : IsEmbedding j₀) (hdisj : Disjoint (range j₀) (range j₁))
    (hb : range j₀ ∪ range j₁ = boundary (n + 1) V) :
    boundary (n + 1) (GluedSpace i j₀) = range (GluedSpace.inr i j₀ ∘ j₁) :=
  (isTopologicalManifold_and_boundary hW hi hib hV h₀ hdisj hb).2

/-- The other end of the cobordism is embedded in the glued manifold. -/
theorem isEmbedding_inr_comp [TopologicalSpace M₁] [CompactSpace W] [CompactSpace V]
    (hW : IsTopologicalManifold (n + 1) W) (hi : IsEmbedding i)
    (hib : range i = boundary (n + 1) W) (hV : IsTopologicalManifold (n + 1) V)
    (h₀ : IsEmbedding j₀) (h₁ : IsEmbedding j₁) : IsEmbedding (GluedSpace.inr i j₀ ∘ j₁) := by
  have := compactSpace_of_range_eq_boundary hW hi hib
  have := hW.t2Space
  have := hV.t2Space
  exact (GluedSpace.isClosedEmbedding_inr (hi.continuous.isClosedEmbedding hi.injective)
    (h₀.continuous.isClosedEmbedding h₀.injective)).isEmbedding.comp h₁

omit [TopologicalSpace M₀] in
/-- Gluing two connected pieces along a nonempty seam gives a connected space. -/
theorem connectedSpace_gluedSpace [ConnectedSpace W] [ConnectedSpace V] [Nonempty M₀] :
    ConnectedSpace (GluedSpace i j₀) := by
  obtain ⟨y⟩ := ‹Nonempty M₀›
  have : Nonempty (GluedSpace i j₀) := ⟨GluedSpace.inl i j₀ (i y)⟩
  have hl := isConnected_range (GluedSpace.continuous_inl (a := i) (b := j₀))
  have hr := isConnected_range (GluedSpace.continuous_inr (a := i) (b := j₀))
  refine connectedSpace_iff_univ.2 ?_
  have huniv : range (GluedSpace.inl i j₀) ∪ range (GluedSpace.inr i j₀) = univ :=
    eq_univ_of_forall fun x => (GluedSpace.exists_inl_or_inr x).imp (fun ⟨p, hp⟩ => ⟨p, hp.symm⟩)
      fun ⟨q, hq⟩ => ⟨q, hq.symm⟩
  rw [← huniv]
  exact hl.union ⟨_, mem_range_self (i y), j₀ y, (GluedSpace.inl_seam y).symm⟩ hr

end TopManifold
