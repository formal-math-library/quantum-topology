import Canon.Lemmas.StatementNotions.BallDecomposition.Interior

/-!
# Points that are not identified with others

The boundary of a glued manifold consists of boundary points.  A point that is not identified with
another one is a boundary point after gluing exactly if it was one before.

## Main results

* `PLBlob.GluingSequence.mem_range_incl_iff`: boundary points of a glued manifold.
-/

open Set Topology

noncomputable section

namespace PLBlob

variable {k : ℕ}

/-- A point that is not glued to another one is a boundary point after gluing exactly if it was one
before. -/
theorem Gluing.mem_range_incl_iff {X W : Manifold (k + 1)} (g : Gluing X W) {x : X}
    (hx : ∀ y, g.proj x = g.proj y → x = y) : g.proj x ∈ range W.incl ↔ x ∈ range X.incl := by
  have hC : IsClosed (range (X.incl ∘ g.fst) ∪ range (X.incl ∘ g.snd)) :=
    (isCompact_range (X.isPL_incl.comp g.isPL_fst).continuous).isClosed.union
      (isCompact_range (X.isPL_incl.comp g.isPL_snd).continuous).isClosed
  have hne (p : g.seam) : X.incl (g.fst p) ≠ X.incl (g.snd p) := fun h =>
    disjoint_left.1 g.disjoint_range ⟨p, rfl⟩ ⟨p, (X.incl_injective h).symm⟩
  have hxC : x ∉ range (X.incl ∘ g.fst) ∪ range (X.incl ∘ g.snd) := by
    rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact hne p (hx _ ((g.proj_eq_iff _ _).2 (.inr ⟨p, .inl ⟨rfl, rfl⟩⟩)))
    · exact hne p (hx _ ((g.proj_eq_iff _ _).2 (.inr ⟨p, .inr ⟨rfl, rfl⟩⟩))).symm
  obtain ⟨A, hA, hAc, hAx⟩ := exists_mem_nhds_isClosed_subset (hC.isOpen_compl.mem_nhds hxC)
  have hinj (a) (ha : a ∈ A) (y) (h : g.proj a = g.proj y) : a = y := by
    obtain h | ⟨p, ⟨h, -⟩ | ⟨h, -⟩⟩ := (g.proj_eq_iff a y).1 h
    exacts [h, (hAx ha (.inl ⟨p, h.symm⟩)).elim, (hAx ha (.inr ⟨p, h.symm⟩)).elim]
  have : CompactSpace A := isCompact_iff_compactSpace.1 hAc.isCompact
  have hcont := g.isPL_proj.continuous
  have he := (Continuous.isClosedEmbedding (f := fun a : A => g.proj a)
    (hcont.comp continuous_subtype_val) fun a b h => Subtype.ext (hinj a a.2 b h)).isEmbedding
  have hB : range (g.proj ∘ Subtype.val : A → W) ∈ 𝓝 (g.proj x) := by
    have hc' : IsClosed (g.proj '' (interior A)ᶜ) :=
      (isOpen_interior.isClosed_compl.isCompact.image hcont).isClosed
    refine Filter.mem_of_superset (hc'.isOpen_compl.mem_nhds ?_) fun w hw => ?_
    · rintro ⟨y, hy, h⟩
      exact hy (hinj x (mem_of_mem_nhds hA) y h.symm ▸ mem_interior_iff_mem_nhds.2 hA)
    · obtain ⟨y, rfl⟩ := g.proj_surjective w
      exact ⟨⟨y, interior_subset (not_not.1 fun h => hw ⟨y, h, rfl⟩)⟩, rfl⟩
  rw [Manifold.mem_range_incl_iff, Manifold.mem_range_incl_iff]
  exact (TopManifold.mem_boundary_iff_of_nhds_homeomorph he.toHomeomorph
    ⟨x, mem_of_mem_nhds hA⟩ hA hB).symm

/-- A point that is not identified with another one in a gluing decomposition is a boundary point at
the end exactly if it is one at the beginning. -/
theorem GluingSequence.mem_range_incl_iff : ∀ {k : ℕ} {X W : Manifold (k + 1)}
    (h : GluingSequence X W) {x : X}, (∀ y, h.proj x = h.proj y → x = y) →
      (h.proj x ∈ range W.incl ↔ x ∈ range X.incl)
  | _, X, W, .homeo e, x, _ => by
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨b, rfl⟩ := EquivLike.surjective (Manifold.Homeo.boundary e) b
      exact ⟨b, EquivLike.injective e hb⟩
    · rintro ⟨b, rfl⟩
      exact ⟨Manifold.Homeo.boundary e b, rfl⟩
  | _, _, _, .glue g h, x, hx => by
    have hg (y) (hy : g.proj x = g.proj y) : x = y := hx y (congrArg h.proj hy)
    refine (h.mem_range_incl_iff fun z hz => ?_).trans (g.mem_range_incl_iff hg)
    obtain ⟨y, rfl⟩ := g.proj_surjective z
    exact congrArg g.proj (hx y hz)

end PLBlob

end
