import Canon.StatementNotions.PLManifold

/-!
# Interior points in gluing decompositions

Gluing a manifold to itself along its boundary keeps the interior points: they are not identified
with other points, and they stay interior.

## Main results

* `PLBlob.GluingSequence.eq_of_proj_eq`: a point of the interior is the only one over its image.
-/

open Set Topology

noncomputable section

namespace PLBlob

variable {k : ℕ}

/-- A gluing identifies no interior point with another point. -/
theorem Gluing.eq_of_proj_eq {X W : Manifold (k + 1)} (g : Gluing X W) {x y : X}
    (hx : x ∉ range X.incl) (h : g.proj x = g.proj y) : x = y := by
  obtain h | ⟨p, ⟨h, -⟩ | ⟨h, -⟩⟩ := (g.proj_eq_iff x y).1 h
  · exact h
  · exact (hx ⟨_, h.symm⟩).elim
  · exact (hx ⟨_, h.symm⟩).elim

/-- A gluing maps interior points to interior points. -/
theorem Gluing.proj_notMem_range_incl {X W : Manifold (k + 1)} (g : Gluing X W) {x : X}
    (hx : x ∉ range X.incl) : g.proj x ∉ range W.incl := by
  have hc : IsClosed (range X.incl) := (isCompact_range X.isPL_incl.continuous).isClosed
  obtain ⟨A, hA, hAc, hAx⟩ := exists_mem_nhds_isClosed_subset (hc.isOpen_compl.mem_nhds hx)
  have hinj : ∀ a ∈ A, ∀ y, g.proj a = g.proj y → a = y := fun a ha y => g.eq_of_proj_eq (hAx ha)
  have : CompactSpace A := isCompact_iff_compactSpace.1 hAc.isCompact
  have hcont := g.isPL_proj.continuous
  have hinj' : Function.Injective fun a : A => g.proj a := fun a b h =>
    Subtype.ext (hinj a a.2 b h)
  have he := (Continuous.isClosedEmbedding (hcont.comp continuous_subtype_val) hinj').isEmbedding
  have hB : range (g.proj ∘ Subtype.val : A → W) ∈ 𝓝 (g.proj x) := by
    have hc' : IsClosed (g.proj '' (interior A)ᶜ) :=
      (isOpen_interior.isClosed_compl.isCompact.image hcont).isClosed
    refine Filter.mem_of_superset (hc'.isOpen_compl.mem_nhds ?_) fun w hw => ?_
    · rintro ⟨y, hy, h⟩
      exact hy (hinj x (mem_of_mem_nhds hA) y h.symm ▸ mem_interior_iff_mem_nhds.2 hA)
    · obtain ⟨y, rfl⟩ := g.proj_surjective w
      exact ⟨⟨y, interior_subset (not_not.1 fun h => hw ⟨y, h, rfl⟩)⟩, rfl⟩
  rw [Manifold.mem_range_incl_iff] at hx ⊢
  exact fun h => hx ((TopManifold.mem_boundary_iff_of_nhds_homeomorph he.toHomeomorph
    ⟨x, mem_of_mem_nhds hA⟩ hA hB).2 h)

/-- In a gluing decomposition no interior point is identified with another point. -/
theorem GluingSequence.eq_of_proj_eq : ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W)
    {x y : X}, x ∉ X.rim → h.proj x = h.proj y → x = y
  | _, _, _, .homeo e, _, _, _, h => EquivLike.injective e h
  | _, _, _, .glue g s, _, _, hx, h =>
    g.eq_of_proj_eq hx (s.eq_of_proj_eq (g.proj_notMem_range_incl hx) h)

/-- A ball has interior points. -/
theorem Manifold.IsBall.exists_notMem_range_incl {X : Manifold (k + 1)} (hX : X.IsBall) :
    ∃ x : X, x ∉ range X.incl := by
  obtain ⟨e⟩ := hX
  let z : cube (k + 1) := ⟨fun _ => 1 / 2, fun _ => by norm_num, fun _ => by norm_num⟩
  refine ⟨e.symm z, fun ⟨x, hx⟩ => ?_⟩
  have h : ((e.symm z : X) : Fin X.ambientDim → ℝ) ∈ boundarySet (k + 1) X.carrier := hx ▸ x.2
  obtain ⟨i, h | h⟩ := (mem_boundarySet_Icc_iff (fun _ => zero_lt_one) z.2).1
    ((mem_boundarySet_iff_of_germ subset_rfl subset_rfl e.symm.toHomeomorph z self_mem_nhdsWithin
      self_mem_nhdsWithin).2 h)
  all_goals norm_num [z] at h

/-- A ball is not empty. -/
theorem Manifold.IsBall.nonempty {X : Manifold k} (hX : X.IsBall) : Nonempty X :=
  hX.elim fun e => ⟨e.symm ⟨0, ⟨le_rfl, zero_le_one⟩⟩⟩

end PLBlob

end
