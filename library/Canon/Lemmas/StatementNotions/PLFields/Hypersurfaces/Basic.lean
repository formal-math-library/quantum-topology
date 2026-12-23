import Canon.Lemmas.StatementNotions.PLFields.GluedSubsets

/-!
# Proper hypersurfaces

A proper hypersurface in a compact piecewise-linear manifold is a submanifold of codimension one
that meets the boundary in its own boundary: finitely many points in the interior of a curve, curves
in a surface.

## Main definitions

* `PLBlob.IsHypersurface X K`: the set `K` is a proper hypersurface in the manifold `X`.

## Main results

* `PLBlob.isHypersurface_iff_finite`: in a curve these are the finite sets of interior points.
* `PLBlob.IsHypersurface.boundary`: a proper hypersurface meets the boundary in one.
-/

open Set Function Filter Topology PLTopology

noncomputable section

namespace PLBlob

variable {k : ℕ}

/-- Near its point `x`, the set `K` is a submanifold of codimension one, and `x` is a boundary point
of `K` if it is one of `X`, and only then. -/
def IsHypersurfaceAt (X : Manifold k) (K : Set X) (x : X) : Prop :=
  ∃ j, j + 1 = k ∧ IsLocallyCube j (Subtype.val '' K) x.1 ∧
    (x.1 ∈ rimSet j (Subtype.val '' K) ↔ x ∈ X.rim)

/-- The closed set `K` is a **proper hypersurface** in the manifold `X`: a piecewise-linear manifold
of one dimension less, whose boundary is its part in the boundary of `X`. -/
def IsHypersurface (X : Manifold k) (K : Set X) : Prop :=
  IsClosed K ∧ ∀ x ∈ K, IsHypersurfaceAt X K x

theorem isHypersurfaceAt_iff {X : Manifold (k + 1)} {K : Set X} {x : X} : IsHypersurfaceAt X K x ↔
    IsLocallyCube k (Subtype.val '' K) x.1 ∧ (x.1 ∈ rimSet k (Subtype.val '' K) ↔ x ∈ X.rim) :=
  ⟨fun ⟨_, hj, h⟩ => Nat.succ_injective hj ▸ h, fun h => ⟨k, rfl, h⟩⟩

/-- Embeddings preserve hypersurfaces where their image is a neighbourhood. -/
theorem isHypersurfaceAt_preimage_iff {X Z : Manifold k} {i : X → Z} (hi : IsPL i)
    (hinj : Injective i) {K : Set Z} {x : X} (hx : i x ∈ K) (h : range i ∈ 𝓝 (i x)) :
    IsHypersurfaceAt X (i ⁻¹' K) x ↔ IsHypersurfaceAt Z K (i x) := by
  have hg := sameGerm_preimage hi hinj hx h
  refine exists_congr fun j => and_congr_right fun _ => and_congr
    ⟨isLocallyCube_of_sameGerm hg.symm, isLocallyCube_of_sameGerm hg⟩ ?_
  rw [mem_rimSet_iff_rimSet_of_sameGerm hg, Manifold.mem_rim_iff hi.continuous hinj h]

theorem isHypersurface_empty (X : Manifold k) : IsHypersurface X ∅ :=
  ⟨isClosed_empty, fun _ h => h.elim⟩

namespace IsHypersurface

/-- A proper hypersurface as a manifold. -/
def toManifold {X : Manifold (k + 1)} {K : Set X} (h : IsHypersurface X K) : Manifold k where
  ambientDim := X.ambientDim
  carrier := Subtype.val '' K
  isCompact := h.1.isCompact.image continuous_subtype_val
  isLocallyCube := by
    rintro _ ⟨x, hx, rfl⟩
    exact (isHypersurfaceAt_iff.1 (h.2 x hx)).1

theorem preimage {X Z : Manifold k} {K : Set Z} (h : IsHypersurface Z K) {i : X → Z} (hi : IsPL i)
    (hinj : Injective i) (ho : IsOpen (range i)) : IsHypersurface X (i ⁻¹' K) :=
  ⟨h.1.preimage hi.continuous, fun x hx => (isHypersurfaceAt_preimage_iff hi hinj hx
    (ho.mem_nhds (mem_range_self x))).2 (h.2 _ hx)⟩

/-- Hypersurfaces in two manifolds form one in their disjoint union. -/
theorem of_isSum {X Y Z : Manifold k} {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j) {K : Set Z}
    (hX : IsHypersurface X (i ⁻¹' K)) (hY : IsHypersurface Y (j ⁻¹' K)) : IsHypersurface Z K := by
  refine ⟨?_, fun z hz => ?_⟩
  · convert (h.isPL_left.continuous.isClosedMap _ hX.1).union
      (h.isPL_right.continuous.isClosedMap _ hY.1) using 1
    rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range, ← inter_union_distrib_left,
      show range i ∪ range j = univ from h.isCompl_range.sup_eq_top, inter_univ]
  · rcases IsSum.exists_left_or_right h z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact (isHypersurfaceAt_preimage_iff h.isPL_left h.injective_left hz
        (h.isOpenEmbedding_left.isOpen_range.mem_nhds ⟨x, rfl⟩)).1 (hX.2 x hz)
    · exact (isHypersurfaceAt_preimage_iff h.isPL_right h.injective_right hz
        ((IsSum.symm h).isOpenEmbedding_left.isOpen_range.mem_nhds ⟨y, rfl⟩)).1 (hY.2 y hz)

end IsHypersurface

/-- In a curve the proper hypersurfaces are the finite sets of interior points. -/
theorem isHypersurface_iff_finite {X : Manifold 1} {K : Set X} :
    IsHypersurface X K ↔ K.Finite ∧ Disjoint K X.rim := by
  constructor
  · intro h
    have := discreteTopology_zero h.toManifold
    have : Finite h.toManifold := finite_of_compact_of_discrete
    exact ⟨(toFinite h.toManifold.carrier).of_finite_image Subtype.val_injective.injOn,
      Set.disjoint_left.2 fun x hx hr => (isHypersurfaceAt_iff.1 (h.2 x hx)).2.2 hr⟩
  · rintro ⟨hK, hr⟩
    refine ⟨hK.isClosed, fun x hx => ⟨0, rfl, ⟨{x.1}, singleton_subset_iff.2 ⟨x, hx, rfl⟩, ?_,
      ⟨.ofAffine (.const ℝ _ 0) (.const ℝ _ x.1) continuous_const continuous_const
        (fun _ _ => ⟨le_rfl, zero_le_one⟩) (fun _ _ => rfl) (fun _ hy => hy.symm)
        fun _ _ => Subsingleton.elim _ _⟩⟩, iff_of_false id (Set.disjoint_left.1 hr hx)⟩⟩
    have h := ((hK.image Subtype.val).subset (sdiff_subset (t := {x.1}))).isClosed
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (h.isOpen_compl.mem_nhds fun h => h.2 rfl)] with y hy hyx
    exact by_contra fun h => hyx ⟨hy, h⟩

/-- The boundary of a proper hypersurface is a proper hypersurface in the boundary. -/
theorem IsHypersurface.boundary {X : Manifold (k + 1)} {K : Set X} (h : IsHypersurface X K) :
    IsHypersurface X.boundary (X.incl ⁻¹' K) := by
  refine ⟨h.1.preimage X.isPL_incl.continuous, fun y hy => ?_⟩
  obtain ⟨hc, hr⟩ := isHypersurfaceAt_iff.1 (h.2 _ hy)
  have hr := hr.2 (mem_range_self y)
  cases k with
  | zero => exact hr.elim
  | succ k =>
    have hb : Subtype.val '' (X.incl ⁻¹' K) = boundarySet (k + 1) (Subtype.val '' K) := by
      ext z
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact (isHypersurfaceAt_iff.1 (h.2 _ hz)).2.2 (mem_range_self z)
      · intro hz
        obtain ⟨z, hzK, rfl⟩ := boundarySet_subset _ hz
        obtain ⟨z, rfl⟩ := (isHypersurfaceAt_iff.1 (h.2 _ hzK)).2.1 hz
        exact ⟨z, hzK, rfl⟩
    obtain ⟨z, hz⟩ := exists_sameGerm_boundarySet hc hr
    obtain ⟨z', hz'⟩ := exists_sameGerm_boundarySet (X.isLocallyCube _ (X.boundary_subset y.2)) y.2
    rw [← hb] at hz
    exact isHypersurfaceAt_iff.2 ⟨hb ▸ isLocallyCube_boundarySet hc hr, iff_of_false
      (notMem_rimSet_of_sameGerm_univ (V := Fin X.ambientDim → ℝ) hz) fun h =>
        notMem_rimSet_of_sameGerm_univ hz' (Manifold.mem_range_incl.1 h)⟩

end PLBlob

end
