/-
The ends of the strips along which two surfaces are glued.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Seams

/-!
# The ends of a seam

The boundary of a composite is glued from the boundaries of the pieces. If a part of it meets two
seams only, one end of each, then the two ends of such a seam lie in different parts.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.mem_of_mapParts_eq`: the parts of the
  boundary of a composite.
* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.not_joinedIn_boundary`: the ends of a seam.
-/

open ChainFactorization Set Function Topology Manifold
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily.IsComposite

variable {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ} {B : SurfaceFamily α γ n}
  {D : SurfaceFamily γ β n} {Z : SurfaceFamily α β n}
  {i : ExtendedSimplex n → B.carrier → Z.carrier} {j : ExtendedSimplex n → D.carrier → Z.carrier}

/-- Parts of the boundaries of the pieces that have the same sides of the seams form parts of the
boundary of the composite. -/
theorem mem_of_mapParts_eq (h : IsComposite B D Z i j)
    {P : Set (ConnectedComponents ((𝓡∂ 2).boundary B.carrier))}
    {Q : Set (ConnectedComponents ((𝓡∂ 2).boundary D.carrier))}
    (hPQ : ∀ k s, B.side (.inr k) s ∈ P ↔ D.side (.inl k) s ∈ Q)
    {c c' : ConnectedComponents ((𝓡∂ 2).boundary B.carrier) ⊕
      ConnectedComponents ((𝓡∂ 2).boundary D.carrier)}
    (hc : c'.elim h.left.isEmbeddingFamily.mapParts h.right.isEmbeddingFamily.mapParts =
      c.elim h.left.isEmbeddingFamily.mapParts h.right.isEmbeddingFamily.mapParts)
    (h' : c ∈ Sum.inl '' P ∪ Sum.inr '' Q) : c' ∈ Sum.inl '' P ∪ Sum.inr '' Q := by
  have := locallyPathConnectedSpace_boundary (S := B.carrier)
  have := locallyPathConnectedSpace_boundary (S := D.carrier)
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  have hi := h.left.isEmbeddingFamily
  have hj := h.right.isEmbeddingFamily
  let q : (𝓡∂ 2).boundary B.carrier ⊕ (𝓡∂ 2).boundary D.carrier → (𝓡∂ 2).boundary Z.carrier :=
    Sum.elim (fun x => ⟨i b x, (hi.mem_boundary_iff b).2 x.2⟩)
      fun y => ⟨j b y, (hj.mem_boundary_iff b).2 y.2⟩
  have hq : IsQuotientMap q := by
    refine IsOpenMap.isQuotientMap (.sumElim ?_ ?_) (.sumElim ?_ ?_) ?_
    · exact ((hi.isOpenEmbedding b).isOpenMap.restrictPreimage ((𝓡∂ 2).boundary Z.carrier)).comp
        (Homeomorph.setCongr (ext fun x => (hi.mem_boundary_iff b).symm)).isOpenMap
    · exact ((hj.isOpenEmbedding b).isOpenMap.restrictPreimage ((𝓡∂ 2).boundary Z.carrier)).comp
        (Homeomorph.setCongr (ext fun x => (hj.mem_boundary_iff b).symm)).isOpenMap
    · exact ((hi.isOpenEmbedding b).continuous.comp continuous_subtype_val).subtype_mk _
    · exact ((hj.isOpenEmbedding b).continuous.comp continuous_subtype_val).subtype_mk _
    · rintro ⟨z, hz⟩
      rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      exacts [⟨.inl ⟨x, (hi.mem_boundary_iff b).1 hz⟩, rfl⟩,
        ⟨.inr ⟨y, (hj.mem_boundary_iff b).1 hz⟩, rfl⟩]
  let R : Set ((𝓡∂ 2).boundary B.carrier ⊕ (𝓡∂ 2).boundary D.carrier) :=
    Sum.map ConnectedComponents.mk ConnectedComponents.mk ⁻¹' (.inl '' P ∪ .inr '' Q)
  have hR : IsClopen R := (isClopen_discrete _).preimage
    (ConnectedComponents.continuous_coe.sumMap ConnectedComponents.continuous_coe)
  have hPQ' : ∀ x y, q (.inl x) = q (.inr y) → (.inl x ∈ R ↔ .inr y ∈ R) := fun x y hxy => by
    obtain ⟨k, z, hx, hy⟩ := (h.eq_iff b x y).1 (congrArg Subtype.val hxy)
    have h1 := hPQ k (0 < z.1.1 1)
    rw [← mk_eq_side (b := b) (e := .inr k) hx, ← mk_eq_side (b := b) (e := .inl k) hy] at h1
    simpa [R] using h1
  have hqR : q ⁻¹' (q '' R) = R := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro (x | y) ⟨x' | y', h1, h2⟩
    · rwa [← Subtype.ext (h.left.injective b (congrArg Subtype.val h2))]
    · exact (hPQ' _ _ h2.symm).2 h1
    · exact (hPQ' _ _ h2).1 h1
    · rwa [← Subtype.ext (h.right.injective b (congrArg Subtype.val h2))]
  have hmk : ∀ u, (Sum.map ConnectedComponents.mk ConnectedComponents.mk u).elim hi.mapParts
      hj.mapParts = ConnectedComponents.mk (q u) := by
    rintro (x | y)
    exacts [hi.mapParts_mk b rfl, hj.mapParts_mk b rfl]
  have hsurj : Surjective (Sum.map (ConnectedComponents.mk (α := (𝓡∂ 2).boundary B.carrier))
      (ConnectedComponents.mk (α := (𝓡∂ 2).boundary D.carrier))) :=
    ConnectedComponents.surjective_coe.sumMap ConnectedComponents.surjective_coe
  obtain ⟨u, rfl⟩ := hsurj c
  obtain ⟨u', rfl⟩ := hsurj c'
  rw [hmk, hmk, ConnectedComponents.coe_eq_coe'] at hc
  exact hqR.le ((hq.isClopen_preimage.1 (hqR.symm ▸ hR)).connectedComponent_subset
    (mem_image_of_mem q h') hc)

/-- The ends of a seam lie in different parts of the boundary, if only one other seam has an end in
the part in which it begins. -/
theorem not_joinedIn_boundary (h : IsComposite B D Z i j) (b : ExtendedSimplex n)
    {s t : Fin γ.numOpen} (hst : B.next (.inr s) = .inr t) (hts : D.next (.inl t) = .inl s)
    (hs : D.next (.inl s) ≠ .inl s) :
    ¬ JoinedIn ((𝓡∂ 2).boundary Z.carrier) ((h.seams b s).arc.1 0) ((h.seams b s).arc.1 1) := by
  intro h'
  obtain ⟨h1, h2⟩ := mk_arc_collarStrip_eq_side D b (.inl s)
  have h3 : B.side (.inr s) true = B.side (.inr t) false := next_eq_iff.1 hst
  have h4 : D.side (.inl t) false = D.side (.inl s) true := next_eq_iff.1 hts
  have key := h.mem_of_mapParts_eq (P := {B.side (.inr s) true}) (Q := {D.side (.inl s) true})
    (c := .inr (D.side (.inl s) true)) (c' := .inr (D.side (.inl s) false)) (fun k r => ?_) ?_
    (.inr ⟨_, rfl, rfl⟩)
  · obtain ⟨_, -, h5⟩ | ⟨_, h5, h6⟩ := key
    · exact absurd h5 Sum.inl_ne_inr
    · exact hs (next_eq_iff.2 ((Sum.inr_injective h6).symm.trans h5))
  · rw [mem_singleton_iff, mem_singleton_iff]
    cases r
    · rw [eq_comm]
      refine (next_eq_iff (e := .inr s) (e' := .inr k)).symm.trans (.trans ?_
        (next_eq_iff (e := .inl k) (e' := .inl s)))
      rw [hst, ← hts, D.next.apply_eq_iff_eq, Sum.inr.injEq, Sum.inl.injEq, eq_comm]
    · rw [h3, ← h4, eq_comm (b := D.side _ _)]
      refine (next_eq_iff (e := .inr k) (e' := .inr t)).symm.trans (.trans ?_
        (next_eq_iff (e := .inl t) (e' := .inl k)))
      rw [hts, ← hst, B.next.apply_eq_iff_eq, Sum.inr.injEq, Sum.inl.injEq, eq_comm]
  · rw [Sum.elim_inr, Sum.elim_inr]
    refine (congrArg _ h2.symm).trans (.trans ?_ (congrArg _ h1))
    rw [h.right.isEmbeddingFamily.mapParts_mk b (y := ⟨_, (h.seams b s).arc.2.2⟩) rfl,
      h.right.isEmbeddingFamily.mapParts_mk b (y := ⟨_, (h.seams b s).arc.2.1⟩) rfl,
      mk_eq_mk_iff_joinedIn]
    exact h'.symm

end StatementNotions.OpenModuli.SurfaceFamily.IsComposite
