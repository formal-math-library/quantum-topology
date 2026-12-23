import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.RingConnected
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.TriangleCircle
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PictureArcs

/-!
# The pictures of the rings

The rings are apart, and their pictures are closed connected sets.

## Main results

* `Canon.ChainMail.disjoint_ring`, `Canon.ChainMail.isConnected_pictureMap_ring`.
-/

open Set Real

noncomputable section

namespace Canon.ChainMail

attribute [local instance high] instBEqOfDecidableEq

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V} [Nontrivial V]

omit [Nontrivial V] in
/-- The rings are apart. -/
theorem disjoint_ring : Pairwise (Function.onFun Disjoint (ring T)) := by
  have edge : ∀ e e' : T.Simplex 1, ∀ x ∈ edgeRing T e, x ∈ edgeRing T e' → e = e' := by
    intro e e' x ⟨he, hle, _⟩ ⟨he', hle', _⟩
    have sub : ∀ k, e k = e' 0 ∨ e k = e' 1 := fun k => by
      by_contra! h
      have h₁ := hle' _ h.1 h.2
      have hk : x.1 (e k) = x.1 (e 0) := by
        fin_cases k
        exacts [rfl, he.symm]
      by_cases h0 : e' 0 = e 0 ∨ e' 0 = e 1
      · rcases h0 with h0 | h0 <;> rw [h0] at h₁ <;> linarith
      · push Not at h0
        linarith [hle _ h0.1 h0.2]
    refine OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (Finset.eq_of_subset_of_card_le
      (fun v hv => ?_) (by simp [OrderedSimplicialComplex.Simplex.card_vertices]))
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
    rcases sub k with h | h <;> rw [h] <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have tri : ∀ s s' : T.Simplex 2, ∀ x ∈ triangleRing T s, x ∈ triangleRing T s' → s = s' := by
    intro s s' x ⟨_, hle, _⟩ ⟨h0, _, _⟩
    refine OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (Finset.eq_of_subset_of_card_le
      (fun v hv => ?_) (by simp [OrderedSimplicialComplex.Simplex.card_vertices]))
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
    by_contra h
    linarith [hle k, h0 _ h]
  have apart : ∀ (e : T.Simplex 1) (s : T.Simplex 2), ∀ x ∈ edgeRing T e, x ∉ triangleRing T s := by
    intro e s x he hs
    obtain ⟨v, w, hvw, hhi⟩ := (triangleRing_subset_levelSet s hs).2
    obtain ⟨u, h₁, h₂, hle⟩ := (edgeRing_subset_levelSet e he).1 v w hvw
    linarith [hhi u h₁ h₂]
  rintro (e | s) (e' | s') hne <;> refine disjoint_left.2 fun x hx hx' => ?_
  exacts [hne (congrArg _ (edge e e' x hx hx')), apart e s' x hx hx', apart e' s x hx' hx,
    hne (congrArg _ (tri s s' x hx hx'))]

omit [Nontrivial V] in
/-- The ring of an edge is closed. -/
theorem isClosed_edgeRing (e : T.Simplex 1) : IsClosed (edgeRing T e) := by
  have : edgeRing T e = {x : Space T | x.1 (e 0) = x.1 (e 1)} ∩
      ((⋂ u ∈ {u | u ≠ e 0 ∧ u ≠ e 1}, {x : Space T | x.1 u + 1 / 4 ≤ x.1 (e 0)}) ∩
        ⋃ u ∈ {u | u ≠ e 0 ∧ u ≠ e 1}, {x : Space T | x.1 u + 1 / 4 = x.1 (e 0)}) := by
    ext x
    simp [edgeRing, and_assoc]
  rw [this]
  exact (isClosed_eq (continuous_coord _) (continuous_coord _)).inter ((isClosed_biInter fun u _ =>
    isClosed_le ((continuous_coord u).add continuous_const) (continuous_coord _)).inter
    ((toFinite _).isClosed_biUnion fun u _ =>
      isClosed_eq ((continuous_coord u).add continuous_const) (continuous_coord _)))

/-- The picture of each ring is a closed connected set. -/
theorem isConnected_pictureMap_ring (c : T.Simplex 1 ⊕ T.Simplex 2) :
    IsConnected (pictureMap T '' {x | x.1 ∈ ring T c}) ∧
      IsClosed (pictureMap T '' {x | x.1 ∈ ring T c}) := by
  obtain e | s := c
  · have hlow : edgeRing T e ⊆ lowSet T (2 / 3) := fun x hx =>
      lowSet_mono (by norm_num) (edgeRing_subset_levelSet e hx).1
    have hval : Subtype.val '' {x : lowSet T (2 / 3) | x.1 ∈ edgeRing T e} = edgeRing T e :=
      Subtype.image_preimage_coe _ _ |>.trans (inter_eq_right.2 hlow)
    have hconn := isConnected_edgeRing (T := T) e
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · obtain ⟨x, hx⟩ := hconn.nonempty
      exact ⟨_, ⟨x, hlow hx⟩, hx, rfl⟩
    · refine IsPreconnected.image ?_ _ continuous_pictureMap.continuousOn
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      show IsPreconnected (Subtype.val '' {x : lowSet T (2 / 3) | x.1 ∈ edgeRing T e})
      rw [hval]
      exact hconn.isPreconnected
    · have : CompactSpace (lowSet T (2 / 3)) :=
        isCompact_iff_compactSpace.1 (isClosed_lowSet _).isCompact
      refine ((IsClosed.preimage continuous_subtype_val ?_).isCompact.image
        continuous_pictureMap).isClosed
      exact isClosed_edgeRing e
  · show IsConnected (pictureMap T '' {x | x.1 ∈ triangleRing T s}) ∧
      IsClosed (pictureMap T '' {x | x.1 ∈ triangleRing T s})
    rw [pictureMap_image_triangleRing]
    exact ⟨isConnected_range (contDiff_pairMeridian _).continuous,
      ((pairMeridian_periodic (L' := capRow T) _).compact_of_continuous (by positivity)
        (contDiff_pairMeridian _).continuous).isClosed⟩

end Canon.ChainMail

end
