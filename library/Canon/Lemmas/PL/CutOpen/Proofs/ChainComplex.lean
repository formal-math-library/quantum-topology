/-
Ordered sets whose complex of chains is a three-manifold.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ManifoldComplex
import Canon.Lemmas.PL.CutOpen.Proofs.CutOrder
import Canon.Lemmas.Topology.SpineModels.Realisation
import Canon.Published2.OrderComplex

/-!
# Complexes of chains

The complex of the chains of a finite ordered set, in the space of functions on the set, is a
piecewise-linear three-manifold with boundary exactly when its links are discs and spheres.

## Main definitions

* `PL.chainComplex O`: the complex of chains.

## Main results

* `PL.IsChainManifold.isPLManifoldSet`, `PL.isChainManifold_of_manifold`: it is a manifold if the
  links are discs and spheres, and only then.
* `PL.mem_plBoundary_chainComplex_iff`: its boundary.
-/

open Finset Canon Canon.TriangleSurface SpineModels

noncomputable section

namespace PL

/-- Relabelling keeps discs and spheres. -/
theorem isDisc_or_image {α β : Type*} [DecidableEq α] [DecidableEq β] {T : Finset (Finset α)}
    {r : α → β} (hr : Set.InjOn r (vertices T))
    (h : IsDisc T ∨ IsSurface T ∧ IsConnected T ∧ boundary T = ∅ ∧ eulerChar T = 2) :
    IsDisc (T.image (image r)) ∨ IsSurface (T.image (image r)) ∧ IsConnected (T.image (image r)) ∧
      boundary (T.image (image r)) = ∅ ∧ eulerChar (T.image (image r)) = 2 := by
  rw [boundary_image hr, eulerChar_image hr, image_eq_empty]
  rcases h with h | h
  · exact .inl ⟨h.toIsSurface.image hr, h.connected.image hr,
      boundary_image hr ▸ h.boundary_nonempty.image _, (eulerChar_image hr).trans h.eulerChar_eq⟩
  · exact .inr ⟨h.1.image hr, h.2.1.image hr, h.2.2⟩

variable {O : Type*} [PartialOrder O] [Fintype O] [DecidableEq O]

variable (O) in
/-- The complex of the chains of `O` in the space of functions on `O`. -/
def chainComplex : Geometry.SimplicialComplex ℝ (O → ℝ) :=
  realise (Published2.OrderComplex.orderComplex O).toPreAbstractSimplicialComplex

variable (O) in
theorem finite_faces_chainComplex : (chainComplex O).faces.Finite := finite_faces_realise _

omit [Fintype O] [DecidableEq O] in
theorem mem_faces_orderComplex_iff {c : Finset O} :
    c ∈ (Published2.OrderComplex.orderComplex O).toPreAbstractSimplicialComplex.faces ↔
      c.Nonempty ∧ ∀ x ∈ c, ∀ y ∈ c, x ≤ y ∨ y ≤ x :=
  and_congr_right' ⟨fun h _ hx _ hy => h.total hx hy, fun h x hx y hy _ => h x hx y hy⟩

theorem image_corner_mem_faces_iff {c : Finset O} : c.image corner ∈ (chainComplex O).faces ↔
    c.Nonempty ∧ ∀ x ∈ c, ∀ y ∈ c, x ≤ y ∨ y ≤ x :=
  SpineModels.image_corner_mem_faces_iff.trans mem_faces_orderComplex_iff

theorem mem_space_chainComplex {y : O → ℝ} : y ∈ (chainComplex O).space ↔
    (∀ a, 0 ≤ y a) ∧ ∑ a, y a = 1 ∧ ∀ a b, y a ≠ 0 → y b ≠ 0 → a ≤ b ∨ b ≤ a := by
  rw [chainComplex, mem_space_realise_iff, mem_faces_orderComplex_iff]
  refine and_congr_right' (and_congr_right fun h1 => ?_)
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun h a b ha hb => h.2 a ha b hb, fun h => ⟨?_, fun a ha b hb => h a b ha hb⟩⟩
  obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
  exact ⟨a, by simpa using ha⟩

/-- The triangles opposite a vertex. -/
theorem linkTriangles_chainComplex (a : O) :
    linkTriangles (finite_faces_chainComplex O) (corner a) =
      (chainLink a).image (image corner) := by
  ext q
  rw [mem_linkTriangles, mem_image]
  constructor
  · rintro ⟨haq, hq, hc⟩
    obtain ⟨b, hb, hbq⟩ := mem_faces_realise_iff.1 hq
    have hab : a ∈ b := by
      obtain ⟨x, hx, e⟩ := mem_image.1 (hbq ▸ mem_insert_self (corner a) q)
      exact corner_injective e ▸ hx
    have hbq' : (b.erase a).image corner = q := by
      rw [image_erase corner_injective, hbq, erase_insert haq]
    refine ⟨b.erase a, mem_chainLink.2 ⟨?_, notMem_erase a b, ?_⟩, hbq'⟩
    · rw [← hc, ← hbq', card_image_of_injective _ corner_injective]
    · rw [insert_erase hab]
      exact (mem_faces_orderComplex_iff.1 hb).2
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨hc, hat, ht⟩ := mem_chainLink.1 ht
    refine ⟨fun h => ?_, ?_, ?_⟩
    · obtain ⟨x, hx, e⟩ := mem_image.1 h
      exact hat (corner_injective e ▸ hx)
    · rw [← image_insert]
      exact image_corner_mem_faces_iff.2 ⟨insert_nonempty a t, ht⟩
    · rw [card_image_of_injective _ corner_injective, hc]

/-- The complex of chains is a manifold if its links are discs and spheres. -/
theorem IsChainManifold.isPLManifoldSet (hO : IsChainManifold O) :
    IsPLManifoldSet 3 (chainComplex O).space := by
  refine isPLManifoldSet_of_links (finite_faces_chainComplex O) (fun s hs => ?_) fun v hv => ?_
  · obtain ⟨b, hb, rfl⟩ := mem_faces_realise_iff.1 hs
    obtain ⟨⟨a, ha⟩, hb⟩ := mem_faces_orderComplex_iff.1 hb
    obtain ⟨t, ht, hct⟩ := hO.exists_mem a (b.erase a) (notMem_erase a b) (by rwa [insert_erase ha])
    obtain ⟨hc, hat, ht⟩ := mem_chainLink.1 ht
    refine ⟨(insert a t).image corner, (mem_topFaces _).2 ⟨image_corner_mem_faces_iff.2
      ⟨insert_nonempty a t, ht⟩, ?_⟩, image_subset_image (subset_insert_iff.2 hct)⟩
    rw [card_image_of_injective _ corner_injective, card_insert_of_notMem hat, hc]
  · obtain ⟨b, hb, hbv⟩ := mem_faces_realise_iff.1 hv
    obtain ⟨⟨a, ha⟩, -⟩ := mem_faces_orderComplex_iff.1 hb
    obtain rfl := mem_singleton.1 (hbv ▸ mem_image_of_mem corner ha)
    rw [linkTriangles_chainComplex]
    exact isDisc_or_image corner_injective.injOn (hO.isDisc_or a)

/-- If the complex of chains is a manifold, then its links are discs and spheres. -/
theorem isChainManifold_of_manifold
    (h : IsTopologicalManifoldWithBoundary 3 (chainComplex O).space) : IsChainManifold O := by
  refine ⟨fun a c hac hc => ?_, fun a => ?_⟩
  · obtain ⟨q, hq, hcq⟩ := exists_topFace_superset_of_manifold (finite_faces_chainComplex O) h
      (image_corner_mem_faces_iff.2 ⟨insert_nonempty a c, hc⟩)
    obtain ⟨hq, hq4⟩ := (mem_topFaces _).1 hq
    obtain ⟨b, hb, rfl⟩ := mem_faces_realise_iff.1 hq
    rw [image_subset_image_iff corner_injective] at hcq
    rw [card_image_of_injective _ corner_injective] at hq4
    have hab := hcq (mem_insert_self a c)
    refine ⟨b.erase a, mem_chainLink.2 ⟨by rw [card_erase_of_mem hab, hq4], notMem_erase a b, ?_⟩,
      subset_erase.2 ⟨(subset_insert a c).trans hcq, hac⟩⟩
    rw [insert_erase hab]
    exact (mem_faces_orderComplex_iff.1 hb).2
  · have ha : {corner a} ∈ (chainComplex O).faces := by
      rw [← image_singleton]
      exact image_corner_mem_faces_iff.2 ⟨singleton_nonempty a, by simp⟩
    have h1 := isDisc_linkTriangles_or_isSphere (finite_faces_chainComplex O) h ha
    rw [linkTriangles_chainComplex] at h1
    have : Nonempty O := ⟨a⟩
    have hl : Function.LeftInverse (Function.invFun corner) (corner : O → O → ℝ) :=
      Function.leftInverse_invFun corner_injective
    have h2 := isDisc_or_image (r := Function.invFun (corner : O → O → ℝ)) ?_ h1
    · rwa [image_image, show image (Function.invFun corner) ∘ image (corner : O → O → ℝ) = id from
        funext fun t => by rw [Function.comp_apply, image_image, hl.comp_eq_id, image_id, id],
        image_id] at h2
    · rw [vertices_image]
      intro x hx y hy e
      obtain ⟨u, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
      obtain ⟨v, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
      rw [hl u, hl v] at e
      rw [e]

/-- A triangle of the complex of chains lies in as many tetrahedra as the edge opposite a vertex
lies in triangles of the link. -/
theorem degree_topFaces_chainComplex {a : O} {e : Finset O} (he : e ∈ edges (chainLink a)) :
    degree (topFaces (finite_faces_chainComplex O) 3) ((insert a e).image corner) =
      degree (chainLink a) e := by
  obtain ⟨-, t, ht, het⟩ := mem_edges.1 he
  rw [← degree_image corner_injective.injOn he, ← linkTriangles_chainComplex, degree_linkTriangles,
    image_insert, degree]
  intro h
  obtain ⟨x, hx, e⟩ := mem_image.1 h
  exact (mem_chainLink.1 ht).2.1 (het (corner_injective e ▸ hx))

/-- A point lies in the open face of the elements at which it does not vanish. -/
theorem mem_openFace_chainComplex {y : O → ℝ} (hy : y ∈ (chainComplex O).space) :
    y ∈ openFace ((univ.filter fun b => y b ≠ 0).image corner) := by
  obtain ⟨h0, h1, -⟩ := mem_space_chainComplex.1 hy
  obtain ⟨a, -, -⟩ := exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
  have : Nonempty O := ⟨a⟩
  have hl (b : O) : y (Function.invFun corner (corner b : O → ℝ)) = y b :=
    congrArg y (Function.leftInverse_invFun corner_injective b)
  refine ⟨fun p => y (Function.invFun corner p), fun p hp => ?_, ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := mem_image.1 hp
    exact (h0 _).lt_of_ne' ((hl b).trans_ne (mem_filter.1 hb).2)
  · rw [sum_image corner_injective.injOn, ← h1]
    exact (sum_congr rfl fun b _ => hl b).trans (sum_filter_ne_zero univ)
  · rw [sum_image corner_injective.injOn]
    simp only [hl]
    rw [sum_filter_of_ne fun b _ h => (smul_ne_zero_iff.1 h).1]
    ext b
    simp [corner, Pi.single_apply]

/-- The points of the boundary lie in triangles of degree one. -/
theorem mem_plBoundary_chainComplex_iff (hX : IsPLManifoldSet 3 (chainComplex O).space) {y : O → ℝ}
    (hy : y ∈ (chainComplex O).space) : y ∈ plBoundary 3 (chainComplex O).space ↔
      ∃ a, ∃ e ∈ boundary (chainLink a), ∀ b, y b ≠ 0 → b ∈ insert a e := by
  obtain ⟨h0, h1, hc⟩ := mem_space_chainComplex.1 hy
  have hs : (univ.filter fun b => y b ≠ 0).image corner ∈ (chainComplex O).faces := by
    refine image_corner_mem_faces_iff.2 ⟨?_, fun a ha b hb => ?_⟩
    · obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
      exact ⟨a, by simpa using ha⟩
    · exact hc a b (by simpa using ha) (by simpa using hb)
  rw [mem_plBoundary_iff_isBoundaryFace_topFaces (finite_faces_chainComplex O) hX hs
    (mem_openFace_chainComplex hy)]
  constructor
  · rintro ⟨u, huc, hsu, hu⟩
    obtain ⟨q, hq⟩ := card_eq_one.1 hu
    obtain ⟨hq, huq⟩ := mem_filter.1 (hq.ge (mem_singleton_self q))
    obtain ⟨hqf, hqc⟩ := (mem_topFaces _).1 hq
    obtain ⟨b, hb, rfl⟩ := mem_faces_realise_iff.1 hqf
    obtain ⟨u, hub, rfl⟩ := subset_image_iff.1 huq
    rw [card_image_of_injective _ corner_injective] at huc hqc
    obtain ⟨a, ha⟩ := card_pos.1 (huc.symm ▸ three_pos)
    have he : u.erase a ∈ edges (chainLink a) := by
      refine mem_edges.2 ⟨by rw [card_erase_of_mem ha, huc], b.erase a, mem_chainLink.2 ⟨?_,
        notMem_erase a b, ?_⟩, erase_subset_erase a hub⟩
      · rw [card_erase_of_mem (hub ha), hqc]
      · rw [insert_erase (hub ha)]
        exact (mem_faces_orderComplex_iff.1 hb).2
    refine ⟨a, u.erase a, mem_boundary.2 ⟨he, ?_⟩, fun b hb => ?_⟩
    · rw [← degree_topFaces_chainComplex he, insert_erase ha, hu]
    · rw [insert_erase ha]
      exact (image_subset_image_iff corner_injective).1 hsu (by simpa using hb)
  · rintro ⟨a, e, he, hye⟩
    obtain ⟨he, hd⟩ := mem_boundary.1 he
    obtain ⟨hec, t, ht, het⟩ := mem_edges.1 he
    refine ⟨(insert a e).image corner, ?_, image_subset_image fun b hb => hye b (by simpa using hb),
      (degree_topFaces_chainComplex he).trans hd⟩
    rw [card_image_of_injective _ corner_injective, card_insert_of_notMem fun h =>
      (mem_chainLink.1 ht).2.1 (het h), hec]

end PL
