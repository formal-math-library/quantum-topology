/-
The tetrahedra of a complex with a cone tetrahedron over each boundary triangle.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.FamilyGluing
import Canon.Lemmas.Port.Combinatorics.TriangleSurface.BoundaryCycles
import Mathlib.Data.Finset.Option

/-!
# Coned boundary

A set of tetrahedra with the local structure of a three-manifold, its boundary triangles forming a
closed surface, gets one cone tetrahedron over each boundary triangle.  All apexes have one name;
they are identified only through shared triangles.  The result is a closed family, in which the
tetrahedra at an edge of the set are joined through triangles at that edge, and so are the cone
tetrahedra at a boundary vertex.

* `LowDimensionalTopology.Tower.coneFamily`: the family.
* `LowDimensionalTopology.Tower.isClosedFamily_coneFamily`: it is closed.
* `LowDimensionalTopology.Tower.reflTransGen_faceStep_edge`, `LowDimensionalTopology.Tower.reflTransGen_faceStep_apex`:
  the two connections.
-/

open Finset Port.TriangleSurface Function

namespace LowDimensionalTopology.Tower

variable {E : Type*} [DecidableEq E] {Q : Finset (Finset E)}

/-- The tetrahedra with a cone tetrahedron over each boundary triangle; the apexes are `none`. -/
def coneFamily (Q : Finset (Finset E)) : Finset (Finset (Option E)) :=
  Q.image (·.map Embedding.some) ∪ (boundaryTriangles Q).image fun F => insertNone F

/-- A set of tetrahedra that can be coned: the local structure of a three-manifold, with the
triangles of single members forming a closed surface. -/
structure IsConeBase (Q : Finset (Finset E)) : Prop where
  /-- The local structure. -/
  isThreeManifoldComplex : IsThreeManifoldComplex Q
  /-- The boundary triangles form a surface. -/
  isSurface : IsSurface (boundaryTriangles Q)
  /-- It is closed. -/
  boundary_eq : boundary (boundaryTriangles Q) = ∅

/-- Members are tetrahedra of the set or cones over boundary triangles. -/
theorem mem_coneFamily {m : Finset (Option E)} :
    m ∈ coneFamily Q ↔
      (∃ q ∈ Q, q.map Embedding.some = m) ∨ ∃ F ∈ boundaryTriangles Q, insertNone F = m := by
  simp [coneFamily]

/-- There are at most five members for each tetrahedron. -/
theorem card_coneFamily_le (h4 : ∀ q ∈ Q, q.card = 4) : (coneFamily Q).card ≤ 5 * Q.card := by
  have hbd : (boundaryTriangles Q).card ≤ 4 * Q.card :=
    (card_filter_le _ _).trans (card_biUnion_le.trans (le_of_eq (by
      rw [sum_congr rfl fun q hq => by rw [card_powersetCard, h4 q hq, show Nat.choose 4 3 = 4 from
        rfl], sum_const, smul_eq_mul, mul_comm])))
  calc (coneFamily Q).card ≤ _ + _ := card_union_le _ _
    _ ≤ Q.card + (boundaryTriangles Q).card := add_le_add card_image_le card_image_le
    _ ≤ 5 * Q.card := by omega

/-- The real vertices of a member lie in a tetrahedron. -/
theorem exists_superset_eraseNone {m : Finset (Option E)} (hm : m ∈ coneFamily Q) :
    ∃ q ∈ Q, eraseNone m ⊆ q := by
  rcases mem_coneFamily.1 hm with ⟨q, hq, rfl⟩ | ⟨F, hF, rfl⟩
  · exact ⟨q, hq, fun x hx => by simpa using hx⟩
  · obtain ⟨hF3, hd⟩ := mem_boundaryTriangles.1 hF
    obtain ⟨q, hq⟩ := card_pos.1
      (show 0 < (Q.filter (F ⊆ ·)).card by rw [← degree, hd]; exact one_pos)
    exact ⟨q, (mem_filter.1 hq).1, fun x hx => (mem_filter.1 hq).2 (by simpa using hx)⟩

/-- A member with the apex is a cone. -/
theorem exists_eq_insertNone {m : Finset (Option E)} (hm : m ∈ coneFamily Q) (hn : none ∈ m) :
    ∃ F ∈ boundaryTriangles Q, insertNone F = m := by
  rcases mem_coneFamily.1 hm with ⟨q, -, rfl⟩ | h
  · simp at hn
  · exact h

/-- An edge of the closed surface is in two of its triangles. -/
theorem IsConeBase.degree_edge (h : IsConeBase Q) {e F : Finset E} (hF : F ∈ boundaryTriangles Q)
    (he : e.card = 2) (heF : e ⊆ F) : degree (boundaryTriangles Q) e = 2 := by
  have hee : e ∈ edges (boundaryTriangles Q) := mem_edges.2 ⟨he, F, hF, heF⟩
  have hpos : 0 < degree (boundaryTriangles Q) e := card_pos.2 ⟨F, mem_filter.2 ⟨hF, heF⟩⟩
  have hle := h.isSurface.degree_le e hee
  have hne : degree (boundaryTriangles Q) e ≠ 1 := fun h1 =>
    notMem_empty e (h.boundary_eq ▸ mem_filter.2 ⟨hee, h1⟩)
  omega

/-- A triangle of the set is in two members. -/
theorem card_filter_map (hQ : IsThreeManifoldComplex Q) {v q : Finset E} (hv : v.card = 3)
    (hq : q ∈ Q) (hvq : v ⊆ q) :
    ((coneFamily Q).filter (v.map Embedding.some ⊆ ·)).card = 2 := by
  have h1 : (Q.image (·.map Embedding.some)).filter (v.map Embedding.some ⊆ ·) =
      (Q.filter (v ⊆ ·)).image (·.map Embedding.some) := by
    ext m
    simp only [mem_filter, mem_image]
    exact ⟨fun ⟨⟨p, hp, e⟩, hm⟩ => ⟨p, ⟨hp, map_subset_map.1 (e ▸ hm)⟩, e⟩,
      fun ⟨p, ⟨hp, hpv⟩, e⟩ => ⟨⟨p, hp, e⟩, e ▸ map_subset_map.2 hpv⟩⟩
  have h2 : ((boundaryTriangles Q).image fun F => insertNone F).filter
      (v.map Embedding.some ⊆ ·) =
      ((boundaryTriangles Q).filter (· = v)).image fun F => insertNone F := by
    ext m
    simp only [mem_filter, mem_image]
    refine ⟨fun ⟨⟨F, hF, e⟩, hm⟩ => ⟨F, ⟨hF, (eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm⟩,
      e⟩, fun ⟨F, ⟨hF, hFv⟩, e⟩ => ⟨⟨F, hF, e⟩, fun x hx => ?_⟩⟩
    · simpa [← e] using hm (mem_map_of_mem Embedding.some hx)
    · rw [(mem_boundaryTriangles.1 hF).1, hv]
    · obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      subst e hFv
      simpa using hy
  have hdis : Disjoint (Q.image (·.map Embedding.some))
      ((boundaryTriangles Q).image fun F => insertNone F) := disjoint_left.2 fun m hm hm' => by
    obtain ⟨p, -, rfl⟩ := mem_image.1 hm
    obtain ⟨F, -, e⟩ := mem_image.1 hm'
    simpa using (e ▸ none_mem_insertNone : none ∈ p.map Embedding.some)
  rw [coneFamily, filter_union, card_union_of_disjoint
    (hdis.mono (filter_subset _ _) (filter_subset _ _)), h1, h2,
    card_image_of_injective _ fun a b e => (map_inj (f := Embedding.some)).1 e,
    card_image_of_injective _ (insertNone (α := E)).injective, filter_eq']
  have hle : degree Q v ≤ 2 := hQ.degree_le v hv
  have hpos : 0 < degree Q v := card_pos.2 ⟨q, mem_filter.2 ⟨hq, hvq⟩⟩
  rw [← degree]
  split_ifs with hb
  · rw [(mem_boundaryTriangles.1 hb).2, card_singleton]
  · have : degree Q v ≠ 1 := fun h1 => hb (mem_boundaryTriangles.2 ⟨hv, h1⟩)
    rw [card_empty]
    omega

/-- A triangle at an apex is in two members. -/
theorem IsConeBase.card_filter_insertNone (h : IsConeBase Q) {e F : Finset E}
    (hF : F ∈ boundaryTriangles Q) (he : e.card = 2) (heF : e ⊆ F) :
    ((coneFamily Q).filter (insertNone e ⊆ ·)).card = 2 := by
  have : (coneFamily Q).filter (insertNone e ⊆ ·) =
      ((boundaryTriangles Q).filter (e ⊆ ·)).image fun G => insertNone G := by
    ext m
    simp only [mem_filter, mem_image]
    refine ⟨fun ⟨hm, hem⟩ => ?_, fun ⟨G, ⟨hG, heG⟩, e'⟩ =>
      ⟨mem_coneFamily.2 (.inr ⟨G, hG, e'⟩), e' ▸ insertNone.monotone heG⟩⟩
    obtain ⟨G, hG, rfl⟩ := exists_eq_insertNone hm (hem none_mem_insertNone)
    exact ⟨G, ⟨hG, insertNone.le_iff_le.1 hem⟩, rfl⟩
  rw [this, card_image_of_injective _ (insertNone (α := E)).injective]
  exact h.degree_edge hF he heF

/-- **The coned family is closed.** -/
theorem isClosedFamily_coneFamily (h : IsConeBase Q) : IsClosedFamily (coneFamily Q) := by
  have h4 : ∀ m ∈ coneFamily Q, m.card = 4 := fun m hm => by
    rcases mem_coneFamily.1 hm with ⟨q, hq, rfl⟩ | ⟨F, hF, rfl⟩
    · rw [card_map, h.isThreeManifoldComplex.card_eq q hq]
    · rw [card_insertNone, (mem_boundaryTriangles.1 hF).1]
  refine ⟨h4, fun m hm w hw => ?_⟩
  have hu : (m.erase w).card = 3 := by rw [card_erase_of_mem hw, h4 m hm]
  by_cases hn : none ∈ m.erase w
  · obtain ⟨F, hF, rfl⟩ := exists_eq_insertNone hm (mem_of_mem_erase hn)
    obtain ⟨e, he⟩ : ∃ e, e = eraseNone ((insertNone F).erase w) := ⟨_, rfl⟩
    have hins : insertNone e = (insertNone F).erase w := by
      rw [he, insertNone_eraseNone, insert_eq_of_mem hn]
    have he2 : e.card = 2 := by
      have := congrArg card hins
      rw [card_insertNone, hu] at this
      omega
    rw [← hins]
    exact h.card_filter_insertNone hF he2 fun x hx => by
      rw [he, mem_eraseNone] at hx
      simpa using mem_of_mem_erase hx
  · obtain ⟨q, hq, hsub⟩ := exists_superset_eraseNone hm
    have hmap : (eraseNone (m.erase w)).map Embedding.some = m.erase w := by
      rw [map_some_eraseNone, erase_eq_of_notMem hn]
    rw [← hmap]
    refine card_filter_map h.isThreeManifoldComplex ?_ hq ((eraseNone.monotone
      (erase_subset w m)).trans hsub)
    rw [← card_map Embedding.some, hmap, hu]

variable (h : IsConeBase Q)

/-- A member with the vertices of an edge is joined to a tetrahedron of the set there. -/
private theorem exists_tetrahedron {c : Finset E} {t : Fin (coneFamily Q).card}
    (hc : c.map Embedding.some ⊆ (isClosedFamily_coneFamily h).member t) :
    ∃ q ∈ Q, c ⊆ q ∧ ∃ t', (isClosedFamily_coneFamily h).member t' = q.map Embedding.some ∧
      Relation.ReflTransGen ((isClosedFamily_coneFamily h).FaceStep (c.map Embedding.some)) t t' ∧
      Relation.ReflTransGen ((isClosedFamily_coneFamily h).FaceStep (c.map Embedding.some)) t' t := by
  have hfam := isClosedFamily_coneFamily h
  rcases mem_coneFamily.1 (hfam.member_mem t) with ⟨q, hq, e⟩ | ⟨F, hF, e⟩
  · exact ⟨q, hq, map_subset_map.1 (e ▸ hc), t, e.symm, .refl, .refl⟩
  · obtain ⟨hF3, hd⟩ := mem_boundaryTriangles.1 hF
    obtain ⟨q, hq⟩ := card_pos.1
      (show 0 < (Q.filter (F ⊆ ·)).card by rw [← degree, hd]; exact one_pos)
    obtain ⟨hq, hFq⟩ := mem_filter.1 hq
    obtain ⟨t', ht'⟩ := hfam.exists_member_eq (mem_coneFamily.2 (.inl ⟨q, hq, rfl⟩))
    have hcF : c ⊆ F := fun x hx => by
      simpa [← e] using hc (mem_map_of_mem Embedding.some hx)
    have hne : t ≠ t' := by
      rintro rfl
      have hn : none ∈ insertNone F := none_mem_insertNone
      rw [e, ht'] at hn
      simp at hn
    have hu : (F.map Embedding.some).card = 3 := by rw [card_map, hF3]
    have hFt : F.map Embedding.some ⊆ hfam.member t := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      simpa [← e] using hy
    have hFt' : F.map Embedding.some ⊆ hfam.member t' := ht' ▸ map_subset_map.2 hFq
    exact ⟨q, hq, hcF.trans hFq, t', ht',
      .single (hfam.faceStep_of_common hne hu (map_subset_map.2 hcF) hFt hFt'),
      .single (hfam.faceStep_of_common hne.symm hu (map_subset_map.2 hcF) hFt' hFt)⟩

/-- **The members at an edge of the set are joined through triangles there.** -/
theorem reflTransGen_faceStep_edge {c : Finset E} (hc : c.Nonempty) (hc2 : c.card ≤ 2)
    {t t' : Fin (coneFamily Q).card}
    (ht : c.map Embedding.some ⊆ (isClosedFamily_coneFamily h).member t)
    (ht' : c.map Embedding.some ⊆ (isClosedFamily_coneFamily h).member t') :
    Relation.ReflTransGen ((isClosedFamily_coneFamily h).FaceStep (c.map Embedding.some))
      t t' := by
  have hfam := isClosedFamily_coneFamily h
  obtain ⟨q, hq, hcq, s, hs, h1, -⟩ := exists_tetrahedron h ht
  obtain ⟨q', hq', hcq', s', hs', -, h2⟩ := exists_tetrahedron h ht'
  refine h1.trans (Relation.ReflTransGen.trans ?_ h2)
  clear h1 h2
  induction h.isThreeManifoldComplex.star_connected c hc hc2 q hq hcq q' hq' hcq'
    generalizing s' with
  | refl => rw [hfam.member_injective (hs.trans hs'.symm)]
  | @tail q₁ q₂ _ hstep ih =>
    obtain ⟨hq₁, -, u, hu, hcu, hu₁, hu₂⟩ := hstep
    obtain ⟨r, hr⟩ := hfam.exists_member_eq (mem_coneFamily.2 (.inl ⟨q₁, hq₁, rfl⟩))
    have h01 := ih hq₁ (hcu.trans hu₁) r hr
    by_cases hrs : r = s'
    · exact hrs ▸ h01
    · exact h01.tail (hfam.faceStep_of_common hrs (by rw [card_map, hu]) (map_subset_map.2 hcu)
        (hr ▸ map_subset_map.2 hu₁) (hs' ▸ map_subset_map.2 hu₂))

/-- **The cone members at a boundary vertex are joined through triangles at the apex there.** -/
theorem reflTransGen_faceStep_apex {a : E} {t t' : Fin (coneFamily Q).card}
    (ht : none ∈ (isClosedFamily_coneFamily h).member t)
    (hta : some a ∈ (isClosedFamily_coneFamily h).member t)
    (ht' : none ∈ (isClosedFamily_coneFamily h).member t')
    (hta' : some a ∈ (isClosedFamily_coneFamily h).member t') :
    Relation.ReflTransGen ((isClosedFamily_coneFamily h).FaceStep {none, some a}) t t' := by
  have hfam := isClosedFamily_coneFamily h
  obtain ⟨F, hF, e⟩ := exists_eq_insertNone (hfam.member_mem t) ht
  obtain ⟨F', hF', e'⟩ := exists_eq_insertNone (hfam.member_mem t') ht'
  have haF : a ∈ F := by simpa [← e] using hta
  have haF' : a ∈ F' := by simpa [← e'] using hta'
  clear hta' ht'
  induction h.isSurface.star_connected a F hF haF F' hF' haF' generalizing t' with
  | refl => rw [hfam.member_injective (e.symm.trans e')]
  | @tail F₁ F₂ _ hstep ih =>
    obtain ⟨hF₁, -, ε, hε, haε, hε₁, hε₂⟩ := hstep
    obtain ⟨r, hr⟩ := hfam.exists_member_eq (mem_coneFamily.2 (.inr ⟨F₁, hF₁, rfl⟩))
    have h01 := ih hF₁ hr.symm (hε₁ haε)
    by_cases hrs : r = t'
    · exact hrs ▸ h01
    · refine h01.tail (hfam.faceStep_of_common hrs (u := insertNone ε) ?_ ?_
        (hr ▸ insertNone.monotone hε₁) (e' ▸ insertNone.monotone hε₂))
      · rw [card_insertNone, (mem_edges.1 hε).1]
      · exact insert_subset none_mem_insertNone
          (singleton_subset_iff.2 (some_mem_insertNone.2 haε))

end LowDimensionalTopology.Tower
