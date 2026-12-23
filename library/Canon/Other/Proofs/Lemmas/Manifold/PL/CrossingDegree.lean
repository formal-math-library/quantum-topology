import Canon.Other.Proofs.Lemmas.Manifold.PL.LineEdges
import Canon.Other.Proofs.Lemmas.Manifold.PL.TransversalFaces

/-!
# The degree of the crossing graph of two complexes

In space let two complexes of triangles cross transversally at a common point and let a complex
have the faces of both as full subcomplexes. Then its edges at the point which lie in both number
one for each pair of triangles through the point, or two where the point is inside both.

## Main result

* `Canon.card_crossingNeighbours`
-/

open Set Module

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K K₁ K₂ : Geometry.SimplicialComplex ℝ E} {s t : Finset E} {x : E}

/-- **Degree of the crossing graph.** At a vertex where two complexes cross transversally the
neighbours along their common part number the pairs of triangles there, twice when the vertex is
inside both. -/
theorem card_crossingNeighbours (hdim : finrank ℝ E = 3) (hK : K.faces.Finite)
    (hspace : K.space = K₁.space)
    (hfull₁ : ∀ a ∈ K₁.faces, ∀ r ∈ K.faces, (openFace r ∩ convexHull ℝ (a : Set E)).Nonempty →
      convexHull ℝ (r : Set E) ⊆ convexHull ℝ (a : Set E))
    (hfull₂ : ∀ b ∈ K₂.faces, ∀ r ∈ K.faces, (openFace r ∩ convexHull ℝ (b : Set E)).Nonempty →
      convexHull ℝ (r : Set E) ⊆ convexHull ℝ (b : Set E))
    (hx : ({x} : Finset E) ∈ K.faces) (hs : s ∈ K₁.faces) (ht : t ∈ K₂.faces)
    (hxs : x ∈ openFace s) (hxt : x ∈ openFace t) {A B : Finset (Finset E)}
    (hA : ∀ a, a ∈ A ↔ a ∈ K₁.faces ∧ s ⊆ a ∧ a.card = 3)
    (hB : ∀ b, b ∈ B ↔ b ∈ K₂.faces ∧ t ⊆ b ∧ b.card = 3)
    (hle₁ : ∀ a ∈ K₁.faces, a.card ≤ 3) (hle₂ : ∀ b ∈ K₂.faces, b.card ≤ 3)
    (hcard : 5 ≤ s.card + t.card)
    (htrans : ∀ a ∈ K₁.faces, ∀ b ∈ K₂.faces, s ⊆ a → t ⊆ b →
      affineSpan ℝ (↑(a ∪ b) : Set E) = ⊤)
    {N : Finset E}
    (hN : ∀ q, q ∈ N ↔ q ≠ x ∧ ({x, q} : Finset E) ∈ K.faces ∧
      openFace ({x, q} : Finset E) ⊆ K₂.space) :
    N.card = A.card * B.card * (if s.card + t.card = 6 then 2 else 1) := by
  classical
  have hinf : ∀ a ∈ K₁.faces, ∀ b ∈ K₂.faces, s ⊆ a → t ⊆ b →
      finrank ℝ ↥(vectorSpan ℝ (a : Set E) ⊓ vectorSpan ℝ (b : Set E)) + 5 = a.card + b.card := by
    intro a ha b hb hsa htb
    have hrank : ∀ {r : Finset E}, AffineIndependent ℝ ((↑) : r → E) → r.Nonempty →
        finrank ℝ (vectorSpan ℝ (r : Set E)) + 1 = r.card := by
      intro r hr hne
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 hne.card_pos
      have h := hr.finrank_vectorSpan (n := n) (by simp [hn])
      rw [show range ((↑) : r → E) = (r : Set E) from Subtype.range_coe] at h
      omega
    have h := finrank_inf_vectorSpan_add
      (convexHull_subset_affineSpan _ (convexHull_mono (Finset.coe_subset.2 hsa)
        (openFace_subset_convexHull s hxs)))
      (convexHull_subset_affineSpan _ (convexHull_mono (Finset.coe_subset.2 htb)
        (openFace_subset_convexHull t hxt))) (htrans a ha b hb hsa htb)
    have h₁ := hrank (K₁.indep ha) (Geometry.SimplicialComplex.nonempty_of_mem_faces ha)
    have h₂ := hrank (K₂.indep hb) (Geometry.SimplicialComplex.nonempty_of_mem_faces hb)
    omega
  -- a neighbour lies in one pair of triangles
  have hpair : ∀ q ∈ N, ∃ a ∈ A, ∃ b ∈ B, q ∈ convexHull ℝ (a : Set E) ∧
      q ∈ convexHull ℝ (b : Set E) ∧ ∀ a' ∈ A, ∀ b' ∈ B, q ∈ convexHull ℝ (a' : Set E) →
        q ∈ convexHull ℝ (b' : Set E) → a' = a ∧ b' = b := by
    intro q hq
    obtain ⟨hqx, he, hR⟩ := (hN q).1 hq
    obtain ⟨m, hm⟩ := openFace_nonempty (show ({x, q} : Finset E).Nonempty by simp)
    obtain ⟨a, ha, hma⟩ := exists_face_mem_openFace K₁
      (hspace ▸ openFace_subset_space he hm)
    obtain ⟨b, hb, hmb⟩ := exists_face_mem_openFace K₂ (hR hm)
    have hae := hfull₁ a ha _ he ⟨m, hm, openFace_subset_convexHull a hma⟩
    have hbe := hfull₂ b hb _ he ⟨m, hm, openFace_subset_convexHull b hmb⟩
    have hxe : x ∈ convexHull ℝ (↑({x, q} : Finset E) : Set E) :=
      subset_convexHull ℝ _ (by simp)
    have hqe : q ∈ convexHull ℝ (↑({x, q} : Finset E) : Set E) :=
      subset_convexHull ℝ _ (by simp)
    have hsa := face_subset_of_mem hs ha hxs (hae hxe)
    have htb := face_subset_of_mem ht hb hxt (hbe hxe)
    -- the edge gives the two faces a common direction
    have hpos : 0 < finrank ℝ ↥(vectorSpan ℝ (a : Set E) ⊓ vectorSpan ℝ (b : Set E)) := by
      refine Nat.pos_of_ne_zero fun h0 => hqx ?_
      have h := Submodule.finrank_eq_zero.1 h0
      have hmem : q - x ∈ vectorSpan ℝ (a : Set E) ⊓ vectorSpan ℝ (b : Set E) :=
        Submodule.mem_inf.2 ⟨sub_mem_vectorSpan_of_mem_convexHull (hae hqe) (hae hxe),
          sub_mem_vectorSpan_of_mem_convexHull (hbe hqe) (hbe hxe)⟩
      rw [h, Submodule.mem_bot, sub_eq_zero] at hmem
      exact hmem
    have := hinf a ha b hb hsa htb
    have := hle₁ a ha
    have := hle₂ b hb
    refine ⟨a, (hA a).2 ⟨ha, hsa, by omega⟩, b, (hB b).2 ⟨hb, htb, by omega⟩, hae hqe, hbe hqe,
      fun a' ha' b' hb' hqa hqb => ⟨?_, ?_⟩⟩
    · obtain ⟨ha', hsa', hca⟩ := (hA a').1 ha'
      have hmm : m ∈ convexHull ℝ (a' : Set E) := convexHull_min
        (by simp [Set.insert_subset_iff, hqa,
          convexHull_mono (Finset.coe_subset.2 hsa') (openFace_subset_convexHull s hxs)])
        (convex_convexHull ℝ _) (openFace_subset_convexHull _ hm)
      exact (Finset.eq_of_subset_of_card_le (face_subset_of_mem ha ha' hma hmm) (by omega)).symm
    · obtain ⟨hb', htb', hcb⟩ := (hB b').1 hb'
      have hmm : m ∈ convexHull ℝ (b' : Set E) := convexHull_min
        (by simp [Set.insert_subset_iff, hqb,
          convexHull_mono (Finset.coe_subset.2 htb') (openFace_subset_convexHull t hxt)])
        (convex_convexHull ℝ _) (openFace_subset_convexHull _ hm)
      exact (Finset.eq_of_subset_of_card_le (face_subset_of_mem hb hb' hmb hmm) (by omega)).symm
  -- and each pair holds its share
  let N' : Finset E × Finset E → Finset E := fun p => N.filter fun q =>
    q ∈ convexHull ℝ (p.1 : Set E) ∧ q ∈ convexHull ℝ (p.2 : Set E)
  have hshare : ∀ p ∈ A ×ˢ B, (N' p).card = if s.card + t.card = 6 then 2 else 1 := by
    rintro ⟨a, b⟩ hp
    obtain ⟨haA, hbB⟩ := Finset.mem_product.1 hp
    obtain ⟨ha, hsa, hca⟩ := (hA a).1 haA
    obtain ⟨hb, htb, hcb⟩ := (hB b).1 hbB
    set J := convexHull ℝ (a : Set E) ∩ convexHull ℝ (b : Set E)
    have hJK : J ⊆ K.space := fun y hy => hspace ▸ K₁.convexHull_subset_space ha hy.1
    have hJfull : ∀ r ∈ K.faces, (openFace r ∩ J).Nonempty →
        convexHull ℝ (r : Set E) ⊆ J := fun r hr ⟨y, hy, hya, hyb⟩ =>
      subset_inter (hfull₁ a ha r hr ⟨y, hy, hya⟩) (hfull₂ b hb r hr ⟨y, hy, hyb⟩)
    have hN' : ∀ q, q ∈ N' (a, b) ↔ q ≠ x ∧ ({x, q} : Finset E) ∈ K.faces ∧ q ∈ J := by
      intro q
      simp only [N', Finset.mem_filter, hN]
      refine ⟨fun ⟨⟨h₁, h₂, _⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂, ?_⟩, h₃⟩⟩
      refine fun y hy => K₂.convexHull_subset_space hb (convexHull_min ?_ (convex_convexHull ℝ _)
        (openFace_subset_convexHull _ hy))
      simp [Set.insert_subset_iff, h₃.2,
        convexHull_mono (Finset.coe_subset.2 htb) (openFace_subset_convexHull t hxt)]
    have hsle := hle₁ s hs
    have htle := hle₂ t ht
    have hone : finrank ℝ ↥(vectorSpan ℝ (a : Set E) ⊓ vectorSpan ℝ (b : Set E)) = 1 := by
      have := hinf a ha b hb hsa htb
      omega
    have hdrop : s.card + t.card ≠ 6 →
        vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) = ⊥ := fun h6 => by
      have := hinf s hs t ht subset_rfl subset_rfl
      exact Submodule.finrank_eq_zero.1 (by omega)
    split_ifs with h6
    · obtain rfl : s = a := Finset.eq_of_subset_of_card_le hsa (by omega)
      obtain rfl : t = b := Finset.eq_of_subset_of_card_le htb (by omega)
      obtain ⟨u, hu, hline, hmem⟩ := exists_line_of_transversal hxs hxt hone
      obtain ⟨q, r, hqr, h⟩ := exists_edges_of_line hK hx hJK hJfull hline hu hmem
      rw [show N' (s, t) = {q, r} by ext z; rw [hN', h]; simp, Finset.card_pair hqr]
    · obtain ⟨u, hu, hray, hmem⟩ : ∃ u : E, u ≠ 0 ∧
          (∀ y ∈ J, ∃ e : ℝ, 0 ≤ e ∧ y = x + e • u) ∧
          ∀ᶠ e in nhdsWithin (0 : ℝ) (Ici 0), x + e • u ∈ J := by
        by_cases h3 : s.card = 3
        · obtain rfl : s = a := Finset.eq_of_subset_of_card_le hsa (by omega)
          obtain ⟨p, hpt, hpb⟩ := Finset.exists_eq_insert_iff.2 ⟨htb, by omega⟩
          subst hpb
          exact exists_ray_of_transversal (K₂.indep hb) hpt hxs hxt (hdrop h6) hone
        · obtain rfl : t = b := Finset.eq_of_subset_of_card_le htb (by omega)
          obtain ⟨p, hps, hpa⟩ := Finset.exists_eq_insert_iff.2 ⟨hsa, by omega⟩
          subst hpa
          obtain ⟨u, hu, hray, hmem⟩ := exists_ray_of_transversal (K₁.indep ha) hps hxt hxs
            (by rw [inf_comm]; exact hdrop h6) (by rw [inf_comm]; exact hone)
          exact ⟨u, hu, fun y hy => hray y hy.symm, hmem.mono fun e he => he.symm⟩
      obtain ⟨q, h⟩ := exists_edge_of_ray hK hx hJK hJfull hray hu hmem
      rw [show N' (a, b) = {q} by ext z; rw [hN', h]; simp, Finset.card_singleton]
  have hunion : N = (A ×ˢ B).biUnion N' := by
    ext q
    simp only [Finset.mem_biUnion, N', Finset.mem_filter, Finset.mem_product, Prod.exists]
    refine ⟨fun hq => ?_, fun ⟨_, _, _, hq, _⟩ => hq⟩
    obtain ⟨a, ha, b, hb, hqa, hqb, -⟩ := hpair q hq
    exact ⟨a, b, ⟨ha, hb⟩, hq, hqa, hqb⟩
  have hdisj : ((A ×ˢ B : Finset _) : Set (Finset E × Finset E)).PairwiseDisjoint N' := by
    intro p hp p' hp' hne
    refine Finset.disjoint_left.2 fun q hq hq' => hne ?_
    simp only [N', Finset.mem_filter] at hq hq'
    obtain ⟨a, -, b, -, -, -, huniq⟩ := hpair q hq.1
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
    obtain ⟨h₁', h₂'⟩ := Finset.mem_product.1 hp'
    obtain ⟨e₁, e₂⟩ := huniq _ h₁ _ h₂ hq.2.1 hq.2.2
    obtain ⟨e₁', e₂'⟩ := huniq _ h₁' _ h₂' hq'.2.1 hq'.2.2
    exact Prod.ext (e₁.trans e₁'.symm) (e₂.trans e₂'.symm)
  rw [hunion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hshare, Finset.sum_const,
    smul_eq_mul, Finset.card_product]

end Canon
