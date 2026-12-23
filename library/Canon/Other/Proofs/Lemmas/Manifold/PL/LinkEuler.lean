import Canon.Other.Proofs.Lemmas.Manifold.PL.EulerStar
import Canon.Other.Proofs.Lemmas.Manifold.PL.LinkSurface

/-!
# The Euler characteristic of a vertex link

In a three-dimensional polyhedral manifold the link of a vertex has Euler characteristic two
inside and one on the boundary.
-/

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} {U : Set E} {f : E → Fin 3 → ℝ} {v : E}

open Classical in
/-- The link of a vertex has Euler characteristic two inside and one on the boundary. -/
theorem eulerChar_linkTriangles (hK : K.faces.Finite) (hf : IsPLChartOn 3 K.space U f)
    (hv : {v} ∈ K.faces) (hvU : v ∈ U) :
    TriangleSurface.eulerChar (linkTriangles hK v) =
      if v ∈ plBoundary 3 K.space then 1 else 2 := by
  have hvo : v ∈ openFace ({v} : Finset E) := by rw [openFace_singleton]; rfl
  let T := hK.toFinset.filter (v ∈ ·)
  have hT : ∀ {t}, t ∈ T ↔ t ∈ K.faces ∧ v ∈ t := by simp [T]
  -- the faces of the link in each dimension are those at the vertex without it
  have hlink : ∀ k : ℕ, k < 3 →
      ((T.filter fun t ↦ t.card = k + 2).image (·.erase v)) =
        (linkTriangles hK v).biUnion (·.powersetCard (k + 1)) := by
    intro k hk
    ext q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard, hT]
    constructor
    · rintro ⟨t, ⟨⟨ht, hvt⟩, htc⟩, rfl⟩
      obtain ⟨u, hu, htu⟩ := exists_facet_superset hK ht
      have huc := card_facet hK hf hvo hvU hu
        ((Finset.singleton_subset_iff.2 hvt).trans htu)
      refine ⟨u.erase v, (mem_linkTriangles hK).2 ⟨Finset.notMem_erase v u,
        by rw [Finset.insert_erase (htu hvt)]; exact hu.1, ?_⟩, Finset.erase_subset_erase v htu, ?_⟩
      · rw [Finset.card_erase_of_mem (htu hvt), huc]
      · rw [Finset.card_erase_of_mem hvt, htc]; omega
    · rintro ⟨u, hu, hqu, hqc⟩
      obtain ⟨hvu, huf, -⟩ := (mem_linkTriangles hK).1 hu
      have hvq : v ∉ q := fun h ↦ hvu (hqu h)
      refine ⟨insert v q, ⟨⟨K.down_closed huf (Finset.insert_subset_insert v hqu)
        (Finset.insert_nonempty v q), Finset.mem_insert_self v q⟩, ?_⟩, Finset.erase_insert hvq⟩
      rw [Finset.card_insert_of_notMem hvq, hqc]
  have hcount : ∀ k : ℕ, k < 3 → ((linkTriangles hK v).biUnion (·.powersetCard (k + 1))).card =
      (T.filter fun t ↦ t.card = k + 2).card := by
    intro k hk
    rw [← hlink k hk, Finset.card_image_of_injOn]
    intro a ha b hb hab
    have ha' := (hT.1 (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1).2
    have hb' := (hT.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).1).2
    rw [← Finset.insert_erase ha', ← Finset.insert_erase hb']
    exact congrArg (insert v) hab
  have h0 : (linkTriangles hK v).biUnion (·.powersetCard 1) =
      (TriangleSurface.vertices (linkTriangles hK v)).map ⟨_, Finset.singleton_injective⟩ := by
    ext q
    simp only [TriangleSurface.vertices, Finset.mem_biUnion, Finset.mem_powersetCard,
      Finset.card_eq_one, Finset.mem_map, Function.Embedding.coeFn_mk, id]
    constructor
    · rintro ⟨u, hu, hqu, a, rfl⟩
      exact ⟨a, ⟨u, hu, Finset.singleton_subset_iff.1 hqu⟩, rfl⟩
    · rintro ⟨a, ⟨u, hu, hau⟩, rfl⟩
      exact ⟨u, hu, Finset.singleton_subset_iff.2 hau, a, rfl⟩
  have h2 : (linkTriangles hK v).biUnion (·.powersetCard 3) = linkTriangles hK v := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
    constructor
    · rintro ⟨u, hu, hqu, hqc⟩
      rwa [Finset.eq_of_subset_of_card_le hqu
        (by rw [hqc, ((mem_linkTriangles hK).1 hu).2.2])]
    · exact fun hq ↦ ⟨q, hq, subset_rfl, ((mem_linkTriangles hK).1 hq).2.2⟩
  have hV := hcount 0 (by norm_num)
  rw [h0, Finset.card_map] at hV
  have hF := hcount 2 (by norm_num)
  rw [h2] at hF
  have hone : T.filter (fun t ↦ t.card = 1) = {{v}} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2
      ⟨hT.2 ⟨hv, Finset.mem_singleton_self v⟩, Finset.card_singleton v⟩, fun t ht ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 ht).2
    rw [Finset.mem_singleton.1 (hT.1 (Finset.mem_filter.1 ht).1).2]
  have hrange : ∀ t ∈ T, t.card ∈ Finset.Icc 1 4 := fun t ht ↦ by
    obtain ⟨htf, hvt⟩ := hT.1 ht
    exact Finset.mem_Icc.2 ⟨Finset.card_pos.2 ⟨v, hvt⟩,
      card_le hK hf hvo hvU htf (Finset.singleton_subset_iff.2 hvt)⟩
  have hsum := euler_star_eq hK hf hv hvo hvU
  simp only [Finset.singleton_subset_iff] at hsum
  rw [← Finset.sum_fiberwise_of_maps_to hrange,
    Finset.sum_congr rfl (fun k _ ↦ Finset.sum_congr rfl fun t ht ↦ by
      rw [(Finset.mem_filter.1 ht).2])] at hsum
  simp only [Finset.sum_const, show Finset.Icc 1 4 = {1, 2, 3, 4} from rfl] at hsum
  simp [hone] at hsum
  rw [TriangleSurface.eulerChar, hV, hF, show TriangleSurface.edges (linkTriangles hK v) =
    (linkTriangles hK v).biUnion (·.powersetCard (1 + 1)) from rfl, hcount 1 (by norm_num)]
  split_ifs at hsum ⊢ <;> push_cast at hsum ⊢ <;> linarith

end Canon
