import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Acyclic
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Tetrahedra
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Cycles on the boundary of an acyclic set of tetrahedra

In a set of tetrahedra with the local structure of a three-manifold, the triangles of a single
tetrahedron form a closed surface. When the vertex links are spheres or discs and every edge
cocycle mod 2 is a coboundary, every cycle of edges on that surface separates it: a sum of
triangles with that cycle as boundary is made from a chain of triangles in the whole, whose dual
cocycle on tetrahedra is a coboundary as it is one at each vertex.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {Q : Finset (Finset α)} {v : α} {e u : Finset α}

/-- The triangles of a single member. -/
def boundaryTriangles (Q : Finset (Finset α)) : Finset (Finset α) :=
  (Q.biUnion fun q => q.powersetCard 3).filter fun u => degree Q u = 1

/-- The links of the vertices are spheres or discs. -/
def HasVertexLinks (Q : Finset (Finset α)) : Prop :=
  ∀ v ∈ vertices Q,
    IsSurface ((Q.filter (v ∈ ·)).image (·.erase v)) ∧
    IsConnected ((Q.filter (v ∈ ·)).image (·.erase v)) ∧
    eulerChar ((Q.filter (v ∈ ·)).image (·.erase v)) =
      if (boundary ((Q.filter (v ∈ ·)).image (·.erase v))).Nonempty then 1 else 2

/-- Every cocycle mod 2 on the edges is a coboundary. -/
def EdgeCocyclesAreCoboundaries (Q : Finset (Finset α)) : Prop :=
  ∀ c : α → α → ZMod 2, (∀ q ∈ Q, ∀ x ∈ q, ∀ y ∈ q, ∀ z ∈ q, c x y + c y z = c x z) →
    ∃ φ : α → ZMod 2, ∀ q ∈ Q, ∀ x ∈ q, ∀ y ∈ q, c x y = φ x + φ y

/-- Membership among the triangles of a single member. -/
theorem mem_boundaryTriangles : u ∈ boundaryTriangles Q ↔ u.card = 3 ∧ degree Q u = 1 := by
  simp only [boundaryTriangles, mem_filter, mem_biUnion, mem_powersetCard]
  refine ⟨fun h => ⟨h.1.choose_spec.2.2, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (Q.filter (u ⊆ ·)).card by rw [← degree, h.2]; simp)
  exact ⟨q, (mem_filter.1 hq).1, (mem_filter.1 hq).2, h.1⟩

/-- A link edge has the degree of its triangle. -/
theorem degree_link (hv : v ∉ e) :
    degree ((Q.filter (v ∈ ·)).image (·.erase v)) e = degree Q (insert v e) := by
  rw [degree, filter_image, card_image_of_injOn]
  · refine congrArg card ?_
    ext q
    simp only [mem_filter, insert_subset_iff]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.trans (erase_subset v q)⟩,
      fun h => ⟨⟨h.1, h.2.1⟩, fun x hx => mem_erase.2 ⟨fun he => hv (he ▸ hx), h.2.2 hx⟩⟩⟩
  · intro a ha b hb hab
    rw [← insert_erase (mem_filter.1 (mem_filter.1 (mem_coe.1 ha)).1).2,
      ← insert_erase (mem_filter.1 (mem_filter.1 (mem_coe.1 hb)).1).2]
    exact congrArg (insert v) hab

/-- The edges of a link are the triangles at the vertex without it. -/
theorem mem_edges_link : e ∈ edges ((Q.filter (v ∈ ·)).image (·.erase v)) ↔
    v ∉ e ∧ e.card = 2 ∧ ∃ q ∈ Q, insert v e ⊆ q := by
  simp only [mem_edges, mem_image, mem_filter]
  constructor
  · rintro ⟨hc, t, ⟨q, ⟨hq, hvq⟩, rfl⟩, het⟩
    exact ⟨fun h => (mem_erase.1 (het h)).1 rfl, hc, q, hq,
      insert_subset hvq (het.trans (erase_subset v q))⟩
  · rintro ⟨hv, hc, q, hq, hsub⟩
    exact ⟨hc, _, ⟨q, ⟨hq, hsub (mem_insert_self v e)⟩, rfl⟩, fun x hx =>
      mem_erase.2 ⟨fun h => hv (h ▸ hx), hsub (mem_insert_of_mem hx)⟩⟩

/-- The triangles of a single member form a closed surface. -/
theorem isSurface_boundaryTriangles (hQ : IsThreeManifoldComplex Q) (hlink : HasVertexLinks Q) :
    IsSurface (boundaryTriangles Q) ∧ boundary (boundaryTriangles Q) = ∅ := by
  have htwo : ∀ e ∈ edges (boundaryTriangles Q), degree (boundaryTriangles Q) e = 2 := by
    intro e he
    obtain ⟨hc, u, hu, heu⟩ := mem_edges.1 he
    obtain ⟨hu3, hd⟩ := mem_boundaryTriangles.1 hu
    obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (Q.filter (u ⊆ ·)).card by rw [← degree, hd]; simp)
    have h := hQ.card_boundary_triangles_at hc (mem_simplices.2 ⟨card_pos.1 (by omega), q,
      (mem_filter.1 hq).1, heu.trans (mem_filter.1 hq).2⟩) ⟨u, hu3, heu, hd⟩
    rwa [degree, boundaryTriangles, filter_comm]
  refine ⟨⟨fun u hu => (mem_boundaryTriangles.1 hu).1, fun e he => (htwo e he).le, ?_⟩,
    filter_eq_empty_iff.2 fun e he h => by rw [htwo e he] at h; omega⟩
  intro v s hs hvs t ht hvt
  classical
  set L := (Q.filter (v ∈ ·)).image (·.erase v) with hL
  have hrim : ∀ u ∈ boundaryTriangles Q, v ∈ u → u.erase v ∈ boundary L := by
    intro u hu hvu
    obtain ⟨hu3, hd⟩ := mem_boundaryTriangles.1 hu
    obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (Q.filter (u ⊆ ·)).card by rw [← degree, hd]; simp)
    refine mem_boundary.2 ⟨mem_edges_link.2 ⟨notMem_erase v u,
      by rw [card_erase_of_mem hvu, hu3], q, (mem_filter.1 hq).1,
      by rw [insert_erase hvu]; exact (mem_filter.1 hq).2⟩, ?_⟩
    rw [hL, degree_link (notMem_erase v u), insert_erase hvu, hd]
  have hvQ : v ∈ vertices Q := by
    obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (Q.filter (s ⊆ ·)).card by
      rw [← degree, (mem_boundaryTriangles.1 hs).2]; simp)
    exact mem_vertices.2 ⟨q, (mem_filter.1 hq).1, (mem_filter.1 hq).2 hvs⟩
  obtain ⟨hLs, hLc, hLχ⟩ := hlink v hvQ
  have hb : (boundary L).Nonempty := ⟨_, hrim s hs hvs⟩
  have hdisc : IsDisc L := ⟨hLs, hLc, hb, hLχ.trans (if_pos hb)⟩
  let Reach := fun w => ∃ u ∈ boundaryTriangles Q, v ∈ u ∧ w ∈ u.erase v ∧
    Relation.ReflTransGen (Adj (boundaryTriangles Q) (v ∈ ·)) s u
  have hstep : ∀ u ∈ boundaryTriangles Q, ∀ u' ∈ boundaryTriangles Q, v ∈ u → v ∈ u' →
      ∀ w, w ∈ u.erase v → w ∈ u' → Adj (boundaryTriangles Q) (v ∈ ·) u u' := by
    intro u hu u' hu' hvu hvu' w hw hwu'
    obtain ⟨hwv, hwu⟩ := mem_erase.1 hw
    exact ⟨hu, hu', {v, w}, mem_edges.2 ⟨card_pair hwv.symm, u, hu,
      by simp [insert_subset_iff, hvu, hwu]⟩, mem_insert_self v {w},
      by simp [insert_subset_iff, hvu, hwu], by simp [insert_subset_iff, hvu', hwu']⟩
  have hall : (vertices (boundary L)).filter Reach = vertices (boundary L) := by
    refine hdisc.eq_vertices_boundary (filter_subset _ _) (fun f hf a ha b hb haR => ?_) ?_
    · refine mem_filter.2 ⟨mem_vertices.2 ⟨f, hf, hb⟩, ?_⟩
      obtain ⟨u, hu, hvu, hau, hsu⟩ := (mem_filter.1 haR).2
      obtain ⟨hfe, hfd⟩ := mem_boundary.1 hf
      obtain ⟨hvf, hfc, q, hq, hsub⟩ := mem_edges_link.1 hfe
      rw [hL, degree_link hvf] at hfd
      have hu' : insert v f ∈ boundaryTriangles Q :=
        mem_boundaryTriangles.2 ⟨by rw [card_insert_of_notMem hvf, hfc], hfd⟩
      exact ⟨insert v f, hu', mem_insert_self v f, by rw [erase_insert hvf]; exact hb,
        hsu.tail (hstep u hu _ hu' hvu (mem_insert_self v f) a hau (mem_insert_of_mem ha))⟩
    · obtain ⟨a, ha⟩ := card_pos.1 (show 0 < (s.erase v).card by
        rw [card_erase_of_mem hvs, (mem_boundaryTriangles.1 hs).1]; norm_num)
      exact ⟨a, mem_filter.2 ⟨mem_vertices.2 ⟨_, hrim s hs hvs, ha⟩, s, hs, hvs, ha, .refl⟩⟩
  obtain ⟨w, hw⟩ := card_pos.1 (show 0 < (t.erase v).card by
    rw [card_erase_of_mem hvt, (mem_boundaryTriangles.1 ht).1]; norm_num)
  have hmem : w ∈ (vertices (boundary L)).filter Reach :=
    hall.symm ▸ mem_vertices.2 ⟨_, hrim t ht hvt, hw⟩
  obtain ⟨u, hu, hvu, hwu, hsu⟩ := (mem_filter.1 hmem).2
  exact hsu.tail (hstep u hu t ht hvu hvt w hwu (mem_of_mem_erase hw))

/-- When edge cocycles are coboundaries, every cycle of edges bounds a chain of triangles. -/
theorem isAcyclic_triangles (hH : EdgeCocyclesAreCoboundaries Q) :
    IsAcyclic (Q.biUnion fun q => q.powersetCard 3) := by
  set T := Q.biUnion fun q => q.powersetCard 3 with hT
  intro c hc
  let d : (T → ZMod 2) →ₗ[ZMod 2] (edges T → ZMod 2) :=
    { toFun := fun R e => ∑ t : T, if e.1 ⊆ t.1 then R t else 0
      map_add' := fun R S => by ext e; simp [← sum_add_distrib, ite_add_ite]
      map_smul' := fun r R => by ext e; simp [mul_sum] }
  by_cases hmem : (fun e : edges T => c e.1) ∈ LinearMap.range d
  · obtain ⟨R, hR⟩ := hmem
    refine ⟨fun t => if h : t ∈ T then R ⟨t, h⟩ else 0, fun e he => ?_⟩
    rw [← congrFun hR ⟨e, he⟩]
    simp only [coboundary, sum_filter, d, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← sum_coe_sort T]
    exact sum_congr rfl fun t _ => by simp [t.2]
  obtain ⟨f, hfc, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hmem inferInstance
  refine absurd ?_ hfc
  let F : Finset α → ZMod 2 := fun e => if h : e ∈ edges T then f (Pi.single ⟨e, h⟩ 1) else 0
  have hfx : ∀ x : edges T → ZMod 2, f x = ∑ e : edges T, x e * F e.1 := fun x => by
    conv_lhs => rw [← univ_sum_single x]
    rw [map_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [show F e.1 = f (Pi.single e 1) by simp [F, e.2],
      show (Pi.single e (x e) : edges T → ZMod 2) = x e • Pi.single e 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  have hzero : ∀ t ∈ T, ∑ e ∈ (edges T).filter (· ⊆ t), F e = 0 := fun t ht => by
    have h0 : f (d (Pi.single ⟨t, ht⟩ 1)) = 0 :=
      (Submodule.eq_bot_iff _).1 hf _ ⟨_, LinearMap.mem_range_self d _, rfl⟩
    rw [hfx] at h0
    rw [← h0, sum_filter, ← sum_coe_sort (edges T)]
    refine sum_congr rfl fun e _ => ?_
    simp only [d, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (⟨t, ht⟩ : T) (fun b _ hb => by simp [hb])
      (fun h => absurd (mem_univ _) h)]
    simp
  let b : α → α → ZMod 2 := fun x y => if x = y then 0 else F {x, y}
  have hb : ∀ q ∈ Q, ∀ x ∈ q, ∀ y ∈ q, ∀ z ∈ q, b x y + b y z = b x z := by
    intro q hq x hx y hy z hz
    rcases eq_or_ne x y with rfl | hxy
    · simp [b]
    rcases eq_or_ne y z with rfl | hyz
    · simp [b]
    rcases eq_or_ne x z with rfl | hxz
    · simp [b, hxy, hyz, Finset.pair_comm y x, CharTwo.add_self_eq_zero]
    have ht : ({x, y, z} : Finset α) ∈ T := by
      simp only [hT, mem_biUnion, mem_powersetCard]
      exact ⟨q, hq, by simp [insert_subset_iff, hx, hy, hz],
        card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩⟩
    have hset : (edges T).filter (· ⊆ {x, y, z}) = {{x, y}, {y, z}, {x, z}} := by
      ext e
      simp only [mem_filter, mem_edges, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨hc, -⟩, hsub⟩
        obtain ⟨a, a', haa, rfl⟩ := card_eq_two.1 hc
        simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton] at hsub
        grind
      · rintro (rfl | rfl | rfl) <;>
          exact ⟨⟨card_pair (by assumption), _, ht, by simp [insert_subset_iff]⟩,
            by simp [insert_subset_iff]⟩
    have hne : ∀ {a b c d : α}, a ∈ ({c, d} : Finset α) → b ∈ ({c, d} : Finset α) → a ≠ b →
        ({a, b} : Finset α) = {c, d} := fun ha hb hab =>
      eq_of_subset_of_card_le (by simp [insert_subset_iff, ha, hb])
        (card_le_two.trans (card_pair hab).ge)
    have h := hzero _ ht
    have h1 : ({x, y} : Finset α) ∉ ({{y, z}, {x, z}} : Finset (Finset α)) := by
      simp only [mem_insert, mem_singleton, not_or]
      constructor <;> intro he
      · have : x ∈ ({y, z} : Finset α) := he ▸ by simp
        simp [hxy, hxz] at this
      · have : y ∈ ({x, z} : Finset α) := he ▸ by simp
        simp [hxy.symm, hyz] at this
    have h2 : ({y, z} : Finset α) ≠ {x, z} := fun he => by
      have : y ∈ ({x, z} : Finset α) := he ▸ by simp
      simp [hxy.symm, hyz] at this
    rw [hset, sum_insert h1, sum_pair h2, ← add_assoc] at h
    simp only [b, if_neg hxy, if_neg hyz, if_neg hxz]
    exact CharTwo.add_eq_zero.1 h
  obtain ⟨φ, hφ⟩ := hH b hb
  rw [hfx, sum_coe_sort (edges T) fun e => c e * F e]
  have hF : ∀ e ∈ edges T, F e = ∑ v ∈ e, φ v := by
    intro e he
    obtain ⟨hec, t, ht, het⟩ := mem_edges.1 he
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hec
    simp only [hT, mem_biUnion, mem_powersetCard] at ht
    obtain ⟨q, hq, htq, -⟩ := ht
    have := hφ q hq x (htq (het (by simp))) y (htq (het (by simp)))
    simpa [b, hxy] using this
  rw [sum_congr rfl fun e he => by rw [hF e he, mul_sum],
    sum_comm' (t' := vertices (edges T)) (s' := fun v => (edges T).filter (v ∈ ·))]
  · refine sum_eq_zero fun v _ => ?_
    rw [← sum_mul, show ∑ e ∈ (edges T).filter (v ∈ ·), c e = 0 from hc v, zero_mul]
  · intro e v
    simp only [mem_filter, mem_vertices]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, e, h.1, h.2⟩, fun h => h.1⟩

/-- A dual cocycle on the tetrahedra at a vertex is a coboundary there. -/
theorem exists_dual_coboundary_at (hlink : HasVertexLinks Q)
    (C : Finset α → ZMod 2)
    (hC : ∀ e : Finset α, e.card = 2 → e ∈ simplices Q → ¬ IsBoundaryFace Q e →
      coboundary (Q.biUnion fun q => q.powersetCard 3) C e = 0) (v : α) :
    ∃ D : Finset α → ZMod 2, ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ∀ u, u.card = 3 → v ∈ u → u ⊆ q →
      u ⊆ q' → D q + D q' = C u := by
  by_cases hv : v ∈ vertices Q
  swap
  · exact ⟨0, fun q hq _ _ _ u _ hvu huq _ => absurd (mem_vertices.2 ⟨q, hq, huq hvu⟩) hv⟩
  obtain ⟨hLs, hLc, hLχ⟩ := hlink v hv
  set L := (Q.filter (v ∈ ·)).image (·.erase v) with hL
  obtain ⟨R, hR⟩ := (exists_coboundary_eq hLs.card_eq hLs.degree_le hLc hLχ).1
    (fun e => C (insert v e)) fun w hw => by
      obtain ⟨hwv, hwb⟩ := mem_sdiff.1 hw
      obtain ⟨f, hf, hwf⟩ := mem_vertices.1 hwv
      obtain ⟨q, hqv, rfl⟩ := mem_image.1 hf
      obtain ⟨hq, hvq⟩ := mem_filter.1 hqv
      obtain ⟨hne, hwq⟩ := mem_erase.1 hwf
      have he2 : ({v, w} : Finset α).card = 2 := card_pair hne.symm
      have heQ : ({v, w} : Finset α) ∈ simplices Q :=
        mem_simplices.2 ⟨insert_nonempty v {w}, q, hq, by simp [insert_subset_iff, hvq, hwq]⟩
      have hnb : ¬ IsBoundaryFace Q {v, w} := by
        rintro ⟨u, hu, heu, hd⟩
        simp only [insert_subset_iff, singleton_subset_iff] at heu
        refine hwb (mem_vertices.2 ⟨u.erase v, mem_boundary.2 ⟨?_, ?_⟩,
          mem_erase.2 ⟨hne, heu.2⟩⟩)
        · obtain ⟨r, hr⟩ := card_pos.1 (show 0 < (Q.filter (u ⊆ ·)).card by
            rw [← degree, hd]; simp)
          exact mem_edges_link.2 ⟨notMem_erase v u, by rw [card_erase_of_mem heu.1, hu], r,
            (mem_filter.1 hr).1, by rw [insert_erase heu.1]; exact (mem_filter.1 hr).2⟩
        · rw [degree_link (notMem_erase v u), insert_erase heu.1, hd]
      rw [← hC {v, w} he2 heQ hnb, edgeSum, coboundary]
      refine sum_bij (fun f _ => insert v f) ?_ ?_ ?_ fun _ _ => rfl
      · intro f hf
        rw [mem_filter] at hf
        obtain ⟨hvf, hfc, r, hr, hsub⟩ := mem_edges_link.1 (mem_sdiff.1 hf.1).1
        simp only [mem_filter, mem_biUnion, mem_powersetCard]
        exact ⟨⟨r, hr, hsub, by rw [card_insert_of_notMem hvf, hfc]⟩,
          by simp [insert_subset_iff, hf.2]⟩
      · intro f hf f' hf' he
        rw [mem_filter] at hf hf'
        rw [← erase_insert (mem_edges_link.1 (mem_sdiff.1 hf.1).1).1, he,
          erase_insert (mem_edges_link.1 (mem_sdiff.1 hf'.1).1).1]
      · intro u hu
        simp only [mem_filter, mem_biUnion, mem_powersetCard] at hu
        obtain ⟨⟨r, hr, hur, hu3⟩, hsub⟩ := hu
        simp only [insert_subset_iff, singleton_subset_iff] at hsub
        have hwu : w ∈ u.erase v := mem_erase.2 ⟨hne, hsub.2⟩
        refine ⟨u.erase v, mem_filter.2 ⟨?_, hwu⟩, insert_erase hsub.1⟩
        exact mem_interior_of_mem (mem_edges_link.2 ⟨notMem_erase v u,
          by rw [card_erase_of_mem hsub.1, hu3], r, hr, by rwa [insert_erase hsub.1]⟩) hwu hwb
  refine ⟨fun q => R (q.erase v), fun q hq q' hq' hne u hu3 hvu huq huq' => ?_⟩
  have hmem : ∀ r ∈ Q, u ⊆ r → r.erase v ∈ L := fun r hr hur =>
    mem_image_of_mem _ (mem_filter.2 ⟨hr, hur hvu⟩)
  have hne' : q.erase v ≠ q'.erase v := fun he => hne (by
    rw [← insert_erase (huq hvu), he, insert_erase (huq' hvu)])
  have hi : u.erase v ∈ interior L := mem_interior_of_ne (hmem q hq huq) (hmem q' hq' huq')
    (erase_subset_erase v huq) (erase_subset_erase v huq') hne'
    (by rw [card_erase_of_mem hvu, hu3])
  have h := hR _ hi
  have hpair : L.filter (u.erase v ⊆ ·) = {q.erase v, q'.erase v} := by
    refine (eq_of_subset_of_card_le ?_ ((hLs.degree_le _ (mem_sdiff.1 hi).1).trans
      (card_pair hne').ge)).symm
    simp [insert_subset_iff, hmem q hq huq, hmem q' hq' huq', erase_subset_erase v huq,
      erase_subset_erase v huq']
  rw [coboundary, hpair, sum_pair hne', insert_erase hvu] at h
  exact h

/-- When edge cocycles are coboundaries and the links are spheres or discs, every cycle on the
surface of boundary triangles separates it. -/
theorem isAcyclic_boundaryTriangles (hQ : IsThreeManifoldComplex Q) (hlink : HasVertexLinks Q)
    (hH : EdgeCocyclesAreCoboundaries Q) : IsAcyclic (boundaryTriangles Q) := by
  classical
  intro c hc
  set T := Q.biUnion fun q => q.powersetCard 3 with hT
  have hBT : boundaryTriangles Q ⊆ T := filter_subset _ _
  set z : Finset α → ZMod 2 := fun e => if e ∈ edges (boundaryTriangles Q) then c e else 0
  have hz : ∀ v, edgeSum (edges T) z v = 0 := fun v => by
    rw [← hc v, edgeSum, edgeSum, sum_filter, sum_filter,
      ← sum_subset (edges_mono hBT) fun e _ he => by simp [z, he]]
    exact sum_congr rfl fun e he => by simp [z, he]
  obtain ⟨C, hC⟩ := isAcyclic_triangles hH z hz
  have hbd : ∀ e ∈ edges (boundaryTriangles Q), IsBoundaryFace Q e := fun e he => by
    obtain ⟨-, u, hu, heu⟩ := mem_edges.1 he
    exact ⟨u, (mem_boundaryTriangles.1 hu).1, heu, (mem_boundaryTriangles.1 hu).2⟩
  have hCint : ∀ e : Finset α, e.card = 2 → e ∈ simplices Q → ¬ IsBoundaryFace Q e →
      coboundary T C e = 0 := by
    intro e he hes hnb
    obtain ⟨-, q, hq, heq⟩ := mem_simplices.1 hes
    obtain ⟨u, hu⟩ := card_pos.1 (show 0 < ((q.powersetCard 3).filter (e ⊆ ·)).card by
      rw [card_triangles_at (hQ.card_eq q hq) he heq]; norm_num)
    have heT : e ∈ edges T := mem_edges.2
      ⟨he, u, mem_biUnion.2 ⟨q, hq, (mem_filter.1 hu).1⟩, (mem_filter.1 hu).2⟩
    rw [hC e heT]
    exact if_neg fun h => hnb (hbd e h)
  choose D hD using exists_dual_coboundary_at hlink C hCint
  let b : α → α → ZMod 2 := fun x y =>
    if h : ∃ q ∈ Q, x ∈ q ∧ y ∈ q then D x h.choose + D y h.choose else 0
  have hb : ∀ q ∈ Q, ∀ x ∈ q, ∀ y ∈ q, b x y = D x q + D y q := by
    intro q hq x hx y hy
    have h : ∃ r ∈ Q, x ∈ r ∧ y ∈ r := ⟨q, hq, hx, hy⟩
    simp only [b, dif_pos h]
    obtain ⟨hr, hxr, hyr⟩ := h.choose_spec
    rcases eq_or_ne x y with rfl | hxy
    · rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
    generalize h.choose = r at hr hxr hyr ⊢
    have hp := hQ.star_connected {x, y} (insert_nonempty x {y}) card_le_two r hr
      (by simp [insert_subset_iff, hxr, hyr]) q hq (by simp [insert_subset_iff, hx, hy])
    clear hq hx hy h
    induction hp with
    | refl => rfl
    | @tail a a' _ haa ih =>
      rw [ih]
      obtain ⟨ha, ha', u, hu, hsub, hua, hua'⟩ := haa
      simp only [insert_subset_iff, singleton_subset_iff] at hsub
      rcases eq_or_ne a a' with rfl | hne
      · rfl
      have h1 := hD x a ha a' ha' hne u hu hsub.1 hua hua'
      have h2 := hD y a ha a' ha' hne u hu hsub.2 hua hua'
      rw [← CharTwo.add_eq_zero]
      calc D x a + D y a + (D x a' + D y a') = (D x a + D x a') + (D y a + D y a') := by ring
        _ = 0 := by rw [h1, h2, CharTwo.add_self_eq_zero]
  obtain ⟨φ, hφ⟩ := hH b fun q hq x hx y hy w hw => by
    rw [hb q hq x hx y hy, hb q hq y hy w hw, hb q hq x hx w hw]
    calc D x q + D y q + (D y q + D w q) = D x q + D w q + (D y q + D y q) := by ring
      _ = D x q + D w q := by rw [CharTwo.add_self_eq_zero, add_zero]
  let P : Finset α → ZMod 2 := fun q => if h : q.Nonempty then D h.choose q + φ h.choose else 0
  have hP : ∀ q ∈ Q, ∀ x ∈ q, P q = D x q + φ x := by
    intro q hq x hx
    have h : q.Nonempty := ⟨x, hx⟩
    simp only [P, dif_pos h]
    have h' := hφ q hq _ h.choose_spec x hx
    rw [hb q hq _ h.choose_spec x hx] at h'
    rw [← CharTwo.add_eq_zero]
    calc D h.choose q + φ h.choose + (D x q + φ x) =
        (D h.choose q + D x q) + (φ h.choose + φ x) := by ring
      _ = 0 := by rw [h', CharTwo.add_self_eq_zero]
  let R : Finset α → ZMod 2 := fun u => C u + ∑ q ∈ Q.filter (u ⊆ ·), P q
  refine ⟨R, fun e he => ?_⟩
  have hoff : ∀ u ∈ T, u ∉ boundaryTriangles Q → R u = 0 := by
    intro u hu hnb
    obtain ⟨q, hq, hu'⟩ := mem_biUnion.1 hu
    obtain ⟨huq, hu3⟩ := mem_powersetCard.1 hu'
    have hpos : 0 < degree Q u := card_pos.2 ⟨q, mem_filter.2 ⟨hq, huq⟩⟩
    have h2 : degree Q u = 2 := by
      have := hQ.degree_le u hu3
      have : degree Q u ≠ 1 := fun h => hnb (mem_boundaryTriangles.2 ⟨hu3, h⟩)
      omega
    obtain ⟨a, a', hne, hpair⟩ := card_eq_two.1 h2
    have ha : a ∈ Q.filter (u ⊆ ·) := hpair ▸ mem_insert_self a {a'}
    have ha' : a' ∈ Q.filter (u ⊆ ·) := hpair ▸ mem_insert_of_mem (mem_singleton_self a')
    rw [mem_filter] at ha ha'
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < u.card by omega)
    simp only [R, hpair, sum_pair hne, hP a ha.1 x (ha.2 hx), hP a' ha'.1 x (ha'.2 hx)]
    rw [← hD x a ha.1 a' ha'.1 hne u hu3 hx ha.2 ha'.2]
    calc D x a + D x a' + (D x a + φ x + (D x a' + φ x)) =
        (D x a + D x a) + (D x a' + D x a') + (φ x + φ x) := by ring
      _ = 0 := by simp only [CharTwo.add_self_eq_zero]
  have hsum : ∑ u ∈ T.filter (e ⊆ ·), ∑ q ∈ Q.filter (u ⊆ ·), P q = 0 := by
    rw [sum_comm' (t' := Q.filter (e ⊆ ·)) (s' := fun q => (q.powersetCard 3).filter (e ⊆ ·))]
    · refine sum_eq_zero fun q hq => ?_
      rw [mem_filter] at hq
      rw [sum_const, card_triangles_at (hQ.card_eq q hq.1) (mem_edges.1 he).1 hq.2, two_nsmul,
        CharTwo.add_self_eq_zero]
    · intro u q
      simp only [mem_filter, hT, mem_biUnion, mem_powersetCard]
      exact ⟨fun ⟨⟨⟨r, _, _, hu3⟩, heu⟩, hq, huq⟩ => ⟨⟨⟨huq, hu3⟩, heu⟩, hq, heu.trans huq⟩,
        fun ⟨⟨⟨huq, hu3⟩, heu⟩, hq, _⟩ => ⟨⟨⟨q, hq, huq, hu3⟩, heu⟩, hq, huq⟩⟩
  calc coboundary (boundaryTriangles Q) R e = coboundary T R e :=
        sum_subset (filter_subset_filter _ hBT) fun u hu hu' =>
          hoff u (mem_filter.1 hu).1 fun h => hu' (mem_filter.2 ⟨h, (mem_filter.1 hu).2⟩)
    _ = coboundary T C e := by
        simp only [coboundary, R]
        rw [sum_add_distrib, hsum, add_zero]
    _ = c e := by rw [hC e (edges_mono hBT he)]; exact if_pos he

end Canon.TriangleSurface
