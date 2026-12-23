import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Acyclic
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Components

/-!
# The sides of a circle on an acyclic closed surface

A circle of edges that is the boundary of a sum of triangles of a closed surface has a connected
side; if every cycle of the surface separates, that side is a disc with the circle as its rim.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {S Z : Finset (Finset α)} {R : Finset α → ZMod 2}
  {s e : Finset α}

/-- A circle of edges: at most two at a vertex, none closed under meeting save all. -/
structure IsCircuit (Z : Finset (Finset α)) : Prop where
  card_eq : ∀ e ∈ Z, e.card = 2
  nonempty : Z.Nonempty
  card_at_le : ∀ v, (Z.filter (v ∈ ·)).card ≤ 2
  eq_of_closed : ∀ C ⊆ Z, C.Nonempty →
    (∀ e ∈ C, ∀ f ∈ Z, (e ∩ f).Nonempty → f ∈ C) → C = Z

/-- In a closed surface an edge lies in exactly two triangles. -/
theorem degree_eq_two_of_closed (hS : IsSurface S) (hS0 : boundary S = ∅) (he : e ∈ edges S) :
    degree S e = 2 :=
  degree_eq_two hS.degree_le (mem_sdiff.2 ⟨he, by simp [hS0]⟩)

/-- The side of a circle given by a sum of triangles with it as boundary: a connected surface with
that circle as boundary, saturated among the triangles of the sum. -/
theorem exists_circuit_side (hS : IsSurface S) (hS0 : boundary S = ∅) (hZ : IsCircuit Z)
    (hR : ∀ f ∈ edges S, coboundary S R f = if f ∈ Z then 1 else 0) (hs : s ∈ S) (hs1 : R s = 1)
    (he : e ∈ Z) (hes : e ⊆ s) :
    ∃ D ⊆ S.filter (R · = 1), s ∈ D ∧ IsSaturated (S.filter (R · = 1)) D ∧ IsSurface D ∧
      IsConnected D ∧ boundary D = Z := by
  set S₁ := S.filter (R · = 1) with hS₁
  -- the boundary of the sum
  have hrim : ∀ f ∈ edges S₁, degree S₁ f = 1 ↔ f ∈ Z := by
    intro f hf
    have hfS := edges_mono (filter_subset _ S) hf
    obtain ⟨a, b, hab, hpair⟩ := card_eq_two.1
      (show (S.filter (f ⊆ ·)).card = 2 from degree_eq_two_of_closed hS hS0 hfS)
    have hval := hR f hfS
    rw [coboundary, hpair, sum_pair hab] at hval
    rw [degree, hS₁, filter_comm, hpair]
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h01 (R a) with h1 | h1 <;> rcases h01 (R b) with h2 | h2 <;>
      simp only [filter_insert, filter_singleton, h1, h2, zero_ne_one, if_false, if_true] <;>
      rw [h1, h2] at hval
    · exfalso
      obtain ⟨-, t, ht, hft⟩ := mem_edges.1 hf
      have : t ∈ ({a, b} : Finset (Finset α)) :=
        hpair ▸ mem_filter.2 ⟨(mem_filter.1 ht).1, hft⟩
      simp only [mem_insert, mem_singleton] at this
      have ht1 := (mem_filter.1 ht).2
      rcases this with rfl | rfl <;> simp [h1, h2] at ht1
    · simp only [zero_add] at hval
      simp only [card_singleton, true_iff]
      by_contra hn
      rw [if_neg hn] at hval
      exact one_ne_zero hval
    · simp only [add_zero] at hval
      simp only [insert_empty_eq, card_singleton, true_iff]
      by_contra hn
      rw [if_neg hn] at hval
      exact one_ne_zero hval
    · rw [CharTwo.add_self_eq_zero] at hval
      rw [card_pair hab]
      refine iff_of_false (by norm_num) fun hn => ?_
      rw [if_pos hn] at hval
      exact zero_ne_one hval
  have hsurf : IsSurface S₁ := by
    refine ⟨fun t ht => hS.card_eq t (mem_filter.1 ht).1, fun f hf => ?_,
      fun v a ha hva b hb hvb => ?_⟩
    · exact le_trans (card_le_card (filter_subset_filter _ (filter_subset _ S)))
        (hS.degree_le f (edges_mono (filter_subset _ S) hf))
    · obtain ⟨haS, ha1⟩ := mem_filter.1 ha
      obtain ⟨hbS, hb1⟩ := mem_filter.1 hb
      have hcut : cutEdges S R ⊆ Z := by
        intro f hf
        obtain ⟨hfi, p, hp, q, hq, hfp, hfq, hne⟩ := mem_filter.1 hf
        by_contra hn
        have hfE := (mem_sdiff.1 hfi).1
        have hval := hR f hfE
        rw [if_neg hn, coboundary] at hval
        have hpq : p ≠ q := fun h => hne (h ▸ rfl)
        have hpair : S.filter (f ⊆ ·) = {p, q} := (eq_of_subset_of_card_le
          (by simp [insert_subset_iff, hp, hq, hfp, hfq])
          (by rw [← degree, degree_eq_two_of_closed hS hS0 hfE, card_pair hpq])).symm
        rw [hpair, sum_pair hpq, CharTwo.add_eq_zero] at hval
        exact hne hval
      have hle := (card_le_card (filter_subset_filter (v ∈ ·) hcut)).trans (hZ.card_at_le v)
      have h := star_region hS R (v := v) (by rw [hS0]; simp; omega) haS hva hbS hvb
        (ha1.trans hb1.symm)
      rwa [ha1] at h
  have hsS₁ : s ∈ S₁ := mem_filter.2 ⟨hs, hs1⟩
  have hsat := hsurf.isSaturated_component s
  refine ⟨component S₁ s, hsat.1, mem_component.2 ⟨hsS₁, .refl⟩, hsat, hsat.isSurface hsurf,
    isConnected_component hsS₁, ?_⟩
  have hsub : boundary (component S₁ s) ⊆ Z := fun f hf => by
    obtain ⟨hfb, -⟩ := hsat.mem_boundary_iff.1 hf
    exact (hrim f (boundary_subset_edges hfb)).1 (mem_boundary.1 hfb).2
  have hemem : e ∈ boundary (component S₁ s) := by
    have heE : e ∈ edges (component S₁ s) :=
      mem_edges.2 ⟨hZ.card_eq e he, s, mem_component.2 ⟨hsS₁, .refl⟩, hes⟩
    exact hsat.mem_boundary_iff.2
      ⟨mem_boundary.2 ⟨edges_mono hsat.1 heE, (hrim e (edges_mono hsat.1 heE)).2 he⟩, heE⟩
  refine hZ.eq_of_closed _ hsub ⟨e, hemem⟩ fun f hf g hg hne => ?_
  obtain ⟨v, hv⟩ := hne
  obtain ⟨hvf, hvg⟩ := mem_inter.1 hv
  have hD := hsat.isSurface hsurf
  have h2 := two_le_card_boundary_at hD.card_eq hD.degree_le (mem_vertices.2 ⟨f, hf, hvf⟩)
  have heq : (boundary (component S₁ s)).filter (v ∈ ·) = Z.filter (v ∈ ·) :=
    eq_of_subset_of_card_le (filter_subset_filter _ hsub) ((hZ.card_at_le v).trans h2)
  exact (mem_filter.1 (heq.symm ▸ mem_filter.2 ⟨hg, hvg⟩)).1

/-- If every cycle of a closed surface separates, the side of a circle is a disc. -/
theorem exists_disc_side (hS : IsSurface S) (hS0 : boundary S = ∅) (hac : IsAcyclic S)
    (hZ : IsCircuit Z) (hR : ∀ f ∈ edges S, coboundary S R f = if f ∈ Z then 1 else 0)
    (hs : s ∈ S) (hs1 : R s = 1) (he : e ∈ Z) (hes : e ⊆ s) :
    ∃ D ⊆ S.filter (R · = 1), IsSaturated (S.filter (R · = 1)) D ∧ IsDisc D ∧ boundary D = Z := by
  obtain ⟨D, hD1, -, hsat, hD, hconn, hbd⟩ := exists_circuit_side hS hS0 hZ hR hs hs1 he hes
  have hDS : D ⊆ S := hD1.trans (filter_subset _ _)
  have heE : e ∈ edges S := mem_edges.2 ⟨hZ.card_eq e he, s, hs, hes⟩
  -- the other side
  obtain ⟨s', hs', hne⟩ := exists_mem_ne (s := S.filter (e ⊆ ·))
    (by rw [← degree, degree_eq_two_of_closed hS hS0 heE]; norm_num) s
  obtain ⟨hs'S, hes'⟩ := mem_filter.1 hs'
  have hpair : S.filter (e ⊆ ·) = {s, s'} := (eq_of_subset_of_card_le
    (by simp [insert_subset_iff, hs, hes, hs'S, hes'])
    (by rw [← degree, degree_eq_two_of_closed hS hS0 heE, card_pair hne.symm])).symm
  have hs'0 : R s' + 1 = 1 := by
    have h := hR e heE
    rw [if_pos he, coboundary, hpair, sum_pair hne.symm, hs1, add_comm] at h
    exact h
  have hR' : ∀ f ∈ edges S, coboundary S (fun t => R t + 1) f = if f ∈ Z then 1 else 0 := by
    intro f hf
    rw [← hR f hf, coboundary, coboundary, sum_add_distrib, sum_const, ← degree,
      degree_eq_two_of_closed hS hS0 hf, two_nsmul, CharTwo.add_self_eq_zero, add_zero]
  obtain ⟨B, hB1, -, -, hB, hBconn, hBbd⟩ :=
    exists_circuit_side hS hS0 hZ hR' hs'S hs'0 he hes'
  have hBS : B ⊆ S := hB1.trans (filter_subset _ _)
  have hdisj : ∀ t ∈ D, t ∉ B := fun t ht htB => by
    have h1 := (mem_filter.1 (hD1 ht)).2
    have h2 := (mem_filter.1 (hB1 htB)).2
    simp only [h1] at h2
    exact absurd h2 (by decide)
  -- at an edge of one side the triangles are on that side, or one on each at the circle
  have hat : ∀ (X : Finset (Finset α)), X ⊆ S → ∀ f ∈ edges X, f ∉ boundary X → IsSurface X →
      X.filter (f ⊆ ·) = S.filter (f ⊆ ·) := fun X hX f hf hfb hXs =>
    eq_of_subset_of_card_le (filter_subset_filter _ hX) (by
      rw [← degree, ← degree, degree_eq_two_of_closed hS hS0 (edges_mono hX hf),
        degree_eq_two hXs.degree_le (mem_sdiff.2 ⟨hf, hfb⟩)])
  have hDne : (boundary D).Nonempty := hbd.symm ▸ hZ.nonempty
  refine ⟨D, hD1, hsat, ⟨hD, hconn, hDne, (isAcyclic_iff_eulerChar_eq_one hD.card_eq hD.degree_le
    hconn hDne).1 fun c hc => ?_⟩, hbd⟩
  let c' : Finset α → ZMod 2 := fun f => if f ∈ edges D then c f else 0
  obtain ⟨R', hR''⟩ := hac c' fun v => by
    rw [← hc v, edgeSum, edgeSum, sum_filter, sum_filter,
      ← sum_subset (edges_mono hDS) fun f _ hf => by simp [c', hf]]
    exact sum_congr rfl fun f hf => by simp [c', hf]
  obtain ⟨b₀, hb₀⟩ := hBconn.1
  have hconst : ∀ t ∈ B, R' t = R' b₀ := fun t ht =>
    eq_of_coboundary_eq_zero hB.degree_le hBconn (fun f hf => by
      obtain ⟨hfE, hfb⟩ := mem_sdiff.1 hf
      rw [coboundary, hat B hBS f hfE hfb hB, ← coboundary, hR'' f (edges_mono hBS hfE)]
      refine if_neg fun hfD => ?_
      obtain ⟨hc2, t, ht, hft⟩ := mem_edges.1 hfD
      exact hdisj t ht (mem_filter.1 ((hat B hBS f hfE hfb hB).ge
        (mem_filter.2 ⟨hDS ht, hft⟩))).1) ht hb₀
  refine ⟨fun t => R' t + R' b₀, fun f hf => ?_⟩
  have hfS := edges_mono hDS hf
  have hc' : coboundary S (fun t => R' t + R' b₀) f = c f := by
    rw [coboundary, sum_add_distrib, sum_const, ← degree, degree_eq_two_of_closed hS hS0 hfS,
      two_nsmul, CharTwo.add_self_eq_zero, add_zero, ← coboundary, hR'' f hfS]
    exact if_pos hf
  rw [← hc']
  refine sum_subset (filter_subset_filter _ hDS) fun t ht ht' => ?_
  obtain ⟨htS, hft⟩ := mem_filter.1 ht
  have htD : t ∉ D := fun h => ht' (mem_filter.2 ⟨h, hft⟩)
  have hfZ : f ∈ boundary D := by_contra fun hfb =>
    htD (mem_filter.1 ((hat D hDS f hf hfb hD).ge ht)).1
  -- the triangle across the circle is on the other side
  have htB : t ∈ B := by
    obtain ⟨-, u, hu, hfu⟩ := mem_edges.1 hf
    obtain ⟨-, w, hw, hfw⟩ := mem_edges.1 (boundary_subset_edges (hBbd.symm ▸ hbd ▸ hfZ :
      f ∈ boundary B))
    rcases eq_or_eq_of_subset hS.degree_le (hDS hu) (hBS hw) htS hfu hfw hft
      (fun h => hdisj u hu (h ▸ hw)) (mem_edges.1 hf).1 with rfl | rfl
    · exact absurd hu htD
    · exact hw
  rw [hconst t htB, CharTwo.add_self_eq_zero]

end Canon.TriangleSurface
