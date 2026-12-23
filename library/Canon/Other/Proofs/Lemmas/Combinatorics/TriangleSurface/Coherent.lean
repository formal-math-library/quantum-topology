import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.BoundaryCycles
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Components
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coherent orientations of surfaces

Oriented tetrahedra orient their boundary triangles coherently. On a coherently oriented closed
surface the signed sum over the triangles of the coboundary of an edge function vanishes, so the
Euler characteristic is at least two when every integral cocycle of edges is a coboundary.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {S Q : Finset (Finset α)}

/-- A coherent orientation of triangles: the positive orders of the vertices of each triangle,
opposite along a common edge. -/
structure IsCoherent (S : Finset (Finset α)) (P : α → α → α → Prop) : Prop where
  rotate : ∀ a b c, ({a, b, c} : Finset α) ∈ S → P a b c → P b c a
  swap : ∀ a b c, ({a, b, c} : Finset α) ∈ S → (P b a c ↔ ¬ P a b c)
  opposite : ∀ a b c d, ({a, b, c} : Finset α) ∈ S → ({a, b, d} : Finset α) ∈ S → c ≠ d →
    (P a b c ↔ ¬ P a b d)

/-- An orientation of tetrahedra: the positive orders of the vertices of each, exchanged by
transpositions, opposite across a common triangle. -/
structure IsTetrahedralOrientation (Q : Finset (Finset α)) (P : α → α → α → α → Prop) : Prop where
  swap_fst : ∀ a b c d, ({a, b, c, d} : Finset α) ∈ Q → (P b a c d ↔ ¬ P a b c d)
  swap_mid : ∀ a b c d, ({a, b, c, d} : Finset α) ∈ Q → (P a c b d ↔ ¬ P a b c d)
  swap_last : ∀ a b c d, ({a, b, c, d} : Finset α) ∈ Q → (P a b d c ↔ ¬ P a b c d)
  opposite : ∀ a b c d d', ({a, b, c, d} : Finset α) ∈ Q → ({a, b, c, d'} : Finset α) ∈ Q →
    d ≠ d' → (P a b c d ↔ ¬ P a b c d')

/-- The vertices of a triangle written out are distinct. -/
theorem ne_of_card_eq_three {a b c : α} (h : ({a, b, c} : Finset α).card = 3) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have key : ∀ x y, ({a, b, c} : Finset α) ⊆ {x, y} → False := fun x y hsub => by
    have := (card_le_card hsub).trans card_le_two
    omega
  exact ⟨fun e => key b c (by simp [e]), fun e => key a c (by simp [e]),
    fun e => key b c (by simp [e])⟩

/-- A set with one element more than a part of it is that part with the element. -/
theorem exists_eq_insert {u q : Finset α} (hsub : u ⊆ q) (hc : q.card = u.card + 1) :
    ∃ x, x ∉ u ∧ q = insert x u := by
  obtain ⟨x, hx⟩ := card_eq_one.1 (show (q \ u).card = 1 by
    rw [card_sdiff_of_subset hsub, hc, Nat.add_sub_cancel_left])
  have hxm : x ∈ q \ u := hx ▸ mem_singleton_self x
  exact ⟨x, (mem_sdiff.1 hxm).2, by rw [insert_eq, ← hx, sdiff_union_of_subset hsub]⟩

/-- A saturated part of the boundary of oriented tetrahedra is oriented coherently: round
each of its edges the two boundary triangles begin and end the run of tetrahedra. -/
theorem IsTetrahedralOrientation.exists_isCoherent {P : α → α → α → α → Prop}
    (hP : IsTetrahedralOrientation Q P) (hQ : ∀ q ∈ Q, q.card = 4)
    (hdeg : ∀ u : Finset α, u.card = 3 → degree Q u ≤ 2) (hS : IsSurface S)
    (hSQ : IsSaturated (boundaryTriangles Q) S) :
    ∃ P₃, IsCoherent S P₃ := by
  classical
  have hone : ∀ a b c, ({a, b, c} : Finset α) ∈ S → ∃! w, ({w, a, b, c} : Finset α) ∈ Q := by
    intro a b c h
    obtain ⟨h3, hd⟩ := mem_boundaryTriangles.1 (hSQ.1 h)
    obtain ⟨q, hq⟩ := card_eq_one.1 (show (Q.filter (({a, b, c} : Finset α) ⊆ ·)).card = 1 from hd)
    obtain ⟨hqQ, hsub⟩ := mem_filter.1 (hq ▸ mem_singleton_self q :
      q ∈ Q.filter (({a, b, c} : Finset α) ⊆ ·))
    obtain ⟨w, hw, rfl⟩ := exists_eq_insert hsub (by rw [hQ q hqQ, h3])
    refine ⟨w, hqQ, fun x hx => ?_⟩
    have hmem : ({x, a, b, c} : Finset α) ∈ Q.filter (({a, b, c} : Finset α) ⊆ ·) :=
      mem_filter.2 ⟨hx, subset_insert _ _⟩
    rw [hq, mem_singleton] at hmem
    have hxn : x ∉ ({a, b, c} : Finset α) := fun h' => by
      have := hQ _ hx
      rw [insert_eq_of_mem h', h3] at this
      omega
    exact (mem_insert.1 (hmem ▸ mem_insert_self x _)).resolve_right hxn
  let P₃ : α → α → α → Prop := fun a b c => ∃ w, ({w, a, b, c} : Finset α) ∈ Q ∧ P w a b c
  have hrot : ∀ w a b c : α, ({w, b, c, a} : Finset α) = {w, a, b, c} := fun w a b c => by
    ext x; simp; tauto
  refine ⟨P₃, fun a b c _ ⟨w, hw, hp⟩ => ⟨w, by rwa [hrot], ?_⟩, fun a b c h => ?_,
    fun a b c d hc hd hcd => ?_⟩
  · rwa [hP.swap_last w b a c (by rwa [Finset.insert_comm b a {c}]), hP.swap_mid w a b c hw,
      not_not]
  · obtain ⟨w, hw, hu⟩ := hone a b c h
    have hab : ∀ x, ({x, b, a, c} : Finset α) = {x, a, b, c} := fun x => by
      rw [Finset.insert_comm b a {c}]
    refine ⟨fun ⟨x, hx, hxp⟩ ⟨y, hy, hyp⟩ => ?_, fun hn => ⟨w, by rwa [hab],
      (hP.swap_mid w a b c hw).2 fun hp => hn ⟨w, hw, hp⟩⟩⟩
    rw [hab] at hx
    rw [hu x hx] at hxp
    rw [hu y hy] at hyp
    exact (hP.swap_mid w a b c hw).1 hxp hyp
  -- the vertices round the edge and the tetrahedra between them
  have h3c := hS.card_eq _ hc
  obtain ⟨hab, -, -⟩ := ne_of_card_eq_three h3c
  have he : ({a, b} : Finset α) ∈ edges S :=
    mem_edges.2 ⟨card_pair hab, _, hc, by simp [insert_subset_iff]⟩
  set L := (Q.biUnion id).filter fun x =>
    ({a, b, x} : Finset α).card = 3 ∧ ∃ q ∈ Q, ({a, b, x} : Finset α) ⊆ q
  have hLmem : ∀ x, x ∈ L ↔ ({a, b, x} : Finset α).card = 3 ∧
      ∃ q ∈ Q, ({a, b, x} : Finset α) ⊆ q := fun x => by
    refine ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨?_, h⟩⟩
    obtain ⟨q, hq, hsub⟩ := h.2
    exact mem_biUnion.2 ⟨q, hq, hsub (by simp)⟩
  have hperm : ∀ x y : α, ({a, b, x, y} : Finset α) = insert y {a, b, x} := fun x y => by
    ext z; simp; tauto
  have hLy : ∀ {x y}, ({a, b, x, y} : Finset α) ∈ Q → x ∈ L ∧ y ∈ L ∧
      y ∉ ({a, b, x} : Finset α) := by
    intro x y h
    have key : ∀ {x y}, ({a, b, x, y} : Finset α) ∈ Q →
        ({a, b, x} : Finset α).card = 3 ∧ y ∉ ({a, b, x} : Finset α) := fun {x y} h => by
      have h4 := hQ _ h
      rw [hperm] at h4
      have h3 := card_le_three (a := a) (b := b) (c := x)
      by_cases hy : y ∈ ({a, b, x} : Finset α)
      · rw [insert_eq_of_mem hy] at h4; omega
      · exact ⟨by rw [card_insert_of_notMem hy] at h4; omega, hy⟩
    refine ⟨(hLmem x).2 ⟨(key h).1, _, h, by simp [insert_subset_iff]⟩,
      (hLmem y).2 ⟨?_, _, h, by simp [insert_subset_iff]⟩, (key h).2⟩
    exact (key (x := y) (y := x) (by rwa [pair_comm])).1
  let succs : α → Finset α := fun x =>
    L.filter fun y => ({a, b, x, y} : Finset α) ∈ Q ∧ P a b x y
  let preds : α → Finset α := fun x =>
    L.filter fun y => ({a, b, y, x} : Finset α) ∈ Q ∧ P a b y x
  have hsum : ∑ x ∈ L, (succs x).card = ∑ x ∈ L, (preds x).card := by
    simp only [succs, preds, card_filter]
    exact sum_comm
  have hflip : ∀ {x y}, ({a, b, x, y} : Finset α) ∈ Q → (P a b y x ↔ ¬ P a b x y) :=
    fun h => hP.swap_last a b _ _ h
  have htotal : ∀ x ∈ L, (succs x).card + (preds x).card = degree Q {a, b, x} := by
    intro x hx
    obtain ⟨h3, -⟩ := (hLmem x).1 hx
    have hdisj : Disjoint (succs x) (preds x) := disjoint_left.2 fun y hy hy' =>
      (hflip (mem_filter.1 hy).2.1).1 (mem_filter.1 hy').2.2 (mem_filter.1 hy).2.2
    rw [← card_union_of_disjoint hdisj]
    refine card_bij (fun y _ => ({a, b, x, y} : Finset α)) (fun y hy => ?_)
      (fun y hy y' hy' h => ?_)
      fun q hq => ?_
    · refine mem_filter.2 ⟨?_, by simp [insert_subset_iff]⟩
      rcases mem_union.1 hy with h | h
      · exact (mem_filter.1 h).2.1
      · rw [pair_comm]; exact (mem_filter.1 h).2.1
    · have hyn : y ∉ ({a, b, x} : Finset α) := by
        rcases mem_union.1 hy with h | h
        · exact (hLy (mem_filter.1 h).2.1).2.2
        · exact (hLy (y := y) (by rw [pair_comm]; exact (mem_filter.1 h).2.1)).2.2
      rw [hperm, hperm] at h
      exact (mem_insert.1 (h ▸ mem_insert_self y _)).resolve_right hyn
    · obtain ⟨hqQ, hsub⟩ := mem_filter.1 hq
      obtain ⟨y, -, rfl⟩ := exists_eq_insert hsub (by rw [hQ q hqQ, h3])
      rw [← hperm] at hqQ
      refine ⟨y, ?_, hperm x y⟩
      by_cases hp : P a b x y
      · exact mem_union_left _ (mem_filter.2 ⟨(hLy hqQ).2.1, hqQ, hp⟩)
      · exact mem_union_right _ (mem_filter.2
          ⟨(hLy hqQ).2.1, by rwa [pair_comm], (hflip hqQ).2 hp⟩)
  -- only two triangles at the edge are on the boundary
  have hinner : ∀ x ∈ L, x ≠ c → x ≠ d → (succs x).card = (preds x).card := by
    intro x hx hxc hxd
    obtain ⟨h3, q, hq, hxq⟩ := (hLmem x).1 hx
    have hpos : 1 ≤ degree Q {a, b, x} := card_pos.2 ⟨q, mem_filter.2 ⟨hq, hxq⟩⟩
    have h2 : degree Q {a, b, x} = 2 := by
      by_contra h2
      have hle := hdeg _ h3
      have hxS : ({a, b, x} : Finset α) ∈ S :=
        hSQ.mem_of_subset he (mem_boundaryTriangles.2 ⟨h3, by omega⟩) (by simp [insert_subset_iff])
      have hthree : ({{a, b, c}, {a, b, d}, {a, b, x}} : Finset (Finset α)).card = 3 := by
        have hne : ∀ {y z}, ({a, b, y} : Finset α).card = 3 → y ≠ z →
            ({a, b, y} : Finset α) ≠ {a, b, z} := fun {y z} hy3 hyz h => by
          obtain ⟨-, h2, h3⟩ := ne_of_card_eq_three hy3
          have : y ∈ ({a, b, z} : Finset α) := h ▸ by simp
          simp [hyz, h2.symm, h3.symm] at this
        exact card_eq_three.2 ⟨_, _, _, hne h3c hcd, hne h3c (Ne.symm hxc),
          hne (hS.card_eq _ hd) (Ne.symm hxd), rfl⟩
      have := (card_le_card (show ({{a, b, c}, {a, b, d}, {a, b, x}} : Finset (Finset α)) ⊆
          S.filter (({a, b} : Finset α) ⊆ ·) by
        simp [insert_subset_iff, hc, hd, hxS])).trans (hS.degree_le _ he)
      rw [hthree] at this
      omega
    have hs : (succs x).card ≤ 1 := card_le_one.2 fun y hy y' hy' => by_contra fun hne =>
      (hP.opposite a b x y y' (mem_filter.1 hy).2.1 (mem_filter.1 hy').2.1 hne).1
        (mem_filter.1 hy).2.2 (mem_filter.1 hy').2.2
    have hp : (preds x).card ≤ 1 := card_le_one.2 fun y hy y' hy' => by_contra fun hne => by
      obtain ⟨-, h, hp⟩ := mem_filter.1 hy
      obtain ⟨-, h', hp'⟩ := mem_filter.1 hy'
      rw [pair_comm] at h h'
      exact (hflip h).1 hp ((hP.opposite a b x y y' h h' hne).2 ((hflip h').1 hp'))
    have := htotal x hx
    omega
  have hmemL : ∀ z, ({a, b, z} : Finset α) ∈ S → z ∈ L ∧ degree Q {a, b, z} = 1 := by
    intro z hz
    obtain ⟨h3, h1⟩ := mem_boundaryTriangles.1 (hSQ.1 hz)
    obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (Q.filter (({a, b, z} : Finset α) ⊆ ·)).card by
      rw [← degree, h1]; exact one_pos)
    exact ⟨(hLmem z).2 ⟨h3, q, (mem_filter.1 hq).1, (mem_filter.1 hq).2⟩, h1⟩
  obtain ⟨hcL, hc1⟩ := hmemL c hc
  obtain ⟨hdL, hd1⟩ := hmemL d hd
  have hfirst : ∀ z, ({a, b, z} : Finset α) ∈ S → (P₃ a b z ↔ (preds z).card = 1) := by
    intro z hz
    obtain ⟨w, hw, hu⟩ := hone a b z hz
    have hmove : ∀ y, ({y, a, b, z} : Finset α) ∈ Q → ({a, b, y, z} : Finset α) ∈ Q ∧
        (P y a b z ↔ P a b y z) := fun y hy => by
      have h1 : ({a, y, b, z} : Finset α) ∈ Q := by rwa [Finset.insert_comm a y]
      have h2 : ({a, b, y, z} : Finset α) ∈ Q := by rwa [Finset.insert_comm b y]
      refine ⟨h2, ?_⟩
      rw [hP.swap_mid a y b z h1, hP.swap_fst y a b z hy, not_not]
    refine ⟨fun ⟨y, hy, hp⟩ => ?_, fun h => ?_⟩
    · obtain ⟨h2, hiff⟩ := hmove y hy
      have hyp : y ∈ preds z := mem_filter.2 ⟨(hLy h2).1, h2, hiff.1 hp⟩
      have := card_pos.2 ⟨y, hyp⟩
      have := htotal z (hmemL z hz).1
      rw [(hmemL z hz).2] at this
      omega
    · obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < (preds z).card)
      obtain ⟨-, hyQ, hp⟩ := mem_filter.1 hy
      have hy' : ({y, a, b, z} : Finset α) ∈ Q := by
        rwa [Finset.insert_comm y a, Finset.insert_comm y b]
      exact ⟨y, hy', (hmove y hy').2.2 hp⟩
  rw [hfirst c hc, hfirst d hd]
  have htc := htotal c hcL
  have htd := htotal d hdL
  rw [hc1] at htc
  rw [hd1] at htd
  have hsub : ({c, d} : Finset α) ⊆ L := by simp [insert_subset_iff, hcL, hdL]
  rw [← sum_sdiff hsub, ← sum_sdiff hsub (f := fun x => (preds x).card), sum_pair hcd, sum_pair hcd,
    sum_congr rfl fun x hx => by
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hx
      exact hinner x hx.1 hx.2.1 hx.2.2] at hsum
  omega

/-- A coherently oriented closed surface whose integral edge cocycles are all coboundaries has
Euler characteristic at least two. -/
theorem IsCoherent.two_le_eulerChar {P : α → α → α → Prop} (hP : IsCoherent S P)
    (hS : IsSurface S) (hS0 : boundary S = ∅) (hne : S.Nonempty)
    (hcob : ∀ z : α → α → ℤ, (∀ a b, z b a = -z a b) →
      (∀ a b c, ({a, b, c} : Finset α) ∈ S → z a b + z b c + z c a = 0) →
      ∃ φ : α → ℤ, ∀ a b, ({a, b} : Finset α) ∈ edges S → z a b = φ b - φ a) :
    2 ≤ eulerChar S := by
  classical
  have htail : ∀ e : edges S, ∃ a b, a ≠ b ∧ e.1 = {a, b} :=
    fun e => card_eq_two.1 (mem_edges.1 e.2).1
  choose tl hd hne' htl using htail
  -- the sign of an edge in a triangle
  let sgn : Finset α → edges S → ℚ := fun t e =>
    if ∃ c, t = {tl e, hd e, c} ∧ P (tl e) (hd e) c then 1 else -1
  let A : (edges S → ℚ) →ₗ[ℚ] (S → ℚ) := LinearMap.pi fun t =>
    ∑ e : edges S, if e.1 ⊆ t.1 then sgn t.1 e • LinearMap.proj e else 0
  let B : (vertices S → ℚ) →ₗ[ℚ] (edges S → ℚ) := LinearMap.pi fun e =>
    LinearMap.proj ⟨hd e, edge_subset_vertices e.2 (by rw [htl e]; simp)⟩ -
      LinearMap.proj ⟨tl e, edge_subset_vertices e.2 (by rw [htl e]; simp)⟩
  have hA : ∀ x t, A x t = ∑ e : edges S, if e.1 ⊆ t.1 then sgn t.1 e * x e else 0 := fun x t => by
    simp only [A, LinearMap.pi_apply, LinearMap.sum_apply]
    exact sum_congr rfl fun e _ => by split_ifs <;> simp
  have hcancel : ∀ e : edges S, (∑ t : S, if e.1 ⊆ t.1 then sgn t.1 e else 0) = 0 := by
    intro e
    rw [← sum_filter]
    obtain ⟨t, t', htt, hpair⟩ := card_eq_two.1
      (show (S.filter (e.1 ⊆ ·)).card = 2 from
        degree_eq_two hS.degree_le (mem_sdiff.2 ⟨e.2, by simp [hS0]⟩))
    have hmem : ∀ u ∈ S.filter (e.1 ⊆ ·), ∃ c, u = {tl e, hd e, c} := fun u hu => by
      obtain ⟨hu, hsub⟩ := mem_filter.1 hu
      obtain ⟨c, -, rfl⟩ := exists_eq_insert hsub (by rw [hS.card_eq u hu, (mem_edges.1 e.2).1])
      refine ⟨c, ?_⟩
      rw [htl e]; ext; simp; tauto
    obtain ⟨c, hc⟩ := hmem t (hpair ▸ mem_insert_self t {t'})
    obtain ⟨c', hc'⟩ := hmem t' (hpair ▸ mem_insert_of_mem (mem_singleton_self t'))
    subst hc hc'
    have hcS : ({tl e, hd e, c} : Finset α) ∈ S :=
      (mem_filter.1 (hpair ▸ mem_insert_self _ _)).1
    have hcS' : ({tl e, hd e, c'} : Finset α) ∈ S :=
      (mem_filter.1 (hpair ▸ mem_insert_of_mem (mem_singleton_self _))).1
    have hcc : c ≠ c' := fun h => htt (h ▸ rfl)
    have hsgn : ∀ y, ({tl e, hd e, y} : Finset α) ∈ S →
        sgn {tl e, hd e, y} e = if P (tl e) (hd e) y then 1 else -1 := fun y hy => by
      refine if_congr ⟨fun ⟨z, hz, hp⟩ => ?_, fun h => ⟨y, rfl, h⟩⟩ rfl rfl
      obtain ⟨-, h2, h3⟩ := ne_of_card_eq_three (hS.card_eq _ hy)
      have : y ∈ ({tl e, hd e, z} : Finset α) := hz ▸ by simp
      simp only [mem_insert, mem_singleton, h3.symm, h2.symm, false_or] at this
      rwa [this]
    calc ∑ u ∈ (univ : Finset S).filter (fun u => e.1 ⊆ u.1), sgn u.1 e
        = ∑ u ∈ S.filter (e.1 ⊆ ·), sgn u e := by
          refine sum_bij (fun u _ => u.1) (fun u hu => mem_filter.2 ⟨u.2, (mem_filter.1 hu).2⟩)
            (fun u _ u' _ h => Subtype.ext h) (fun u hu => ⟨⟨u, (mem_filter.1 hu).1⟩,
              mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩, rfl⟩) fun _ _ => rfl
      _ = 0 := by
          rw [hpair, sum_pair htt, hsgn c hcS, hsgn c' hcS']
          have := hP.opposite _ _ _ _ hcS hcS' hcc
          by_cases h : P (tl e) (hd e) c
          · simp [h, this.1 h]
          · simp [h, not_not.1 (mt this.2 h)]
  let tot : (S → ℚ) →ₗ[ℚ] ℚ := ∑ t : S, LinearMap.proj t
  have hrange : LinearMap.range A ≤ LinearMap.ker tot := by
    rintro _ ⟨x, rfl⟩
    simp only [LinearMap.mem_ker, tot, LinearMap.sum_apply, LinearMap.proj_apply, hA]
    rw [sum_comm]
    refine sum_eq_zero fun e _ => ?_
    calc _ = (∑ t : S, if e.1 ⊆ t.1 then sgn t.1 e else 0) * x e := by
          rw [sum_mul]
          exact sum_congr rfl fun t _ => by split_ifs <;> simp
      _ = 0 := by rw [hcancel, zero_mul]
  have htot : tot.range = ⊤ := by
    obtain ⟨t₀, ht₀⟩ := hne
    refine LinearMap.range_eq_top.2 fun r => ⟨Pi.single ⟨t₀, ht₀⟩ r, ?_⟩
    simp [tot, LinearMap.sum_apply]
  -- an integral cycle of the cochains is a coboundary
  have hker : LinearMap.ker A ≤ LinearMap.range B := by
    intro x hx
    obtain ⟨N, hN0, hN⟩ : ∃ N : ℤ, N ≠ 0 ∧ ∀ e, ∃ m : ℤ, (N : ℚ) * x e = m := by
      refine ⟨∏ e, ((x e).den : ℤ), prod_ne_zero_iff.2 fun e _ => by simp, fun e => ?_⟩
      obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun e => ((x e).den : ℤ)) (mem_univ e)
      refine ⟨k * (x e).num, ?_⟩
      simp only [hk, Int.cast_mul, Int.cast_natCast]
      rw [mul_comm (((x e).den : ℕ) : ℚ) (k : ℚ), mul_assoc, Rat.den_mul_eq_num]
    choose m hm using hN
    let z : α → α → ℤ := fun a b => if h : ({a, b} : Finset α) ∈ edges S then
      (if a = tl ⟨_, h⟩ then m ⟨_, h⟩ else -m ⟨_, h⟩) else 0
    have hz : ∀ (e : edges S) a b, e.1 = {a, b} → a ≠ b →
        (a = tl e ∧ b = hd e ∧ z a b = m e) ∨ (a = hd e ∧ b = tl e ∧ z a b = -m e) := by
      intro e a b hab hne
      obtain ⟨e, he⟩ := e
      subst hab
      have h1 : a ∈ ({tl ⟨_, he⟩, hd ⟨_, he⟩} : Finset α) := htl ⟨_, he⟩ ▸ by simp
      have h2 : b ∈ ({tl ⟨_, he⟩, hd ⟨_, he⟩} : Finset α) := htl ⟨_, he⟩ ▸ by simp
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact .inl ⟨h1, h2, by simp [z, he, ← h1]⟩
      · refine .inr ⟨h1, h2, ?_⟩
        have : a ≠ tl ⟨_, he⟩ := fun h => hne' ⟨_, he⟩ (h.symm.trans h1)
        simp [z, he, this]
      · exact absurd (h1.trans h2.symm) hne
    have hanti : ∀ a b, z b a = -z a b := by
      intro a b
      by_cases h : ({a, b} : Finset α) ∈ edges S
      · have hne : a ≠ b := fun e => by
          have := (mem_edges.1 h).1
          simp [e] at this
        rcases hz ⟨_, h⟩ a b rfl hne with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          rcases hz ⟨_, h⟩ b a (pair_comm a b) hne.symm with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ <;>
          first
            | exact absurd (h1.trans g1.symm) hne
            | simp [h3, g3]
      · have h' : ({b, a} : Finset α) ∉ edges S := by rwa [pair_comm]
        simp [z, h, h']
    have hcocycle : ∀ a b c, ({a, b, c} : Finset α) ∈ S → P a b c →
        z a b + z b c + z c a = 0 := by
      intro a b c hS' hp
      obtain ⟨hab, hbc, hac⟩ := ne_of_card_eq_three (hS.card_eq _ hS')
      have hp₁ := hP.rotate a b c hS' hp
      have hrot₁ : ({b, c, a} : Finset α) = {a, b, c} := by ext; simp; tauto
      have hrot₂ : ({c, a, b} : Finset α) = {a, b, c} := by ext; simp; tauto
      have hp₂ := hP.rotate b c a (hrot₁ ▸ hS') hp₁
      have heS : ∀ u w, u ≠ w → ({u, w} : Finset α) ⊆ {a, b, c} → ({u, w} : Finset α) ∈ edges S :=
        fun u w huw hsub => mem_edges.2 ⟨card_pair huw, _, hS', hsub⟩
      -- each side of a positively ordered triangle carries its value with sign
      have hside : ∀ u w v, ({u, w, v} : Finset α) = {a, b, c} → P u w v →
          ∀ e : edges S, e.1 = {u, w} → u ≠ w →
            sgn {a, b, c} e * ((N : ℚ) * x e) = (z u w : ℚ) := by
        intro u w v huvw hpu e he huw
        have hvS : ({u, w, v} : Finset α) ∈ S := huvw ▸ hS'
        rcases hz e u w he huw with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · have : ∃ y, ({a, b, c} : Finset α) = {tl e, hd e, y} ∧ P (tl e) (hd e) y :=
            ⟨v, by rw [← huvw, h1, h2], by rw [← h1, ← h2]; exact hpu⟩
          simp only [sgn, if_pos this, h3, hm, one_mul]
        · have : ¬ ∃ y, ({a, b, c} : Finset α) = {tl e, hd e, y} ∧ P (tl e) (hd e) y := by
            rintro ⟨y, hy, hpy⟩
            rw [← h1, ← h2] at hy hpy
            obtain ⟨-, k2, k3⟩ := ne_of_card_eq_three (hS.card_eq _ hvS)
            have : v ∈ ({w, u, y} : Finset α) := hy ▸ huvw ▸ by simp
            simp only [mem_insert, mem_singleton, k2.symm, k3.symm, false_or] at this
            subst this
            exact (hP.swap u w v hvS).1 hpy hpu
          simp [sgn, if_neg this, h3, hm]
      have h0 : ∑ e : edges S, (if e.1 ⊆ ({a, b, c} : Finset α)
          then sgn {a, b, c} e * ((N : ℚ) * x e) else 0) = 0 := by
        have := congrFun (LinearMap.mem_ker.1 hx) ⟨_, hS'⟩
        rw [hA] at this
        calc _ = (N : ℚ) * ∑ e : edges S, (if e.1 ⊆ ({a, b, c} : Finset α)
              then sgn {a, b, c} e * x e else 0) := by
              rw [mul_sum]
              exact sum_congr rfl fun e _ => by split_ifs <;> ring
          _ = 0 := by rw [this]; simp
      set e₁ : edges S := ⟨{a, b}, heS a b hab (by simp [insert_subset_iff])⟩
      set e₂ : edges S := ⟨{b, c}, heS b c hbc (by simp)⟩
      set e₃ : edges S := ⟨{c, a}, heS c a hac.symm (by simp [insert_subset_iff])⟩
      have hthree : (univ : Finset (edges S)).filter (fun e => e.1 ⊆ ({a, b, c} : Finset α)) =
          {e₁, e₂, e₃} := by
        ext e
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        refine ⟨fun h => ?_, by rintro (rfl | rfl | rfl) <;> simp [e₁, e₂, e₃, insert_subset_iff]⟩
        obtain ⟨u, w, huw, hew⟩ := card_eq_two.1 (mem_edges.1 e.2).1
        have hu : u ∈ ({a, b, c} : Finset α) := h (by simp [hew])
        have hw : w ∈ ({a, b, c} : Finset α) := h (by simp [hew])
        simp only [mem_insert, mem_singleton] at hu hw
        rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
          first
            | exact absurd rfl huw
            | exact .inl (Subtype.ext hew)
            | exact .inl (Subtype.ext (hew.trans (pair_comm _ _)))
            | exact .inr (.inl (Subtype.ext hew))
            | exact .inr (.inl (Subtype.ext (hew.trans (pair_comm _ _))))
            | exact .inr (.inr (Subtype.ext hew))
            | exact .inr (.inr (Subtype.ext (hew.trans (pair_comm _ _))))
      have hd12 : e₁ ≠ e₂ := fun h => by
        have h' : ({a, b} : Finset α) = {b, c} := congrArg Subtype.val h
        have : a ∈ ({b, c} : Finset α) := by rw [← h']; simp
        simp [hab, hac] at this
      have hd13 : e₁ ≠ e₃ := fun h => by
        have h' : ({a, b} : Finset α) = {c, a} := congrArg Subtype.val h
        have : b ∈ ({c, a} : Finset α) := by rw [← h']; simp
        simp [hab.symm, hbc] at this
      have hd23 : e₂ ≠ e₃ := fun h => by
        have h' : ({b, c} : Finset α) = {c, a} := congrArg Subtype.val h
        have : b ∈ ({c, a} : Finset α) := by rw [← h']; simp
        simp [hab.symm, hbc] at this
      rw [← sum_filter, hthree, sum_insert (by simp [hd12, hd13]), sum_pair hd23,
        hside a b c rfl hp e₁ rfl hab, hside b c a hrot₁ hp₁ e₂ rfl hbc,
        hside c a b hrot₂ hp₂ e₃ rfl hac.symm, ← add_assoc] at h0
      exact_mod_cast h0
    obtain ⟨φ, hφ⟩ := hcob z hanti fun a b c h => by
      by_cases hp : P a b c
      · exact hcocycle a b c h hp
      · have := hcocycle b a c (by rwa [Finset.insert_comm]) ((hP.swap a b c h).2 hp)
        rw [hanti a b, hanti c a, hanti b c] at this
        linarith
    refine ⟨fun v => (φ v.1 : ℚ) / N, funext fun e => ?_⟩
    simp only [B, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.proj_apply]
    have he : ({tl e, hd e} : Finset α) ∈ edges S := htl e ▸ e.2
    have h := hφ _ _ he
    rcases hz e _ _ (htl e) (hne' e) with ⟨-, -, h3⟩ | ⟨h1, -, -⟩
    · rw [h3] at h
      have hN' : (N : ℚ) ≠ 0 := Int.cast_ne_zero.2 hN0
      field_simp
      rw [show (φ (hd e) : ℚ) - φ (tl e) = m e by rw [h]; push_cast; ring, ← hm e]
    · exact absurd h1 (hne' e)
  -- constants have no coboundary
  have hconst : (fun _ => (1 : ℚ)) ∈ LinearMap.ker B := by
    simp [LinearMap.mem_ker, B, funext_iff]
  have hBpos : 1 ≤ Module.finrank ℚ (LinearMap.ker B) := by
    rw [Nat.one_le_iff_ne_zero]
    intro h
    rw [Submodule.finrank_eq_zero] at h
    rw [h, Submodule.mem_bot] at hconst
    obtain ⟨t, ht⟩ := hne
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < t.card by rw [hS.card_eq t ht]; norm_num)
    exact one_ne_zero (congrFun hconst ⟨v, mem_vertices.2 ⟨t, ht, hv⟩⟩)
  have h1 := A.finrank_range_add_finrank_ker
  have h2 := B.finrank_range_add_finrank_ker
  have h3 := tot.finrank_range_add_finrank_ker
  have h4 := Submodule.finrank_mono hrange
  have h5 := Submodule.finrank_mono hker
  rw [htot, finrank_top, Module.finrank_self] at h3
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1 h2 h3
  rw [eulerChar]
  omega

end Canon.TriangleSurface
