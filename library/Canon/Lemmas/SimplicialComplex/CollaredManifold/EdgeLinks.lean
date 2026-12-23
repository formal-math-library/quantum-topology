/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.CollaredManifold.Triangles

/-!
# The links of the edges of a collared complex

## Main results

* `PreAbstractSimplicialComplex.connected_link_collared`: the links of the edges are connected.
-/

open Finset Function

namespace PreAbstractSimplicialComplex

open CollarVertex

variable {U V : Type*} [DecidableEq U] [DecidableEq V]
  {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex U} {ι : U → V}

/-! ### The links of the edges -/

/-- The link of a set is connected to one of its vertices. -/
def HasHub {α : Type*} [DecidableEq α] (A : PreAbstractSimplicialComplex α) (e : Finset α) :
    Prop :=
  ∃ y, ∀ x, x ∉ e → insert x e ∈ A.faces →
    Relation.ReflTransGen (fun x y => ({x, y} : Finset α) ∈ (A.link e).faces) x y

/-- A pair of a complex in the other order. -/
theorem pair_mem_swap {α : Type*} [DecidableEq α] {A : PreAbstractSimplicialComplex α} {x y : α}
    (hxy : ({x, y} : Finset α) ∈ A.faces) : ({y, x} : Finset α) ∈ A.faces := by
  rwa [pair_comm]

section Edges

variable (hι : Injective ι) (h : IsManifoldPair K (L.map ι))
include hι h

/-- Two vertices of a cell off a face of it are joined in the link of that face. -/
theorem link_step {a b c : U} (ht : IsTriple L a b c) (s : Bool) (k : Fin 3)
    {x y p q : CollarVertex U V}
    (hsub : ({x, y, p, q} : Finset (CollarVertex U V)) ⊆ univ.image (collarCell ι s k a b c))
    (hx : x ≠ p ∧ x ≠ q) (hy : y ≠ p ∧ y ≠ q) :
    ({x, y} : Finset (CollarVertex U V)) ∈
      ((collared L K (singleton : V → Finset V) ι).link {p, q}).faces := by
  refine ⟨insert_nonempty _ _, by simp [hx.1.symm, hx.2.symm, hy.1.symm, hy.2.symm],
    mem_faces_of_subset (collarCell_mem hι h ht s k)
    (fun z hz => hsub ?_) ⟨x, by simp⟩⟩
  simp only [mem_union, mem_insert, mem_singleton] at hz ⊢
  tauto

/-- A simplex of the surface at a vertex lies in a triangle that starts there. -/
theorem exists_triple_at {a : U} {σ : Finset U} (hσ : σ ∈ L.faces) (ha : a ∈ σ) :
    ∃ b c, IsTriple L a b c ∧ σ ⊆ {a, b, c} := by
  obtain ⟨p, q, r, ht, hsub⟩ := exists_triple hι h hσ
  have := hsub ha
  simp only [mem_insert, mem_singleton] at this
  rcases this with rfl | rfl | rfl
  · exact ⟨q, r, ht, hsub⟩
  · exact ⟨p, r, ht.swap12, by rwa [Finset.insert_comm]⟩
  · exact ⟨p, q, ht.swap23.swap12, hsub.trans fun x => by simp; tauto⟩

variable {a b c : U}

/-- An edge of an end over an edge of the surface. -/
theorem hasHub_sides (ht : IsTriple L a b c) (s : Bool) :
    HasHub (collared L K (singleton : V → Finset V) ι)
      {sideVertex ι s a, sideVertex ι s b} := by
  obtain ⟨p, q, hpq, hiff⟩ := exists_two_triples hι h ht.1 (ht.mem_faces (by simp) (by simp))
  have hp := (hiff p).2 (Or.inl rfl)
  have hq := (hiff q).2 (Or.inr rfl)
  have hne : sideVertex ι s a ≠ sideVertex ι s b := (sideVertex_injective hι s).ne ht.1
  have hZ : ∀ {r : U}, IsTriple L a b r → Relation.ReflTransGen
      (fun x y => ({x, y} : Finset (CollarVertex U V)) ∈
        ((collared L K (singleton : V → Finset V) ι).link
          {sideVertex ι s a, sideVertex ι s b}).faces) (centre₃ a b r) (centre₂ a b) :=
    fun hr => .single (link_step hι h hr s 1
      (by simp [collarCell, Finset.insert_subset_iff, Fin.exists_fin_succ])
      (by cases s <;> simp [sideVertex, centre₃]) (by cases s <;> simp [sideVertex, centre₂]))
  have hside : ∀ {r : U}, IsTriple L a b r → Relation.ReflTransGen
      (fun x y => ({x, y} : Finset (CollarVertex U V)) ∈
        ((collared L K (singleton : V → Finset V) ι).link
          {sideVertex ι s a, sideVertex ι s b}).faces) (sideVertex ι s r) (centre₂ a b) :=
    fun hr => .head (link_step hι h hr s 0
      (by simp [collarCell, Finset.insert_subset_iff, Fin.exists_fin_succ])
      ⟨(sideVertex_injective hι s).ne hr.2.1.symm, (sideVertex_injective hι s).ne hr.2.2.1.symm⟩
      (by cases s <;> simp [sideVertex, centre₃])) (hZ hr)
  refine ⟨centre₂ a b, fun x hx hxe => ?_⟩
  by_cases hxc : ∃ σ, x = centre σ
  · obtain ⟨⟨σ, hσ⟩, rfl⟩ := hxc
    obtain ⟨hL, hcomp⟩ := (mem_collared_iff_of_centre hι h (mem_insert_self _ _)).1 hxe
    have ca := hcomp _ (mem_insert_self _ _) (sideVertex ι s a) (by simp)
    have cb := hcomp _ (mem_insert_self _ _) (sideVertex ι s b) (by simp)
    rw [collarCompat_centre_sideVertex hι] at ca cb
    rcases eq_or_eq_of_pair_subset hι h hp hq hpq (hL _ (mem_insert_self _ _)) ca cb with
      rfl | rfl | rfl
    · exact .refl
    · exact hZ hp
    · exact hZ hq
  push Not at hxc
  have hnc : ∀ σ, centre σ ∉ insert x ({sideVertex ι s a, sideVertex ι s b} :
      Finset (CollarVertex U V)) := fun σ hm => by
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | hm | hm
    · exact hxc σ rfl
    all_goals cases s <;> simp [sideVertex] at hm
  rcases eq_image_of_forall_not_centre hxe hnc with ⟨w, hw, e⟩ | ⟨σ, hσ, e⟩
  · obtain ⟨v, -, rfl⟩ := mem_image.1 (e ▸ mem_insert_self x _ : x ∈ w.image top)
    have hs : s = true := by
      obtain ⟨v', -, hv'⟩ := mem_image.1
        (e ▸ (by simp : sideVertex ι s a ∈ insert (top v) ({sideVertex ι s a, sideVertex ι s b} :
          Finset (CollarVertex U V))) : sideVertex ι s a ∈ w.image top)
      cases s
      · simp [sideVertex] at hv'
      · rfl
    subst hs
    have hlift : ∀ {v v' : V}, Relation.ReflTransGen
        (fun x y => ({x, y} : Finset V) ∈ (K.link {ι a, ι b}).faces) v v' →
        Relation.ReflTransGen (fun x y => ({x, y} : Finset (CollarVertex U V)) ∈
          ((collared L K (singleton : V → Finset V) ι).link
            {sideVertex ι true a, sideVertex ι true b}).faces) (top v) (top v') :=
      fun hvv => Relation.ReflTransGen.lift top (fun x y ⟨_, hd, hu⟩ => by
        refine ⟨insert_nonempty _ _, ?_, ?_⟩
        · simpa [sideVertex] using hd
        · convert image_top_mem_collared (L := L) (ι := ι) hu using 1
          simp [sideVertex]) _ _ hvv
    have hv : ({v} : Finset V) ∈ (K.link {ι a, ι b}).faces := by
      refine mem_vertices_link.2 ⟨fun hm => hx ?_, ?_⟩
      · simpa [sideVertex] using hm
      · refine mem_of_image_top_mem (L := L) (ι := ι) ?_
        simpa [sideVertex, image_insert] using hxe
    have hab : ({ι a, ι b} : Finset V) ∈ K.faces := by
      simpa using image_mem_of_boundary hι h (ht.mem_faces (s := {a, b}) (by simp) (by simp))
    have hc : ({ι p} : Finset V) ∈ (K.link {ι a, ι b}).faces := by
      refine mem_vertices_link.2 ⟨?_, ?_⟩
      · simp [hι.eq_iff, hp.2.1.symm, hp.2.2.1.symm]
      · convert image_mem_of_boundary hι h hp.2.2.2 using 1
        ext; simp; tauto
    refine (hlift (h.connected_link _ hab (card_pair (hι.ne ht.1)) v (ι p) hv hc)).trans ?_
    exact hside hp
  · obtain ⟨u, -, rfl⟩ := mem_image.1 (e ▸ mem_insert_self x _ : x ∈ σ.image bottom)
    have hs : s = false := by
      obtain ⟨v', -, hv'⟩ := mem_image.1
        (e ▸ (by simp : sideVertex ι s a ∈ insert (bottom u) ({sideVertex ι s a, sideVertex ι s b} :
          Finset (CollarVertex U V))) : sideVertex ι s a ∈ σ.image bottom)
      cases s
      · rfl
      · simp [sideVertex] at hv'
    subst hs
    obtain rfl : ({u, a, b} : Finset U) = σ := Finset.image_injective bottom_injective
      (by simpa [sideVertex, image_insert] using e)
    simp [sideVertex] at hx
    exact hside ⟨ht.1, Ne.symm hx.1, Ne.symm hx.2, by
      convert hσ using 1; ext; simp; tauto⟩

/-- The edge from a vertex of an end to its centre. -/
theorem hasHub_vertex (ht : IsTriple L a b c) (s : Bool) :
    HasHub (collared L K (singleton : V → Finset V) ι) {sideVertex ι s a, centre₁ a} := by
  have step : ∀ {x y : U}, IsTriple L a x y →
      ({centre₂ a x, centre₃ a x y} : Finset (CollarVertex U V)) ∈
        ((collared L K (singleton : V → Finset V) ι).link
          {sideVertex ι s a, centre₁ a}).faces := fun {x y} hxy => by
    refine link_step hι h hxy s 2
      (by simp [collarCell, Finset.insert_subset_iff, Fin.exists_fin_succ]) ?_ ?_
    · refine ⟨by cases s <;> simp [sideVertex, centre₂], fun e => ?_⟩
      have e' := congrArg CollarVertex.rank e
      simp [centre₁, centre₂, CollarVertex.rank, hxy.1] at e'
    · refine ⟨by cases s <;> simp [sideVertex, centre₃], fun e => ?_⟩
      have e' := congrArg CollarVertex.rank e
      simp [centre₁, centre₃, CollarVertex.rank, hxy.card] at e'
  have hto : ∀ {x : U}, a ≠ x → ({a, x} : Finset U) ∈ L.faces → Relation.ReflTransGen
      (fun p q => ({p, q} : Finset (CollarVertex U V)) ∈
        ((collared L K (singleton : V → Finset V) ι).link
          {sideVertex ι s a, centre₁ a}).faces) (centre₂ a x) (centre₂ a b) := fun {x} hax he => by
    have key : ∀ {u v : U}, Relation.ReflTransGen (fun x y => IsTriple L a x y) u v →
        Relation.ReflTransGen (fun p q => ({p, q} : Finset (CollarVertex U V)) ∈
          ((collared L K (singleton : V → Finset V) ι).link
            {sideVertex ι s a, centre₁ a}).faces) (centre₂ a u) (centre₂ a v) := fun huv => by
      induction huv with
      | refl => exact .refl
      | @tail y z _ hxy ih =>
        refine (ih.tail (step hxy)).tail ?_
        have := step hxy.swap23
        rwa [show centre₃ a z y = (centre₃ a y z : CollarVertex U V) from by
          simp [centre₃, Finset.pair_comm], pair_comm (centre₂ a z)] at this
    exact key (reflTransGen_triples hι h hax he ht.1 (ht.mem_faces (by simp) (by simp)))
  refine ⟨centre₂ a b, fun x hx hxe => ?_⟩
  obtain ⟨hL, hcomp⟩ := (mem_collared_iff_of_centre hι h
    (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).1 hxe
  have ca := hcomp x (mem_insert_self _ _) (sideVertex ι s a)
    (by simp)
  have cza := hcomp x (mem_insert_self _ _) (centre₁ a)
    (by simp [centre₁])
  rcases exists_of_collarCompat_centre cza with ⟨⟨σ, hσ⟩, rfl⟩ | ⟨s', u, rfl, hu⟩
  · rw [collarCompat_centre_sideVertex hι] at ca
    obtain ⟨p, q, hpq, hsub⟩ := exists_triple_at hι h (hL _ (mem_insert_self _ _)) ca
    rcases eq_of_mem_of_subset_triple ca hsub with rfl | rfl | rfl | rfl
    · exact absurd (by simp [centre₁]) hx
    · exact hto hpq.1 (hpq.mem_faces (by simp) (by simp))
    · exact hto hpq.2.1 (hpq.mem_faces (by simp [Finset.insert_subset_iff]) (by simp))
    · exact .head (pair_mem_swap (step hpq)) (hto hpq.1 (hpq.mem_faces (by simp) (by simp)))
  · obtain rfl := eq_of_collarCompat_sideVertex ca
    obtain rfl := mem_singleton.1 hu
    exact absurd (by simp) hx

/-- The edge from a vertex of an end to the centre of an edge. -/
theorem hasHub_vertex_edge (ht : IsTriple L a b c) (s : Bool) :
    HasHub (collared L K (singleton : V → Finset V) ι) {sideVertex ι s a, centre₂ a b} := by
  obtain ⟨p, q, hpq, hiff⟩ := exists_two_triples hι h ht.1 (ht.mem_faces (by simp) (by simp))
  have hp := (hiff p).2 (Or.inl rfl)
  have hq := (hiff q).2 (Or.inr rfl)
  have hZ : ∀ {r : U}, IsTriple L a b r → ({centre₃ a b r, sideVertex ι s b} :
      Finset (CollarVertex U V)) ∈ ((collared L K (singleton : V → Finset V) ι).link
        {sideVertex ι s a, centre₂ a b}).faces := fun {r} hr => by
    refine link_step hι h hr s 1
      (by simp [collarCell, Finset.insert_subset_iff, Fin.exists_fin_succ]) ?_ ?_
    · exact ⟨(collarCell_injective hι hr s 1).ne (show (3 : Fin 4) ≠ 0 by decide),
        (collarCell_injective hι hr s 1).ne (show (3 : Fin 4) ≠ 2 by decide)⟩
    · exact ⟨(collarCell_injective hι hr s 1).ne (show (1 : Fin 4) ≠ 0 by decide),
        (collarCell_injective hι hr s 1).ne (show (1 : Fin 4) ≠ 2 by decide)⟩
  refine ⟨sideVertex ι s b, fun x hx hxe => ?_⟩
  obtain ⟨hL, hcomp⟩ := (mem_collared_iff_of_centre hι h
    (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).1 hxe
  have ca := hcomp x (mem_insert_self _ _) (sideVertex ι s a)
    (by simp)
  have cab := hcomp x (mem_insert_self _ _) (centre₂ a b)
    (by simp [centre₂])
  rcases exists_of_collarCompat_centre cab with ⟨⟨σ, hσ⟩, rfl⟩ | ⟨s', u, rfl, hu⟩
  · rw [collarCompat_centre_sideVertex hι] at ca
    rcases cab with h' | h'
    · have h'' : σ ⊆ {a, b, p} := h'.trans (by simp [Finset.insert_subset_iff])
      rcases eq_of_mem_of_subset_triple ca h'' with rfl | rfl | rfl | rfl
      · refine .head (link_step hι h hp s 2
          (y := centre₃ a b p)
          (by simp [collarCell, centre₁, Finset.insert_subset_iff, Fin.exists_fin_succ])
          ⟨(collarCell_injective hι hp s 2).ne (show (1 : Fin 4) ≠ 0 by decide),
            (collarCell_injective hι hp s 2).ne (show (1 : Fin 4) ≠ 2 by decide)⟩
          ⟨(collarCell_injective hι hp s 2).ne (show (3 : Fin 4) ≠ 0 by decide),
            (collarCell_injective hι hp s 2).ne (show (3 : Fin 4) ≠ 2 by decide)⟩)
          (.single (hZ hp))
      · exact absurd (by simp [centre₂]) hx
      all_goals exact (absurd (h' (show p ∈ _ by simp))
        (by simp [hp.2.1.symm, hp.2.2.1.symm]))
    · rcases eq_or_eq_of_pair_subset hι h hp hq hpq (hL _ (mem_insert_self _ _)) ca
        (h' (show b ∈ ({a, b} : Finset U) by simp)) with rfl | rfl | rfl
      · exact absurd (by simp [centre₂]) hx
      · exact .single (hZ hp)
      · exact .single (hZ hq)
  · obtain rfl := eq_of_collarCompat_sideVertex ca
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact absurd (by simp) hx
    · exact .refl

/-- The edge from a vertex of an end to the centre of a triangle. -/
theorem hasHub_vertex_apex (ht : IsTriple L a b c) (s : Bool) :
    HasHub (collared L K (singleton : V → Finset V) ι) {sideVertex ι s a, centre₃ a b c} := by
  have he : (centre₃ a c b : CollarVertex U V) = centre₃ a b c := by
    simp [centre₃, Finset.pair_comm c b]
  have i' := fun {x y z} (hx : IsTriple L x y z) k => collarCell_injective hι hx s k
  have hcb : Relation.ReflTransGen (fun x y => ({x, y} : Finset (CollarVertex U V)) ∈
      ((collared L K (singleton : V → Finset V) ι).link
        {sideVertex ι s a, centre₃ a b c}).faces) (sideVertex ι s c) (sideVertex ι s b) :=
    .single (link_step hι h ht s 0
      (by simp [collarCell, Finset.insert_subset_iff, Fin.exists_fin_succ])
      ⟨(i' ht 0).ne (show (2 : Fin 4) ≠ 0 by decide), (i' ht 0).ne (show (2 : Fin 4) ≠ 3 by decide)⟩
      ⟨(i' ht 0).ne (show (1 : Fin 4) ≠ 0 by decide), (i' ht 0).ne
          (show (1 : Fin 4) ≠ 3 by decide)⟩)
  have hab : ({centre₂ a b, sideVertex ι s b} : Finset (CollarVertex U V)) ∈
      ((collared L K (singleton : V → Finset V) ι).link
        {sideVertex ι s a, centre₃ a b c}).faces := link_step hι h ht s 1
      (by simp [collarCell, Finset.insert_subset_iff, Fin.exists_fin_succ])
      ⟨(i' ht 1).ne (show (2 : Fin 4) ≠ 0 by decide), (i' ht 1).ne (show (2 : Fin 4) ≠ 3 by decide)⟩
      ⟨(i' ht 1).ne (show (1 : Fin 4) ≠ 0 by decide), (i' ht 1).ne (show (1 : Fin 4) ≠ 3 by decide)⟩
  have hac : ({centre₂ a c, sideVertex ι s c} : Finset (CollarVertex U V)) ∈
      ((collared L K (singleton : V → Finset V) ι).link
        {sideVertex ι s a, centre₃ a b c}).faces := he ▸ link_step hι h ht.swap23 s 1
      (by simp [collarCell, Finset.insert_subset_iff, Fin.exists_fin_succ])
      ⟨(i' ht.swap23 1).ne (show (2 : Fin 4) ≠ 0 by decide),
        (i' ht.swap23 1).ne (show (2 : Fin 4) ≠ 3 by decide)⟩
      ⟨(i' ht.swap23 1).ne (show (1 : Fin 4) ≠ 0 by decide),
        (i' ht.swap23 1).ne (show (1 : Fin 4) ≠ 3 by decide)⟩
  have ha : ({centre₁ a, centre₂ a b} : Finset (CollarVertex U V)) ∈
      ((collared L K (singleton : V → Finset V) ι).link
        {sideVertex ι s a, centre₃ a b c}).faces := link_step hι h ht s 2
      (by simp [collarCell, Finset.insert_subset_iff, Fin.exists_fin_succ])
      ⟨(i' ht 2).ne (show (1 : Fin 4) ≠ 0 by decide), (i' ht 2).ne (show (1 : Fin 4) ≠ 3 by decide)⟩
      ⟨(i' ht 2).ne (show (2 : Fin 4) ≠ 0 by decide), (i' ht 2).ne (show (2 : Fin 4) ≠ 3 by decide)⟩
  refine ⟨sideVertex ι s b, fun x hx hxe => ?_⟩
  obtain ⟨hL, hcomp⟩ := (mem_collared_iff_of_centre hι h
    (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).1 hxe
  have ca := hcomp x (mem_insert_self _ _) (sideVertex ι s a)
    (by simp)
  have cz := hcomp x (mem_insert_self _ _) (centre₃ a b c)
    (by simp [centre₃])
  rcases exists_of_collarCompat_centre cz with ⟨⟨σ, hσ⟩, rfl⟩ | ⟨s', u, rfl, hu⟩
  · have hsub := subset_triple_of_collarCompat hι h ht (hL _ (mem_insert_self _ _)) cz
    rw [collarCompat_centre_sideVertex hι] at ca
    rcases eq_of_mem_of_subset_triple ca hsub with rfl | rfl | rfl | rfl
    · exact .head ha (.single hab)
    · exact .single hab
    · exact .head hac hcb
    · exact absurd (by simp [centre₃]) hx
  · obtain rfl := eq_of_collarCompat_sideVertex ca
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact absurd (by simp) hx
    · exact .refl
    · exact hcb

/-- The edge between the centres of a vertex and an edge. -/
theorem hasHub_centre_vertex_edge (ht : IsTriple L a b c) :
    HasHub (collared L K (singleton : V → Finset V) ι) {centre₁ a, centre₂ a b} := by
  obtain ⟨p, q, hpq, hiff⟩ := exists_two_triples hι h ht.1 (ht.mem_faces (by simp) (by simp))
  have hp := (hiff p).2 (Or.inl rfl)
  have hq := (hiff q).2 (Or.inr rfl)
  have hZ : ∀ {r : U} (s : Bool), IsTriple L a b r → ({centre₃ a b r, sideVertex ι s a} :
      Finset (CollarVertex U V)) ∈ ((collared L K (singleton : V → Finset V) ι).link
        {centre₁ a, centre₂ a b}).faces := fun {r} s hr => by
    refine link_step hι h hr s 2
      (by simp [collarCell, Finset.insert_subset_iff, Fin.exists_fin_succ]) ?_ ?_
    · exact ⟨(collarCell_injective hι hr s 2).ne (show (3 : Fin 4) ≠ 1 by decide),
        (collarCell_injective hι hr s 2).ne (show (3 : Fin 4) ≠ 2 by decide)⟩
    · exact ⟨(collarCell_injective hι hr s 2).ne (show (0 : Fin 4) ≠ 1 by decide),
        (collarCell_injective hι hr s 2).ne (show (0 : Fin 4) ≠ 2 by decide)⟩
  refine ⟨sideVertex ι false a, fun x hx hxe => ?_⟩
  obtain ⟨hL, hcomp⟩ := (mem_collared_iff_of_centre hι h
    (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).1 hxe
  have cza := hcomp x (mem_insert_self _ _) (centre₁ a)
    (by simp [centre₁])
  have cab := hcomp x (mem_insert_self _ _) (centre₂ a b)
    (by simp [centre₂])
  rcases exists_of_collarCompat_centre cza with ⟨⟨σ, hσ⟩, rfl⟩ | ⟨s', u, rfl, hu⟩
  · have ha : a ∈ σ := by
      rcases cza with h' | h'
      · rcases subset_singleton_iff.1 h' with e | e
        · exact absurd e hσ.ne_empty
        · exact (show σ = {a} from e) ▸ mem_singleton_self a
      · exact singleton_subset_iff.1 h'
    by_cases hb : b ∈ σ
    · rcases eq_or_eq_of_pair_subset hι h hp hq hpq (hL _ (mem_insert_self _ _)) ha hb with
        rfl | rfl | rfl
      · exact absurd (by simp [centre₂]) hx
      · exact .single (hZ false hp)
      · exact .single (hZ false hq)
    · rcases cab with h' | h'
      · have h'' : σ ⊆ {a, b, p} := h'.trans (by simp [Finset.insert_subset_iff])
        rcases eq_of_mem_of_subset_triple ha h'' with rfl | rfl | rfl | rfl
        · exact absurd (by simp [centre₁]) hx
        · simp at hb
        · exact absurd (h' (show p ∈ ({a, p} : Finset U) by simp))
            (by simp [hp.2.1.symm, hp.2.2.1.symm])
        · simp at hb
      · exact absurd (h' (show b ∈ ({a, b} : Finset U) by simp)) hb
  · obtain rfl := mem_singleton.1 hu
    cases s'
    · exact .refl
    · exact .head (pair_mem_swap (hZ true hp)) (.single (hZ false hp))

/-- The edge between the centres of a vertex and a triangle. -/
theorem hasHub_centre_vertex_apex (ht : IsTriple L a b c) :
    HasHub (collared L K (singleton : V → Finset V) ι) {centre₁ a, centre₃ a b c} := by
  have he : (centre₃ a c b : CollarVertex U V) = centre₃ a b c := by
    simp [centre₃, Finset.pair_comm c b]
  have hy : ∀ {y z : U} (s : Bool), IsTriple L a y z →
      ({centre₂ a y, sideVertex ι s a} : Finset (CollarVertex U V)) ∈
        ((collared L K (singleton : V → Finset V) ι).link
          {centre₁ a, centre₃ a y z}).faces := fun {y z} s hyz => by
    refine link_step hι h hyz s 2
      (by simp [collarCell, Finset.insert_subset_iff, Fin.exists_fin_succ]) ?_ ?_
    · exact ⟨(collarCell_injective hι hyz s 2).ne (show (2 : Fin 4) ≠ 1 by decide),
        (collarCell_injective hι hyz s 2).ne (show (2 : Fin 4) ≠ 3 by decide)⟩
    · exact ⟨(collarCell_injective hι hyz s 2).ne (show (0 : Fin 4) ≠ 1 by decide),
        (collarCell_injective hι hyz s 2).ne (show (0 : Fin 4) ≠ 3 by decide)⟩
  refine ⟨sideVertex ι false a, fun x hx hxe => ?_⟩
  obtain ⟨hL, hcomp⟩ := (mem_collared_iff_of_centre hι h
    (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).1 hxe
  have cza := hcomp x (mem_insert_self _ _) (centre₁ a)
    (by simp [centre₁])
  have cz := hcomp x (mem_insert_self _ _) (centre₃ a b c)
    (by simp [centre₃])
  rcases exists_of_collarCompat_centre cza with ⟨⟨σ, hσ⟩, rfl⟩ | ⟨s', u, rfl, hu⟩
  · have hsub := subset_triple_of_collarCompat hι h ht (hL _ (mem_insert_self _ _)) cz
    have ha : a ∈ σ := by
      rcases cza with h' | h'
      · rcases subset_singleton_iff.1 h' with e | e
        · exact absurd e hσ.ne_empty
        · exact (show σ = {a} from e) ▸ mem_singleton_self a
      · exact singleton_subset_iff.1 h'
    rcases eq_of_mem_of_subset_triple ha hsub with rfl | rfl | rfl | rfl
    · exact absurd (by simp [centre₁]) hx
    · exact .single (hy false ht)
    · exact .single (he ▸ hy false ht.swap23)
    · exact absurd (by simp [centre₃]) hx
  · obtain rfl := mem_singleton.1 hu
    cases s'
    · exact .refl
    · exact .head (pair_mem_swap (hy true ht)) (.single (hy false ht))

/-- The edge between the centres of an edge and a triangle. -/
theorem hasHub_centre_edge_apex (ht : IsTriple L a b c) :
    HasHub (collared L K (singleton : V → Finset V) ι) {centre₂ a b, centre₃ a b c} := by
  have he2 : (centre₂ b a : CollarVertex U V) = centre₂ a b := by
    simp [centre₂, Finset.pair_comm]
  have he3 : (centre₃ b a c : CollarVertex U V) = centre₃ a b c := by
    simp [centre₃, Finset.insert_comm]
  have hv : ∀ {x y : U} (s : Bool), IsTriple L x y c →
      ({sideVertex ι s x, centre₁ x} : Finset (CollarVertex U V)) ∈
        ((collared L K (singleton : V → Finset V) ι).link
          {centre₂ x y, centre₃ x y c}).faces := fun {x y} s hxy => by
    refine link_step hι h hxy s 2
      (by simp [collarCell, Finset.insert_subset_iff, Fin.exists_fin_succ]) ?_ ?_
    · exact ⟨(collarCell_injective hι hxy s 2).ne (show (0 : Fin 4) ≠ 2 by decide),
        (collarCell_injective hι hxy s 2).ne (show (0 : Fin 4) ≠ 3 by decide)⟩
    · exact ⟨(collarCell_injective hι hxy s 2).ne (show (1 : Fin 4) ≠ 2 by decide),
        (collarCell_injective hι hxy s 2).ne (show (1 : Fin 4) ≠ 3 by decide)⟩
  have hba : ∀ s : Bool, Relation.ReflTransGen (fun x y => ({x, y} : Finset (CollarVertex U V)) ∈
      ((collared L K (singleton : V → Finset V) ι).link {centre₂ a b, centre₃ a b c}).faces)
      (sideVertex ι s b) (centre₁ a) := fun s => by
    refine .head (link_step hι h ht s 1 (y := sideVertex ι s a)
      (by simp [collarCell, Finset.insert_subset_iff, Fin.exists_fin_succ]) ?_ ?_)
          (.single (hv s ht))
    · exact ⟨(collarCell_injective hι ht s 1).ne (show (1 : Fin 4) ≠ 2 by decide),
        (collarCell_injective hι ht s 1).ne (show (1 : Fin 4) ≠ 3 by decide)⟩
    · exact ⟨(collarCell_injective hι ht s 1).ne (show (0 : Fin 4) ≠ 2 by decide),
        (collarCell_injective hι ht s 1).ne (show (0 : Fin 4) ≠ 3 by decide)⟩
  refine ⟨centre₁ a, fun x hx hxe => ?_⟩
  obtain ⟨hL, hcomp⟩ := (mem_collared_iff_of_centre hι h
    (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).1 hxe
  have cab := hcomp x (mem_insert_self _ _) (centre₂ a b)
    (by simp [centre₂])
  have cz := hcomp x (mem_insert_self _ _) (centre₃ a b c)
    (by simp [centre₃])
  rcases exists_of_collarCompat_centre cab with ⟨⟨σ, hσ⟩, rfl⟩ | ⟨s', u, rfl, hu⟩
  · have hsub := subset_triple_of_collarCompat hι h ht (hL _ (mem_insert_self _ _)) cz
    rcases cab with h' | h'
    · by_cases ha : a ∈ σ
      · rcases eq_of_mem_of_subset_triple ha hsub with rfl | rfl | rfl | rfl
        · exact .refl
        · exact absurd (by simp [centre₂]) hx
        · exact absurd (h' (show c ∈ ({a, c} : Finset U) by simp))
            (by simp [ht.2.1.symm, ht.2.2.1.symm])
        · exact absurd (by simp [centre₃]) hx
      · obtain rfl : σ = {b} := by
          refine eq_singleton_iff_nonempty_unique_mem.2 ⟨hσ, fun y hy => ?_⟩
          have := h' hy
          simp only [mem_insert, mem_singleton] at this
          exact this.resolve_left fun e => ha (e ▸ hy)
        have hb := pair_mem_swap (hv false ht.swap12)
        rw [he2, he3] at hb
        exact .head hb (hba false)
    · rcases eq_of_mem_of_subset_triple (h' (show a ∈ ({a, b} : Finset U) by simp)) hsub with
        rfl | rfl | rfl | rfl
      · exact .refl
      · exact absurd (by simp [centre₂]) hx
      · exact absurd (h' (show b ∈ ({a, b} : Finset U) by simp))
          (by simp [ht.1.symm, ht.2.2.1])
      · exact absurd (by simp [centre₃]) hx
  · simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact .single (hv s' ht)
    · exact hba s'

/-- Every edge of a cell has a hub in its link. -/
theorem hasHub_cell (ht : IsTriple L a b c) (s : Bool) : ∀ (k : Fin 3) (p q : Fin 4), p < q →
    HasHub (collared L K (singleton : V → Finset V) ι)
      {collarCell ι s k a b c p, collarCell ι s k a b c q} := by
  have e1 : (centre₃ b a c : CollarVertex U V) = centre₃ a b c := by
    simp [centre₃, Finset.insert_comm]
  have e2 : (centre₂ b a : CollarVertex U V) = centre₂ a b := by
    simp [centre₂, Finset.pair_comm]
  have e3 : (centre₃ c a b : CollarVertex U V) = centre₃ a b c := by
    simp only [centre₃, CollarVertex.centre.injEq, Subtype.mk.injEq]
    ext x; simp; tauto
  intro k p q
  match k, p, q with
  | 0, 0, 1 => exact fun _ => hasHub_sides hι h ht s
  | 0, 0, 2 => exact fun _ => hasHub_sides hι h ht.swap23 s
  | 0, 1, 2 => exact fun _ => hasHub_sides hι h ht.swap12.swap23 s
  | 0, 0, 3 => exact fun _ => hasHub_vertex_apex hι h ht s
  | 0, 1, 3 =>
    intro _
    have := hasHub_vertex_apex hι h ht.swap12 s
    rw [e1] at this
    exact this
  | 0, 2, 3 =>
    intro _
    have := hasHub_vertex_apex hι h ht.swap23.swap12 s
    rw [e3] at this
    exact this
  | 1, 0, 1 => exact fun _ => hasHub_sides hι h ht s
  | 1, 0, 2 => exact fun _ => hasHub_vertex_edge hι h ht s
  | 1, 1, 2 =>
    intro _
    have := hasHub_vertex_edge hι h ht.swap12 s
    rw [e2] at this
    exact this
  | 1, 0, 3 => exact fun _ => hasHub_vertex_apex hι h ht s
  | 1, 1, 3 =>
    intro _
    have := hasHub_vertex_apex hι h ht.swap12 s
    rw [e1] at this
    exact this
  | 1, 2, 3 => exact fun _ => hasHub_centre_edge_apex hι h ht
  | 2, 0, 1 => exact fun _ => hasHub_vertex hι h ht s
  | 2, 0, 2 => exact fun _ => hasHub_vertex_edge hι h ht s
  | 2, 0, 3 => exact fun _ => hasHub_vertex_apex hι h ht s
  | 2, 1, 2 => exact fun _ => hasHub_centre_vertex_edge hι h ht
  | 2, 1, 3 => exact fun _ => hasHub_centre_vertex_apex hι h ht
  | 2, 2, 3 => exact fun _ => hasHub_centre_edge_apex hι h ht
  | 0, 0, 0 | 0, 1, 0 | 0, 1, 1 | 0, 2, 0 | 0, 2, 1 | 0, 2, 2 | 0, 3, 0 | 0, 3, 1 | 0, 3, 2
  | 0, 3, 3 | 1, 0, 0 | 1, 1, 0 | 1, 1, 1 | 1, 2, 0 | 1, 2, 1 | 1, 2, 2 | 1, 3, 0 | 1, 3, 1
  | 1, 3, 2 | 1, 3, 3 | 2, 0, 0 | 2, 1, 0 | 2, 1, 1 | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 | 2, 3, 0
  | 2, 3, 1 | 2, 3, 2 | 2, 3, 3 =>
    exact fun hlt => absurd hlt (by decide)

/-- The links of the edges are connected. -/
theorem connected_link_collared {e : Finset (CollarVertex U V)}
    (he : e ∈ (collared L K (singleton : V → Finset V) ι).faces) (h2 : e.card = 2)
    {x y : CollarVertex U V}
    (hx : ({x} : Finset (CollarVertex U V)) ∈
      ((collared L K (singleton : V → Finset V) ι).link e).faces)
    (hy : ({y} : Finset (CollarVertex U V)) ∈
      ((collared L K (singleton : V → Finset V) ι).link e).faces) :
    Relation.ReflTransGen (fun x y => ({x, y} : Finset (CollarVertex U V)) ∈
      ((collared L K (singleton : V → Finset V) ι).link e).faces) x y := by
  have hsymm : ∀ {u v}, Relation.ReflTransGen (fun x y => ({x, y} : Finset (CollarVertex U V)) ∈
      ((collared L K (singleton : V → Finset V) ι).link e).faces) u v →
      Relation.ReflTransGen (fun x y => ({x, y} : Finset (CollarVertex U V)) ∈
        ((collared L K (singleton : V → Finset V) ι).link e).faces) v u := fun huv => by
    induction huv with
    | refl => exact .refl
    | tail _ hxy ih => exact .head (pair_mem_swap hxy) ih
  have of_hub : HasHub (collared L K (singleton : V → Finset V) ι) e →
      Relation.ReflTransGen (fun x y => ({x, y} : Finset (CollarVertex U V)) ∈
        ((collared L K (singleton : V → Finset V) ι).link e).faces) x y := fun ⟨z, hz⟩ => by
    obtain ⟨hxe, hxA⟩ := mem_vertices_link.1 hx
    obtain ⟨hye, hyA⟩ := mem_vertices_link.1 hy
    exact (hz x hxe hxA).trans (hsymm (hz y hye hyA))
  by_cases hoff : ∃ z ∈ e, ∀ v, z ≠ top v
  · obtain ⟨s, k, a, b, c, hT, hsub⟩ := exists_collarCell hι h he hoff
    obtain ⟨u, w, huw, rfl⟩ := card_eq_two.1 h2
    obtain ⟨p, -, rfl⟩ := mem_image.1 (hsub (mem_insert_self u _))
    obtain ⟨q, -, rfl⟩ := mem_image.1 (hsub (mem_insert_of_mem (mem_singleton_self w)))
    rcases lt_trichotomy p q with hlt | rfl | hlt
    · exact of_hub (hasHub_cell hι h hT s k p q hlt)
    · exact absurd rfl huw
    · exact of_hub (pair_comm (collarCell ι s k a b c q) _ ▸ hasHub_cell hι h hT s k q p hlt)
  push Not at hoff
  obtain ⟨a, rfl⟩ : ∃ a : Finset V, e = a.image top := ⟨topPart e, Finset.ext fun z =>
    ⟨fun hz => by obtain ⟨v, rfl⟩ := hoff z hz; simpa using hz, fun hz => by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
      simpa using hv⟩⟩
  rw [card_image_of_injective _ top_injective] at h2
  by_cases hb : a ∈ (L.map ι).faces
  · obtain ⟨σ, hσ, rfl⟩ := mem_faces_map.1 hb
    rw [card_image_of_injective _ hι] at h2
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 h2
    obtain ⟨r, r', -, hiff⟩ := exists_two_triples hι h hpq hσ
    refine of_hub ?_
    simpa [sideVertex, image_insert] using hasHub_sides hι h ((hiff r).2 (Or.inl rfl)) true
  · have haK := mem_of_image_top_mem he
    have hne : a.Nonempty := card_pos.1 (by omega)
    have hv : ∀ {z}, ({z} : Finset (CollarVertex U V)) ∈
        ((collared L K (singleton : V → Finset V) ι).link (a.image top)).faces →
        ∃ v, z = top v ∧ ({v} : Finset V) ∈ (K.link a).faces := fun {z} hz => by
      obtain ⟨hze, hzA⟩ := mem_vertices_link.1 hz
      rcases exists_of_insert_image_top hne hzA with ⟨v, rfl, hv⟩ | ⟨σ, rfl, hσ, hsub⟩
      · exact ⟨v, rfl, mem_vertices_link.2 ⟨fun hm => hze (mem_image_of_mem _ hm), hv⟩⟩
      · exact absurd (mem_faces_of_subset ((image_mem_faces_map hι).2 hσ) hsub hne) hb
    obtain ⟨v, rfl, hvK⟩ := hv hx
    obtain ⟨v', rfl, hvK'⟩ := hv hy
    refine Relation.ReflTransGen.lift top (fun p q ⟨_, hd, hu⟩ => ?_) _ _
      (h.connected_link a haK h2 v v' hvK hvK')
    refine ⟨insert_nonempty _ _, ?_, ?_⟩
    · simpa [Finset.disjoint_left] using hd
    · convert image_top_mem_collared (L := L) (ι := ι) hu using 1
      simp

end Edges

end PreAbstractSimplicialComplex
