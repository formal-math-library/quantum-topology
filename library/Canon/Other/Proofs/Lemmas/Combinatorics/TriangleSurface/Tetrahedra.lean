import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions
import Mathlib.Data.Nat.Choose.Sum

/-!
# Sets of tetrahedra with the local structure of a three-manifold

A finite set of four-element sets has this structure when a triangle lies in at most two of them,
those at an edge or a vertex are joined through triangles there, and the alternating count of the
simplices around a simplex is zero at the boundary and one inside. The counts of simplices that
follow from this.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {Q R : Finset (Finset α)} {c e q u : Finset α}

/-- The nonempty subsets of the members. -/
def simplices (Q : Finset (Finset α)) : Finset (Finset α) :=
  (Q.biUnion Finset.powerset).filter (·.Nonempty)

/-- The alternating count of a family of sets. -/
def alternatingCount (C : Finset (Finset α)) : ℤ := ∑ s ∈ C, (-1) ^ s.card

/-- Membership in the simplices. -/
theorem mem_simplices {s : Finset α} : s ∈ simplices Q ↔ s.Nonempty ∧ ∃ q ∈ Q, s ⊆ q := by
  simp [simplices, and_comm]

/-- The set lies in a triangle of a single member. -/
def IsBoundaryFace (Q : Finset (Finset α)) (c : Finset α) : Prop :=
  ∃ u, u.card = 3 ∧ c ⊆ u ∧ degree Q u = 1

/-- Two members share a triangle that contains `c`. -/
def TetAdj (Q : Finset (Finset α)) (c q q' : Finset α) : Prop :=
  q ∈ Q ∧ q' ∈ Q ∧ ∃ u, u.card = 3 ∧ c ⊆ u ∧ u ⊆ q ∧ u ⊆ q'

/-- The alternating count of the simplices around `c`. -/
def starCount (Q : Finset (Finset α)) (c : Finset α) : ℤ :=
  alternatingCount ((simplices Q).filter (c ⊆ ·))

/-- The local structure of a three-manifold with boundary on a set of tetrahedra. -/
structure IsThreeManifoldComplex (Q : Finset (Finset α)) : Prop where
  card_eq : ∀ q ∈ Q, q.card = 4
  degree_le : ∀ u : Finset α, u.card = 3 → degree Q u ≤ 2
  star_connected : ∀ c : Finset α, c.Nonempty → c.card ≤ 2 → ∀ q ∈ Q, c ⊆ q → ∀ q' ∈ Q, c ⊆ q' →
    Relation.ReflTransGen (TetAdj Q c) q q'
  starCount_of_boundary : ∀ c ∈ simplices Q, c.card ≤ 2 → IsBoundaryFace Q c → starCount Q c = 0
  starCount_of_interior : ∀ c ∈ simplices Q, c.card ≤ 2 → ¬ IsBoundaryFace Q c → starCount Q c = 1

/-- In a tetrahedron two triangles contain a given edge. -/
theorem card_triangles_at (hq : q.card = 4) (he : e.card = 2) (heq : e ⊆ q) :
    ((q.powersetCard 3).filter (e ⊆ ·)).card = 2 := by
  have h : (q.powersetCard 3).filter (e ⊆ ·) = (q \ e).image q.erase := by
    ext u
    simp only [mem_filter, mem_powersetCard, mem_image, mem_sdiff]
    constructor
    · rintro ⟨⟨huq, hu⟩, heu⟩
      obtain ⟨w, hw, hwu⟩ := exists_mem_notMem_of_card_lt_card (by omega : u.card < q.card)
      refine ⟨w, ⟨hw, fun h => hwu (heu h)⟩, (eq_of_subset_of_card_le ?_ ?_).symm⟩
      · exact fun v hv => mem_erase.2 ⟨fun h => hwu (h ▸ hv), huq hv⟩
      · rw [card_erase_of_mem hw, hu, hq]
    · rintro ⟨w, ⟨hw, hwe⟩, rfl⟩
      exact ⟨⟨erase_subset _ _, by rw [card_erase_of_mem hw, hq]⟩,
        fun v hv => mem_erase.2 ⟨fun h => hwe (h ▸ hv), heq hv⟩⟩
  rw [h, card_image_of_injOn ((erase_injOn q).mono (by exact sdiff_subset)),
    card_sdiff_of_subset heq]
  omega

/-- Around an edge the members count each twice among the triangles there. -/
theorem two_mul_card_eq_sum_degree (h4 : ∀ q ∈ R, q.card = 4) (he : e.card = 2)
    (heR : ∀ q ∈ R, e ⊆ q) :
    2 * R.card = ∑ u ∈ (R.biUnion fun q => q.powersetCard 3).filter (e ⊆ ·), degree R u := by
  simp only [degree, card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun q hq => ?_
  rw [← card_filter, ← card_triangles_at (h4 q hq) he (heR q hq)]
  refine congrArg card ?_
  ext u
  simp only [mem_filter, mem_biUnion, mem_powersetCard]
  exact ⟨fun ⟨⟨hu, hc⟩, heu⟩ => ⟨⟨⟨q, hq, hu, hc⟩, heu⟩, hu⟩,
    fun ⟨⟨⟨_, _, _, hc⟩, heu⟩, hu⟩ => ⟨⟨hu, hc⟩, heu⟩⟩

/-- A member of a simplex family is one of its simplices. -/
theorem mem_simplices_self (hq : q ∈ Q) (hne : q.Nonempty) : q ∈ simplices Q :=
  mem_simplices.2 ⟨hne, q, hq, subset_rfl⟩

/-- Simplices of four points are the members. -/
theorem mem_of_card_four (h4 : ∀ q ∈ Q, q.card = 4) (hc : c ∈ simplices Q) (h : c.card = 4) :
    c ∈ Q := by
  obtain ⟨-, q, hq, hcq⟩ := mem_simplices.1 hc
  rwa [eq_of_subset_of_card_le hcq (by rw [h, h4 q hq])]

/-- A simplex has at most four points. -/
theorem card_le_four (h4 : ∀ q ∈ Q, q.card = 4) (hc : c ∈ simplices Q) : c.card ≤ 4 := by
  obtain ⟨-, q, hq, hcq⟩ := mem_simplices.1 hc
  exact h4 q hq ▸ card_le_card hcq

/-- The count around a triangle. -/
theorem starCount_of_card_three (h4 : ∀ q ∈ Q, q.card = 4) (hu : u ∈ simplices Q)
    (h : u.card = 3) : starCount Q u = degree Q u - 1 := by
  have hset : (simplices Q).filter (u ⊆ ·) = insert u (Q.filter (u ⊆ ·)) := by
    ext s
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hs, hus⟩
      have := card_le_card hus
      have := card_le_four h4 hs
      rcases (show s.card = 3 ∨ s.card = 4 by omega) with hc | hc
      · exact .inl (eq_of_subset_of_card_le hus (by omega)).symm
      · exact .inr ⟨mem_of_card_four h4 hs hc, hus⟩
    · rintro (rfl | ⟨hs, hus⟩)
      · exact ⟨hu, subset_rfl⟩
      · exact ⟨mem_simplices_self hs (card_pos.1 (by rw [h4 s hs]; norm_num)), hus⟩
  have hnot : u ∉ Q.filter (u ⊆ ·) := fun hm => by
    have := h4 u (mem_filter.1 hm).1
    omega
  rw [starCount, alternatingCount, hset, sum_insert hnot, h,
    sum_congr rfl (g := fun _ => (1 : ℤ)) fun s hs => by
      rw [h4 s (mem_filter.1 hs).1]; norm_num]
  rw [sum_const, nsmul_one, degree]
  ring

/-- The count around a boundary face of a triangle is zero. -/
theorem IsThreeManifoldComplex.starCount_eq_zero (hQ : IsThreeManifoldComplex Q)
    (hc : c ∈ simplices Q) (hc3 : c.card ≤ 3) (hb : IsBoundaryFace Q c) : starCount Q c = 0 := by
  rcases Nat.lt_or_ge c.card 3 with h | h
  · exact hQ.starCount_of_boundary c hc (by omega) hb
  · obtain ⟨u, hu, hcu, hd⟩ := hb
    rw [← eq_of_subset_of_card_le hcu (by omega)] at hd
    rw [starCount_of_card_three hQ.card_eq hc (by omega), hd]
    norm_num

/-- The count around an interior face of a triangle is one. -/
theorem IsThreeManifoldComplex.starCount_eq_one (hQ : IsThreeManifoldComplex Q)
    (hc : c ∈ simplices Q) (hc3 : c.card ≤ 3) (hb : ¬ IsBoundaryFace Q c) :
    starCount Q c = 1 := by
  rcases Nat.lt_or_ge c.card 3 with h | h
  · exact hQ.starCount_of_interior c hc (by omega) hb
  · obtain ⟨-, q, hq, hcq⟩ := mem_simplices.1 hc
    have hpos : 0 < degree Q c := card_pos.2 ⟨q, mem_filter.2 ⟨hq, hcq⟩⟩
    have h2 := hQ.degree_le c (by omega)
    have h1 : degree Q c ≠ 1 := fun h1 => hb ⟨c, by omega, subset_rfl, h1⟩
    rw [starCount_of_card_three hQ.card_eq hc (by omega), show degree Q c = 2 by omega]
    norm_num

/-- At a boundary edge exactly two triangles lie in a single member. -/
theorem IsThreeManifoldComplex.card_boundary_triangles_at (hQ : IsThreeManifoldComplex Q)
    (he : e.card = 2) (hs : e ∈ simplices Q) (hb : IsBoundaryFace Q e) :
    (((Q.biUnion fun q => q.powersetCard 3).filter (e ⊆ ·)).filter
      fun u => degree Q u = 1).card = 2 := by
  set U := (Q.biUnion fun q => q.powersetCard 3).filter (e ⊆ ·) with hU
  set P := Q.filter (e ⊆ ·) with hP
  have hmemU : ∀ {u : Finset α}, u ∈ U ↔ (u.card = 3 ∧ ∃ q ∈ Q, u ⊆ q) ∧ e ⊆ u := fun {u} => by
    simp only [hU, mem_filter, mem_biUnion, mem_powersetCard]
    grind
  have hset : (simplices Q).filter (e ⊆ ·) = insert e (U ∪ P) := by
    ext s
    simp only [mem_filter, mem_insert, mem_union, hmemU, hP]
    constructor
    · rintro ⟨hs', hes⟩
      have := card_le_card hes
      have := card_le_four hQ.card_eq hs'
      rcases (show s.card = 2 ∨ s.card = 3 ∨ s.card = 4 by omega) with hc | hc | hc
      · exact .inl (eq_of_subset_of_card_le hes (by omega)).symm
      · exact .inr (.inl ⟨⟨hc, (mem_simplices.1 hs').2⟩, hes⟩)
      · exact .inr (.inr ⟨mem_of_card_four hQ.card_eq hs' hc, hes⟩)
    · rintro (rfl | ⟨⟨hc, hq⟩, hes⟩ | ⟨hq, hes⟩)
      · exact ⟨hs, subset_rfl⟩
      · exact ⟨mem_simplices.2 ⟨card_pos.1 (by omega), hq⟩, hes⟩
      · exact ⟨mem_simplices_self hq (card_pos.1 (by rw [hQ.card_eq s hq]; norm_num)), hes⟩
  have h4P : ∀ q ∈ P, q.card = 4 := fun q hq => hQ.card_eq q (mem_filter.1 hq).1
  have hdis : Disjoint U P := disjoint_left.2 fun u hu hu' => by
    have := h4P u hu'
    have := (hmemU.1 hu).1.1
    omega
  have hne : e ∉ U ∪ P := fun h => by
    rcases mem_union.1 h with h | h
    · have := (hmemU.1 h).1.1; omega
    · have := h4P e h; omega
  have hcount := hQ.starCount_of_boundary e hs he.le hb
  rw [starCount, alternatingCount, hset, sum_insert hne, sum_union hdis, he,
    sum_congr rfl (g := fun _ => (-1 : ℤ)) (fun u hu => by rw [(hmemU.1 hu).1.1]; norm_num),
    sum_congr rfl (s₁ := P) (g := fun _ => (1 : ℤ)) (fun u hu => by rw [h4P u hu]; norm_num)]
    at hcount
  simp only [sum_const, nsmul_eq_mul] at hcount
  have hhand := two_mul_card_eq_sum_degree h4P he fun q hq => (mem_filter.1 hq).2
  have hsame : ∀ u ∈ U, degree P u = degree Q u := fun u hu => by
    refine congrArg card ?_
    ext q
    simp only [hP, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ((hmemU.1 hu).2).trans h.2⟩, h.2⟩⟩
  have hUeq : (P.biUnion fun q => q.powersetCard 3).filter (e ⊆ ·) = U := by
    ext u
    simp only [hU, hP, mem_filter, mem_biUnion, mem_powersetCard]
    exact ⟨fun ⟨⟨q, hq, hu⟩, h⟩ => ⟨⟨q, hq.1, hu⟩, h⟩,
      fun ⟨⟨q, hq, hu⟩, h⟩ => ⟨⟨q, ⟨hq, h.trans hu.1⟩, hu⟩, h⟩⟩
  rw [hUeq, sum_congr rfl hsame] at hhand
  have hdeg : ∀ u ∈ U, degree Q u + (if degree Q u = 1 then 1 else 0) = 2 := fun u hu => by
    obtain ⟨⟨hc, q, hq, huq⟩, -⟩ := hmemU.1 hu
    have hpos : 0 < degree Q u := card_pos.2 ⟨q, mem_filter.2 ⟨hq, huq⟩⟩
    have := hQ.degree_le u hc
    split_ifs <;> omega
  have htot := sum_congr rfl hdeg (s₁ := U)
  rw [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul] at htot
  simp only [mul_neg, mul_one, neg_one_sq] at hcount
  change _ = ∑ x ∈ U, degree Q x at hhand
  omega

/-- The alternating sum over the nonempty subsets of a set. -/
theorem sum_neg_one_pow_succ_card (x : Finset α) :
    ∑ c ∈ x.powerset.filter (·.Nonempty), (-1 : ℤ) ^ (c.card + 1) =
      if x = ∅ then 0 else 1 := by
  have h := Finset.sum_powerset_neg_one_pow_card (x := x)
  have hsplit : x.powerset.filter (·.Nonempty) = x.powerset.erase ∅ := by
    ext c
    simp [nonempty_iff_ne_empty, and_comm]
  rw [hsplit, sum_erase_eq_sub (empty_mem_powerset x)]
  simp only [pow_succ, mul_neg, mul_one, sum_neg_distrib, h, card_empty, pow_zero]
  split_ifs <;> norm_num

/-- Counting the simplices around the faces of a subcomplex, with signs, counts once each simplex
that meets it, if it contains every simplex on its vertices. -/
theorem sum_starCount {C : Finset (Finset α)} {A : Finset α}
    (hC : ∀ c, c ∈ C ↔ c ∈ simplices Q ∧ c ⊆ A) :
    ∑ c ∈ C, (-1) ^ (c.card + 1) * starCount Q c =
      alternatingCount ((simplices Q).filter fun s => (s ∩ A).Nonempty) := by
  simp only [starCount, alternatingCount, mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  simp only [mul_ite, mul_zero]
  rw [← sum_filter]
  have hset : C.filter (· ⊆ s) = (s ∩ A).powerset.filter (·.Nonempty) := by
    ext c
    obtain ⟨hne, q, hq, hsq⟩ := mem_simplices.1 hs
    simp only [mem_filter, hC, mem_powerset, subset_inter_iff]
    exact ⟨fun h => ⟨⟨h.2, h.1.2⟩, (mem_simplices.1 h.1.1).1⟩,
      fun h => ⟨⟨mem_simplices.2 ⟨h.2, q, hq, h.1.1.trans hsq⟩, h.1.2⟩, h.1.1⟩⟩
  rw [← sum_mul, hset, sum_neg_one_pow_succ_card]
  rcases eq_or_ne (s ∩ A) ∅ with h | h <;> simp [h, nonempty_iff_ne_empty]

/-- The alternating count of the faces of a set of triangles is minus its Euler characteristic. -/
theorem alternatingCount_simplices_triangles {T : Finset (Finset α)}
    (h3 : ∀ t ∈ T, t.card = 3) : alternatingCount (simplices T) = -eulerChar T := by
  have h1 : (simplices T).filter (·.card = 1) = (vertices T).image ({·} : α → Finset α) := by
    ext c
    simp only [mem_filter, mem_image, mem_simplices, card_eq_one, mem_vertices]
    constructor
    · rintro ⟨⟨-, t, ht, hct⟩, v, rfl⟩
      exact ⟨v, ⟨t, ht, hct (mem_singleton_self v)⟩, rfl⟩
    · rintro ⟨v, ⟨t, ht, hv⟩, rfl⟩
      exact ⟨⟨singleton_nonempty v, t, ht, singleton_subset_iff.2 hv⟩, v, rfl⟩
  have h2 : (simplices T).filter (·.card = 2) = edges T := by
    ext c
    simp only [mem_filter, mem_simplices, mem_edges]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨card_pos.1 (by omega), h.2⟩, h.1⟩⟩
  have h3' : (simplices T).filter (·.card = 3) = T := by
    ext c
    simp only [mem_filter, mem_simplices]
    refine ⟨fun ⟨⟨_, t, ht, hct⟩, hc⟩ => ?_,
      fun hc => ⟨⟨card_pos.1 (by rw [h3 c hc]; norm_num), c, hc, subset_rfl⟩, h3 c hc⟩⟩
    rwa [eq_of_subset_of_card_le hct (by rw [hc, h3 t ht])]
  have hsplit : alternatingCount (simplices T) = -((((simplices T).filter (·.card = 1)).card : ℤ) -
      ((simplices T).filter (·.card = 2)).card + ((simplices T).filter (·.card = 3)).card) := by
    simp only [alternatingCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨hne, t, ht, hct⟩ := mem_simplices.1 hc
    have := hne.card_pos
    have := h3 t ht ▸ card_le_card hct
    rcases (show c.card = 1 ∨ c.card = 2 ∨ c.card = 3 by omega) with h | h | h <;> simp [h]
  rw [hsplit, h1, h2, h3', card_image_of_injective _ singleton_injective, eulerChar]

/-- The alternating count of the faces of a set of edges. -/
theorem alternatingCount_simplices_edges {B : Finset (Finset α)} (h2 : ∀ e ∈ B, e.card = 2) :
    alternatingCount (simplices B) = (B.card : ℤ) - (vertices B).card := by
  have h1 : (simplices B).filter (·.card = 1) = (vertices B).image ({·} : α → Finset α) := by
    ext c
    simp only [mem_filter, mem_image, mem_simplices, card_eq_one, mem_vertices]
    constructor
    · rintro ⟨⟨-, e, he, hce⟩, v, rfl⟩
      exact ⟨v, ⟨e, he, hce (mem_singleton_self v)⟩, rfl⟩
    · rintro ⟨v, ⟨e, he, hv⟩, rfl⟩
      exact ⟨⟨singleton_nonempty v, e, he, singleton_subset_iff.2 hv⟩, v, rfl⟩
  have hB : (simplices B).filter (·.card = 2) = B := by
    ext c
    simp only [mem_filter, mem_simplices]
    refine ⟨fun ⟨⟨_, e, he, hce⟩, hc⟩ => ?_,
      fun hc => ⟨⟨card_pos.1 (by rw [h2 c hc]; norm_num), c, hc, subset_rfl⟩, h2 c hc⟩⟩
    rwa [eq_of_subset_of_card_le hce (by rw [hc, h2 e he])]
  have hsplit : alternatingCount (simplices B) = (((simplices B).filter (·.card = 2)).card : ℤ) -
      ((simplices B).filter (·.card = 1)).card := by
    simp only [alternatingCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨hne, e, he, hce⟩ := mem_simplices.1 hc
    have := hne.card_pos
    have := h2 e he ▸ card_le_card hce
    rcases (show c.card = 1 ∨ c.card = 2 by omega) with h | h <;> simp [h]
  rw [hsplit, h1, hB, card_image_of_injective _ singleton_injective]

end Canon.TriangleSurface
