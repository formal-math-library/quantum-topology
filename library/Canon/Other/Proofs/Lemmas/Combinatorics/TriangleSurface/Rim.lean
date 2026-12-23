import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Cut
import Mathlib.Algebra.Group.Basic

/-!
# Paths and the rim of a disc

Vertex lists read as paths of edges, products of labels along them, and the rim of a disc as a
closed path without repetition which may start at any of its vertices.
-/

namespace Canon.TriangleSurface

open Finset

variable {α β G : Type*} [DecidableEq α]

/-- The edges run through by a list of vertices. -/
def pathEdges : List α → List (Finset α)
  | a :: b :: l => {a, b} :: pathEdges (b :: l)
  | _ => []

/-- The product of the labels along a list of vertices. -/
def pathProd [Monoid G] (ℓ : β → β → G) : List β → G
  | a :: b :: l => ℓ a b * pathProd ℓ (b :: l)
  | _ => 1

/-- Two steps of a path. -/
theorem pathEdges_append (p : List α) (x : α) (q : List α) :
    pathEdges (p ++ x :: q) = pathEdges (p ++ [x]) ++ pathEdges (x :: q) := by
  induction p with
  | nil => simp [pathEdges]
  | cons a p ih =>
    cases p with
    | nil => simp [pathEdges]
    | cons b p => simp only [List.cons_append, pathEdges] at ih ⊢; rw [ih]

/-- The labels of two steps of a path multiply. -/
theorem pathProd_append [Monoid G] (ℓ : β → β → G) (p : List β) (x : β) (q : List β) :
    pathProd ℓ (p ++ x :: q) = pathProd ℓ (p ++ [x]) * pathProd ℓ (x :: q) := by
  induction p with
  | nil => simp [pathProd]
  | cons a p ih =>
    cases p with
    | nil => simp [pathProd]
    | cons b p => simp only [List.cons_append, pathProd] at ih ⊢; rw [ih, mul_assoc]

/-- A reversed path runs through the same edges backwards. -/
theorem pathEdges_reverse (l : List α) : pathEdges l.reverse = (pathEdges l).reverse := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        pathEdges_append, ← List.reverse_cons, ih]
      simp [pathEdges, Finset.pair_comm a b]

/-- With labels inverted by reversing edges, a reversed path has the inverse product. -/
theorem pathProd_reverse [Group G] (ℓ : β → β → G) (hℓ : ∀ a b, ℓ b a = (ℓ a b)⁻¹) (l : List β) :
    pathProd ℓ l.reverse = (pathProd ℓ l)⁻¹ := by
  induction l with
  | nil => simp [pathProd]
  | cons a l ih =>
    cases l with
    | nil => simp [pathProd]
    | cons b l =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        pathProd_append, ← List.reverse_cons, ih]
      simp [pathProd, hℓ a b]

/-- The edges of a relabelled path. -/
theorem pathEdges_map [DecidableEq β] (f : α → β) (l : List α) :
    pathEdges (l.map f) = (pathEdges l).map (Finset.image f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => simp only [List.map_cons, pathEdges] at ih ⊢; rw [ih]; simp

/-- An end of an edge of a path lies on the path. -/
theorem mem_of_mem_pathEdges {l : List α} {e : Finset α} (he : e ∈ pathEdges l) {v : α}
    (hv : v ∈ e) : v ∈ l := by
  induction l with
  | nil => simp [pathEdges] at he
  | cons a l ih =>
    cases l with
    | nil => simp [pathEdges] at he
    | cons b l =>
      simp only [pathEdges, List.mem_cons] at he
      rcases he with rfl | he
      · rcases Finset.mem_insert.1 hv with rfl | hv <;> simp_all
      · exact List.mem_cons_of_mem _ (ih he)

/-- The consecutive pairs of a list, closed up, are those of the closed path. -/
theorem cyclicPairs_cons (x : α) (t : List α) :
    (cyclicPairs (x :: t)).map (fun p => ({p.1, p.2} : Finset α)) =
      pathEdges (x :: t ++ [x]) := by
  have h : ∀ (a : α) (t : List α) (z : α),
      (((a :: t).zip (t ++ [z])).map fun p => ({p.1, p.2} : Finset α)) =
        pathEdges (a :: t ++ [z]) := by
    intro a t z
    induction t generalizing a with
    | nil => simp [pathEdges]
    | cons b t ih =>
      simp only [List.cons_append, List.zip_cons_cons, List.map_cons, pathEdges]
      exact congrArg _ (ih b)
  rw [cyclicPairs, List.rotate_cons_succ, List.rotate_zero]
  exact h x t x

omit [DecidableEq α] in
/-- The product along a closed list is that of the closed path. -/
theorem rimProd_cons [Monoid G] (ℓ : α → α → G) (x : α) (t : List α) :
    rimProd ℓ (x :: t) = pathProd ℓ (x :: t ++ [x]) := by
  have h : ∀ (a : α) (t : List α) (z : α),
      (((a :: t).zip (t ++ [z])).map fun p => ℓ p.1 p.2).prod = pathProd ℓ (a :: t ++ [z]) := by
    intro a t z
    induction t generalizing a with
    | nil => simp [pathProd]
    | cons b t ih =>
      simp only [List.cons_append, List.zip_cons_cons, List.map_cons, List.prod_cons, pathProd]
      exact congrArg _ (ih b)
  rw [rimProd, cyclicPairs, List.rotate_cons_succ, List.rotate_zero]
  exact h x t x

/-- A closed path of distinct vertices through exactly the boundary edges is a rim. -/
theorem isRim_cons {T : Finset (Finset α)} {x : α} {t : List α} (hn : (x :: t).Nodup)
    (hlen : 2 ≤ t.length) (he : (pathEdges (x :: t ++ [x])).toFinset = boundary T) :
    IsRim T (x :: t) :=
  ⟨hn, by simp; omega, by rw [cyclicPairs_cons, he]⟩

/-- A rim may be started at any of its vertices. -/
theorem IsRim.exists_start {T : Finset (Finset α)} {l : List α} (hl : IsRim T l) {x : α}
    (hx : x ∈ vertices (boundary T)) :
    ∃ t, IsRim T (x :: t) ∧ (pathEdges (x :: t ++ [x])).toFinset = boundary T ∧
      (x :: t) ~r l := by
  obtain ⟨y, t₀, rfl⟩ : ∃ y t₀, l = y :: t₀ := by
    cases l with
    | nil => exact absurd hl.three_le (by simp)
    | cons y t₀ => exact ⟨y, t₀, rfl⟩
  have he : (pathEdges (y :: t₀ ++ [y])).toFinset = boundary T := by
    rw [← cyclicPairs_cons]; exact hl.toFinset_eq
  obtain ⟨e, hee, hxe⟩ := mem_vertices.1 hx
  rw [← he, List.mem_toFinset] at hee
  have hxl : x ∈ y :: t₀ := by
    rcases List.mem_append.1 (mem_of_mem_pathEdges hee hxe) with h | h
    · exact h
    · exact List.mem_singleton.1 h ▸ List.mem_cons_self
  obtain ⟨p, q, hpq⟩ := List.mem_iff_append.1 hxl
  have hrot : (x :: (q ++ p)) ~r (y :: t₀) := by
    rw [hpq]; exact List.isRotated_append (l := x :: q) (l' := p)
  have hedge : (pathEdges (x :: (q ++ p) ++ [x])).toFinset = boundary T := by
    cases p with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hpq
      obtain ⟨rfl, rfl⟩ := hpq
      simpa using he
    | cons a p =>
      simp only [List.cons_append, List.cons.injEq] at hpq
      obtain ⟨rfl, rfl⟩ := hpq
      rw [← he, show x :: (q ++ y :: p) ++ [x] = (x :: q) ++ y :: (p ++ [x]) by simp,
        pathEdges_append, show y :: (p ++ x :: q) ++ [y] = (y :: p) ++ x :: (q ++ [y]) by simp,
        pathEdges_append (y :: p)]
      simp only [List.toFinset_append, List.cons_append, union_comm]
  refine ⟨q ++ p, isRim_cons (hrot.nodup_iff.2 hl.nodup) ?_ hedge, hedge, hrot⟩
  have h1 := hrot.perm.length_eq
  have h2 := hl.three_le
  simp only [List.length_cons] at h1 h2 ⊢
  omega

/-- Whether the product around a rim is trivial does not depend on where it starts. -/
theorem rimProd_eq_one_iff_of_isRotated [Group G] (ℓ : β → β → G) [DecidableEq β] {l l' : List β}
    (h : l ~r l') : rimProd ℓ l = 1 ↔ rimProd ℓ l' = 1 := by
  obtain ⟨n, rfl⟩ := h
  have hrot : cyclicPairs (l.rotate n) = (cyclicPairs l).rotate n := by
    rw [cyclicPairs, cyclicPairs, List.rotate_rotate, List.zip_eq_zipWith, List.zip_eq_zipWith,
      List.zipWith_rotate_distrib _ _ _ _ (by simp), List.rotate_rotate, add_comm]
  rw [rimProd, rimProd, hrot, List.map_rotate, List.rotate_eq_drop_append_take_mod]
  generalize n % _ = k
  generalize hL : ((cyclicPairs l).map fun p => ℓ p.1 p.2) = L
  rw [List.prod_append]
  conv_lhs => rw [← List.take_append_drop k L, List.prod_append]
  constructor
  · intro h; exact mul_eq_one_comm.1 h
  · intro h; exact mul_eq_one_comm.1 h

/-- A disc has a rim. -/
theorem IsDisc.exists_rim {T : Finset (Finset α)} (hT : IsDisc T) : ∃ l, IsRim T l := by
  classical
  set B := boundary T with hB
  have h2 : ∀ v ∈ vertices B, (B.filter (v ∈ ·)).card = 2 := fun v hv =>
    (hT.card_boundary_at v).trans (if_pos hv)
  have hcard : ∀ e ∈ B, e.card = 2 := fun e he => (mem_edges.1 (boundary_subset_edges he)).1
  have hmem : ∀ a b, ({a, b} : Finset α) ∈ B → b ∈ vertices B ∧ a ≠ b := fun a b h =>
    ⟨mem_vertices.2 ⟨_, h, by simp⟩, fun hab => by simpa [hab] using hcard _ h⟩
  have hnext : ∀ a b, ({a, b} : Finset α) ∈ B → ∃ c, ({b, c} : Finset α) ∈ B ∧ c ≠ a ∧
      ∀ x, ({b, x} : Finset α) ∈ B → x = a ∨ x = c := by
    intro a b hab
    have h := h2 b (hmem a b hab).1
    obtain ⟨e, he, hne⟩ := exists_mem_ne (s := B.filter (b ∈ ·)) (by omega) ({a, b} : Finset α)
    obtain ⟨he, hbe⟩ := mem_filter.1 he
    obtain ⟨c, hc⟩ := card_eq_one.1
      (show (e.erase b).card = 1 by rw [card_erase_of_mem hbe, hcard e he])
    have hec : e = {b, c} := by rw [← insert_erase hbe, hc]
    refine ⟨c, hec ▸ he, fun hca => hne (by rw [hec, hca, Finset.pair_comm]), fun x hx => ?_⟩
    have heq : B.filter (b ∈ ·) = {{a, b}, e} :=
      (eq_of_subset_of_card_le (by simp [insert_subset_iff, hab, he, hbe])
        (by rw [card_pair hne.symm, h])).symm
    have : ({b, x} : Finset α) ∈ B.filter (b ∈ ·) := by simp [hx]
    rw [heq, mem_insert, mem_singleton, hec] at this
    have hbx : b ≠ x := fun hbx => by simpa [hbx] using hcard _ hx
    have hx' : x ∈ ({b, x} : Finset α) := by simp
    rcases this with h | h
    · rw [h] at hx'; simp only [mem_insert, mem_singleton] at hx'; grind
    · rw [h] at hx'; simp only [mem_insert, mem_singleton] at hx'; grind
  let Good : List α → Prop := fun l =>
    l.Nodup ∧ (∀ x ∈ l, x ∈ vertices B) ∧ ∀ e ∈ pathEdges l, e ∈ B
  obtain ⟨e₀, he₀⟩ := hT.boundary_nonempty
  obtain ⟨a₀, b₀, hab₀, rfl⟩ := card_eq_two.1 (hcard e₀ he₀)
  have hlen : ∀ l, Good l → l.length ≤ (vertices B).card := fun l hl => by
    rw [← List.toFinset_card_of_nodup hl.1]
    exact card_le_card fun x hx => hl.2.1 x (List.mem_toFinset.1 hx)
  let P : ℕ → Prop := fun n => ∃ l, Good l ∧ l.length = n
  have hP2 : P 2 := ⟨[a₀, b₀], ⟨by simp [hab₀], by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact mem_vertices.2 ⟨_, he₀, by simp⟩
    · exact mem_vertices.2 ⟨_, he₀, by simp⟩, by simpa [pathEdges] using he₀⟩, rfl⟩
  set N := Nat.findGreatest P (vertices B).card with hN
  have hb2 : 2 ≤ (vertices B).card := (hP2.choose_spec.2) ▸ hlen _ hP2.choose_spec.1
  have hN2 : 2 ≤ N := Nat.le_findGreatest hb2 hP2
  obtain ⟨l, hl, hlN⟩ : P N := Nat.findGreatest_spec hb2 hP2
  have hmax : ∀ l', Good l' → l'.length ≤ N := fun l' hl' =>
    Nat.le_findGreatest (hlen l' hl') ⟨l', hl', rfl⟩
  obtain ⟨q, a, b, rfl⟩ : ∃ q a b, l = q ++ [a, b] := by
    cases l using List.reverseRecOn with
    | nil => simp at hlN; omega
    | append_singleton l b =>
      cases l using List.reverseRecOn with
      | nil => simp at hlN; omega
      | append_singleton q a => exact ⟨q, a, b, by simp⟩
  have hedges : pathEdges (q ++ [a, b]) = pathEdges (q ++ [a]) ++ [{a, b}] := by
    rw [pathEdges_append]; simp [pathEdges]
  have hab : ({a, b} : Finset α) ∈ B := hl.2.2 _ (by simp [hedges])
  obtain ⟨c, hc, hca, hcuniq⟩ := hnext a b hab
  have hcin : c ∈ q ++ [a, b] := by
    by_contra h
    have := hmax (q ++ [a, b] ++ [c]) ⟨by
      rw [List.nodup_append]
      exact ⟨hl.1, by simp, fun x hx y hy => by simp at hy; exact fun h' => h (hy ▸ h' ▸ hx)⟩,
      fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact hl.2.1 x hx
        · exact List.mem_singleton.1 hx ▸ (hmem b c hc).1,
      fun e he => by
        rw [show q ++ [a, b] ++ [c] = (q ++ [a]) ++ b :: [c] by simp, pathEdges_append,
          List.append_assoc, List.singleton_append] at he
        simp only [pathEdges, List.mem_append, List.mem_singleton] at he
        rcases he with he | he
        · exact hl.2.2 e he
        · exact he ▸ hc⟩
    simp at this hlN
    omega
  have hcq : c ∈ q := by
    have := (hmem b c hc).2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcin
    grind
  obtain ⟨p, r, hq⟩ := List.mem_iff_append.1 hcq
  subst hq
  cases p using List.reverseRecOn with
  | append_singleton p d =>
    exfalso
    have hsplit : (p ++ [d]) ++ c :: r ++ [a, b] = (p ++ [d]) ++ c :: (r ++ [a, b]) := by simp
    have hnd := hl.1
    rw [hsplit] at hnd
    have he := hl.2.2
    rw [hsplit, pathEdges_append] at he
    have hdc : ({d, c} : Finset α) ∈ B := he _ (List.mem_append_left _ (by
      rw [show p ++ [d] ++ [c] = p ++ d :: [c] by simp, pathEdges_append]
      simp [pathEdges]))
    obtain ⟨z, q', hz, hzb⟩ : ∃ z q', r ++ [a, b] = z :: q' ∧ z ≠ b := by
      cases r with
      | nil => exact ⟨a, [b], rfl, (hmem a b hab).2⟩
      | cons z r' =>
        refine ⟨z, r' ++ [a, b], rfl, ?_⟩
        simp [List.nodup_append, List.nodup_cons] at hnd
        grind
    have hcz : ({c, z} : Finset α) ∈ B := he _ (List.mem_append_right _ (by
      rw [hz]; simp [pathEdges]))
    obtain ⟨c', -, -, hu⟩ := hnext d c hdc
    have hb' := hu b (by rw [Finset.pair_comm]; exact hc)
    have hz' := hu z hcz
    have hdne : d ≠ b ∧ d ≠ z := by
      have hzm : z ∈ r ++ [a, b] := by rw [hz]; simp
      simp [List.nodup_append, List.nodup_cons] at hnd hzm
      grind
    grind
  | nil =>
    simp only [List.nil_append] at hl hlN hedges ⊢
    set L := c :: r ++ [a, b] with hL
    have hclose : pathEdges (L ++ [c]) = pathEdges L ++ [{b, c}] := by
      rw [show L ++ [c] = (c :: r ++ [a]) ++ b :: [c] by simp [hL], pathEdges_append]
      simp [pathEdges, hL]
    have hsub : ∀ e ∈ pathEdges (L ++ [c]), e ∈ B := by
      intro e he
      rw [hclose, List.mem_append, List.mem_singleton] at he
      exact he.elim (hl.2.2 e) (· ▸ hc)
    have htwo : ∀ x ∈ L, ∃ y z, y ≠ z ∧ ({x, y} : Finset α) ∈ pathEdges (L ++ [c]) ∧
        ({x, z} : Finset α) ∈ pathEdges (L ++ [c]) := by
      intro x hx
      obtain ⟨p, q, hpq⟩ := List.mem_iff_append.1 hx
      have hnd := hl.1
      rw [hpq] at hnd
      cases p using List.reverseRecOn with
      | nil =>
        cases q with
        | nil => simp [hL] at hpq
        | cons z q =>
          have hxc : x = c := by simp [hL] at hpq; exact hpq.1.symm
          subst hxc
          refine ⟨b, z, ?_, by rw [hclose]; simp [Finset.pair_comm x b],
            by rw [hclose, hpq]; simp [pathEdges]⟩
          have hq : r ++ [a, b] = z :: q := by simp [hL] at hpq; exact hpq
          have hnd' : (r ++ [a, b]).Nodup := (List.nodup_cons.1 (hL ▸ hl.1)).2
          cases r with
          | nil => simp at hq; exact fun h => (hmem a b hab).2 (hq.1.trans h.symm)
          | cons r₀ r' =>
            simp at hq
            simp [List.nodup_append, List.nodup_cons] at hnd'
            grind
      | append_singleton p y =>
        obtain ⟨z, q', hz, hyz⟩ : ∃ z q', q ++ [c] = z :: q' ∧ y ≠ z := by
          cases q with
          | nil =>
            refine ⟨c, [], rfl, fun hyc => ?_⟩
            have hy : y = a ∧ x = b := by
              have h' : (c :: r) ++ [a, b] = p ++ [y, x] := by simpa [hL] using hpq
              have := (List.append_inj' h' rfl).2
              simp at this
              exact ⟨this.1.symm, this.2.symm⟩
            have hcn := (List.nodup_cons.1 (hL ▸ hl.1)).1
            exact hcn (by rw [← hyc, hy.1]; simp)
          | cons z q =>
            refine ⟨z, q ++ [c], rfl, fun hyz => ?_⟩
            simp [List.nodup_append, List.nodup_cons] at hnd
            grind
        have e1 : L ++ [c] = p ++ y :: x :: (q ++ [c]) := by rw [hpq]; simp
        refine ⟨y, z, hyz, ?_, ?_⟩ <;>
          rw [e1, pathEdges_append, hz] <;> simp [pathEdges, Finset.pair_comm x y]
    have hA := hT.eq_vertices_boundary (A := L.toFinset)
      (fun x hx => hl.2.1 x (List.mem_toFinset.1 hx)) (by
        intro e he x hx y hy hxA
        obtain ⟨u, w, huw, hu, hw⟩ := htwo x (List.mem_toFinset.1 hxA)
        have hne : ({x, u} : Finset α) ≠ {x, w} := by
          intro h
          have : u ∈ ({x, w} : Finset α) := h ▸ by simp
          have hxu : x ≠ u := fun hxu => by simpa [hxu] using hcard _ (hsub _ hu)
          simp only [mem_insert, mem_singleton] at this
          grind
        have hxv : x ∈ vertices B := hl.2.1 x (List.mem_toFinset.1 hxA)
        have heq : B.filter (x ∈ ·) = {{x, u}, {x, w}} :=
          (eq_of_subset_of_card_le (by simp [insert_subset_iff, hsub _ hu, hsub _ hw])
            (by rw [card_pair hne, h2 x hxv])).symm
        have heL : e ∈ pathEdges (L ++ [c]) := by
          have : e ∈ B.filter (x ∈ ·) := mem_filter.2 ⟨he, hx⟩
          rw [heq, mem_insert, mem_singleton] at this
          rcases this with rfl | rfl <;> assumption
        rcases List.mem_append.1 (mem_of_mem_pathEdges heL hy) with h | h
        · exact List.mem_toFinset.2 h
        · exact List.mem_toFinset.2 (List.mem_singleton.1 h ▸ by simp [hL]))
      ⟨c, by simp [hL]⟩
    refine ⟨L, isRim_cons (x := c) (t := r ++ [a, b]) hl.1 (by simp) ?_⟩
    ext e
    refine ⟨fun he => hsub e (List.mem_toFinset.1 he), fun he => List.mem_toFinset.2 ?_⟩
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (hcard e he)
    have hxv : x ∈ vertices B := mem_vertices.2 ⟨_, he, by simp⟩
    have hxL : x ∈ L.toFinset := hA.symm ▸ hxv
    obtain ⟨u, w, huw, hu, hw⟩ := htwo x (List.mem_toFinset.1 hxL)
    have hne : ({x, u} : Finset α) ≠ {x, w} := by
      intro h
      have : u ∈ ({x, w} : Finset α) := h ▸ by simp
      have hxu : x ≠ u := fun hxu => by simpa [hxu] using hcard _ (hsub _ hu)
      simp only [mem_insert, mem_singleton] at this
      grind
    have heq : B.filter (x ∈ ·) = {{x, u}, {x, w}} :=
      (eq_of_subset_of_card_le (by simp [insert_subset_iff, hsub _ hu, hsub _ hw])
        (by rw [card_pair hne, h2 x hxv])).symm
    have : ({x, y} : Finset α) ∈ B.filter (x ∈ ·) := mem_filter.2 ⟨he, by simp⟩
    rw [heq, mem_insert, mem_singleton] at this
    rcases this with h | h <;> rw [h] <;> assumption

end Canon.TriangleSurface
