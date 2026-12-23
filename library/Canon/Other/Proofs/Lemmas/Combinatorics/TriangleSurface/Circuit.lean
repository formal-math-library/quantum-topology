import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.CycleSide
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Rim

/-!
# Circles in closed walks

A closed walk with a non-trivial product of labels contains a cycle without repetition with one,
and the edges of such a cycle form a circle.
-/

namespace Canon.TriangleSurface

variable {α β G : Type*}

/-- The closed walk through a list, and its steps. -/
theorem forall_mem_cyclicPairs_iff [DecidableEq α] {P : α → α → Prop} (x : α) (t : List α) :
    (∀ p ∈ cyclicPairs (x :: t), P p.1 p.2) ↔ (x :: t ++ [x]).IsChain P := by
  have h : ∀ (a : α) (t : List α) (z : α),
      (∀ p ∈ (a :: t).zip (t ++ [z]), P p.1 p.2) ↔ (a :: t ++ [z]).IsChain P := by
    intro a t z
    induction t generalizing a with
    | nil => simp
    | cons b t ih =>
      rw [List.cons_append, List.zip_cons_cons, List.cons_append, List.cons_append,
        List.isChain_cons_cons, ← List.cons_append, ← ih b, List.forall_mem_cons]
  rw [cyclicPairs, List.rotate_cons_succ, List.rotate_zero]
  exact h x t x

/-- A closed walk with non-trivial product contains a cycle of at least three distinct vertices
with non-trivial product, when constant steps are trivial and reversed steps inverse. -/
theorem exists_nodup_cycle [Group G] (ℓ : β → β → G) (hℓ : ∀ a b, ℓ b a = (ℓ a b)⁻¹)
    (h1 : ∀ a, ℓ a a = 1) {P : β → β → Prop} (x : β) (t : List β)
    (hP : (x :: t ++ [x]).IsChain P) (hne : pathProd ℓ (x :: t ++ [x]) ≠ 1) :
    ∃ y u, (y :: u).Nodup ∧ 2 ≤ u.length ∧ (y :: u ++ [y]).IsChain P ∧
      pathProd ℓ (y :: u ++ [y]) ≠ 1 := by
  induction hn : t.length using Nat.strongRecOn generalizing x t with
  | _ n ih =>
    subst hn
    by_cases hx : x ∈ t
    · obtain ⟨q, r, rfl⟩ := List.mem_iff_append.1 hx
      have heq : x :: (q ++ x :: r) ++ [x] = (x :: q) ++ x :: (r ++ [x]) := by simp
      rw [heq, pathProd_append] at hne
      rw [heq, List.isChain_split] at hP
      by_cases hA : pathProd ℓ (x :: q ++ [x]) = 1
      · rw [hA, one_mul] at hne
        exact ih r.length (by simp; omega) x r hP.2 hne rfl
      · exact ih q.length (by simp) x q hP.1 hA rfl
    by_cases ht : t.Nodup
    · refine ⟨x, t, List.nodup_cons.2 ⟨hx, ht⟩, ?_, hP, hne⟩
      by_contra hlen
      match t, hlen with
      | [], _ => simp [pathProd, h1] at hne
      | [y], _ => simp [pathProd, hℓ x y] at hne
      | _ :: _ :: _, hlen => simp at hlen
    obtain ⟨a, ha⟩ := List.exists_duplicate_iff_not_nodup.2 ht
    obtain ⟨p, s, rfl, hs⟩ : ∃ p s, t = p ++ a :: s ∧ a ∈ s := by
      clear ih hne hP hx ht
      induction ha with
      | cons_mem h => exact ⟨[], _, rfl, h⟩
      | @cons_duplicate b _ _ ih =>
        obtain ⟨p, s, rfl, hs⟩ := ih
        exact ⟨b :: p, s, rfl, hs⟩
    obtain ⟨q, r, rfl⟩ := List.mem_iff_append.1 hs
    have heq : x :: (p ++ a :: (q ++ a :: r)) ++ [x] =
        (x :: p) ++ a :: (q ++ a :: (r ++ [x])) := by simp
    have heq' : a :: (q ++ a :: (r ++ [x])) = (a :: q) ++ a :: (r ++ [x]) := rfl
    have heq'' : x :: (p ++ a :: r) ++ [x] = (x :: p) ++ a :: (r ++ [x]) := by simp
    rw [heq, pathProd_append ℓ (x :: p) a, heq', pathProd_append ℓ (a :: q) a] at hne
    rw [heq, List.isChain_split (c := a) (l₁ := x :: p), heq',
      List.isChain_split (c := a) (l₁ := a :: q)] at hP
    by_cases hB : pathProd ℓ (a :: q ++ [a]) = 1
    · rw [hB, one_mul] at hne
      refine ih (p ++ a :: r).length (by simp) x (p ++ a :: r) ?_ ?_ rfl
      · rw [heq'', List.isChain_split]; exact ⟨hP.1, hP.2.2⟩
      · rw [heq'', pathProd_append]; exact hne
    · exact ih q.length (by simp; omega) a q hP.2.1 hB rfl

/-- Different steps of a cycle of at least three distinct vertices have different edges. -/
theorem eq_of_pair_eq [DecidableEq α] {l : List α} (hl : l.Nodup) (h3 : 3 ≤ l.length)
    {p q : α × α} (hp : p ∈ cyclicPairs l) (hq : q ∈ cyclicPairs l)
    (h : ({p.1, p.2} : Finset α) = {q.1, q.2}) : p = q := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
  simp only [cyclicPairs, List.length_zip, List.length_rotate, min_self] at hi hj
  simp only [cyclicPairs, List.getElem_zip, List.getElem_rotate] at h ⊢
  have hij : i = j ∨ (i = (j + 1) % l.length ∧ (i + 1) % l.length = j) := by
    have h₁ : l[i] ∈ ({l[j], l[(j + 1) % l.length]'(Nat.mod_lt _ (by omega))} : Finset α) :=
      h ▸ Finset.mem_insert_self _ _
    have h₂ : l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) ∈
        ({l[j], l[(j + 1) % l.length]'(Nat.mod_lt _ (by omega))} : Finset α) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton, hl.getElem_inj_iff] at h₁ h₂
    rcases h₁ with h₁ | h₁
    · exact .inl h₁
    rcases h₂ with h₂ | h₂
    · exact .inr ⟨h₁, h₂⟩
    · have hii : i = (i + 1) % l.length := h₁.trans h₂.symm
      by_cases hlast : i + 1 < l.length
      · rw [Nat.mod_eq_of_lt hlast] at hii; omega
      · rw [show i + 1 = l.length by omega, Nat.mod_self] at hii; omega
  rcases hij with rfl | ⟨h₁, h₂⟩
  · rfl
  exfalso
  by_cases hjl : j + 1 < l.length
  · rw [Nat.mod_eq_of_lt hjl] at h₁
    by_cases hil : i + 1 < l.length
    · rw [Nat.mod_eq_of_lt hil] at h₂; omega
    · rw [show i + 1 = l.length by omega, Nat.mod_self] at h₂; omega
  · rw [show j + 1 = l.length by omega, Nat.mod_self] at h₁
    rw [h₁, Nat.mod_eq_of_lt (by omega)] at h₂
    omega

/-- The edges of a cycle of at least three distinct vertices form a circle. -/
theorem isCircuit_of_nodup [DecidableEq α] {l : List α} (hl : l.Nodup) (h3 : 3 ≤ l.length) :
    IsCircuit ((cyclicPairs l).map fun p => ({p.1, p.2} : Finset α)).toFinset := by
  have hfst : (cyclicPairs l).map Prod.fst = l := by
    rw [cyclicPairs, List.map_fst_zip (by simp)]
  have hsnd : (cyclicPairs l).map Prod.snd = l.rotate 1 := by
    rw [cyclicPairs, List.map_snd_zip (by simp)]
  have huniq₁ : ∀ p ∈ cyclicPairs l, ∀ q ∈ cyclicPairs l, p.1 = q.1 → p = q := fun p hp q hq =>
    List.inj_on_of_nodup_map (hfst.symm ▸ hl) hp hq
  have huniq₂ : ∀ p ∈ cyclicPairs l, ∀ q ∈ cyclicPairs l, p.2 = q.2 → p = q := fun p hp q hq =>
    List.inj_on_of_nodup_map (hsnd.symm ▸ List.nodup_rotate.2 hl) hp hq
  have hne : ∀ p ∈ cyclicPairs l, p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    simp only [cyclicPairs, List.length_zip, List.length_rotate, min_self] at hi
    simp only [cyclicPairs, List.getElem_zip, List.getElem_rotate, ne_eq, hl.getElem_inj_iff]
    intro h
    by_cases hlast : i + 1 < l.length
    · rw [Nat.mod_eq_of_lt hlast] at h; omega
    · rw [show i + 1 = l.length by omega, Nat.mod_self] at h; omega
  set Z := ((cyclicPairs l).map fun p => ({p.1, p.2} : Finset α)).toFinset with hZ
  have hmem : ∀ {e}, e ∈ Z ↔ ∃ p ∈ cyclicPairs l, ({p.1, p.2} : Finset α) = e := by simp [hZ]
  refine ⟨fun e he => ?_, ?_, fun v => ?_, fun C hC hCne hclosed => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hmem.1 he
    exact Finset.card_pair (hne p hp)
  · cases l with
    | nil => simp at h3
    | cons x t =>
      exact ⟨_, hmem.2 ⟨_, List.getElem_mem (l := cyclicPairs (x :: t))
        (show 0 < (cyclicPairs (x :: t)).length by simp [cyclicPairs]), rfl⟩⟩
  · have hsub : Z.filter (v ∈ ·) ⊆ (((cyclicPairs l).filter fun p => p.1 = v ∨ p.2 = v).map
        fun p => ({p.1, p.2} : Finset α)).toFinset := by
      intro e he
      obtain ⟨he, hv⟩ := Finset.mem_filter.1 he
      obtain ⟨p, hp, rfl⟩ := hmem.1 he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨p, ⟨hp, hv.imp Eq.symm Eq.symm⟩, rfl⟩
    refine (Finset.card_le_card hsub).trans ?_
    have hone : ∀ f : α × α → α, (∀ p ∈ cyclicPairs l, ∀ q ∈ cyclicPairs l, f p = f q → p = q) →
        ((cyclicPairs l).toFinset.filter fun p => f p = v).card ≤ 1 := fun f hf =>
      Finset.card_le_one.2 fun p hp q hq => by
        simp only [Finset.mem_filter, List.mem_toFinset] at hp hq
        exact hf p hp.1 q hq.1 (hp.2.trans hq.2.symm)
    calc _ ≤ (((cyclicPairs l).toFinset.filter fun p => p.1 = v) ∪
            ((cyclicPairs l).toFinset.filter fun p => p.2 = v)).card := by
          refine le_trans (le_of_eq ?_)
            (Finset.card_image_le (f := fun p => ({p.1, p.2} : Finset α)))
          congr 1
          ext e
          simp [and_or_left, or_and_right, exists_or]
      _ ≤ _ := (Finset.card_union_le _ _).trans
          (add_le_add (hone _ huniq₁) (hone _ huniq₂))
  · refine hC.antisymm fun e he => ?_
    obtain ⟨e₀, he₀⟩ := hCne
    obtain ⟨p₀, hp₀, rfl⟩ := hmem.1 (hC he₀)
    obtain ⟨p, hp, rfl⟩ := hmem.1 he
    let inC : α → Prop := fun a => ∃ f ∈ C, a ∈ f
    have hin : ∀ q ∈ cyclicPairs l, ∀ a ∈ ({q.1, q.2} : Finset α), inC a →
        ({q.1, q.2} : Finset α) ∈ C := fun q hq a ha ⟨f, hf, haf⟩ =>
      hclosed f hf _ (hmem.2 ⟨q, hq, rfl⟩) ⟨a, Finset.mem_inter.2 ⟨haf, ha⟩⟩
    have hstep : ∀ q ∈ cyclicPairs l, inC q.1 ↔ inC q.2 := fun q hq =>
      ⟨fun h => ⟨_, hin q hq q.1 (by simp) h, by simp⟩,
        fun h => ⟨_, hin q hq q.2 (by simp) h, by simp⟩⟩
    cases l with
    | nil => simp at h3
    | cons x t =>
      have hchain := (forall_mem_cyclicPairs_iff (P := fun a b => inC a ↔ inC b) x t).1 hstep
      have hgen : ∀ (L : List α) (y : α), (y :: L).IsChain (fun a b => inC a ↔ inC b) →
          ∀ a ∈ y :: L, inC a ↔ inC y := by
        intro L
        induction L with
        | nil => simp
        | cons b L ih =>
          intro y hy a ha
          rw [List.isChain_cons_cons] at hy
          rcases List.mem_cons.1 ha with rfl | ha
          · rfl
          · exact (ih b hy.2 a ha).trans hy.1.symm
      have hall : ∀ a ∈ x :: t ++ [x], inC a ↔ inC x := hgen _ x hchain
      have h0 : p₀.1 ∈ x :: t ++ [x] :=
        List.mem_append_left _ (List.of_mem_zip hp₀).1
      have h1 : p.1 ∈ x :: t ++ [x] := List.mem_append_left _ (List.of_mem_zip hp).1
      exact hin p hp p.1 (by simp)
        ((hall _ h1).2 ((hall _ h0).1 ⟨_, he₀, by simp⟩))

/-- An even number of edges of a cycle of at least three distinct vertices meet each vertex. -/
theorem edgeSum_cycle_eq_zero [DecidableEq α] {l : List α} (hl : l.Nodup) (h3 : 3 ≤ l.length)
    {F : Finset (Finset α)}
    (hF : ((cyclicPairs l).map fun p => ({p.1, p.2} : Finset α)).toFinset ⊆ F) (v : α) :
    edgeSum F (fun e =>
      if e ∈ ((cyclicPairs l).map fun p => ({p.1, p.2} : Finset α)).toFinset then 1 else 0) v =
        0 := by
  set L := (cyclicPairs l).map fun p => ({p.1, p.2} : Finset α) with hL
  have hfst : (cyclicPairs l).map Prod.fst = l := by
    rw [cyclicPairs, List.map_fst_zip (by simp)]
  have hsnd : (cyclicPairs l).map Prod.snd = l.rotate 1 := by
    rw [cyclicPairs, List.map_snd_zip (by simp)]
  have hLn : L.Nodup := List.Nodup.map_on (fun p hp q hq h => eq_of_pair_eq hl h3 hp hq h)
    (List.Nodup.of_map Prod.fst (hfst.symm ▸ hl))
  have hsplit : ∀ p ∈ cyclicPairs l, (if v ∈ ({p.1, p.2} : Finset α) then (1 : ZMod 2) else 0) =
      (if p.1 = v then 1 else 0) + if p.2 = v then 1 else 0 := by
    intro p hp
    have hne : p.1 ≠ p.2 := fun h => by
      have := (isCircuit_of_nodup hl h3).card_eq _
        (List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp, rfl⟩))
      simp [h] at this
    by_cases h1 : p.1 = v
    · subst h1; simp [hne.symm]
    · simp [Ne.symm h1, h1, eq_comm]
  calc edgeSum F (fun e => if e ∈ L.toFinset then 1 else 0) v
      = ∑ e ∈ L.toFinset, if v ∈ e then (1 : ZMod 2) else 0 := by
        rw [edgeSum, Finset.sum_filter, ← Finset.sum_subset hF fun e _ he => by simp [he]]
        exact Finset.sum_congr rfl fun e he => by simp [he]
    _ = (L.map fun e => if v ∈ e then (1 : ZMod 2) else 0).sum := List.sum_toFinset _ hLn
    _ = ((cyclicPairs l).map fun p =>
          (if p.1 = v then (1 : ZMod 2) else 0) + if p.2 = v then 1 else 0).sum := by
        rw [hL, List.map_map]; exact congrArg List.sum (List.map_congr_left hsplit)
    _ = (l.map fun a => if a = v then (1 : ZMod 2) else 0).sum +
          ((l.rotate 1).map fun a => if a = v then (1 : ZMod 2) else 0).sum := by
        conv_rhs => rw [← hsnd]; arg 1; rw [← hfst]
        rw [List.sum_map_add, List.map_map, List.map_map]
        rfl
    _ = 0 := by
        rw [((List.rotate_perm l 1).map _).sum_eq, CharTwo.add_self_eq_zero]

end Canon.TriangleSurface
