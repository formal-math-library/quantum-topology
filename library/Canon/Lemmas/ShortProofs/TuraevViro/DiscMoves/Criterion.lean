/-
The part of an acyclic starred set of triangles that a chord cuts off.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.DiscOrientation
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Starred

/-!
# The part cut off by a chord

In a set of triangles whose stars are fans at a rim and cycles elsewhere, and in which every cycle
of edges bounds exactly one subset, the subset bounded by an arc of the rim and a chord is again of
that kind, with the arc closed by the chord as its rim.

## Main results

* `piece`: the part cut off by a chord.
* `even_sideEdges`: the sides of a rim form a cycle.
* `exists_cone_split`: a cycle opened at one of its sides.
-/

namespace ShortProofs.TuraevViroExtended.DiscMoves

variable {U : Type*}

/-- Turning a cycle by several steps keeps its sides. -/
theorem mem_sides_append_comm {p : U × U} :
    ∀ l m : List U, p ∈ sides (l ++ m) ↔ p ∈ sides (m ++ l)
  | [], m => by simp
  | a :: l, m => by
    rw [List.cons_append, ← mem_sides_rotate, List.append_assoc, mem_sides_append_comm l]
    simp

/-- In a cycle without repetitions of length at least three no side returns. -/
theorem side_swap_notMem {w : List U} (hn : w.Nodup) (hlen : 3 ≤ w.length) {h v : U}
    (hh : (h, v) ∈ sides w) : (v, h) ∉ sides w := fun hj => by
  have hv : v ∈ w := (mem_of_mem_sides hj).1
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hv
  rw [mem_sides_append_comm] at hh hj
  have hn' : (v :: (q ++ p)).Nodup := List.nodup_append_comm.1 hn
  rw [List.cons_append] at hh hj
  obtain ⟨a, b, l, e⟩ : ∃ a b l, q ++ p = a :: b :: l := by
    match q ++ p, (show 2 ≤ (q ++ p).length by simp at hlen ⊢; omega) with
    | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
  rw [e] at hn' hh hj
  · rw [sides_cons_cons] at hh hj
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn'
    rcases List.mem_cons.1 hj with hj | hj
    · simp only [Prod.mk.injEq, true_and] at hj
      subst hj
      rcases List.mem_cons.1 hh with hh | hh
      · exact hn'.1.1 (congrArg Prod.fst hh).symm
      · rw [List.cons_append, List.cons_append, pairs_cons_cons, List.mem_cons] at hh
        rcases hh with hh | hh
        · exact hn'.1.2.1 (congrArg Prod.snd hh)
        · have := (mem_of_mem_pairs hh).1
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at this
          rcases this with e | e | e
          exacts [hn'.2.1.1 e, hn'.2.1.2 e, hn'.1.1 e.symm]
    · have h2 : v ∈ (pairs (a :: (b :: l ++ [v]))).map Prod.fst := List.mem_map.2 ⟨_, hj, rfl⟩
      rw [map_fst_pairs, ← List.cons_append, List.dropLast_concat] at h2
      simp only [List.mem_cons] at h2
      tauto

variable [DecidableEq U]

/-- A fan may be read backwards. -/
theorem fan_reverse (v : U) (l : List U) : fan v l.reverse = fan v l := by
  suffices ∀ l : List U, fan v l ⊆ fan v l.reverse from
    (this l).antisymm' (by simpa using this l.reverse)
  intro l t ht
  obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_image.1 ht
  refine Finset.mem_image.2
    ⟨(y, x), List.mem_toFinset.2 ((mem_pairs_reverse l).2 (List.mem_toFinset.1 hp)), ?_⟩
  ext; simp; tauto

/-- A disc keeps being one when its rim is turned. -/
theorem Disc.rotate_append {D : Finset (Finset U)} :
    ∀ (l m : List U), Disc (l ++ m) D → Disc (m ++ l) D
  | [], m, h => by simpa using h
  | a :: l, m, h => by
    have := Disc.rotate_append l (m ++ [a]) (by simpa using h.rotate)
    simpa using this

theorem mem_sideEdges {w : List U} {x y : U} :
    ({x, y} : Finset U) ∈ sideEdges w ↔ IsSide w x y := by
  simp only [sideEdges, Finset.mem_image, List.mem_toFinset, IsSide]
  constructor
  · rintro ⟨⟨a, b⟩, hp, e⟩
    have ha : a = x ∨ a = y := by
      have : a ∈ ({x, y} : Finset U) := e ▸ by simp
      simpa using this
    have hb : b = x ∨ b = y := by
      have : b ∈ ({x, y} : Finset U) := e ▸ by simp
      simpa using this
    have hx : x = a ∨ x = b := by
      have : x ∈ ({a, b} : Finset U) := e ▸ by simp
      simpa using this
    have hy : y = a ∨ y = b := by
      have : y ∈ ({a, b} : Finset U) := e ▸ by simp
      simpa using this
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  · rintro (h | h)
    exacts [⟨_, h, rfl⟩, ⟨_, h, Finset.pair_comm _ _⟩]

/-- A cycle passes an even number of times at every vertex. -/
theorem even_sideEdges {w : List U} (hn : w.Nodup) (hlen : 3 ≤ w.length) (v : U) :
    Even ((sideEdges w).filter (v ∈ ·)).card := by
  by_cases hv : v ∈ w
  · obtain ⟨⟨j, hj⟩, h, hh⟩ := exists_mem_sides hv
    have e : (sideEdges w).filter (v ∈ ·) = {{h, v}, {v, j}} := by
      ext e
      simp only [Finset.mem_filter, sideEdges, Finset.mem_image, List.mem_toFinset,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨a, b⟩, hp, rfl⟩, hve⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hve
        rcases hve with rfl | rfl
        · exact Or.inr (by rw [(Prod.mk.injEq ..).mp (sides_inj hn hp hj (Or.inl rfl)) |>.2])
        · exact Or.inl (by rw [(Prod.mk.injEq ..).mp (sides_inj hn hp hh (Or.inr rfl)) |>.1])
      · rintro (rfl | rfl)
        exacts [⟨⟨_, hh, rfl⟩, by simp⟩, ⟨⟨_, hj, rfl⟩, by simp⟩]
    rw [e, Finset.card_pair]
    · exact even_two
    · intro e'
      have : h ∈ ({v, j} : Finset U) := e' ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact side_swap_notMem hn hlen hh hh
      · exact side_swap_notMem hn hlen hh hj
  · rw [Finset.filter_false_of_mem, Finset.card_empty]
    · exact Even.zero
    · intro e he hve
      obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨m₁, m₂⟩ := mem_of_mem_sides (List.mem_toFinset.1 hp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with rfl | rfl <;> exact hv (by assumption)

/-- A cycle read from the other end of one of its sides. -/
theorem exists_cone_split (v : U) {L : List U} {p q : U} (hp : (p, q) ∈ sides L) :
    ∃ M : List U, M.head? = some q ∧ M.getLast? = some p ∧ L.Perm M ∧
      cone v L = cone v M ∧ cone v M = insert {v, p, q} (fan v M) := by
  have hrot : ∀ m n : List U, cone v (m ++ n) = cone v (n ++ m) := fun m n => by
    refine congrArg (Finset.image _) ?_
    ext r
    simp [mem_sides_append_comm m n]
  cases L with
  | nil => exact absurd hp List.not_mem_nil
  | cons a l =>
    rw [sides, show (a :: l) ++ (a :: l).take 1 = a :: (l ++ [a]) by simp] at hp
    obtain ⟨m, n, hmn⟩ : ∃ m n, a :: (l ++ [a]) = m ++ p :: q :: n := by
      suffices ∀ l : List U, (p, q) ∈ pairs l → ∃ m n, l = m ++ p :: q :: n from this _ hp
      intro l
      induction l with
      | nil => exact fun h => absurd h List.not_mem_nil
      | cons x l ih =>
        cases l with
        | nil => exact fun h => absurd h List.not_mem_nil
        | cons y l =>
          intro h
          rcases List.mem_cons.1 h with h | h
          · simp only [Prod.mk.injEq] at h
            exact ⟨[], l, by simp [h.1, h.2]⟩
          · obtain ⟨m, n, e⟩ := ih h
            exact ⟨x :: m, n, by simp [e]⟩
    obtain ⟨M, hM₀, hM₁, hperm, hcone⟩ : ∃ M : List U, M.head? = some q ∧ M.getLast? = some p ∧
        (a :: l).Perm M ∧ cone v (a :: l) = cone v M := by
      cases n using List.reverseRecOn with
      | nil =>
        have e : a :: l = m ++ [p] ∧ a = q := by
          have e2 : a :: l ++ [a] = m ++ [p] ++ [q] := by simpa using hmn
          simpa using List.append_inj' e2 rfl
        exact ⟨a :: l, by simp [e.2], by rw [e.1]; simp, List.Perm.refl _, rfl⟩
      | append_singleton n z =>
        have e : a :: l = m ++ p :: q :: n ∧ a = z := by
          have e2 : a :: l ++ [a] = (m ++ p :: q :: n) ++ [z] := by simpa using hmn
          simpa using List.append_inj' e2 rfl
        refine ⟨q :: n ++ (m ++ [p]), rfl, ?_, ?_, ?_⟩
        · rw [← List.append_assoc]
          exact List.getLast?_concat
        · rw [e.1, show m ++ p :: q :: n = (m ++ [p]) ++ (q :: n) by simp]
          exact List.perm_append_comm
        · rw [e.1, show m ++ p :: q :: n = (m ++ [p]) ++ (q :: n) by simp, hrot]
    refine ⟨M, hM₀, hM₁, hperm, hcone, ?_⟩
    obtain ⟨M', rfl⟩ := List.getLast?_eq_some_iff.1 hM₁
    have hq : (M' ++ [p]).take 1 = [q] := by
      cases M' <;> simp_all
    rw [cone, sides, hq, List.append_assoc, List.singleton_append, pairs_append_cons,
      pairs_cons_cons, pairs_singleton, List.toFinset_append, Finset.image_union, ← fan]
    ext
    simp

namespace IsStarred

variable {w : List U} {D : Finset (Finset U)}

/-- Round a vertex none of whose inner edges is a boundary edge of `S`, all or no triangles are
in `S`. -/
theorem mem_iff_at (h : IsStarred w D) {S : Finset (Finset U)} (hS : S ⊆ D) {v : U}
    (hev : ∀ t ∈ D, v ∈ t → ∀ y ∈ t, y ≠ v → ¬IsSide w v y → boundarySum S {v, y} = 0)
    {t t' : Finset U} (ht : t ∈ D) (hv : v ∈ t) (ht' : t' ∈ D) (hv' : v ∈ t') :
    t ∈ S ↔ t' ∈ S := by
  by_cases hvw : v ∈ w
  · obtain ⟨⟨j, hj⟩, p, hp⟩ := exists_mem_sides hvw
    obtain ⟨L, hL⟩ := h.star_rim hp hj
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := id hL
    have hfan : ∀ {s}, s ∈ D → v ∈ s → s ∈ fan v L := fun hs hvs =>
      h₄ ▸ Finset.mem_filter.2 ⟨hs, hvs⟩
    refine mem_iff_of_fan hS h₂ (fun s hs hvs _ _ _ => hfan hs hvs)
      (h₄ ▸ Finset.filter_subset _ _) (fun y hy => ?_) _ (hfan ht hv) _ (hfan ht' hv')
    obtain ⟨s, hs, hvs, hys⟩ := hL.exists_mem (List.mem_of_mem_tail (List.dropLast_subset _ hy))
    have hnL := (List.nodup_cons.1 h₂).2
    have hyv : y ≠ v := fun e => (List.nodup_cons.1 h₂).1
      (e ▸ List.mem_of_mem_tail (List.dropLast_subset _ hy))
    refine hev s hs hvs y hys hyv ?_
    rintro (e | e)
    · obtain rfl : y = j := congrArg Prod.snd (sides_inj h.nodup e hj (Or.inl rfl))
      obtain ⟨M, rfl⟩ := List.getLast?_eq_some_iff.1 h₁
      rw [List.nodup_append] at hnL
      cases M with
      | nil => simp at hy
      | cons z M =>
        simp only [List.cons_append, List.tail_cons, List.dropLast_concat] at hy
        exact hnL.2.2 y (List.mem_cons_of_mem _ hy) y (by simp) rfl
    · obtain rfl : y = p := congrArg Prod.fst (sides_inj h.nodup e hp (Or.inr rfl))
      cases L with
      | nil => simp at h₀
      | cons z L =>
        obtain rfl : z = y := by simpa using h₀
        exact (List.nodup_cons.1 hnL).1 (List.dropLast_subset _ hy)
  · obtain ⟨L, hn, hlen, hf⟩ := h.star_inner ht hv hvw
    have hcone : ∀ {s}, s ∈ D → v ∈ s → s ∈ cone v L := fun hs hvs =>
      hf ▸ Finset.mem_filter.2 ⟨hs, hvs⟩
    have hsub : cone v L ⊆ D := hf ▸ Finset.filter_subset _ _
    -- constancy on the cycle read from any of its sides
    have hpart : ∀ {p q : U}, (p, q) ∈ sides L → ∀ {s s'}, s ∈ cone v L → s' ∈ cone v L →
        s ≠ {v, p, q} → s' ≠ {v, p, q} → (s ∈ S ↔ s' ∈ S) := by
      intro p q hpq s s' hs hs' hne hne'
      obtain ⟨M, hM₀, hM₁, hperm, hc, hc'⟩ := exists_cone_split v hpq
      have hnM : (v :: M).Nodup := (hperm.cons v).nodup_iff.1 hn
      rw [hc, hc'] at hs hs'
      refine mem_iff_of_fan hS hnM (fun r hr hvr y hy hyr => ?_)
        (fun r hr => hsub (by rw [hc, hc']; exact Finset.mem_insert_of_mem hr)) (fun y hy => ?_)
        _ ((Finset.mem_insert.1 hs).resolve_left hne) _
        ((Finset.mem_insert.1 hs').resolve_left hne')
      · have := hcone hr hvr
        rw [hc, hc'] at this
        refine (Finset.mem_insert.1 this).resolve_left ?_
        rintro rfl
        have hyM : y ∈ M := List.mem_of_mem_tail (List.dropLast_subset _ hy)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyr
        have hnM' := (List.nodup_cons.1 hnM).2
        rcases hyr with rfl | rfl | rfl
        · exact (List.nodup_cons.1 hnM).1 hyM
        · obtain ⟨M', rfl⟩ := List.getLast?_eq_some_iff.1 hM₁
          rw [List.nodup_append] at hnM'
          cases M' with
          | nil => simp at hy
          | cons z M' =>
            simp only [List.cons_append, List.tail_cons, List.dropLast_concat] at hy
            exact hnM'.2.2 y (List.mem_cons_of_mem _ hy) y (by simp) rfl
        · cases M with
          | nil => simp at hM₀
          | cons z M' =>
            obtain rfl : z = y := by simpa using hM₀
            exact (List.nodup_cons.1 hnM').1 (List.dropLast_subset _ hy)
      · have hyM : y ∈ M := List.mem_of_mem_tail (List.dropLast_subset _ hy)
        have hyL : y ∈ L := hperm.mem_iff.2 hyM
        obtain ⟨⟨z, hz⟩, -⟩ := exists_mem_sides hyL
        have hs'' : ({v, y, z} : Finset U) ∈ cone v L :=
          Finset.mem_image.2 ⟨(y, z), List.mem_toFinset.2 hz, rfl⟩
        refine hev _ (hsub hs'') (by simp) y (by simp)
          (fun e => (List.nodup_cons.1 hn).1 (e ▸ hyL)) fun e => ?_
        exact e.elim (fun e => hvw (mem_of_mem_sides e).1) fun e => hvw (mem_of_mem_sides e).2
    -- two readings share a triangle
    obtain ⟨a, b, c, l, rfl⟩ : ∃ a b c l, L = a :: b :: c :: l := by
      match L, hlen with
      | a :: b :: c :: l, _ => exact ⟨a, b, c, l, rfl⟩
    have hne₀ := hn
    · have h1 : (a, b) ∈ sides (a :: b :: c :: l) := by simp [sides_cons_cons]
      have h2 : (b, c) ∈ sides (a :: b :: c :: l) := by simp [sides_cons_cons, pairs_cons_cons]
      have hs : ∀ {x y}, (x, y) ∈ sides (a :: b :: c :: l) →
          ({v, x, y} : Finset U) ∈ cone v (a :: b :: c :: l) := fun e =>
        Finset.mem_image.2 ⟨_, List.mem_toFinset.2 e, rfl⟩
      have hne : ({v, a, b} : Finset U) ≠ {v, b, c} := fun e => by
        have : a ∈ ({v, b, c} : Finset U) := e ▸ by simp
        simp only [List.nodup_cons, List.mem_cons, not_or] at hn
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with e | e | e
        exacts [hn.1.1 e.symm, hn.2.1.1 e, hn.2.1.2.1 e]
      -- a third triangle
      obtain ⟨z, hz⟩ : ∃ z, (c, z) ∈ sides (a :: b :: c :: l) :=
        (exists_mem_sides (by simp)).1
      have hzab : ({v, c, z} : Finset U) ≠ {v, a, b} := fun e => by
        have : c ∈ ({v, a, b} : Finset U) := e ▸ by simp
        simp only [List.nodup_cons, List.mem_cons, not_or] at hn
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with e | e | e
        exacts [hn.1.2.2.1 e.symm, hn.2.1.2.1 e.symm, hn.2.2.1.1 e.symm]
      have hzbc : ({v, c, z} : Finset U) ≠ {v, b, c} := fun e => by
        have : b ∈ ({v, c, z} : Finset U) := e ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with e | e | e
        · simp only [List.nodup_cons, List.mem_cons, not_or] at hn
          exact hn.1.2.1 e.symm
        · simp only [List.nodup_cons, List.mem_cons, not_or] at hn
          exact hn.2.2.1.1 e
        · subst e
          exact side_swap_notMem (List.nodup_cons.1 hn).2 (by simp) h2 hz
      have key : ∀ {s}, s ∈ cone v (a :: b :: c :: l) → (s ∈ S ↔ ({v, c, z} : Finset U) ∈ S) :=
        fun {s} hs' => by
        by_cases e : s = {v, a, b}
        · subst e
          exact hpart h2 hs' (hs hz) hne hzbc
        · exact hpart h1 hs' (hs hz) e hzab
      exact (key (hcone ht hv)).trans (key (hcone ht' hv')).symm

end IsStarred

/-- The sides of an arc closed by a chord. -/
theorem mem_sideEdges_arc {a x : U} {l : List U} {e : Finset U} :
    e ∈ sideEdges (x :: (l ++ [a])) ↔
      e = {a, x} ∨ ∃ p ∈ pairs (x :: (l ++ [a])), e = {p.1, p.2} := by
  have hsides : sides (x :: (l ++ [a])) = pairs (x :: (l ++ [a])) ++ [(a, x)] := by
    rw [sides, show x :: (l ++ [a]) ++ (x :: (l ++ [a])).take 1 = (x :: l) ++ a :: [x] by simp,
      pairs_append_cons]
    simp [pairs_cons_cons, pairs_singleton]
  simp only [sideEdges, hsides, Finset.mem_image, List.mem_toFinset, List.mem_append,
    List.mem_singleton]
  constructor
  · rintro ⟨p, hp | rfl, rfl⟩
    exacts [Or.inr ⟨p, hp, rfl⟩, Or.inl rfl]
  · rintro (rfl | ⟨p, hp, rfl⟩)
    exacts [⟨(a, x), Or.inr rfl, rfl⟩, ⟨p, Or.inl hp, rfl⟩]

/-- **The part cut off by a chord** is starred and acyclic and meets the rest only at the ends of
the chord. -/
theorem piece {w : List U} {D S : Finset (Finset U)} (h : IsStarred w D) (hac : IsAcyclic D)
    {a x : U} {l : List U} (hn : (x :: (l ++ [a])).Nodup) (hl : l ≠ [])
    (harc : ∀ p ∈ pairs (x :: (l ++ [a])), p ∈ sides w)
    (hchord : ¬IsSide w a x) (hedge : ∃ t ∈ D, a ∈ t ∧ x ∈ t)
    (hS : S ⊆ D) (hbd : ∀ e ∈ edges D, boundarySum S e =
      if e ∈ sideEdges (x :: (l ++ [a])) then 1 else 0) :
    IsStarred (x :: (l ++ [a])) S ∧ IsAcyclic S ∧
      ∀ y, (∃ t ∈ S, y ∈ t) → (∃ t ∈ D, t ∉ S ∧ y ∈ t) → y = a ∨ y = x := by
  have hn₀ := hn
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hn₀
  obtain ⟨⟨hxl, hxa⟩, hln, -, hla⟩ := hn₀
  have hal : a ∉ l := fun e => hla a e a rfl rfl
  -- a boundary edge at a vertex off the chord is a side
  have hev : ∀ v, v ≠ a → v ≠ x → ∀ t ∈ D, v ∈ t → ∀ y ∈ t, y ≠ v → ¬IsSide w v y →
      boundarySum S {v, y} = 0 := by
    intro v hva hvx t ht hvt y hy hyv hs
    rw [hbd _ ((mem_edges_pair hyv.symm).2 ⟨t, ht, hvt, hy⟩), if_neg]
    intro e
    rcases mem_sideEdges_arc.1 e with e | ⟨p, hp, e⟩
    · have : v ∈ ({a, x} : Finset U) := e ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim hva hvx
    · refine hs (mem_sideEdges.1 ?_)
      rw [e]
      exact Finset.mem_image.2 ⟨p, List.mem_toFinset.2 (harc p hp), rfl⟩
  -- the triangle at a side is in `S` exactly when the side is on the arc
  have hend : ∀ {v j : U}, (v, j) ∈ sides w → ∀ {t}, t ∈ D → v ∈ t → j ∈ t →
      (t ∈ S ↔ ({v, j} : Finset U) ∈ sideEdges (x :: (l ++ [a]))) := by
    intro v j hj t ht hvt hjt
    obtain ⟨z, -, -, hf⟩ := h.filter_side hj
    have hvj : v ≠ j := fun e => side_swap_notMem h.nodup h.three_le_length hj (e ▸ e ▸ hj)
    have hb := hbd _ ((mem_edges_pair hvj).2 ⟨t, ht, hvt, hjt⟩)
    have hu : ∀ s ∈ D, v ∈ s → j ∈ s → s = t := fun s hs h1 h2 => by
      have e1 : s ∈ D.filter (fun t => v ∈ t ∧ j ∈ t) := Finset.mem_filter.2 ⟨hs, h1, h2⟩
      have e2 : t ∈ D.filter (fun t => v ∈ t ∧ j ∈ t) := Finset.mem_filter.2 ⟨ht, hvt, hjt⟩
      rw [hf, Finset.mem_singleton] at e1 e2
      rw [e1, e2]
    by_cases htS : t ∈ S
    · have : S.filter (fun s => v ∈ s ∧ j ∈ s) = {t} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun e => hu s (hS e.1) e.2.1 e.2.2, fun e => e ▸ ⟨htS, hvt, hjt⟩⟩
      rw [boundarySum_pair, this, Finset.card_singleton, Nat.cast_one] at hb
      split_ifs at hb with hc
      · simp [htS, hc]
      · exact absurd hb one_ne_zero
    · have : S.filter (fun s => v ∈ s ∧ j ∈ s) = ∅ :=
        Finset.filter_false_of_mem fun s hs e => htS (hu s (hS hs) e.1 e.2 ▸ hs)
      rw [boundarySum_pair, this, Finset.card_empty, Nat.cast_zero] at hb
      split_ifs at hb with hc
      · exact absurd hb zero_ne_one
      · simp [htS, hc]
  have hmid : ∀ {v : U}, v ≠ a → v ≠ x → v ∈ w → ∀ {t}, t ∈ D → v ∈ t → (t ∈ S ↔ v ∈ l) := by
    intro v hva hvx hvw t ht hvt
    obtain ⟨⟨j, hj⟩, -⟩ := exists_mem_sides hvw
    obtain ⟨s, hs⟩ : ∃ s, s ∈ D.filter fun t => v ∈ t ∧ j ∈ t := by
      obtain ⟨z, -, -, hf⟩ := h.filter_side hj
      exact ⟨_, hf ▸ Finset.mem_singleton_self _⟩
    obtain ⟨hsD, hvs, hjs⟩ := Finset.mem_filter.1 hs
    rw [h.mem_iff_at hS (hev v hva hvx) ht hvt hsD hvs, hend hj hsD hvs hjs]
    constructor
    · intro e
      rcases mem_sideEdges_arc.1 e with e | ⟨p, hp, e⟩
      · have : v ∈ ({a, x} : Finset U) := e ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact (this.elim hva hvx).elim
      · have : v ∈ ({p.1, p.2} : Finset U) := e ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        obtain ⟨m₁, m₂⟩ := mem_of_mem_pairs hp
        rcases this with e | e
        · rw [← e] at m₁
          simp at m₁
          tauto
        · rw [← e] at m₂
          simp at m₂
          tauto
    · intro hvl
      obtain ⟨m, n, rfl⟩ := List.append_of_mem hvl
      obtain ⟨z, n', hn'⟩ : ∃ z n', n ++ [a] = z :: n' := List.exists_cons_of_ne_nil (by simp)
      have hp : (v, z) ∈ pairs (x :: (m ++ v :: n ++ [a])) := by
        rw [show x :: (m ++ v :: n ++ [a]) = (x :: m) ++ v :: z :: n' by simp [← hn'],
          pairs_append_cons]
        simp [pairs_cons_cons]
      obtain rfl : z = j :=
        congrArg Prod.snd (sides_inj h.nodup (harc _ hp) hj (Or.inl rfl))
      exact mem_sideEdges_arc.2 (Or.inr ⟨_, hp, rfl⟩)
  have hinner : ∀ {v : U}, v ∉ w → v ≠ a ∧ v ≠ x := by
    intro v hv
    obtain ⟨z, m, rfl⟩ := List.exists_cons_of_ne_nil hl
    have h1 := (mem_of_mem_sides (harc (x, z) (by simp [pairs_cons_cons]))).1
    obtain ⟨q, hq⟩ : ∃ q, (q, a) ∈ pairs (x :: (z :: m ++ [a])) := by
      have : a ∈ (pairs (x :: (z :: m ++ [a]))).map Prod.snd := by
        rw [map_snd_pairs]; simp
      obtain ⟨⟨q, a'⟩, hp, rfl⟩ := List.mem_map.1 this
      exact ⟨q, hp⟩
    exact ⟨fun e => hv (e ▸ (mem_of_mem_sides (harc _ hq)).2), fun e => hv (e ▸ h1)⟩
  have hmix : ∀ y, (∃ t ∈ S, y ∈ t) → (∃ t ∈ D, t ∉ S ∧ y ∈ t) → y = a ∨ y = x := by
    rintro y ⟨t, ht, hyt⟩ ⟨t', ht', htS, hyt'⟩
    by_contra hc
    obtain ⟨hya, hyx⟩ := not_or.1 hc
    exact htS ((h.mem_iff_at hS (hev y hya hyx) (hS ht) hyt ht' hyt').1 ht)
  -- the fans at the ends of the chord split at it
  have hsplit : ∀ {v u : U}, (v = a ∧ u = x) ∨ (v = x ∧ u = a) → v ∈ w →
      ∀ {p j : U}, (p, v) ∈ sides w → (v, j) ∈ sides w → ∀ {L}, IsStar D p v j L →
      ∃ M N, L = M ++ u :: N ∧ M ≠ [] ∧ N ≠ [] ∧
        (∀ t ∈ fan v (M ++ [u]), ∀ t' ∈ fan v (M ++ [u]), t ∈ S ↔ t' ∈ S) ∧
        (∀ t ∈ fan v (u :: N), ∀ t' ∈ fan v (u :: N), t ∈ S ↔ t' ∈ S) := by
    intro v u huv hvw p j hp hj L hL
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := id hL
    obtain ⟨t, ht, hta, htx⟩ := hedge
    have hvu : v ≠ u ∧ v ∈ t ∧ u ∈ t := by
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨Ne.symm hxa, hta, htx⟩, ⟨hxa, htx, hta⟩]
    have hns : ¬IsSide w v u := by
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hchord, fun e => hchord e.symm]
    have huL : u ∈ L := by
      have : t ∈ fan v L := h₄ ▸ Finset.mem_filter.2 ⟨ht, hvu.2.1⟩
      exact ((mem_of_mem_fan this).2 u hvu.2.2).resolve_left (Ne.symm hvu.1)
    obtain ⟨M, N, rfl⟩ := List.append_of_mem huL
    have hM : M ≠ [] := by
      rintro rfl
      simp at h₀
      exact hns (h₀ ▸ Or.inr hp)
    have hN : N ≠ [] := by
      rintro rfl
      simp at h₁
      exact hns (h₁ ▸ Or.inl hj)
    have hnn := List.nodup_cons.1 h₂
    have hnd := List.nodup_append.1 hnn.2
    have hp₀ : M.head? = some p := by
      cases M with
      | nil => exact absurd rfl hM
      | cons z M => simpa using h₀
    have hj₁ : N.getLast? = some j := by
      rw [List.getLast?_append] at h₁
      obtain ⟨z, N', rfl⟩ := List.exists_cons_of_ne_nil hN
      rw [List.getLast?_cons_cons] at h₁
      simpa using h₁
    have hzero : ∀ y ∈ M ++ u :: N, y ≠ u → y ≠ p → y ≠ j → boundarySum S {v, y} = 0 := by
      intro y hy hyu hyp hyj
      obtain ⟨s, hs, hvs, hys⟩ := hL.exists_mem hy
      have hyv : y ≠ v := fun e => hnn.1 (e ▸ hy)
      rw [hbd _ ((mem_edges_pair hyv.symm).2 ⟨s, hs, hvs, hys⟩), if_neg]
      intro e
      rcases mem_sideEdges_arc.1 e with e | ⟨r, hr, e⟩
      · have : y ∈ ({a, x} : Finset U) := e ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      · have hside : IsSide w v y := mem_sideEdges.1
          (e ▸ Finset.mem_image.2 ⟨r, List.mem_toFinset.2 (harc r hr), rfl⟩)
        rcases hside with e | e
        exacts [hyj (congrArg Prod.snd (sides_inj h.nodup e hj (Or.inl rfl))),
          hyp (congrArg Prod.fst (sides_inj h.nodup e hp (Or.inr rfl)))]
    have hsub : fan v (M ++ u :: N) ⊆ D := h₄ ▸ Finset.filter_subset _ _
    rw [fan_append_cons] at hsub h₄
    refine ⟨M, N, rfl, hM, hN, ?_, ?_⟩
    · refine mem_iff_of_fan hS ?_ (fun s hs hvs y hy hys => ?_)
        (fun s hs => hsub (Finset.mem_union_left _ hs)) fun y hy => ?_
      · exact h₂.sublist (((List.sublist_append_left [u] N).append_left M).cons_cons v)
      all_goals
        obtain ⟨z, M', rfl⟩ := List.exists_cons_of_ne_nil hM
        simp only [List.cons_append, List.tail_cons, List.dropLast_concat] at hy
        have hyM : y ∈ z :: M' := List.mem_cons_of_mem _ hy
        obtain rfl : z = p := by simpa using hp₀
      · have : s ∈ fan v (z :: M' ++ [u]) ∪ fan v (u :: N) :=
          h₄ ▸ Finset.mem_filter.2 ⟨hs, hvs⟩
        refine (Finset.mem_union.1 this).resolve_right fun e => ?_
        exact ((mem_of_mem_fan e).2 y hys).elim (fun e => hnn.1 (e ▸ List.mem_append_left _ hyM))
          fun e => hnd.2.2 y hyM y e rfl
      · refine hzero y (List.mem_append_left _ hyM) (fun e => hnd.2.2 y hyM u (by simp) e)
          (fun e => (List.nodup_cons.1 hnd.1).1 (e ▸ hy)) fun e => ?_
        exact hnd.2.2 y hyM j (List.mem_cons_of_mem _ (List.mem_of_getLast? hj₁)) e
    · refine mem_iff_of_fan hS ?_ (fun s hs hvs y hy hys => ?_)
        (fun s hs => hsub (Finset.mem_union_right _ hs)) fun y hy => ?_
      · exact h₂.sublist ((List.sublist_append_right M (u :: N)).cons_cons v)
      all_goals
        obtain ⟨N', rfl⟩ := List.getLast?_eq_some_iff.1 hj₁
        simp only [List.tail_cons, List.dropLast_concat] at hy
        have hyN : y ∈ N' ++ [j] := List.mem_append_left _ hy
      · have : s ∈ fan v (M ++ [u]) ∪ fan v (u :: (N' ++ [j])) :=
          h₄ ▸ Finset.mem_filter.2 ⟨hs, hvs⟩
        refine (Finset.mem_union.1 this).resolve_left fun e => ?_
        rcases (mem_of_mem_fan e).2 y hys with e | e
        · exact hnn.1 (e ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hyN))
        · rcases List.mem_append.1 e with e | e
          · exact hnd.2.2 y e y (List.mem_cons_of_mem _ hyN) rfl
          · exact (List.nodup_cons.1 hnd.2.1).1 (List.mem_singleton.1 e ▸ hyN)
      · refine hzero y (List.mem_append_right _ (List.mem_cons_of_mem _ hyN))
          (fun e => (List.nodup_cons.1 hnd.2.1).1 (e ▸ hyN))
          (fun e => hnd.2.2 p (List.mem_of_head? hp₀) y (List.mem_cons_of_mem _ hyN) e.symm)
          fun e => ?_
        exact (List.nodup_append.1 (List.nodup_cons.1 hnd.2.1).2).2.2 y hy j (by simp) e
  -- the stars in `S`
  have hsides : ∀ {p : U × U}, p ∈ sides (x :: (l ++ [a])) →
      p ∈ pairs (x :: (l ++ [a])) ∨ p = (a, x) := by
    intro p hp
    rw [sides, show x :: (l ++ [a]) ++ (x :: (l ++ [a])).take 1 = (x :: l) ++ a :: [x] by simp,
      pairs_append_cons] at hp
    simpa [pairs_cons_cons, pairs_singleton] using hp
  have hstar : IsStarred (x :: (l ++ [a])) S := by
    refine ⟨hn, ?_, fun t ht => h.card_eq t (hS ht), ?_, ?_⟩
    · have := List.length_pos_iff.2 hl
      simp only [List.length_cons, List.length_append, List.length_nil]
      omega
    · intro p v j hp hj
      rcases hsides hj with hj' | e
      · rcases hsides hp with hp' | e
        · -- inside the arc
          have hvl : v ∈ l := by
            have h1 := snd_mem_tail_of_mem_pairs hp'
            have h2 : v ∈ (pairs (x :: (l ++ [a]))).map Prod.fst :=
              List.mem_map.2 ⟨_, hj', rfl⟩
            rw [map_fst_pairs, ← List.cons_append, List.dropLast_concat] at h2
            simp only [List.tail_cons, List.mem_append, List.mem_singleton] at h1
            rcases h1 with e | rfl
            · exact e
            · exact (List.mem_cons.1 h2).resolve_left (Ne.symm hxa)
          have hvw := (mem_of_mem_sides (harc _ hj')).1
          obtain ⟨L, h₀, h₁, h₂, h₃, h₄⟩ := h.star_rim (harc _ hp') (harc _ hj')
          refine ⟨L, h₀, h₁, h₂, h₃, ?_⟩
          rw [← h₄]
          ext t
          simp only [Finset.mem_filter]
          exact ⟨fun e => ⟨hS e.1, e.2⟩, fun e => ⟨(hmid (fun e' => hal (e' ▸ hvl))
            (fun e' => hxl (e' ▸ hvl)) hvw e.1 e.2).2 hvl, e.2⟩⟩
        · -- at `x`
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have hxw := (mem_of_mem_sides (harc _ hj')).1
          obtain ⟨-, q, hq⟩ := exists_mem_sides hxw
          obtain ⟨L, hL⟩ := h.star_rim hq (harc _ hj')
          obtain ⟨M, N, rfl, hM, hN, hcM, hcN⟩ :=
            hsplit (u := p) (Or.inr ⟨rfl, rfl⟩) hxw hq (harc _ hj') hL
          obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hL
          rw [fan_append_cons] at h₄
          obtain ⟨z, N', rfl⟩ := List.exists_cons_of_ne_nil hN
          obtain ⟨z', M', rfl⟩ := List.exists_cons_of_ne_nil hM
          have hin : ∀ t ∈ fan v (p :: z :: N'), t ∈ S := by
            obtain ⟨t, ht⟩ : ∃ t, t ∈ fan v (p :: z :: N') ∧ j ∈ t :=
              exists_mem_fan v (List.mem_cons_of_mem _ (List.mem_of_getLast? (by
                rw [List.getLast?_append, List.getLast?_cons_cons] at h₁
                simpa using h₁)))
            have htD : t ∈ D := (Finset.mem_filter.1
              (h₄ ▸ Finset.mem_union_right _ ht.1 : t ∈ D.filter (v ∈ ·))).1
            have htS : t ∈ S := (hend (harc _ hj') htD (mem_of_mem_fan ht.1).1 ht.2).2
              (mem_sideEdges_arc.2 (Or.inr ⟨_, hj', rfl⟩))
            exact fun s hs => (hcN t ht.1 s hs).1 htS
          have hout : ∀ t ∈ fan v (z' :: M' ++ [p]), t ∉ S := by
            obtain rfl : z' = q := by simpa using h₀
            obtain ⟨t, ht⟩ : ∃ t, t ∈ fan v (z' :: M' ++ [p]) ∧ z' ∈ t := by
              obtain ⟨b, n, hbn⟩ : ∃ b n, M' ++ [p] = b :: n :=
                List.exists_cons_of_ne_nil (by simp)
              rw [List.cons_append, hbn]
              exact ⟨_, (exists_mem_fan v (List.mem_cons_self (a := z'))).choose_spec⟩
            have htD : t ∈ D := (Finset.mem_filter.1
              (h₄ ▸ Finset.mem_union_left _ ht.1 : t ∈ D.filter (v ∈ ·))).1
            have htS : t ∉ S := fun e => by
              have hqe := (hend hq htD ht.2 (mem_of_mem_fan ht.1).1).1 e
              rcases mem_sideEdges_arc.1 hqe with e | ⟨r, hr, e⟩
              · have : z' ∈ ({p, v} : Finset U) := e ▸ by simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                simp only [List.nodup_cons, List.mem_cons, List.mem_append, List.cons_append,
                  not_or] at h₂
                rcases this with e | e
                exacts [h₂.2.1.2.1 e, h₂.1.1 e.symm]
              · have hs : IsSide w z' v := mem_sideEdges.1
                  (e ▸ Finset.mem_image.2 ⟨r, List.mem_toFinset.2 (harc r hr), rfl⟩)
                have hr' : r = (z', v) ∨ r = (v, z') := by
                  obtain ⟨r₁, r₂⟩ := r
                  have a1 : r₁ = z' ∨ r₁ = v := by
                    have : r₁ ∈ ({z', v} : Finset U) := e ▸ by simp
                    simpa using this
                  have a2 : r₂ = z' ∨ r₂ = v := by
                    have : r₂ ∈ ({z', v} : Finset U) := e ▸ by simp
                    simpa using this
                  have hne : r₁ ≠ r₂ := fun e =>
                    side_swap_notMem h.nodup h.three_le_length (harc _ hr) (by
                      have := harc _ hr; subst e; exact this)
                  rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl <;> simp_all
                rcases hr' with rfl | rfl
                · have := snd_mem_tail_of_mem_pairs hr
                  simp only [List.tail_cons, List.mem_append, List.mem_singleton] at this
                  exact this.elim hxl hxa
                · exact side_swap_notMem h.nodup h.three_le_length hq (harc _ hr)
            exact fun s hs e => htS ((hcM t ht.1 s hs).2 e)
          refine ⟨p :: z :: N', rfl, ?_, ?_, by simp, ?_⟩
          · rw [List.getLast?_append, List.getLast?_cons_cons] at h₁
            rw [List.getLast?_cons_cons]
            simpa using h₁
          · exact h₂.sublist ((List.sublist_append_right _ _).cons_cons v)
          · ext t
            simp only [Finset.mem_filter]
            refine ⟨fun e => ?_, fun e => ⟨hin t e, (mem_of_mem_fan e).1⟩⟩
            have : t ∈ fan v (z' :: M' ++ [p]) ∪ fan v (p :: z :: N') :=
              h₄ ▸ Finset.mem_filter.2 ⟨hS e.1, e.2⟩
            exact (Finset.mem_union.1 this).resolve_left fun e' => hout t e' e.1
      · -- at `a`
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have hp' : (p, v) ∈ pairs (j :: (l ++ [v])) := (hsides hp).resolve_right fun e => by
          simp only [Prod.mk.injEq] at e
          exact hxa e.2.symm
        have haw := (mem_of_mem_sides (harc _ hp')).2
        obtain ⟨⟨q, hq⟩, -⟩ := exists_mem_sides haw
        obtain ⟨L, hL⟩ := h.star_rim (harc _ hp') hq
        obtain ⟨M, N, rfl, hM, hN, hcM, hcN⟩ :=
          hsplit (u := j) (Or.inl ⟨rfl, rfl⟩) haw (harc _ hp') hq hL
        obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hL
        rw [fan_append_cons] at h₄
        obtain ⟨z', M', rfl⟩ := List.exists_cons_of_ne_nil hM
        obtain ⟨z, N', rfl⟩ := List.exists_cons_of_ne_nil hN
        obtain rfl : z' = p := by simpa using h₀
        have hin : ∀ t ∈ fan v (z' :: M' ++ [j]), t ∈ S := by
          obtain ⟨t, ht⟩ : ∃ t, t ∈ fan v (z' :: M' ++ [j]) ∧ z' ∈ t := by
            obtain ⟨b, n, hbn⟩ : ∃ b n, M' ++ [j] = b :: n :=
              List.exists_cons_of_ne_nil (by simp)
            rw [List.cons_append, hbn]
            exact ⟨_, (exists_mem_fan v (List.mem_cons_self (a := z'))).choose_spec⟩
          have htD : t ∈ D := (Finset.mem_filter.1
            (h₄ ▸ Finset.mem_union_left _ ht.1 : t ∈ D.filter (v ∈ ·))).1
          have htS : t ∈ S := (hend (harc _ hp') htD ht.2 (mem_of_mem_fan ht.1).1).2
            (mem_sideEdges_arc.2 (Or.inr ⟨_, hp', rfl⟩))
          exact fun s hs => (hcM t ht.1 s hs).1 htS
        have hout : ∀ t ∈ fan v (j :: z :: N'), t ∉ S := by
          have hqN : q ∈ z :: N' := List.mem_of_getLast? (by
            rw [List.getLast?_append, List.getLast?_cons_cons] at h₁
            simpa using h₁)
          obtain ⟨t, ht⟩ : ∃ t, t ∈ fan v (j :: z :: N') ∧ q ∈ t :=
            exists_mem_fan v (List.mem_cons_of_mem _ hqN)
          have htD : t ∈ D := (Finset.mem_filter.1
            (h₄ ▸ Finset.mem_union_right _ ht.1 : t ∈ D.filter (v ∈ ·))).1
          have htS : t ∉ S := fun e => by
            have hn₂ := (List.nodup_append.1 (List.nodup_cons.1 h₂).2)
            rcases mem_sideEdges_arc.1 ((hend hq htD (mem_of_mem_fan ht.1).1 ht.2).1 e) with
              e | ⟨r, hr, e⟩
            · have : q ∈ ({v, j} : Finset U) := e ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with e | e
              · exact (List.nodup_cons.1 h₂).1
                  (e ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hqN))
              · exact (List.nodup_cons.1 hn₂.2.1).1 (e ▸ hqN)
            · obtain ⟨r₁, r₂⟩ := r
              have hne : r₁ ≠ r₂ := fun e =>
                side_swap_notMem h.nodup h.three_le_length (harc _ hr) (by
                  have := harc _ hr; subst e; exact this)
              have a1 : r₁ = v ∨ r₁ = q := by
                have : r₁ ∈ ({v, q} : Finset U) := e ▸ by simp
                simpa using this
              have a2 : r₂ = v ∨ r₂ = q := by
                have : r₂ ∈ ({v, q} : Finset U) := e ▸ by simp
                simpa using this
              rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl
              · exact hne rfl
              · have : r₁ ∈ (pairs (j :: (l ++ [r₁]))).map Prod.fst :=
                  List.mem_map.2 ⟨_, hr, rfl⟩
                rw [map_fst_pairs, ← List.cons_append, List.dropLast_concat] at this
                exact (List.mem_cons.1 this).elim (fun e => hxa e.symm) hal
              · exact side_swap_notMem h.nodup h.three_le_length hq (harc _ hr)
              · exact hne rfl
          exact fun s hs e => htS ((hcN t ht.1 s hs).2 e)
        refine ⟨z' :: M' ++ [j], rfl, List.getLast?_concat, ?_, by simp, ?_⟩
        · exact h₂.sublist
            (((List.sublist_append_left [j] (z :: N')).append_left (z' :: M')).cons_cons v)
        · ext t
          simp only [Finset.mem_filter]
          refine ⟨fun e => ?_, fun e => ⟨hin t e, (mem_of_mem_fan e).1⟩⟩
          have : t ∈ fan v (z' :: M' ++ [j]) ∪ fan v (j :: z :: N') :=
            h₄ ▸ Finset.mem_filter.2 ⟨hS e.1, e.2⟩
          exact (Finset.mem_union.1 this).resolve_right fun e' => hout t e' e.1
    · intro t v ht hvt hv
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or] at hv
      have hvw : v ∉ w := fun e => hv.2.1 ((hmid hv.2.2 hv.1 e (hS ht) hvt).1 ht)
      obtain ⟨L, hnL, hlen, hf⟩ := h.star_inner (hS ht) hvt hvw
      refine ⟨L, hnL, hlen, ?_⟩
      rw [← hf]
      ext s
      simp only [Finset.mem_filter]
      exact ⟨fun e => ⟨hS e.1, e.2⟩,
        fun e => ⟨(h.mem_iff_at hS (hev v hv.2.2 hv.1) (hS ht) hvt e.1 e.2).1 ht, e.2⟩⟩
  refine ⟨hstar, ⟨fun T hT hz => ?_, fun Z hZ heven => ?_⟩, hmix⟩
  · refine hac.eq_empty T (hT.trans hS) fun e _ => ?_
    by_cases heS : e ∈ edges S
    · exact hz e heS
    · rw [boundarySum, Finset.filter_false_of_mem, Finset.card_empty, Nat.cast_zero]
      exact fun t ht het => heS (Finset.mem_biUnion.2 ⟨t, hT ht,
        Finset.mem_powersetCard.2 ⟨het, card_of_mem_edges ‹_›⟩⟩)
  · have hsub : edges S ⊆ edges D := Finset.biUnion_subset_biUnion_of_subset_left _ hS
    obtain ⟨T, hT, hTb⟩ := hac.exists_bounding Z (hZ.trans hsub) heven
    have hTS : T ⊆ S := by
      rw [← Finset.sdiff_eq_empty_iff_subset]
      refine hac.eq_empty _ (Finset.sdiff_subset.trans hT) ?_
      -- only the chord can be in the boundary, hence nothing is
      have hz : ∀ e ∈ edges D, e ≠ {a, x} → boundarySum (T \ S) e = 0 := by
        intro e he hne
        obtain ⟨y, z, hyz, rfl⟩ := exists_of_mem_edges he
        by_cases hin : ∃ t ∈ D, t ∉ S ∧ y ∈ t ∧ z ∈ t
        · have hnS : ∀ t ∈ S, y ∈ t → z ∉ t := fun t ht hyt hzt => by
            obtain ⟨s, hs, hsS, hys, hzs⟩ := hin
            rcases hmix y ⟨t, ht, hyt⟩ ⟨s, hs, hsS, hys⟩ with rfl | rfl <;>
              rcases hmix z ⟨t, ht, hzt⟩ ⟨s, hs, hsS, hzs⟩ with rfl | rfl <;>
              first | exact hyz rfl | exact hne rfl | exact hne (Finset.pair_comm _ _)
          have heq : (T \ S).filter (fun t => y ∈ t ∧ z ∈ t) =
              T.filter (fun t => y ∈ t ∧ z ∈ t) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_sdiff]
            exact ⟨fun e => ⟨e.1.1, e.2⟩, fun e => ⟨⟨e.1, fun ht => hnS t ht e.2.1 e.2.2⟩, e.2⟩⟩
          rw [boundarySum_pair, heq, ← boundarySum_pair, hTb _ he, if_neg]
          intro hZe
          obtain ⟨t, ht, hyt, hzt⟩ := (mem_edges_pair hyz).1 (hZ hZe)
          exact hnS t ht hyt hzt
        · rw [boundarySum_pair, Finset.filter_false_of_mem, Finset.card_empty, Nat.cast_zero]
          intro t ht e
          obtain ⟨htT, htS⟩ := Finset.mem_sdiff.1 ht
          exact hin ⟨t, hT htT, htS, e.1, e.2⟩
      intro e he
      by_cases hne : e = {a, x}
      · subst hne
        have hsum := sum_boundarySum (S := T \ S) (E := edges D) a
          (fun t ht => h.card_eq t (hT (Finset.mem_sdiff.1 ht).1))
          (fun e he => card_of_mem_edges he)
          (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.sdiff_subset.trans hT))
        rwa [Finset.sum_eq_single_of_mem ({a, x} : Finset U)
          (Finset.mem_filter.2 ⟨he, by simp⟩)
          (fun e he' hne => hz e (Finset.mem_filter.1 he').1 hne)] at hsum
      · exact hz e he hne
    exact ⟨T, hTS, fun e he => hTb e (hsub he)⟩

end ShortProofs.TuraevViroExtended.DiscMoves
