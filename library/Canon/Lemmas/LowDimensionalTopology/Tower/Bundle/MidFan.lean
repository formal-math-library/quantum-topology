/-
Fans with marked middles on their sides.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.PolygonChart

/-!
# Fans with middles on their sides

Middles inserted into the list of the sides of a charted fan, one after the other by subdivision,
leave a chart of the same corners in which they are named.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.withMids`, `midTriples`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.IsPolygonChart.withMids_fan`: the chart of the fan with middles.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

variable {V : Type*}

/-- The list with the middle of each side after its first end. -/
def withMids (mid : V → Option V) : List V → List V
  | [] => []
  | [a] => [a]
  | a :: b :: l => a :: ((mid a).toList ++ withMids mid (b :: l))

/-- The middles of the sides with their ends. -/
def midTriples (mid : V → Option V) (l : List V) : Set (V × V × V) :=
  {m | (m.1, m.2.2) ∈ sidesFrom l ∧ mid m.1 = some m.2.1}

/-- The first member stays first. -/
theorem exists_withMids_cons (mid : V → Option V) (a : V) (l : List V) :
    ∃ t, withMids mid (a :: l) = a :: t := by
  rcases l with _ | ⟨b, l⟩ <;> exact ⟨_, rfl⟩

/-- The members are the old ones and middles. -/
theorem mem_withMids {mid : V → Option V} : ∀ {l : List V} {u : V}, u ∈ withMids mid l →
    u ∈ l ∨ ∃ a b, (a, b) ∈ sidesFrom l ∧ mid a = some u
  | [], _, h => by simp [withMids] at h
  | [a], _, h => .inl (by simpa [withMids] using h)
  | a :: b :: l, u, h => by
    simp only [withMids, List.mem_cons, List.mem_append, Option.mem_toList] at h
    rcases h with rfl | h | h
    · exact .inl List.mem_cons_self
    · exact .inr ⟨a, b, List.mem_cons_self, h⟩
    · rcases mem_withMids h with h | ⟨c, d, hcd, hu⟩
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr ⟨c, d, List.mem_cons_of_mem _ hcd, hu⟩

/-- No side twice and none both ways. -/
def HasSimpleSides (l : List V) : Prop :=
  (sidesFrom l).Nodup ∧ ∀ a b, (a, b) ∈ sidesFrom l → (b, a) ∉ sidesFrom l

theorem sidesFrom_append_cons : ∀ (P : List V) (a : V) (S : List V),
    sidesFrom (P ++ a :: S) = sidesFrom (P ++ [a]) ++ sidesFrom (a :: S)
  | [], _, _ => rfl
  | [c], a, S => rfl
  | c :: d :: P, a, S => by
    rw [List.cons_append, List.cons_append, sidesFrom_cons, List.cons_append, List.cons_append,
      sidesFrom_cons, List.cons_append, ← List.cons_append, ← List.cons_append,
      sidesFrom_append_cons (d :: P) a S]
    simp only [List.cons_append]

/-- A side split by a fresh middle leaves simple sides. -/
theorem HasSimpleSides.insert {P S : List V} {a e b : V}
    (h : HasSimpleSides (P ++ a :: b :: S)) (he : e ∉ P ++ a :: b :: S) :
    HasSimpleSides (P ++ a :: e :: b :: S) := by
  obtain ⟨hnd, hrev⟩ := h
  rw [sidesFrom_append_cons, sidesFrom_cons] at hnd hrev
  simp only [List.mem_append, List.mem_cons, not_or] at he
  obtain ⟨heP, hea, heb, heS⟩ := he
  have hold : ∀ p ∈ sidesFrom (P ++ [a]) ++ sidesFrom (b :: S), p.1 ≠ e ∧ p.2 ≠ e := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp <;>
      obtain ⟨h1, h2⟩ := fst_mem_of_mem_sidesFrom hp <;>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1 h2 <;>
      constructor <;> rintro h' <;> simp_all
  have hsub : ∀ p ∈ sidesFrom (P ++ [a]) ++ sidesFrom (b :: S),
      p ∈ sidesFrom (P ++ [a]) ++ (a, b) :: sidesFrom (b :: S) := fun p hp => by
    simp only [List.mem_append, List.mem_cons] at hp ⊢
    tauto
  have hnd' : (sidesFrom (P ++ [a]) ++ sidesFrom (b :: S)).Nodup :=
    hnd.sublist ((List.Sublist.refl _).append (List.sublist_cons_self _ _))
  have hkey : ∀ p, p ∈ sidesFrom (P ++ a :: e :: b :: S) ↔
      p = (a, e) ∨ p = (e, b) ∨ p ∈ sidesFrom (P ++ [a]) ++ sidesFrom (b :: S) := fun p => by
    rw [sidesFrom_append_cons, sidesFrom_cons, sidesFrom_cons]
    simp only [List.mem_append, List.mem_cons]
    tauto
  refine ⟨?_, fun c d hcd hdc => ?_⟩
  · rw [sidesFrom_append_cons, sidesFrom_cons, sidesFrom_cons,
      show ∀ (A B : List (V × V)) x y, A ++ x :: y :: B = A ++ ([x, y] ++ B) from
        fun _ _ _ _ => rfl,
      (List.perm_append_comm_assoc _ _ _).nodup_iff]
    refine List.nodup_append.2 ⟨by simp [Ne.symm hea], hnd', fun x hx y hy hxy => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (hold y hy).2 (congrArg Prod.snd hxy).symm
    · exact (hold y hy).1 (congrArg Prod.fst hxy).symm
  · rw [hkey] at hcd hdc
    rcases hcd with hcd | hcd | hcd <;> rcases hdc with hdc | hdc | hdc
    · simp only [Prod.mk.injEq] at hcd hdc
      exact hea (hcd.2.symm.trans (hdc.1 ▸ rfl))
    · simp only [Prod.mk.injEq] at hcd hdc
      obtain rfl : a = b := hcd.1.symm.trans hdc.2
      exact hrev a a (by simp) (by simp)
    · simp only [Prod.mk.injEq] at hcd
      exact (hold _ hdc).1 hcd.2
    · simp only [Prod.mk.injEq] at hcd hdc
      obtain rfl : a = b := hdc.1.symm.trans hcd.2
      exact hrev a a (by simp) (by simp)
    · simp only [Prod.mk.injEq] at hcd hdc
      exact heb (hdc.1.symm.trans hcd.2)
    · simp only [Prod.mk.injEq] at hcd
      exact (hold _ hdc).2 hcd.1
    · simp only [Prod.mk.injEq] at hdc
      exact (hold _ hcd).1 hdc.2
    · simp only [Prod.mk.injEq] at hdc
      exact (hold _ hcd).2 hdc.1
    · exact hrev c d (hsub _ hcd) (hsub _ hdc)

variable [Fintype V] [DecidableEq V] {l : List V} {v : V} {M : Set (V × V × V)}

omit [Fintype V] in
/-- The fan with a side split is the subdivision of the fan. -/
theorem fanTriangles_insert {P S : List V} {a e b : V}
    (h : HasSimpleSides (P ++ a :: b :: S)) (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b) :
    stellarFaces e {a, b} (fanTriangles v (sidesFrom (P ++ a :: b :: S))) =
      fanTriangles v (sidesFrom (P ++ a :: e :: b :: S)) := by
  obtain ⟨hnd, hrev⟩ := h
  rw [sidesFrom_append_cons, sidesFrom_cons] at hnd hrev ⊢
  rw [sidesFrom_append_cons P a (e :: b :: S), sidesFrom_cons, sidesFrom_cons]
  have hnot : ∀ p ∈ sidesFrom (P ++ [a]) ++ sidesFrom (b :: S),
      ¬(({a, b} : Finset V) ⊆ {v, p.1, p.2}) := fun p hp hsub => by
    have h1 := hsub (Finset.mem_insert_self a {b})
    have h2 := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    simp only [Finset.mem_insert, Finset.mem_singleton, hva.symm, hvb.symm, false_or] at h1 h2
    have hp' : p ∈ sidesFrom (P ++ [a]) ++ (a, b) :: sidesFrom (b :: S) := by
      simp only [List.mem_append, List.mem_cons] at hp ⊢
      tauto
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hab (h1.trans h2.symm)
    · rw [show p = (a, b) from Prod.ext h1.symm h2.symm] at hp
      exact (List.nodup_cons.1 ((List.perm_middle.nodup_iff).1 hnd)).1 hp
    · exact hrev a b (by simp) (show (b, a) ∈ _ by rwa [show (b, a) = p from Prod.ext h2 h1])
    · exact hab (h1.trans h2.symm)
  have hsplit : ∀ u ∈ ({a, b} : Finset V), insert e (({v, a, b} : Finset V).erase u) =
      if u = a then {v, e, b} else {v, a, e} := fun u hu => by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · simp only [if_pos, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨h, rfl | rfl | rfl⟩) <;> simp_all
      · rintro (rfl | rfl | rfl) <;> simp_all [Ne.symm]
    · simp only [if_neg hab.symm, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨h, rfl | rfl | rfl⟩) <;> simp_all
      · rintro (rfl | rfl | rfl) <;> simp_all
  ext σ
  simp only [stellarFaces, fanTriangles, mem_union, mem_ofPred_eq, List.mem_append,
    List.mem_cons]
  constructor
  · rintro (⟨⟨p, hp, rfl⟩, hn⟩ | ⟨τ, ⟨p, hp, rfl⟩, hF, u, hu, rfl⟩)
    · rcases hp with hp | rfl | hp
      · exact ⟨p, .inl hp, rfl⟩
      · exact absurd (fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto) hn
      · exact ⟨p, .inr (.inr (.inr hp)), rfl⟩
    · rcases hp with hp | rfl | hp
      · exact absurd hF (hnot p (List.mem_append_left _ hp))
      · rw [hsplit u hu]
        split_ifs
        · exact ⟨(e, b), .inr (.inr (.inl rfl)), rfl⟩
        · exact ⟨(a, e), .inr (.inl rfl), rfl⟩
      · exact absurd hF (hnot p (List.mem_append_right _ hp))
  · rintro ⟨p, hp | rfl | rfl | hp, rfl⟩
    · exact .inl ⟨⟨p, .inl hp, rfl⟩, hnot p (List.mem_append_left _ hp)⟩
    · exact .inr ⟨_, ⟨(a, b), .inr (.inl rfl), rfl⟩, by simp [Finset.subset_iff], b, by simp,
        by rw [hsplit b (by simp), if_neg hab.symm]⟩
    · exact .inr ⟨_, ⟨(a, b), .inr (.inl rfl), rfl⟩, by simp [Finset.subset_iff], a, by simp,
        by rw [hsplit a (by simp), if_pos rfl]⟩
    · exact .inl ⟨⟨p, .inr (.inr hp), rfl⟩, hnot p (List.mem_append_right _ hp)⟩

/-- **The chart of a fan with middles on its sides.** -/
theorem IsPolygonChart.withMids_fan {mid : V → Option V} : ∀ {S : List V} (P : List V),
    IsPolygonChart (fanTriangles v (sidesFrom (P ++ S))) l M → HasSimpleSides (P ++ S) →
    (∀ a b, (a, b) ∈ sidesFrom S → a ≠ b ∧ v ≠ a ∧ v ≠ b) →
    (∀ a b e, (a, b) ∈ sidesFrom S → mid a = some e → e ≠ v ∧ e ∉ P ∧ e ∉ S ∧ e ∉ l ∧
      ∀ m ∈ M, e ≠ m.1 ∧ e ≠ m.2.1 ∧ e ≠ m.2.2) →
    (sidesFrom S).Pairwise (fun p q => ∀ e, mid p.1 = some e → mid q.1 ≠ some e) →
    IsPolygonChart (fanTriangles v (sidesFrom (P ++ withMids mid S))) l (M ∪ midTriples mid S) ∧
      HasSimpleSides (P ++ withMids mid S)
  | [], P, h, hs, _, _, _ => ⟨h.mono (by simp [midTriples, sidesFrom]), hs⟩
  | [a], P, h, hs, _, _, _ => ⟨h.mono (by simp [midTriples, sidesFrom]), hs⟩
  | a :: b :: S, P, h, hs, hne, hfresh, hpw => by
    rw [sidesFrom_cons, List.pairwise_cons] at hpw
    obtain ⟨hpw₁, hpw₂⟩ := hpw
    have hP : P ++ a :: b :: S = (P ++ [a]) ++ b :: S := by simp
    obtain ⟨ih, ihs⟩ := IsPolygonChart.withMids_fan (P ++ [a]) (hP ▸ h) (hP ▸ hs)
      (fun c d hcd => hne c d (List.mem_cons_of_mem _ hcd))
      (fun c d e hcd he => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hfresh c d e (List.mem_cons_of_mem _ hcd) he
        simp only [List.mem_cons, not_or] at h3
        exact ⟨h1, by simp [h2, h3.1], by simp [h3.2.1, h3.2.2], h4, h5⟩) hpw₂
    obtain ⟨t, ht⟩ := exists_withMids_cons mid b S
    rw [List.append_assoc, List.singleton_append, ht] at ih ihs
    have hM : M ∪ midTriples mid (a :: b :: S) ⊆
        (match mid a with | some e => {(a, e, b)} | none => ∅) ∪
          (M ∪ midTriples mid (b :: S)) := by
      rintro ⟨x, e, y⟩ (hm | ⟨hm, hme⟩)
      · exact .inr (.inl hm)
      · rw [sidesFrom_cons, List.mem_cons] at hm
        rcases hm with hm | hm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hm
          refine .inl ?_
          simp only at hme
          rw [hme]
          rfl
        · exact .inr (.inr ⟨hm, hme⟩)
    cases hmid : mid a with
    | none =>
      rw [show withMids mid (a :: b :: S) = a :: b :: t by simp [withMids, hmid, ht]]
      rw [hmid] at hM
      exact ⟨ih.mono fun m hm => (hM hm).elim (fun h => absurd h (by simp)) id, ihs⟩
    | some e =>
      rw [show withMids mid (a :: b :: S) = a :: e :: b :: t by simp [withMids, hmid, ht]]
      rw [hmid] at hM
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfresh a b e List.mem_cons_self hmid
      obtain ⟨hab, hva, hvb⟩ := hne a b List.mem_cons_self
      simp only [List.mem_cons, not_or] at h3
      have hnot : e ∉ P ++ a :: b :: t := by
        simp only [List.mem_append, List.mem_cons, not_or]
        refine ⟨h2, h3.1, h3.2.1, fun het => ?_⟩
        rcases mem_withMids (show e ∈ withMids mid (b :: S) by simp [ht, het]) with h' | h'
        · rcases List.mem_cons.1 h' with h' | h'
          exacts [h3.2.1 h', h3.2.2 h']
        · obtain ⟨c, d, hcd, hc⟩ := h'
          exact hpw₁ (c, d) hcd e hmid hc
      refine ⟨?_, ihs.insert hnot⟩
      rw [← fanTriangles_insert ihs hva hvb hab]
      refine IsPolygonChart.mono (ih.split hab ?_ h3.1 h3.2.1 h4 ?_) ?_
      · rintro ⟨σ, ⟨p, hp, rfl⟩, he⟩
        obtain ⟨g1, g2⟩ := fst_mem_of_mem_sidesFrom hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with he | he | he
        · exact h1 he
        · exact hnot (he ▸ g1)
        · exact hnot (he ▸ g2)
      · rintro m (hm | ⟨hm, hme⟩)
        · exact h5 m hm
        · obtain ⟨g1, g2⟩ := fst_mem_of_mem_sidesFrom hm
          exact ⟨fun e' => (List.mem_cons.1 g1).elim (fun g => h3.2.1 (e'.trans g))
              fun g => h3.2.2 (e'.symm ▸ g),
            fun e' => hpw₁ _ hm e hmid (e'.symm ▸ hme),
            fun e' => (List.mem_cons.1 g2).elim (fun g => h3.2.1 (e'.trans g))
              fun g => h3.2.2 (e'.symm ▸ g)⟩
      · exact fun m hm => (hM hm).elim (fun h => .inl h) .inr

end LowDimensionalTopology.Tower.Bundle
