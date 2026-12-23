import Canon.Lemmas.WFoam.CongParity
import Canon.Lemmas.WFoam.InclInjective
import Canon.Lemmas.WFoam.WireJoin

/-!
# Leaving out wens commutes with the circuit algebra operations

A potential of a disjoint union is a pair of potentials, and a potential of a diagram with two
tangle ends glued comes from a potential of the diagram with equal parities at the two ends;
leaving out the wens commutes with both operations.

## Main results

* `WFoamB.Diagram.unwen_juxt`, `WFoamB.Diagram.exists_potential_of_contract`,
  `WFoamB.Diagram.exists_potential_contract`, `WFoamB.Diagram.unwen_contract`.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {a b : Diagram Bool} {p : End → Bool}

/-- The name in a disjoint union with a diagram on the left of an end of the right diagram. -/
def shiftEnd {σ : Type} (d : Diagram σ) : End → End :=
  End.map (· + d.ends) (· + d.vertices.length) (· + d.caps)

/-- The potentials of the two parts of a disjoint union, put together. -/
def joinPot {σ : Type} (d : Diagram σ) (p q : End → Bool) : End → Bool
  | End.tangle i => if i < d.ends then p (End.tangle i) else q (End.tangle (i - d.ends))
  | End.leg v l =>
    if v < d.vertices.length then p (End.leg v l) else q (End.leg (v - d.vertices.length) l)
  | End.cap k => if k < d.caps then p (End.cap k) else q (End.cap (k - d.caps))

/-- The two parts of potentials put together. -/
theorem joinPot_left {σ : Type} {d : Diagram σ} (p q : End → Bool) {e : End}
    (he : e ∈ d.skeletonEnds) : joinPot d p q e = p e := by
  induction e using End.cases' with
  | tangle i =>
    rcases mem_skeletonEnds_cases he with ⟨k, hk, e⟩ | ⟨v, -, l, e⟩ | ⟨k, -, e⟩
    · exact if_pos ((Sum.inl.inj e : i = k) ▸ hk)
    · exact absurd e (tangle_ne_leg i v l)
    · exact absurd e (tangle_ne_cap i k)
  | leg v l => exact if_pos (lt_of_leg_mem_skeletonEnds he)
  | cap k => exact if_pos (lt_of_cap_mem_skeletonEnds he)

/-- On the right part it is the second one. -/
theorem joinPot_right {σ : Type} (d : Diagram σ) (p q : End → Bool) (e : End) :
    joinPot d p q (shiftEnd d e) = q e := by
  induction e using End.cases' with
  | tangle i => change (if i + d.ends < d.ends then _ else _) = _; simp
  | leg v l => change (if v + d.vertices.length < d.vertices.length then _ else _) = _; simp
  | cap k => change (if k + d.caps < d.caps then _ else _) = _; simp

/-- The edges of a disjoint union. -/
theorem strands_juxt' {σ : Type} (a b : Diagram σ) : (juxt a b).strands =
    a.strands ++ b.strands.map fun s =>
      (shiftEnd a s.1, s.2.1.map (Mark.map (· + a.chords.length)), shiftEnd a s.2.2) := rfl

/-- The wens of a word with renumbered chords. -/
theorem wenCount_map_shift (f : ℕ → ℕ) (w : List Mark) :
    wenCount (w.map (Mark.map f)) = wenCount w :=
  wenCount_map _ (Mark.map_eq_wen f) w

/-- A potential of a disjoint union gives potentials of its parts. -/
theorem IsPotential.of_juxt {σ : Type} {a b : Diagram σ} (h : IsPotential p (juxt a b)) :
    IsPotential p a ∧ IsPotential (fun e => p (shiftEnd a e)) b := by
  refine ⟨⟨h.leg, fun s hs => h.edge s ?_⟩, ⟨fun v l => h.leg _ l, fun s hs => ?_⟩⟩
  · rw [strands_juxt']
    exact List.mem_append_left _ hs
  · have := h.edge (shiftEnd a s.1, s.2.1.map (Mark.map (· + a.chords.length)), shiftEnd a s.2.2)
      (by rw [strands_juxt']; exact List.mem_append_right _ (List.mem_map_of_mem hs))
    rwa [wenCount_map_shift] at this

/-- Potentials of the parts give one of the disjoint union. -/
theorem IsPotential.juxt {σ : Type} {a b : Diagram σ} {q : End → Bool} (ha : a.Valid)
    (hp : IsPotential p a) (hq : IsPotential q b) : IsPotential (joinPot a p q) (juxt a b) := by
  refine ⟨fun v l => ?_, fun s hs => ?_⟩
  · change (if _ then _ else _) = if _ then _ else _
    split_ifs
    · exact hp.leg v l
    · exact hq.leg _ l
  · rw [strands_juxt'] at hs
    rcases List.mem_append.1 hs with hs | hs
    · rw [joinPot_left p q (ha.1.subset (List.mem_flatMap.2 ⟨s, hs, List.mem_cons_self⟩)),
        joinPot_left p q (ha.1.subset
          (List.mem_flatMap.2 ⟨s, hs, List.mem_cons_of_mem _ List.mem_cons_self⟩))]
      exact hp.edge s hs
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      rw [wenCount_map_shift, joinPot_right, joinPot_right]
      exact hq.edge t ht

/-- Leaving out the wens commutes with the disjoint union. -/
theorem unwen_juxt (ha : a.Valid) (hb : b.Valid) (hla : a.loops = []) (hlb : b.loops = [])
    (p : End → Bool) :
    (juxt a b).unwen p = juxt (a.unwen p) (b.unwen fun e => p (shiftEnd a e)) := by
  have hl : (juxt a b).loops = [] := by
    change a.loops ++ b.loops.map _ = []
    rw [hla, hlb]; rfl
  have hla' : (a.unwen p).chords.length = a.chords.length := by simp [chords_unwen]
  have hend : shiftEnd (a.unwen p) = shiftEnd a := by
    unfold shiftEnd
    rw [show (a.unwen p).ends = a.ends from rfl, show (a.unwen p).caps = a.caps from rfl,
      vertices_unwen, length_twistTypes]
  refine ext_of_loops rfl ?_ rfl ?_ (loops_unwen hl p) ?_ ?_
  · rw [vertices_unwen]
    change twistTypes p (a.vertices ++ b.vertices) = twistTypes p a.vertices ++
      twistTypes (fun e => p (shiftEnd a e)) b.vertices
    refine List.ext_getElem (by simp [length_twistTypes]) fun i h1 h2 => ?_
    rw [length_twistTypes, List.length_append] at h1
    rw [getElem_twistTypes _ _ (by simpa using h1), List.getElem_append, List.getElem_append]
    simp only [length_twistTypes]
    split_ifs with h
    · rw [getElem_twistTypes _ _ h]
    · rw [getElem_twistTypes _ _ (by omega)]
      congr 2
      exact congrArg (fun n => End.leg n 0) (by omega : i = i - a.vertices.length + a.vertices.length)
  · rw [strands_unwen, strands_juxt', strands_juxt', hend, hla', strands_unwen, strands_unwen,
      List.map_append, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun s _ => Prod.ext rfl (Prod.ext ?_ rfl)
    simp only [Function.comp_apply, flatMap_dropWen, List.filter_map]
    congr 1
    refine List.filter_congr fun x _ => decide_eq_decide.2 ?_
    exact not_congr (Mark.map_eq_wen _ x)
  · change (a.unwen p).loops ++ ((b.unwen _).loops.map _) = []
    rw [loops_unwen hla, loops_unwen hlb]; rfl
  · refine chords_ext (by simp [chords_unwen, Diagram.juxt]) fun c hc => ?_
    have hv := ha.juxt hb
    have hlen : (juxt a b).chords.length = a.chords.length + b.chords.length := by
      simp [Diagram.juxt]
    have hc' : c < a.chords.length + b.chords.length := by
      simpa [chords_unwen, hlen] using hc
    have hsgn : ∀ x y : Diagram Bool, x.chords.length = a.chords.length →
        sgn (juxt x y) c = if c < a.chords.length then sgn x c
          else sgn y (c - a.chords.length) := fun x y hx => by
      change (x.chords ++ y.chords).getD c true = _
      simp only [sgn, List.getD_eq_getElem?_getD]
      split_ifs with h
      · rw [List.getElem?_append_left (by omega)]
      · rw [List.getElem?_append_right (by omega), hx]
    rw [sgn_unwen p _ (by omega), hsgn a b rfl, hsgn _ _ hla']
    split_ifs with h
    · rw [sgn_unwen p a h]
      have hm := (ha.mem_marks h).1
      rw [marks_eq_append, hla] at hm
      simp only [List.flatten_nil, List.append_nil, strandMarks, List.mem_flatten,
        List.mem_map] at hm
      obtain ⟨_, ⟨s, hs, rfl⟩, hm⟩ := hm
      rw [ha.markFlag_eq p hs (over_ne_wen c) hm, hv.markFlag_eq p
        (by rw [strands_juxt']; exact List.mem_append_left _ hs) (over_ne_wen c) hm]
    · have h' : c - a.chords.length < b.chords.length := by omega
      rw [sgn_unwen _ b h']
      have hm := (hb.mem_marks h').1
      rw [marks_eq_append, hlb] at hm
      simp only [List.flatten_nil, List.append_nil, strandMarks, List.mem_flatten,
        List.mem_map] at hm
      obtain ⟨_, ⟨s, hs, rfl⟩, hm⟩ := hm
      have hmap : Mark.over c =
          Mark.map (· + a.chords.length) (Mark.over (c - a.chords.length)) :=
        congrArg Mark.over (by omega : c = c - a.chords.length + a.chords.length)
      rw [hb.markFlag_eq _ hs (over_ne_wen _) hm, hv.markFlag_eq p
        (s := (shiftEnd a s.1, s.2.1.map (Mark.map (· + a.chords.length)), shiftEnd a s.2.2))
        (by rw [strands_juxt']; exact List.mem_append_right _ (List.mem_map_of_mem hs))
        (over_ne_wen c) (by rw [hmap]; exact List.mem_map_of_mem hm), hmap]
      congr 2
      unfold wenParityTo
      have hi : Function.Injective (Mark.map (· + a.chords.length)) :=
        Mark.map_injective (add_left_injective _)
      rw [List.takeWhile_map, wenCount_map_shift]
      simp [hi.eq_iff, Function.comp_def]

/-- The parity of the wens of two words put together. -/
theorem decide_wenCount_append (u v : List Mark) : decide (wenCount (u ++ v) % 2 = 1) =
    (decide (wenCount u % 2 = 1) != decide (wenCount v % 2 = 1)) := by
  simp only [wenCount, List.count_append, Nat.add_mod (List.count Mark.wen u)]
  rcases Nat.mod_two_eq_zero_or_one (List.count Mark.wen u) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (List.count Mark.wen v) with h' | h' <;> simp [h, h']

/-- The wens before a mark of the second of two words put together. -/
theorem wenParityTo_append_right {z : Mark} {u : List Mark} (hz : z ∉ u) (v : List Mark) :
    wenParityTo (u ++ v) z = (decide (wenCount u % 2 = 1) != wenParityTo v z) := by
  unfold wenParityTo
  rw [List.takeWhile_append_of_pos (p := fun y => decide (y ≠ z))
    (fun x hx => decide_eq_true fun e => hz (e ▸ hx))]
  exact decide_wenCount_append u _

/-- The data of a gluing of two tangle ends that makes no closed component. -/
structure Glued {σ : Type} (d : Diagram σ) (i j : ℕ) (x y : Strand) : Prop where
  /-- The diagram is valid. -/
  valid : d.Valid
  /-- The first edge is one of the diagram. -/
  memx : x ∈ d.strands
  /-- The second edge is one of the diagram. -/
  memy : y ∈ d.strands
  /-- They are different. -/
  ne : x ≠ y
  /-- They meet at the two ends, in one order or the other. -/
  ends : ∃ a b, ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) ∧ x.2.2 = End.tangle a ∧ y.1 = End.tangle b
  /-- The result has the joined edge in place of the two. -/
  eq : contract i j d = mk (d.ends - 2) d.vertices d.caps
    ((glueEnd i j x.1, x.2.1 ++ y.2.1, glueEnd i j y.2.2) ::
      ((d.strands.erase x).erase y).map fun s => (glueEnd i j s.1, s.2.1, glueEnd i j s.2.2))
    d.loops d.chords

/-- A gluing that is made and leaves no closed component. -/
theorem exists_glued {σ : Type} {d : Diagram σ} (hd : d.Valid) {i j : ℕ}
    (h : i < d.ends ∧ j < d.ends ∧ i ≠ j ∧ d.isOut (End.tangle i) ≠ d.isOut (End.tangle j))
    (hl : (contract i j d).loops = []) : ∃ x y, Glued d i j x y ∧ d.loops = [] := by
  obtain ⟨a, b, x, y, hab, hx, hy, ha, hb⟩ :=
    HasSkeleton.exists_strands_of_isOut_ne hd.1 h.1 h.2.1 h.2.2.2
  have e := contract_eq_ite hd.1 h.1 h.2.1 h.2.2.1 h.2.2.2 hab hx hy ha hb
  by_cases hxy : x = y
  · rw [e, if_pos hxy] at hl
    exact absurd hl (List.cons_ne_nil _ _)
  rw [if_neg hxy] at e
  rw [e] at hl
  exact ⟨x, y, ⟨hd, List.mem_of_find?_eq_some hx, List.mem_of_find?_eq_some hy, hxy,
    ⟨a, b, hab, by simpa using List.find?_some hx, by simpa using List.find?_some hy⟩, e⟩, hl⟩

/-- Away from the two glued ends the renaming keeps different ends different, and every end is
one of its values. -/
theorem glueEnd_spec {i j : ℕ} (hij : i ≠ j) :
    (∀ e e' : End, e ≠ End.tangle i → e ≠ End.tangle j → e' ≠ End.tangle i →
      e' ≠ End.tangle j → glueEnd i j e = glueEnd i j e' → e = e') ∧
    (∀ m, ∃ k, k ≠ i ∧ k ≠ j ∧ glueEnd i j (End.tangle k) = End.tangle m) ∧
    (∀ v l, glueEnd i j (End.leg v l) = End.leg v l) ∧
    ∀ k, glueEnd i j (End.cap k) = End.cap k := by
  have hs : ∀ k, k ≠ i → k ≠ j → glueEnd i j (End.tangle k) =
      End.tangle (k - ((if i < k then 1 else 0) + if j < k then 1 else 0)) := fun k h1 h2 => by
    change End.tangle (shiftDown [i, j] (if k = j then i else k)) = _
    rw [if_neg h2, shiftDown_pair]
  refine ⟨fun e e' h1 h2 h3 h4 h => ?_, fun m => ?_, fun _ _ => rfl, fun _ => rfl⟩
  · induction e using End.cases' with
    | tangle k =>
      have h1' : k ≠ i := fun e => h1 (congrArg End.tangle e)
      have h2' : k ≠ j := fun e => h2 (congrArg End.tangle e)
      rw [hs k h1' h2'] at h
      induction e' using End.cases' with
      | tangle k' =>
        have h3' : k' ≠ i := fun e => h3 (congrArg End.tangle e)
        have h4' : k' ≠ j := fun e => h4 (congrArg End.tangle e)
        rw [hs k' h3' h4'] at h
        have h := Sum.inl.inj h
        refine congrArg End.tangle ?_
        split_ifs at h <;> omega
      | leg v l => exact absurd h (tangle_ne_leg _ _ _)
      | cap c => exact absurd h (tangle_ne_cap _ _)
    | leg v l =>
      induction e' using End.cases' with
      | tangle k => exact absurd h.symm (tangle_ne_leg _ _ _)
      | leg v' l' => exact h
      | cap c => exact h
    | cap c =>
      induction e' using End.cases' with
      | tangle k => exact absurd h.symm (tangle_ne_cap _ _)
      | leg v' l' => exact h
      | cap c' => exact h
  · have hk : ∃ k, k ≠ i ∧ k ≠ j ∧ k - ((if i < k then 1 else 0) + if j < k then 1 else 0) = m := by
      by_cases h0 : m < i ∧ m < j
      · exact ⟨m, by omega, by omega, by split_ifs <;> omega⟩
      by_cases h1 : m + 1 ≠ i ∧ m + 1 ≠ j ∧ ((i < m + 1 ∧ m + 1 < j) ∨ (j < m + 1 ∧ m + 1 < i))
      · exact ⟨m + 1, by omega, by omega, by split_ifs <;> omega⟩
      · exact ⟨m + 2, by omega, by omega, by split_ifs <;> omega⟩
    obtain ⟨k, h1, h2, h3⟩ := hk
    exact ⟨k, h1, h2, by rw [hs k h1 h2, h3]⟩

/-- The ends of the edges of a gluing other than at the glued ends avoid those ends. -/
theorem Glued.avoid {σ : Type} {d : Diagram σ} {i j : ℕ} {x y : Strand} (h : Glued d i j x y) :
    (x.1 ≠ End.tangle i ∧ x.1 ≠ End.tangle j) ∧ (y.2.2 ≠ End.tangle i ∧ y.2.2 ≠ End.tangle j) ∧
    ∀ s ∈ (d.strands.erase x).erase y, s ∈ d.strands ∧
      (s.1 ≠ End.tangle i ∧ s.1 ≠ End.tangle j) ∧
      (s.2.2 ≠ End.tangle i ∧ s.2.2 ≠ End.tangle j) := by
  obtain ⟨a, b, hab, hxa, hyb⟩ := h.ends
  have hnd := HasSkeleton.nodup_strandEnds h.valid.1
  have hst : d.strands.Nodup := List.Nodup.of_map _ (HasSkeleton.nodup_starts h.valid.1)
  have avoid : ∀ t ∈ d.strands, ∀ e, (e = t.1 ∨ e = t.2.2) →
      (e = End.tangle i ∨ e = End.tangle j) → (t = x ∧ e = x.2.2) ∨ (t = y ∧ e = y.1) := by
    intro t ht e hte he
    have he' : e = End.tangle a ∨ e = End.tangle b := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he
      · exact he.symm
    rcases he' with rfl | rfl
    · exact Or.inl ⟨eq_of_common_end hnd ht h.memx (hte.imp Eq.symm Eq.symm) (Or.inr hxa), hxa.symm⟩
    · exact Or.inr ⟨eq_of_common_end hnd ht h.memy (hte.imp Eq.symm Eq.symm) (Or.inl hyb), hyb.symm⟩
  have hxne := ends_ne_of_nodup hnd h.memx
  have hyne := ends_ne_of_nodup hnd h.memy
  have hx : ¬(x.1 = End.tangle i ∨ x.1 = End.tangle j) := fun e => by
    rcases avoid x h.memx _ (Or.inl rfl) e with ⟨-, e'⟩ | ⟨e', -⟩
    · exact hxne e'
    · exact h.ne e'
  have hy : ¬(y.2.2 = End.tangle i ∨ y.2.2 = End.tangle j) := fun e => by
    rcases avoid y h.memy _ (Or.inr rfl) e with ⟨e', -⟩ | ⟨-, e'⟩
    · exact h.ne e'.symm
    · exact hyne e'.symm
  refine ⟨not_or.1 hx, not_or.1 hy, fun s hs => ?_⟩
  rw [List.Nodup.mem_erase_iff (hst.erase x), hst.mem_erase_iff] at hs
  refine ⟨hs.2.2, not_or.1 fun e => ?_, not_or.1 fun e => ?_⟩
  · rcases avoid s hs.2.2 _ (Or.inl rfl) e with ⟨e', -⟩ | ⟨e', -⟩
    · exact hs.2.1 e'
    · exact hs.1 e'
  · rcases avoid s hs.2.2 _ (Or.inr rfl) e with ⟨e', -⟩ | ⟨e', -⟩
    · exact hs.2.1 e'
    · exact hs.1 e'

/-- A potential of a diagram with two ends glued comes from one with equal parities there. -/
theorem exists_potential_of_contract {σ : Type} {d : Diagram σ} {i j : ℕ} {x y : Strand}
    (h : Glued d i j x y) (hij : i ≠ j) {p' : End → Bool}
    (hp : IsPotential p' (contract i j d)) :
    ∃ p, IsPotential p d ∧ p (End.tangle i) = p (End.tangle j) ∧
      ∀ e, e ≠ End.tangle i → e ≠ End.tangle j → p' (glueEnd i j e) = p e := by
  obtain ⟨a, b, hab, hxa, hyb⟩ := h.ends
  obtain ⟨hx, hy, hrest⟩ := h.avoid
  set c := (p' (glueEnd i j x.1) != decide (wenCount x.2.1 % 2 = 1)) with hc
  refine ⟨fun e => if e = End.tangle i ∨ e = End.tangle j then c else p' (glueEnd i j e),
    ⟨fun v l => ?_, fun s hs => ?_⟩, by simp, fun e h1 h2 => by simp [h1, h2]⟩
  · have : ∀ l, ¬(End.leg v l = End.tangle i ∨ End.leg v l = End.tangle j) :=
      fun l => not_or.2 ⟨(tangle_ne_leg i v l).symm, (tangle_ne_leg j v l).symm⟩
    simp only [this, if_false, (glueEnd_spec hij).2.2.1]
    exact hp.leg v l
  · have hmem : ∀ {t : Strand}, t = (glueEnd i j x.1, x.2.1 ++ y.2.1, glueEnd i j y.2.2) ∨
        t ∈ ((d.strands.erase x).erase y).map (fun s =>
          (glueEnd i j s.1, s.2.1, glueEnd i j s.2.2)) → t ∈ (contract i j d).strands := by
      intro t ht
      rw [h.eq]
      exact List.mem_cons.2 ht
    have hab' : (x.2.2 = End.tangle i ∨ x.2.2 = End.tangle j) ∧
        (y.1 = End.tangle i ∨ y.1 = End.tangle j) := by
      rw [hxa, hyb]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    by_cases hsx : s = x
    · subst hsx
      simp only [hx, hab'.1, or_self, if_false, if_true, hc]
      cases p' (glueEnd i j s.1) <;> cases decide (wenCount s.2.1 % 2 = 1) <;> rfl
    by_cases hsy : s = y
    · subst hsy
      have e := hp.edge _ (hmem (Or.inl rfl))
      simp only [hy, hab'.2, or_self, if_false, if_true, hc]
      simp only [decide_wenCount_append] at e
      revert e
      cases p' (glueEnd i j x.1) <;> cases p' (glueEnd i j s.2.2) <;>
        cases decide (wenCount x.2.1 % 2 = 1) <;> cases decide (wenCount s.2.1 % 2 = 1) <;> simp
    · have hs' : s ∈ (d.strands.erase x).erase y :=
        (List.mem_erase_of_ne hsy).2 ((List.mem_erase_of_ne hsx).2 hs)
      obtain ⟨-, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hrest s hs'
      have e := hp.edge _ (hmem (Or.inr (List.mem_map.2 ⟨s, hs', rfl⟩)))
      simpa [a1, a2, b1, b2] using e

/-- A potential with equal parities at two glued ends gives one of the glued diagram. -/
theorem exists_potential_contract {σ : Type} {d : Diagram σ} {i j : ℕ} {x y : Strand}
    (h : Glued d i j x y) (hij : i ≠ j) {q : End → Bool} (hq : IsPotential q d)
    (he : q (End.tangle i) = q (End.tangle j)) :
    ∃ q', IsPotential q' (contract i j d) ∧
      ∀ e, e ≠ End.tangle i → e ≠ End.tangle j → q' (glueEnd i j e) = q e := by
  classical
  obtain ⟨a, b, hab, hxa, hyb⟩ := h.ends
  obtain ⟨hx, hy, hrest⟩ := h.avoid
  obtain ⟨hinj, -, hleg, -⟩ := glueEnd_spec hij
  refine ⟨fun ε => if h : ∃ e, e ≠ End.tangle i ∧ e ≠ End.tangle j ∧ glueEnd i j e = ε
    then q h.choose else false, ⟨fun v l => ?_, fun s hs => ?_⟩, fun e h1 h2 => ?_⟩
  rotate_right
  · beta_reduce
    rw [dif_pos ⟨e, h1, h2, rfl⟩]
    generalize_proofs hex
    obtain ⟨g1, g2, g3⟩ := hex.choose_spec
    rw [hinj _ _ g1 g2 h1 h2 g3]
  all_goals
    have key : ∀ e, e ≠ End.tangle i → e ≠ End.tangle j →
        (if h : ∃ e', e' ≠ End.tangle i ∧ e' ≠ End.tangle j ∧ glueEnd i j e' = glueEnd i j e
          then q h.choose else false) = q e := fun e h1 h2 => by
      rw [dif_pos ⟨e, h1, h2, rfl⟩]
      generalize_proofs hex
      obtain ⟨g1, g2, g3⟩ := hex.choose_spec
      rw [hinj _ _ g1 g2 h1 h2 g3]
  · have k₁ := key _ (tangle_ne_leg i v l).symm (tangle_ne_leg j v l).symm
    have k₀ := key _ (tangle_ne_leg i v 0).symm (tangle_ne_leg j v 0).symm
    rw [hleg] at k₁ k₀
    exact k₁.trans ((hq.leg v l).trans k₀.symm)
  · rw [h.eq] at hs
    simp only [strands_mk, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨t, ht, rfl⟩
    · simp only [key _ hx.1 hx.2, key _ hy.1 hy.2]
      have e1 := hq.edge x h.memx
      have e2 := hq.edge y h.memy
      rw [hxa] at e1
      rw [hyb] at e2
      have hv : q (End.tangle a) = q (End.tangle b) := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he
        · exact he.symm
      rw [decide_wenCount_append, e1, e2, hv]
      cases q x.1 <;> cases q (End.tangle b) <;> cases q y.2.2 <;> rfl
    · obtain ⟨htm, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hrest t ht
      simp only [key _ a1 a2, key _ b1 b2]
      exact hq.edge t htm

/-- Leaving out the wens commutes with gluing. -/
theorem unwen_contract {i j : ℕ} {x y : Strand} (h : Glued a i j x y) (hl : a.loops = [])
    (hi : i < a.ends ∧ j < a.ends ∧ i ≠ j ∧ a.isOut (End.tangle i) ≠ a.isOut (End.tangle j))
    {p p' : End → Bool} (hp : IsPotential p a) (hpq : p (End.tangle i) = p (End.tangle j))
    (hpp : ∀ e, e ≠ End.tangle i → e ≠ End.tangle j → p' (glueEnd i j e) = p e) :
    (contract i j a).unwen p' = contract i j (a.unwen p) := by
  have hv := h.valid
  have hsame : ∀ ε, (a.unwen p).isOut ε = a.isOut ε := fun ε => by
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
    simp [stops, strands_unwen, List.map_map, Function.comp_def]
  obtain ⟨a₀, b₀, hab, hxa, hyb⟩ := h.ends
  obtain ⟨hx, hy, hrest⟩ := h.avoid
  obtain ⟨-, -, hgl, -⟩ := glueEnd_spec hi.2.2.1
  set F : Strand → Strand := fun s => (s.1, s.2.1.flatMap Mark.dropWen, s.2.2) with hF
  have hnd := HasSkeleton.nodup_strandEnds hv.1
  have hA := hv.unwen p
  have hmem : ∀ t ∈ a.strands, F t ∈ (a.unwen p).strands := fun t ht => List.mem_map_of_mem ht
  have hndA := HasSkeleton.nodup_strandEnds hA.1
  have hx' : (a.unwen p).strandInto (End.tangle a₀) = some (F x) := by
    rw [← hxa]
    exact strandInto_eq_of_mem hA.1 (hmem x h.memx)
  have hy' : (a.unwen p).strandFrom (End.tangle b₀) = some (F y) := by
    rw [← hyb]
    exact strandFrom_eq_of_mem hA.1 (hmem y h.memy)
  have hFinj : ∀ s ∈ a.strands, ∀ t ∈ a.strands, F s = F t → s = t := fun s hs t ht e =>
    eq_of_common_end hnd hs ht (Or.inl rfl) (Or.inl (congrArg (fun u : Strand => u.1) e).symm)
  have hna : End.tangle a₀ ∉ (a.unwen p).starts := fun e => by
    obtain ⟨u, hu, e⟩ := List.mem_map.1 e
    have := eq_of_common_end hndA (hmem x h.memx) hu (Or.inr hxa) (Or.inl e)
    subst this
    exact ends_ne_of_nodup hndA hu (e.trans hxa.symm)
  have hnb : End.tangle b₀ ∉ (a.unwen p).stops := fun e => by
    obtain ⟨u, hu, e⟩ := List.mem_map.1 e
    have := eq_of_common_end hndA (hmem y h.memy) hu (Or.inl hyb) (Or.inr e)
    subst this
    exact ends_ne_of_nodup hndA hu (hyb.trans e.symm)
  have eB := contract_eq_ite hA.1 hi.1 hi.2.1 hi.2.2.1 (by rw [hsame, hsame]; exact hi.2.2.2)
    hab hx' hy' hna hnb
  rw [if_neg fun e => h.ne (hFinj _ h.memx _ h.memy e)] at eB
  have hvC : (contract i j a).Valid := hv.contract i j
  have hlC : (contract i j a).loops = [] := by rw [h.eq]; exact hl
  rw [eB]
  refine ext_of_loops ?_ ?_ ?_ ?_ (loops_unwen hlC p') (loops_unwen hl p) ?_
  · change (contract i j a).ends = _
    rw [h.eq]; rfl
  · rw [vertices_unwen]
    change _ = twistTypes p a.vertices
    have : (contract i j a).vertices = a.vertices := by rw [h.eq]; rfl
    rw [this]
    refine List.map_congr_left fun u _ => ?_
    have hpu := hpp _ (tangle_ne_leg i u.2 0).symm (tangle_ne_leg j u.2 0).symm
    rw [hgl] at hpu
    rw [hpu]
  · change (contract i j a).caps = _
    rw [h.eq]; rfl
  · rw [strands_unwen, h.eq]
    change List.map F (_ :: _) = _ :: List.map _ (((a.strands.map F).erase (F x)).erase (F y))
    rw [← map_erase_of_forall (fun s hs e => hFinj s hs x h.memx e), ← map_erase_of_forall
      (fun s hs e => hFinj s (List.mem_of_mem_erase hs) y h.memy e)]
    simp only [List.map_cons, List.map_map, hF, List.flatMap_append]
    rfl
  · refine chords_ext ?_ fun c hc => ?_
    · simp only [chords_unwen, List.length_map, List.length_zipIdx, chords_mk]
      rw [h.eq]; rfl
    have hcl : (contract i j a).chords = a.chords := by rw [h.eq]; rfl
    have hc' : c < a.chords.length := by simpa [chords_unwen, hcl] using hc
    rw [sgn_unwen p' _ (by rwa [hcl])]
    change (sgn (contract i j a) c != _) = sgn (a.unwen p) c
    rw [sgn_unwen p a hc']
    congr 1
    · simp only [sgn, hcl]
    have hm := (hv.mem_marks hc').1
    rw [marks_eq_append, hl] at hm
    simp only [List.flatten_nil, List.append_nil, strandMarks, List.mem_flatten,
      List.mem_map] at hm
    obtain ⟨_, ⟨s, hs, rfl⟩, hm⟩ := hm
    have hz := over_ne_wen c
    rw [hv.markFlag_eq p hs hz hm]
    have hfst : (glueEnd i j x.1, x.2.1 ++ y.2.1, glueEnd i j y.2.2) ∈ (contract i j a).strands := by
      rw [h.eq]; exact List.mem_cons_self
    by_cases hsx : s = x
    · subst hsx
      rw [hvC.markFlag_eq p' hfst hz (List.mem_append_left _ hm), hpp _ hx.1 hx.2,
        wenParityTo_append hm]
    by_cases hsy : s = y
    · subst hsy
      have hnx : Mark.over c ∉ x.2.1 := fun e => hsx (hv.eq_strand_of_mem hs h.memx hz hm e)
      rw [hvC.markFlag_eq p' hfst hz (List.mem_append_right _ hm), hpp _ hx.1 hx.2,
        wenParityTo_append_right hnx]
      have e1 := hp.edge x h.memx
      have e2 := hp.edge s hs
      have hvv : p (End.tangle a₀) = p x.2.2 := by rw [hxa]
      rw [e1]
      have hab2 : p x.2.2 = p s.1 := by
        rw [hxa, hyb]
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpq
        · exact hpq.symm
      rw [hab2]
      cases p x.1 <;> cases p s.1 <;> cases wenParityTo s.2.1 (Mark.over c) <;> rfl
    · have hs' : s ∈ (a.strands.erase x).erase y :=
        (List.mem_erase_of_ne hsy).2 ((List.mem_erase_of_ne hsx).2 hs)
      have hmem : (glueEnd i j s.1, s.2.1, glueEnd i j s.2.2) ∈ (contract i j a).strands := by
        rw [h.eq]; exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨s, hs', rfl⟩)
      rw [hvC.markFlag_eq p' hmem hz hm, hpp _ (hrest s hs').2.1.1 (hrest s hs').2.1.2]

end Diagram

end WFoamB
