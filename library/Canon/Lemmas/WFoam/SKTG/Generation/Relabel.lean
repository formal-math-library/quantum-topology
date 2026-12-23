import Canon.Lemmas.WFoam.SKTG.Generation.Replace

/-!
# All decorations and numberings of a net

Every vertex can be replaced by a vertex of either family with its legs in any order. A net in
which no vertex has its legs `1` and `2` joined therefore passes the property on to the same net
with its vertices numbered and decorated in any way.

## Main definitions

* `WFoamB.SKTG.Net.relabel`: a net with its vertices renumbered and redecorated.

## Main results

* `WFoamB.SKTG.Seeded.bubble_all`, `WFoamB.SKTG.Seeded.admits_relabel`.
-/

namespace WFoamB

namespace SKTG

open Diagram Net

variable {P : Skeleton → Prop}

/-- The cyclic order of the legs in the derived bubbles. -/
def legTurn : Equiv.Perm Leg :=
  (finRotate 3).symm

/-- Two decorated bubbles compose. -/
theorem Bubble.trans (hP : Closed P) {t g f : Bool} {π π' : Equiv.Perm Leg}
    (h : Bubble P t π g) (h' : Bubble P g π' f) : Bubble P t (π' * π) f := by
  obtain ⟨first, i, j, hij, hS⟩ := h
  refine ⟨true, i, j, hij, ?_⟩
  have hmv := h'.admits_moveLast hP hS (v := if first then 1 else 0)
    (by cases first <;> simp) (by cases first <;> rfl)
    (fun h => by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, edge] at h
      cases first <;> rcases h with h | h | h | h <;>
        rcases Sym2.eq_iff.1 h with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
        first
        | exact Sum.inr_ne_inl e
        | exact Sum.inr_ne_inl e'
        | (have := (leg_inj.1 e).1; simp at this; done)
        | (have := (leg_inj.1 e').1; simp at this))
  refine cast (congrArg (Admits P) ?_) hmv
  cases first <;> simp [moveLast] <;> exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- The derivation of a bubble that turns a vertex of the family `true`. -/
def turnTrue : Derivation :=
  .unzip (.unzip (.insert (.unzip (.stick true (.unzip (.insert (.unzip (.unzip (.stick false
    .associator (.unzip (.unzip (.insert (.insert .balloon .bubble (End.leg 0 1)) .associator
    (End.tangle 0)) 6 0) 4 0) (End.leg 3 0)) 3 7) 2 4) .twist (End.tangle 0)) 5 0) .noose
    (End.tangle 0)) 5 3) .bubble (End.leg 3 1)) 3 0) 3 1

/-- The derivation of a bubble that turns a vertex of the family `false`. -/
def turnFalse : Derivation :=
  .unzip (.unzip (.insert (.unzip (.stick false (.unzip (.unzip (.insert (.unzip (.stick true
    .twist (.unzip (.unzip (.insert (.insert .noose .bubble (End.leg 0 2)) .associator (End.leg
    0 0)) 0 3) 1 2) (End.tangle 0)) 5 0) .associator (End.leg 0 0)) 0 4) 2 3) .balloon (End.leg
    3 0)) 3 5) .bubble (End.leg 3 2)) 2 3) 1 2

/-- The derivation of a bubble with two vertices of the family `false`. -/
def bothFalse : Derivation :=
  .unzip (.insert (.unzip (.unzip (.insert (.unzip (.stick false (.unzip (.insert .associator
    turnFalse (End.leg 1 0)) 5 1) .balloon (End.leg 2 0)) 2 5) .twist (End.leg 3 1)) 1 3) 3 1)
    .twist (End.tangle 0)) 3 0

/-- The derivation of a bubble with two vertices of the family `true`. -/
def bothTrue : Derivation :=
  .unzip (.insert (.unzip (.unzip (.insert (.unzip (.stick true (.unzip (.insert (.unzip
    (.insert .associator turnTrue (End.leg 3 2)) 2 5) .twist (End.tangle 0)) 5 0) .noose
    (End.tangle 0)) 5 3) .twist (End.leg 3 2)) 3 0) 1 2) .twist (End.leg 0 0)) 0 2

/-- A derived bubble. -/
theorem Bubble.of_derivation (hP : Seeded P) {t f : Bool} {π : Equiv.Perm Leg} (first : Bool)
    (i j : Fin 2) (hij : i ≠ j) (d : Derivation)
    (hg : d.Gives ⟨2, if first then [!t, f] else [f, !t],
      [(End.tangle i, End.leg (if first then 0 else 1) 0),
        (End.tangle j, End.leg (if first then 1 else 0) (π 0)),
        (End.leg (if first then 0 else 1) 2, End.leg (if first then 1 else 0) (π 1)),
        (End.leg (if first then 0 else 1) 1, End.leg (if first then 1 else 0) (π 2))], 0⟩)
    (hw : Net.WF ⟨2, if first then [!t, f] else [f, !t],
      [(End.tangle i, End.leg (if first then 0 else 1) 0),
        (End.tangle j, End.leg (if first then 1 else 0) (π 0)),
        (End.leg (if first then 0 else 1) 2, End.leg (if first then 1 else 0) (π 1)),
        (End.leg (if first then 0 else 1) 1, End.leg (if first then 1 else 0) (π 2))], 0⟩) :
    Bubble P t π f :=
  ⟨first, i, j, hij, hw, Derivation.holds hP hg⟩

theorem perm_leg_eq (π : Equiv.Perm Leg) :
    π = 1 ∨ π = legTurn ∨ π = legTurn * legTurn ∨ π = Equiv.swap 1 2 ∨
      π = legTurn * Equiv.swap 1 2 ∨
      π = legTurn * legTurn * Equiv.swap 1 2 := by
  revert π
  decide

/-- Every decorated bubble has the property. -/
theorem Seeded.bubble_all (hP : Seeded P) (t : Bool) (π : Equiv.Perm Leg) (f : Bool) :
    Bubble P t π f := by
  have hd : ∀ t, Bubble P t (1 : Equiv.Perm Leg) t ∧ Bubble P t (Equiv.swap 1 2) t := by
    rintro ⟨_ | _⟩
    · exact ⟨Bubble.of_derivation hP false 1 0 (by decide) .bubble (by decide) (by decide),
        Bubble.of_derivation hP false 1 0 (by decide) .twist (by decide) (by decide)⟩
    · exact ⟨Bubble.of_derivation hP true 0 1 (by decide) .bubble (by decide) (by decide),
        Bubble.of_derivation hP true 0 1 (by decide) .twist (by decide) (by decide)⟩
  have hTT : Bubble P true legTurn true :=
    Bubble.of_derivation hP false 1 0 (by decide) turnTrue (by decide +kernel) (by decide)
  have hTF : Bubble P true legTurn false :=
    Bubble.of_derivation hP false 0 1 (by decide) bothFalse (by decide +kernel) (by decide)
  have hFF : Bubble P false legTurn false :=
    Bubble.of_derivation hP false 0 1 (by decide) turnFalse (by decide +kernel) (by decide)
  have hFT : Bubble P false legTurn true :=
    Bubble.of_derivation hP false 1 0 (by decide) bothTrue (by decide +kernel) (by decide)
  have same : ∀ t π, Bubble P t π t := fun t π => by
    have hs : Bubble P t legTurn t := by cases t <;> assumption
    rcases perm_leg_eq π with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(hd t).1, hs, hs.trans hP.closed hs, (hd t).2, (hd t).2.trans hP.closed hs,
      (hd t).2.trans hP.closed (hs.trans hP.closed hs)]
  rcases t with _ | _ <;> rcases f with _ | _
  · exact same _ _
  · simpa [← mul_assoc] using (same false (legTurn⁻¹ * π)).trans hP.closed hFT
  · simpa [← mul_assoc] using (same true (legTurn⁻¹ * π)).trans hP.closed hTF
  · exact same _ _

namespace Net

/-- The end of the vertex with the original number `u` in the numbering `o` with the orders of
legs `c`. -/
def place (o : List ℕ) (c : ℕ → Equiv.Perm Leg × Bool) : End → End
  | End.leg u l => End.leg (o.idxOf u) ((c u).1 l)
  | e => e

/-- A net with the vertices numbered in the order `o` and decorated by `c`: the order of the legs
and the family. -/
def relabel (o : List ℕ) (c : ℕ → Equiv.Perm Leg × Bool) (U : Net) : Net :=
  ⟨U.ends, o.map fun u => (c u).2, U.pairs.map (Prod.map (place o c) (place o c)), U.loops⟩

theorem idxOf_erase_append {o : List ℕ} (hn : o.Nodup) {u x : ℕ} (hu : u ∈ o) (hx : x ∈ o)
    (hxu : x ≠ u) : (o.erase u ++ [u]).idxOf x = shiftDown [o.idxOf u] (o.idxOf x) := by
  have hv := List.idxOf_lt_length_iff.2 hu
  have hi := List.idxOf_lt_length_iff.2 hx
  have hne : o.idxOf x ≠ o.idxOf u := fun e => hxu ((List.idxOf_inj hx).1 e)
  rw [List.idxOf_append_of_mem ((List.mem_erase_of_ne hxu).2 hx), shiftDown_single]
  have he : o.erase u = o.eraseIdx (o.idxOf u) := List.erase_eq_eraseIdx_of_idxOf rfl
  have hlt : (o.idxOf x - if o.idxOf u < o.idxOf x then 1 else 0) < (o.erase u).length := by
    rw [List.length_erase_of_mem hu]
    split_ifs <;> omega
  refine (congrArg (List.idxOf · (o.erase u)) ?_).trans ((hn.erase u).idxOf_getElem _ hlt)
  simp only [he, List.getElem_eraseIdx]
  split_ifs <;>
    first
    | omega
    | exact (List.getElem_idxOf hi).symm
    | (simp only [show o.idxOf x - 1 + 1 = o.idxOf x by omega]; exact (List.getElem_idxOf hi).symm)

end Net

/-- Moving one vertex to the end with a new decoration. -/
theorem Seeded.admits_move (hP : Seeded P) {k n N : ℕ} {fs : List Bool} {L : List (End × End)}
    {o : List ℕ} (ho : o.Perm (List.range N)) (hW : Net.WF ⟨k, fs, L, n⟩) (hN : fs.length = N)
    (c : ℕ → Equiv.Perm Leg × Bool) {u : ℕ} (hu : u < N) (d : Equiv.Perm Leg × Bool)
    (hl : s(End.leg u ((c u).1.symm 1), End.leg u ((c u).1.symm 2)) ∉ L.map edge)
    (h : Admits P (Net.relabel o c ⟨k, fs, L, n⟩)) :
    Admits P (Net.relabel (o.erase u ++ [u]) (Function.update c u d) ⟨k, fs, L, n⟩) := by
  have hn : o.Nodup := ho.nodup_iff.2 List.nodup_range
  have huo : u ∈ o := ho.mem_iff.2 (List.mem_range.2 hu)
  have hv := List.idxOf_lt_length_iff.2 huo
  have hmem : ∀ {x l}, End.leg x l ∈ Net.ports L → x ∈ o := fun {x l} hx => by
    rcases hW.bound hx with ⟨i, -, e⟩ | ⟨y, hy, l', e⟩
    · exact absurd e.symm fun e => Sum.inl_ne_inr e
    · exact ho.mem_iff.2 (List.mem_range.2 ((leg_inj.1 e).1 ▸ hN ▸ hy))
  have hb := (hP.bubble_all (c u).2 (d.1 * (c u).1.symm) d.2).admits_moveLast hP.closed h
    (v := o.idxOf u) (by simpa using hv)
    (by simp [List.getD_eq_getElem?_getD, hv]) ?_
  · refine cast (congrArg (Admits P) ?_) hb
    have hlen : (o.erase u).length = o.length - 1 := List.length_erase_of_mem huo
    simp only [moveLast, Net.relabel, List.length_map, List.map_map, List.map_append, List.map_cons,
      List.map_nil, Function.update_self, Net.mk.injEq, true_and, and_true]
    refine ⟨?_, List.map_congr_left fun q hq => ?_⟩
    · rw [List.eraseIdx_map, ← List.erase_eq_eraseIdx_of_idxOf rfl]
      refine congrArg (· ++ _) (List.map_congr_left fun x hx => ?_)
      rw [Function.update_of_ne (List.Nodup.mem_erase_iff hn |>.1 hx).1]
    · have key : ∀ e ∈ Net.ports L, moveEnd (o.idxOf u) (o.length - 1) (d.1 * (c u).1.symm)
          (place o c e) = place (o.erase u ++ [u]) (Function.update c u d) e := fun e he => by
        rcases hW.bound he with ⟨i, -, rfl⟩ | ⟨x, -, l, rfl⟩
        · rfl
        by_cases hxu : x = u
        · subst hxu
          have hne : x ∉ o.erase x := fun hh => ((hn.mem_erase_iff).1 hh).1 rfl
          show (if o.idxOf x = o.idxOf x then _ else _) = End.leg _ _
          rw [if_pos rfl, List.idxOf_append_of_notMem hne, Function.update_self]
          simp [hlen]
        · show (if o.idxOf x = o.idxOf u then _ else _) = End.leg _ _
          rw [if_neg fun e => hxu ((List.idxOf_inj (hmem he)).1 e),
            Function.update_of_ne hxu, idxOf_erase_append hn huo (hmem he) hxu]
      exact Prod.ext (key _ (mem_ports_fst hq)) (key _ (mem_ports_snd hq))
  · intro hh
    apply hl
    simp only [List.map_map, List.mem_map] at hh
    obtain ⟨q, hq, e⟩ := hh
    refine List.mem_map.2 ⟨q, hq, ?_⟩
    have inv : ∀ (z : End) (l : Leg), z ∈ Net.ports L → place o c z = End.leg (o.idxOf u) l →
        z = End.leg u ((c u).1.symm l) := fun z l hz e => by
      rcases hW.bound hz with ⟨i, -, rfl⟩ | ⟨x, -, m, rfl⟩
      · exact absurd e fun e => Sum.inl_ne_inr e
      · obtain ⟨e1, e2⟩ := leg_inj.1 (show End.leg (o.idxOf x) ((c x).1 m) = _ from e)
        obtain rfl := (List.idxOf_inj (hmem hz)).1 e1
        rw [← e2, Equiv.symm_apply_apply]
    rcases Sym2.eq_iff.1 (show s(place o c q.1, place o c q.2) =
      s(End.leg (o.idxOf u) 1, End.leg (o.idxOf u) 2) from e) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [edge, inv _ _ (mem_ports_fst hq) e1, inv _ _ (mem_ports_snd hq) e2]
    · rw [edge, inv _ _ (mem_ports_fst hq) e1, inv _ _ (mem_ports_snd hq) e2, Sym2.eq_swap]

/-- **All decorations and numberings.** One numbering and decoration without joined legs `1` and
`2` gives all others. -/
theorem Seeded.admits_relabel (hP : Seeded P) {k n N : ℕ} {fs : List Bool}
    {L : List (End × End)} (hW : Net.WF ⟨k, fs, L, n⟩) (hN : fs.length = N)
    {o₀ : List ℕ} (ho₀ : o₀.Perm (List.range N)) {c₀ : ℕ → Equiv.Perm Leg × Bool}
    (hl : ∀ u < N, s(End.leg u ((c₀ u).1.symm 1), End.leg u ((c₀ u).1.symm 2)) ∉ L.map edge)
    (h : Admits P (Net.relabel o₀ c₀ ⟨k, fs, L, n⟩)) {o : List ℕ} (ho : o.Perm (List.range N))
    (c : ℕ → Equiv.Perm Leg × Bool) : Admits P (Net.relabel o c ⟨k, fs, L, n⟩) := by
  have hno : o.Nodup := ho.nodup_iff.2 List.nodup_range
  suffices H : ∀ (b a : List ℕ), o = a ++ b → ∀ (p : List ℕ) (e : ℕ → Equiv.Perm Leg × Bool),
      (p ++ a).Perm (List.range N) → (∀ u ∈ a, e u = c u) → (∀ u ∈ p, e u = c₀ u) →
      Admits P (Net.relabel (p ++ a) e ⟨k, fs, L, n⟩) → Admits P (Net.relabel o c ⟨k, fs, L, n⟩) by
    exact H o [] rfl o₀ c₀ (by simpa using ho₀) (by simp) (fun _ _ => rfl) (by simpa using h)
  intro b
  induction b with
  | nil =>
    intro a ha p e hp hea _ hA
    rw [List.append_nil] at ha
    subst ha
    obtain rfl : p = [] := List.eq_nil_iff_length_eq_zero.2 (by
      have := hp.length_eq
      simp [ho.length_eq] at this
      exact this ▸ rfl)
    have hce : ∀ u < N, e u = c u := fun u hu => hea u (ho.mem_iff.2 (List.mem_range.2 hu))
    refine cast (congrArg (Admits P) ?_) hA
    simp only [Net.relabel, List.nil_append, Net.mk.injEq, true_and, and_true]
    refine ⟨List.map_congr_left fun u hu => by rw [hce u (List.mem_range.1 (ho.mem_iff.1 hu))],
      List.map_congr_left fun q hq => ?_⟩
    have key : ∀ z ∈ Net.ports L, place o e z = place o c z := fun z hz => by
      rcases hW.bound hz with ⟨i, -, rfl⟩ | ⟨x, hx, m, rfl⟩
      · rfl
      · show End.leg _ _ = End.leg _ _
        rw [hce x (hN ▸ hx)]
    exact Prod.ext (key _ (mem_ports_fst hq)) (key _ (mem_ports_snd hq))
  | cons u b ih =>
    intro a ha p e hp hea hep hA
    have hua : u ∉ a := fun hu => by
      rw [ha, List.nodup_append] at hno
      exact hno.2.2 u hu u List.mem_cons_self rfl
    have huN : u < N := List.mem_range.1
      (ho.mem_iff.1 (ha ▸ List.mem_append_right _ List.mem_cons_self))
    have hup : u ∈ p := (List.mem_append.1 (hp.mem_iff.2 (List.mem_range.2 huN))).resolve_right hua
    have hA' := hP.admits_move hp hW hN e huN (c u) (by rw [hep u hup]; exact hl u huN) hA
    rw [List.erase_append_left _ hup, List.append_assoc] at hA'
    refine ih (a ++ [u]) (by rw [ha, List.append_assoc]; rfl) (p.erase u)
      (Function.update e u (c u)) ?_ ?_ ?_ hA'
    · refine List.Perm.trans ?_ hp
      rw [← List.append_assoc]
      exact (List.perm_append_comm.trans ((List.perm_cons_erase hup).symm.append_right a))
    · intro x hx
      by_cases hxu : x = u
      · rw [hxu, Function.update_self]
      · rw [Function.update_of_ne hxu]
        exact hea x ((List.mem_append.1 hx).resolve_right (by simp [hxu]))
    · intro x hx
      have hpn : p.Nodup := (List.nodup_append.1 (hp.nodup_iff.2 List.nodup_range)).1
      rw [Function.update_of_ne (hpn.mem_erase_iff.1 hx).1]
      exact hep x (List.mem_of_mem_erase hx)

end SKTG

end WFoamB
