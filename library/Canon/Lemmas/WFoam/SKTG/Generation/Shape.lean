import Canon.Lemmas.WFoam.SKTG.Generation.Relabel

/-!
# The shape of a net

The ends of a well formed net are joined in pairs; a net is connected when every end can be
reached from the first tangle end along edges and through vertices. Two vertices can be given
the last two numbers and any decoration.

## Main definitions

* `WFoamB.SKTG.Net.Linked`, `WFoamB.SKTG.Net.Connected`.

## Main results

* `WFoamB.SKTG.Net.WF.edge_unique`, `WFoamB.SKTG.Net.exists_rest`.
* `WFoamB.SKTG.Net.exists_normal`, `WFoamB.SKTG.Seeded.admits_of_relabel`.
-/

namespace WFoamB

namespace SKTG

open Diagram

variable {P : Skeleton → Prop}

namespace Net

/-- Two ends are next to each other when an edge joins them or they are at one vertex. -/
def Adjacent (L : List (End × End)) (a b : End) : Prop :=
  s(a, b) ∈ L.map edge ∨ ∃ v l l', a = End.leg v l ∧ b = End.leg v l'

/-- One end is reached from another along edges and through vertices. -/
def Linked (L : List (End × End)) : End → End → Prop :=
  Relation.ReflTransGen (Adjacent L)

/-- A net is connected when every end is linked to the first tangle end. -/
def Connected (U : Net) : Prop :=
  ∀ e ∈ ports U.pairs, Linked U.pairs (End.tangle 0) e

theorem Adjacent.symm {L : List (End × End)} {a b : End} (h : Adjacent L a b) :
    Adjacent L b a := by
  rcases h with h | ⟨v, l, l', ha, hb⟩
  · exact Or.inl (Sym2.eq_swap ▸ h)
  · exact Or.inr ⟨v, l', l, hb, ha⟩

theorem Linked.symm {L : List (End × End)} {a b : End} (h : Linked L a b) : Linked L b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact (Relation.ReflTransGen.single h.symm).trans ih

theorem linked_edge {L : List (End × End)} {a b : End} (h : s(a, b) ∈ L.map edge) :
    Linked L a b :=
  Relation.ReflTransGen.single (Or.inl h)

theorem linked_vertex {L : List (End × End)} (v : ℕ) (l l' : Leg) :
    Linked L (End.leg v l) (End.leg v l') :=
  Relation.ReflTransGen.single (Or.inr ⟨v, l, l', rfl, rfl⟩)

/-- A set of ends that no step leaves contains every end of a connected net, once it contains
one. -/
theorem Connected.mem_of_closed {U : Net} (h : U.Connected) {S : End → Prop}
    (hS : ∀ a b, S a → Adjacent U.pairs a b → S b) {x y : End} (hx : x ∈ ports U.pairs)
    (hy : y ∈ ports U.pairs) (hSx : S x) : S y := by
  have key : ∀ {a b : End}, Linked U.pairs a b → S a → S b := fun {a b} hab ha => by
    induction hab with
    | refl => exact ha
    | tail _ h ih => exact hS _ _ ih h
  exact key (h y hy) (key (h x hx).symm hSx)

/-- A renaming that sends adjacent ends to linked ends preserves connectedness. -/
theorem Connected.map {U V : Net} (h : U.Connected) (φ : End → End)
    (h0 : φ (End.tangle 0) = End.tangle 0)
    (hadj : ∀ a b, Adjacent U.pairs a b → Linked V.pairs (φ a) (φ b))
    (hsurj : ∀ e ∈ ports V.pairs, ∃ x ∈ ports U.pairs, Linked V.pairs (φ x) e) :
    V.Connected := fun e he => by
  obtain ⟨x, hx, hxe⟩ := hsurj e he
  refine Relation.ReflTransGen.trans ?_ hxe
  rw [← h0]
  exact Relation.ReflTransGen.lift' φ hadj _ _ (h x hx)

theorem mem_ports_of_edge {L : List (End × End)} {a b : End} (h : s(a, b) ∈ L.map edge) :
    a ∈ ports L ∧ b ∈ ports L := by
  obtain ⟨p, hp, e⟩ := List.mem_map.1 h
  rcases Sym2.eq_iff.1 (show s(p.1, p.2) = s(a, b) from e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨mem_ports_fst hp, mem_ports_snd hp⟩
  · exact ⟨mem_ports_snd hp, mem_ports_fst hp⟩

/-- An end lies on an edge. -/
theorem exists_edge {L : List (End × End)} {e : End} (h : e ∈ ports L) :
    ∃ x, s(e, x) ∈ L.map edge := by
  obtain ⟨p, rest, hp⟩ := exists_pair h
  exact ⟨p, Sym2.eq_swap ▸ hp.mem_iff.2 List.mem_cons_self⟩

/-- An end lies on one edge only, and the two ends of an edge differ. -/
theorem WF.edge_unique {U : Net} (hU : U.WF) {a b b' : End} (h : s(a, b) ∈ U.pairs.map edge)
    (h' : s(a, b') ∈ U.pairs.map edge) : b = b' ∧ a ≠ b := by
  obtain ⟨p, rest, hp⟩ := exists_pair (mem_ports_of_edge h).1
  have hnd := (ports_perm_edge hp).nodup_iff.1 hU.nodup
  simp only [ports_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
  have key : ∀ c, s(a, c) ∈ U.pairs.map edge → c = p := fun c hc => by
    rcases List.mem_cons.1 (hp.mem_iff.1 hc) with h | h
    · rcases Sym2.eq_iff.1 (h : s(a, c) = s(p, a)) with ⟨e, -⟩ | ⟨-, e⟩
      · exact absurd e.symm hnd.1.1
      · exact e
    · exact absurd (mem_ports_of_edge h).1 hnd.2.1
  exact ⟨(key b h).trans (key b' h').symm, key b h ▸ Ne.symm hnd.1.1⟩

/-- Given edges can be listed first. -/
theorem exists_rest {L : List (End × End)} :
    ∀ {E : List (End × End)}, (E.map edge).Nodup → (∀ p ∈ E, edge p ∈ L.map edge) →
      ∃ R, (L.map edge).Perm ((E ++ R).map edge)
  | [], _, _ => ⟨L, List.Perm.refl _⟩
  | p :: E, hn, hE => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨R, hR⟩ := exists_rest hn.2 fun q hq => hE q (List.mem_cons_of_mem _ hq)
    have hp : edge p ∈ R.map edge := by
      have := hR.mem_iff.1 (hE p List.mem_cons_self)
      rw [List.map_append, List.mem_append] at this
      exact this.resolve_left hn.1
    obtain ⟨q, hq, hqp⟩ := List.mem_map.1 hp
    refine ⟨R.erase q, hR.trans ?_⟩
    simp only [List.cons_append, List.map_cons, List.map_append]
    refine (((List.perm_cons_erase hq).map edge).append_left _).trans ?_
    rw [List.map_cons, hqp]
    exact List.perm_middle

/-- The six legs of the last two vertices split off. -/
theorem perm_skelEnds_last {k M : ℕ} {X : List End}
    (h : ([End.leg M 0, End.leg M 1, End.leg M 2, End.leg (M + 1) 0, End.leg (M + 1) 1,
      End.leg (M + 1) 2] ++ X).Perm (skelEnds k (M + 2) 0)) : X.Perm (skelEnds k M 0) := by
  have h' := h.trans ((skelEnds_add k M 2).trans List.perm_append_comm)
  rw [shiftV, map_skelEndsOn] at h'
  simpa [skelEndsOn, List.range_succ, Nat.add_comm 1 M] using h'

/-- A vertex has two legs that can become the legs `1` and `2` without being joined. -/
theorem WF.exists_safe {U : Net} (hU : U.WF) (u : ℕ) : ∃ π : Equiv.Perm Leg,
    s(End.leg u (π.symm 1), End.leg u (π.symm 2)) ∉ U.pairs.map edge := by
  by_cases h : s(End.leg u 1, End.leg u 2) ∈ U.pairs.map edge
  · refine ⟨Equiv.swap 0 1, fun h' => ?_⟩
    rw [show (Equiv.swap 0 1 : Equiv.Perm Leg).symm 1 = 0 from rfl,
      show (Equiv.swap 0 1 : Equiv.Perm Leg).symm 2 = 2 from rfl] at h'
    rw [Sym2.eq_swap] at h h'
    exact absurd (leg_inj.1 (hU.edge_unique h h').1).2 (by decide)
  · exact ⟨1, h⟩

/-- A net is its own relabelling. -/
theorem relabel_self {U : Net} (hU : U.WF) :
    relabel (List.range U.fams.length) (fun u => (1, U.fams.getD u true)) U = U := by
  obtain ⟨k, fs, L, n⟩ := U
  simp only [relabel, Net.mk.injEq, true_and, and_true]
  refine ⟨List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getD_eq_getElem?_getD, h2],
    (List.map_congr_left fun p hp => ?_).trans (List.map_id' L)⟩
  have key : ∀ e ∈ ports L,
      place (List.range fs.length) (fun u => (1, fs.getD u true)) e = e := fun e he => by
    rcases hU.bound he with ⟨i, -, rfl⟩ | ⟨v, hv, l, rfl⟩
    · rfl
    · show End.leg ((List.range fs.length).idxOf v) l = _
      rw [show (List.range fs.length).idxOf v = v from
        (congrArg (List.idxOf · _) (List.getElem_range (by simpa using hv))).symm.trans
          (List.nodup_range.idxOf_getElem v _)]
  exact Prod.ext (key _ (mem_ports_fst hp)) (key _ (mem_ports_snd hp))

theorem place_injective {o : List ℕ} (c : ℕ → Equiv.Perm Leg × Bool) {k n : ℕ} {fs : List Bool}
    {L : List (End × End)} (hU : WF ⟨k, fs, L, n⟩) (ho : o.Perm (List.range fs.length))
    {a b : End} (ha : a ∈ ports L) (hb : b ∈ ports L) (h : place o c a = place o c b) :
    a = b := by
  have hm : ∀ {v}, v < fs.length → v ∈ o := fun hv => ho.mem_iff.2 (List.mem_range.2 hv)
  rcases hU.bound ha with ⟨i, -, rfl⟩ | ⟨v, hv, l, rfl⟩ <;>
    rcases hU.bound hb with ⟨j, -, rfl⟩ | ⟨w, -, m, rfl⟩
  · exact h
  · exact absurd h fun e => Sum.inl_ne_inr e
  · exact absurd h.symm fun e => Sum.inl_ne_inr e
  · obtain ⟨e1, e2⟩ := leg_inj.1 (h : End.leg _ _ = End.leg _ _)
    obtain rfl := (List.idxOf_inj (hm hv)).1 e1
    rw [(c v).1.injective e2]

/-- A relabelled well formed net is well formed. -/
theorem WF.relabel {k n : ℕ} {fs : List Bool} {L : List (End × End)} (hU : WF ⟨k, fs, L, n⟩)
    {o : List ℕ} (ho : o.Perm (List.range fs.length)) (c : ℕ → Equiv.Perm Leg × Bool) :
    WF (relabel o c ⟨k, fs, L, n⟩) := by
  have hlen : o.length = fs.length := by simpa using ho.length_eq
  show (ports (L.map _)).Perm (skelEnds k (o.map _).length 0)
  rw [ports_map, List.length_map, hlen]
  have hn : ((ports L).map (place o c)).Nodup :=
    (List.nodup_map_iff_inj_on hU.nodup).2 fun a ha b hb h => place_injective c hU ho ha hb h
  refine ((List.subperm_of_subset hn ?_).perm_of_length_le ?_)
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    rcases hU.bound hx with ⟨i, hi, rfl⟩ | ⟨v, hv, l, rfl⟩
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem (List.mem_range.2 hi)))
    · have hv' : o.idxOf v < fs.length :=
        hlen ▸ List.idxOf_lt_length_iff.2 (ho.mem_iff.2 (List.mem_range.2 hv))
      refine List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨_, List.mem_range.2 hv', ?_⟩))
      show End.leg _ ((c v).1 l) ∈ _
      generalize (c v).1 l = m
      fin_cases m <;> simp
  · rw [List.length_map]
    exact (List.Perm.length_eq hU).ge

theorem adjacent_place {o : List ℕ} {c : ℕ → Equiv.Perm Leg × Bool} {L : List (End × End)}
    {a b : End} (h : Adjacent L a b) :
    Adjacent (L.map (Prod.map (place o c) (place o c))) (place o c a) (place o c b) := by
  rcases h with h | ⟨v, l, l', rfl, rfl⟩
  · left
    obtain ⟨p, hp, e⟩ := List.mem_map.1 h
    exact List.mem_map.2 ⟨_, List.mem_map_of_mem hp,
      (edge_map _ p).trans (congrArg (Sym2.map (place o c)) e)⟩
  · exact Or.inr ⟨o.idxOf v, (c v).1 l, (c v).1 l', rfl, rfl⟩

/-- A relabelled connected net is connected. -/
theorem Connected.relabel {U : Net} (h : U.Connected) (o : List ℕ)
    (c : ℕ → Equiv.Perm Leg × Bool) : (U.relabel o c).Connected := by
  refine h.map (place o c) rfl (fun a b hab => Relation.ReflTransGen.single (adjacent_place hab))
    fun e he => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (ports_map (place o c) U.pairs ▸ he)
  exact ⟨x, hx, Relation.ReflTransGen.refl⟩

/-- **Normal form.** Two vertices get the last two numbers with given decorations, the others
decorations under which their legs `1` and `2` are not joined. -/
theorem exists_normal {k n M : ℕ} {fs : List Bool} {L : List (End × End)}
    (hU : WF ⟨k, fs, L, n⟩) (hN : fs.length = M + 2) {u w : ℕ} (hu : u < M + 2) (hw : w < M + 2)
    (huw : u ≠ w) (du dw : Equiv.Perm Leg × Bool) :
    ∃ (o : List ℕ) (c : ℕ → Equiv.Perm Leg × Bool) (gs : List Bool),
      o.Perm (List.range fs.length) ∧ gs.length = M ∧
      o.map (fun v => (c v).2) = gs ++ [du.2, dw.2] ∧
      (∀ l, place o c (End.leg u l) = End.leg M (du.1 l)) ∧
      (∀ l, place o c (End.leg w l) = End.leg (M + 1) (dw.1 l)) ∧
      (∀ v < M + 2, v ≠ u → v ≠ w → o.idxOf v < M) ∧
      c u = du ∧ c w = dw ∧
      ∀ v, v ≠ u → v ≠ w →
        s(End.leg v ((c v).1.symm 1), End.leg v ((c v).1.symm 2)) ∉ L.map edge := by
  choose π hπ using fun v => hU.exists_safe v
  set r := ((List.range (M + 2)).erase u).erase w with hr
  have hwu : w ∈ (List.range (M + 2)).erase u :=
    (List.mem_erase_of_ne huw.symm).2 (List.mem_range.2 hw)
  have hnd : ((List.range (M + 2)).erase u).Nodup := List.nodup_range.erase u
  have hur : u ∉ r := fun h => (List.nodup_range.mem_erase_iff.1 (List.mem_of_mem_erase h)).1 rfl
  have hwr : w ∉ r := fun h => (hnd.mem_erase_iff.1 h).1 rfl
  have hrl : r.length = M := by
    rw [hr, List.length_erase_of_mem hwu, List.length_erase_of_mem (List.mem_range.2 hu)]
    simp
  set c : ℕ → Equiv.Perm Leg × Bool :=
    fun v => if v = u then du else if v = w then dw else (π v, true) with hc
  have hiu : (r ++ [u, w]).idxOf u = M := by simp [List.idxOf_append_of_notMem hur, hrl]
  have hiw : (r ++ [u, w]).idxOf w = M + 1 := by
    simp [List.idxOf_append_of_notMem hwr, hrl, List.idxOf_cons_ne _ huw]
  refine ⟨r ++ [u, w], c, r.map fun v => (c v).2, ?_, by simpa using hrl, ?_, fun l => ?_,
    fun l => ?_, fun v hv h1 h2 => ?_, by simp [hc], by simp [hc, huw.symm], fun v h1 h2 => ?_⟩
  · rw [hN]
    refine (List.perm_append_comm.trans ?_).trans (List.perm_cons_erase (List.mem_range.2 hu)).symm
    exact (List.perm_cons_erase hwu).symm.cons _
  · simp [hc, huw.symm]
  · show End.leg _ _ = _
    simp [hiu, hc]
  · show End.leg _ _ = _
    simp [hiw, hc, huw.symm]
  · have hvr : v ∈ r := (List.mem_erase_of_ne h2).2 ((List.mem_erase_of_ne h1).2
      (List.mem_range.2 hv))
    rw [List.idxOf_append_of_mem hvr, ← hrl]
    exact List.idxOf_lt_length_iff.2 hvr
  · simpa [hc, h1, h2] using hπ v

end Net

open Net

/-- One safe decoration with the property gives the property. -/
theorem Seeded.admits_of_relabel (hP : Seeded P) {k n : ℕ} {fs : List Bool}
    {L : List (End × End)} (hU : Net.WF ⟨k, fs, L, n⟩) {o : List ℕ}
    (ho : o.Perm (List.range fs.length)) {c : ℕ → Equiv.Perm Leg × Bool}
    (hl : ∀ u < fs.length,
      s(End.leg u ((c u).1.symm 1), End.leg u ((c u).1.symm 2)) ∉ L.map edge)
    (h : Admits P (Net.relabel o c ⟨k, fs, L, n⟩)) : Admits P ⟨k, fs, L, n⟩ :=
  relabel_self hU ▸ hP.admits_relabel hU rfl ho hl h (List.Perm.refl _)
    fun u => (1, fs.getD u true)

end SKTG

end WFoamB
