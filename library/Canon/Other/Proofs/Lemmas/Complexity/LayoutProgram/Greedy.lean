import Canon.Other.Proofs.Lemmas.Complexity.LayoutProgram.Correct
import Canon.Other.Proofs.Lemmas.Complexity.Program.IndexOf
import Canon.Other.Proofs.Lemmas.Complexity.Program.Slices
import Canon.Other.Proofs.Lemmas.Complexity.UnknottingVerifier
import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Runs

/-!
# The greedy layout by a program

The greedy steps are run on numbers of slots: they commute with the numbering, and every list of
partners keeps their states short, so the tables of the greedy layout and the runs of its polygon
are computed from a code in polynomial time.

## Main definitions

* `Canon.Complexity.LayoutTable.greedy`: the tables.
* `Canon.Complexity.runsIn`, `Canon.Complexity.runsBound`: the runs of the code in a string, and a
  bound on their coordinates.

## Main results

* `Canon.Complexity.runsIn_code`, `Canon.Complexity.isPolyTimeFun_runsIn`,
  `Canon.Complexity.natAbs_runsIn_le`.
-/

namespace Canon.Complexity

open UnorientedDiagram UnorientedDiagram.Layout

namespace LayoutTable

/-- The slot numbers of the crossing of the slot `y`, clockwise from `y`. -/
def clockwisePlaces (y : ℕ) : List ℕ :=
  [y, (y % 4 + 3) % 4 + 4 * (y / 4), (y % 4 + 2) % 4 + 4 * (y / 4),
    (y % 4 + 1) % 4 + 4 * (y / 4)]

/-- One greedy step on numbers, from the number of crossings and the table of partners. -/
def greedyStep (d : ℕ × List ℕ) (s : Greedy.State ℕ) : Greedy.State ℕ :=
  Greedy.step (entryAt d.2) clockwisePlaces ((List.range d.1).map fun c => 4 * c) s

/-- The last greedy state on numbers. -/
def greedyState (d : ℕ × List ℕ) : Greedy.State ℕ :=
  (greedyStep d)^[5 * d.1] ([], [], [], [], 0)

/-- The first entry with a given key, read by a function. -/
def lookup (key out : ℕ × ℕ → ℕ) (l : List (ℕ × ℕ)) (c : ℕ) : ℕ :=
  ((l.filter fun e => decide (key e = c)).head?.map out).getD 0

/-- The tables of the greedy layout. -/
def greedy (d : ℕ × List ℕ) : LayoutTable :=
  ((List.range (4 * d.1)).map fun j => (greedyState d).2.1.idxOf j,
    (List.range d.1).map (lookup (·.1 / 4) (·.1 % 4) (greedyState d).2.2.1),
    (List.range d.1).map (lookup (·.1 / 4) Prod.snd (greedyState d).2.2.1),
    (List.range (4 * d.1)).map (lookup Prod.fst Prod.snd (greedyState d).2.2.2.1))

/-- The places of a crossing are numbered as its slots. -/
private theorem clockwisePlaces_slotIndex {D : UnorientedDiagram}
    (x : Fin D.numCrossings × Fin 4) : clockwisePlaces (slotIndex x) =
      (D.clockwiseSlots x.1 x.2).map fun y => (slotIndex y : ℕ) := by
  simp only [clockwisePlaces, clockwiseSlots, List.map_cons, List.map_nil, slotIndex_val,
    Fin.val_add, List.cons.injEq, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, show ((1 : Fin 4) : ℕ) = 1 from rfl, and_true]
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> omega

/-- The state on numbers of a code is the numbered state. -/
private theorem greedyState_eq (D : UnorientedDiagram) :
    greedyState (D.numCrossings, edgeTable D) =
      Greedy.mapState (fun x => (slotIndex x : ℕ))
        (Greedy.stateAt D (5 * D.numCrossings)) := by
  have hinj : Function.Injective fun x : Fin D.numCrossings × Fin 4 => (slotIndex x : ℕ) :=
    Fin.val_injective.comp slotIndex.injective
  have hstart : ((List.range D.numCrossings).map fun c => 4 * c) =
      (Greedy.startSlots D).map fun x => (slotIndex x : ℕ) := by
    rw [Greedy.startSlots, List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]
    exact List.map_congr_left fun c _ => by simp [slotIndex_val]
  rw [greedyState, Greedy.stateAt]
  generalize 5 * D.numCrossings = i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    change Greedy.step _ _ ((List.range D.numCrossings).map fun c => 4 * c) _ = _
    rw [hstart]
    exact Greedy.step_map hinj (fun x => partner_eq (D := D) default x)
      clockwisePlaces_slotIndex _ _

/-- The tables of a code are those of its greedy layout. -/
theorem toLayout_greedy (D : UnorientedDiagram) :
    toLayout D (greedy (D.numCrossings, edgeTable D)) = D.greedyLayout := by
  have hinj : Function.Injective fun x : Fin D.numCrossings × Fin 4 => (slotIndex x : ℕ) :=
    Fin.val_injective.comp slotIndex.injective
  have hidx : ∀ (l : List (Fin D.numCrossings × Fin 4)) x,
      (l.map fun y => (slotIndex y : ℕ)).idxOf (slotIndex x : ℕ) = l.idxOf x := fun l x => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp [List.idxOf_cons, ih, beq_eq_decide, hinj.eq_iff]
  have hfind : ∀ {γ : Type} (q : γ → Bool) (l : List γ), (l.filter q).head? = l.find? q :=
    fun q l => List.head?_filter
  have hlt : ∀ x : Fin D.numCrossings × Fin 4, (slotIndex x : ℕ) < 4 * D.numCrossings := fun x => by
    have := (slotIndex x).isLt; omega
  simp only [toLayout, greedy, greedyState_eq, Greedy.mapState, greedyLayout, entryAt,
    Layout.mk.injEq]
  refine ⟨funext fun x => ?_, funext fun c => Fin.ext ?_, funext fun c => ?_, funext fun x => ?_⟩
  · simp [hlt x, hidx]
  · simp only [lookup, Greedy.firstOf, hfind, List.find?_map, Function.comp_def, slotIndex_div,
      Fin.val_inj, Prod.map_fst, List.length_map, List.length_range, Fin.is_lt, getElem?_pos,
      List.getElem_map, List.getElem_range, Option.getD_some, Option.map_map]
    rcases List.find? _ _ with _ | e
    · simp
    · simp [slotIndex_mod, Nat.mod_eq_of_lt e.1.2.isLt]
  · simp [lookup, Greedy.birthOf, hfind, List.find?_map, Function.comp_def, slotIndex_div,
      Fin.val_inj]
  · simp [hlt x, lookup, Greedy.capOf, hfind, List.find?_map, Function.comp_def, Fin.val_inj]

/-- The states stay short, whatever the table of partners. -/
private theorem small_iterate (d : ℕ × List ℕ) (i : ℕ) :
    let M := (code d.2).length + 4 * d.1 + 3
    let s := (greedyStep d)^[i] ([], [], [], [], 0)
    (∀ x ∈ s.1, x ≤ M) ∧ (∀ x ∈ s.2.1, x ≤ M) ∧ (∀ e ∈ s.2.2.1, e.1 ≤ M ∧ e.2 ≤ 2 * i) ∧
      (∀ e ∈ s.2.2.2.1, e.1 ≤ M ∧ e.2 ≤ 2 * i) ∧ s.1.length ≤ 4 * i ∧ s.2.1.length ≤ 4 * i ∧
      s.2.2.1.length ≤ i ∧ s.2.2.2.1.length ≤ 2 * i ∧ s.2.2.2.2 ≤ 2 * i := by
  intro M s
  induction i with
  | zero => simp [s]
  | succ i ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih
    simp only [s, Function.iterate_succ_apply']
    generalize (greedyStep d)^[i] ([], [], [], [], 0) = r at h1 h2 h3 h4 h5 h6 h7 h8 h9
    obtain ⟨L, G, bs, cs, t⟩ := r
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hp : ∀ x, entryAt d.2 x ≤ (code d.2).length := fun x => by
      cases h : d.2[x]? with
      | none => simp [entryAt, h]
      | some v =>
        have := length_code_le_of_mem (List.mem_of_getElem? h)
        rw [length_code_nat] at this
        simpa [entryAt, h] using this
    have hq : ∀ y, y + 3 ≤ M → ∀ z ∈ clockwisePlaces y, z ≤ M := fun y hy z hz => by
      simp [clockwisePlaces] at hz
      omega
    have hkeep : ∀ l : List (ℕ × ℕ), (∀ e ∈ l, e.1 ≤ M ∧ e.2 ≤ 2 * i) →
        ∀ e ∈ l, e.1 ≤ M ∧ e.2 ≤ 2 * (i + 1) := fun l hl e he => by
      have := hl e he; omega
    simp only [greedyStep, Greedy.step]
    rcases hL : L.find? (Greedy.leavesLine (entryAt d.2) L) with _ | x
    · rcases hF : L.find? (Greedy.isFollowed (entryAt d.2) L) with _ | x
      · rcases hS : ((List.range d.1).map fun c => 4 * c).find? (Greedy.isUnplaced G) with _ | y
        · simp only [Option.map_none, Option.getD_none]
          exact ⟨h1, h2, hkeep _ h3, hkeep _ h4, by omega, by omega, by omega, by omega, by omega⟩
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hS)
          rw [List.mem_range] at hc
          have hy := hq (4 * c) (by omega)
          simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some,
            Greedy.birthStep, List.mem_append, List.mem_cons, List.length_append, List.length_cons]
          refine ⟨fun z hz => hz.elim (hy z) (h1 z), fun z hz => hz.elim (hy z) (h2 z), ?_,
            hkeep _ h4, ?_, ?_, by omega, by omega, by omega⟩
          · rintro e (rfl | he)
            · dsimp only; omega
            · exact hkeep _ h3 e he
          all_goals simp only [clockwisePlaces, List.length_cons, List.length_nil]; omega
      · have hx := h1 x (List.mem_of_find?_eq_some hF)
        have hy := hp x
        simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some,
          Greedy.closeStep, List.mem_append, List.mem_cons, List.length_append, List.length_cons,
          List.length_take, List.length_drop]
        refine ⟨fun z hz => hz.elim (fun h => h1 z (List.mem_of_mem_take h))
          (fun h => h1 z (List.mem_of_mem_drop h)), h2, hkeep _ h3, ?_, by omega, by omega,
          by omega, by omega, by omega⟩
        rintro e (rfl | rfl | he)
        · dsimp only; omega
        · dsimp only; omega
        · exact hkeep _ h4 e he
    · have hx := h1 x (List.mem_of_find?_eq_some hL)
      have hy := hp x
      have hQ := hq (entryAt d.2 x) (by omega)
      simp only [Option.map_some, Option.getD_some, Greedy.joinStep, List.mem_append,
        List.mem_cons, List.length_append, List.length_cons, List.length_take, List.length_drop,
        List.length_tail]
      refine ⟨fun z hz => hz.elim (fun h => h.elim (fun h => h1 z (List.mem_of_mem_take h))
          fun h => hQ z (List.mem_of_mem_tail h)) (fun h => h1 z (List.mem_of_mem_drop h)),
        fun z hz => hz.elim (fun h => h.elim (fun h => h2 z (List.mem_of_mem_take h)) (hQ z))
          (fun h => h2 z (List.mem_of_mem_drop h)), ?_, ?_, ?_, ?_, by omega, by omega, by omega⟩
      · rintro e (rfl | he)
        · dsimp only; omega
        · exact hkeep _ h3 e he
      · rintro e (rfl | rfl | he)
        · dsimp only; omega
        · dsimp only; omega
        · exact hkeep _ h4 e he
      all_goals simp only [clockwisePlaces, List.length_cons, List.length_nil]; omega

end LayoutTable

namespace IsPolyTimeFun

open LayoutTable

variable {W : Type} [BitCoded W]

/-- One greedy step is computed in polynomial time. -/
theorem layoutGreedyStep :
    IsPolyTimeFun fun p : (ℕ × List ℕ) × Greedy.State ℕ => greedyStep p.1 p.2 := by
  have hp : ∀ {V : Type} [BitCoded V] {d : V → ℕ × List ℕ} {x : V → ℕ}, IsPolyTimeFun d →
      IsPolyTimeFun x → IsPolyTimeFun fun v => entryAt (d v).2 (x v) :=
    fun hd hx => layoutEntryAt hd.snd hx
  have hq : ∀ {V : Type} [BitCoded V] {y : V → ℕ}, IsPolyTimeFun y →
      IsPolyTimeFun fun v => clockwisePlaces (y v) := fun hy =>
    have h : ∀ s : ℕ, IsPolyTimeFun fun v => (_ % 4 + s) % 4 + 4 * (_ / 4) := fun s =>
      (((hy.mod (const 4)).add (const s)).mod (const 4)).add ((const 4).mul (hy.natDiv (const 4)))
    hy.cons ((h 3).cons ((h 2).cons ((h 1).cons (const []))))
  have hd : IsPolyTimeFun fun p : (ℕ × List ℕ) × Greedy.State ℕ => p.1 := id.fst
  have hs : IsPolyTimeFun fun p : (ℕ × List ℕ) × Greedy.State ℕ => p.2 := id.snd
  have hd' : IsPolyTimeFun fun q : ((ℕ × List ℕ) × Greedy.State ℕ) × ℕ => q.1.1 := id.fst.fst
  have hs' : IsPolyTimeFun fun q : ((ℕ × List ℕ) × Greedy.State ℕ) × ℕ => q.1.2 := id.fst.snd
  have hjoined := (hs.fst.filter (p := fun (p : (ℕ × List ℕ) × Greedy.State ℕ) x =>
      !p.2.1.any fun z => decide (z = entryAt p.1.2 x))
    (any (p := fun (q : ((ℕ × List ℕ) × Greedy.State ℕ) × ℕ) z =>
      decide (z = entryAt q.1.1.2 q.2)) hs'.fst
      (id.snd.beq (hp (hd'.comp id.fst) id.fst.snd))).not).head?
  have hclosed := (hs.fst.filter (p := fun (p : (ℕ × List ℕ) × Greedy.State ℕ) x =>
      decide (p.2.1[p.2.1.idxOf x + 1]? = Option.some (entryAt p.1.2 x)))
    ((hs'.fst.getElem? (hs'.fst.idxOf id.snd).succ).beq (hp hd' id.snd).some)).head?
  have hborn := ((hd.fst.listRange.map (g := fun _ (c : ℕ) => 4 * c)
      ((const 4).mul id.snd)).filter
    (p := fun (p : (ℕ × List ℕ) × Greedy.State ℕ) y => !p.2.2.1.any fun z => decide (z = y))
    (any (p := fun (q : ((ℕ × List ℕ) × Greedy.State ℕ) × ℕ) z => decide (z = q.2)) hs'.snd.fst
      (id.snd.beq id.fst.snd)).not).head?
  have hxj := hjoined.getD (const 0)
  have hxc := hclosed.getD (const 0)
  have hxb := hborn.getD (const 0)
  have hij := hs.fst.idxOf hxj
  have hig := hs.snd.fst.idxOf hxj
  have hQ := hq (hp hd hxj)
  have ht := hs.snd.snd.snd.snd
  have hj := ((listTake hs.fst hij).append hQ.tail |>.append (listDrop hs.fst hij.succ)).pair
    (((listTake hs.snd.fst hig.succ).append hQ |>.append (listDrop hs.snd.fst hig.succ)).pair
      ((((hp hd hxj).pair ht).cons hs.snd.snd.fst).pair
        (((hxj.pair ht.succ).cons (((hp hd hxj).pair ht.succ).cons hs.snd.snd.snd.fst)).pair
          (ht.add (const 2)))))
  have hic := hs.fst.idxOf hxc
  have hc := ((listTake hs.fst hic).append (listDrop hs.fst (hic.add (const 2)))).pair
    (hs.snd.fst.pair (hs.snd.snd.fst.pair
      (((hxc.pair ht).cons (((hp hd hxc).pair ht).cons hs.snd.snd.snd.fst)).pair ht.succ)))
  have hb := ((hq hxb).append hs.fst).pair (((hq hxb).append hs.snd.fst).pair
    (((hxb.pair ht).cons hs.snd.snd.fst).pair (hs.snd.snd.snd.fst.pair ht.succ)))
  refine (hjoined.isSome.bite hj (hclosed.isSome.bite hc (hborn.isSome.bite hb hs))).congr
    fun ⟨d, L, G, bs, cs, t⟩ => ?_
  have hfind : ∀ (q q' : ℕ → Bool) (l : List ℕ), (∀ x, q x = q' x) →
      (l.filter q).head? = l.find? q' := fun q q' l h => by
    rw [List.head?_filter, funext h]
  have hany : ∀ (l : List ℕ) (a : ℕ), (!l.any fun z => decide (z = a)) = !l.contains a :=
    fun l a => by
      induction l with
      | nil => rfl
      | cons b l ih =>
        rw [List.any_cons, List.contains_cons, Bool.not_or, Bool.not_or, ih,
          show (a == b) = decide (b = a) by simp [beq_eq_decide, eq_comm]]
  rw [hfind _ (Greedy.leavesLine (entryAt d.2) L) L fun x => hany L _,
    hfind _ (Greedy.isFollowed (entryAt d.2) L) L fun x => by simp [Greedy.isFollowed],
    hfind _ (Greedy.isUnplaced G) _ fun x => hany G _]
  simp only [greedyStep, Greedy.step]
  rcases L.find? (Greedy.leavesLine (entryAt d.2) L) with _ | x
  · rcases L.find? (Greedy.isFollowed (entryAt d.2) L) with _ | x
    · rcases ((List.range d.1).map fun c => 4 * c).find? (Greedy.isUnplaced G) with _ | y <;>
        simp [Greedy.birthStep]
    · simp [Greedy.closeStep]
  · simp [Greedy.joinStep]

/-- The tables of the greedy layout are computed in polynomial time. -/
theorem layoutGreedy {D : W → ℕ × List ℕ} (hD : IsPolyTimeFun D) :
    IsPolyTimeFun fun w => LayoutTable.greedy (D w) := by
  let f : (ℕ × List ℕ) × Greedy.State ℕ → (ℕ × List ℕ) × Greedy.State ℕ :=
    fun s => (s.1, greedyStep s.1 s.2)
  have e : ∀ d s i, f^[i] (d, s) = (d, (greedyStep d)^[i] s) := fun d s i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
  have hstate : IsPolyTimeFun greedyState := by
    let Q : Polynomial ℕ := 100 * (Polynomial.X + 1) * (Polynomial.X + 1) + 3
    refine ((iterateFrom (f := f) (id.fst.pair layoutGreedyStep)
      ((id (α := ℕ × List ℕ)).pair (const (([], [], [], [], 0) : Greedy.State ℕ)))
      ((const 5).mul id.fst) (2 * Polynomial.X + 1 + Q * (50 * (Q + 1))) fun d i hi =>
      ?_).snd).congr
      fun d => by rw [e]; rfl
    rw [e]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := small_iterate d i
    generalize (greedyStep d)^[i] ([], [], [], [], 0) = r at *
    obtain ⟨L, G, bs, cs, t⟩ := r
    have hX : (code d.2).length + d.1 ≤ (code d).length := by
      rw [length_code_prod, length_code_nat]; omega
    set X := (code d).length
    have hQ : 100 * (X + 1) ≤ Q.eval X := by
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one]
      nlinarith
    set K := Q.eval X
    have hl : ∀ l : List ℕ, l.length ≤ K → (∀ x ∈ l, x ≤ K) →
        (code l).length ≤ K * (2 * K + 1) := fun l hl hx =>
      (length_code_list_le (C := K) fun x hxl => by rw [length_code_nat]; exact hx x hxl).trans
        (Nat.mul_le_mul_right _ hl)
    have hl' : ∀ l : List (ℕ × ℕ), l.length ≤ K → (∀ x ∈ l, x.1 ≤ K ∧ x.2 ≤ K) →
        (code l).length ≤ K * (2 * (3 * K + 1) + 1) := fun l hl hx =>
      (length_code_list_le (C := 3 * K + 1) fun x hxl => by
        rw [length_code_prod, length_code_nat, length_code_nat]
        have := hx x hxl; omega).trans (Nat.mul_le_mul_right _ hl)
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
    have a1 := hl L (by omega) fun x hx => by have := h1 x hx; omega
    have a2 := hl G (by omega) fun x hx => by have := h2 x hx; omega
    have a3 := hl' bs (by omega) fun x hx => by have := h3 x hx; omega
    have a4 := hl' cs (by omega) fun x hx => by have := h4 x hx; omega
    simp only [length_code_prod, length_code_nat, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one, ← show K = Q.eval X from rfl]
      at *
    nlinarith
  have hs := hstate.comp hD
  have hlook : ∀ {key out : ℕ × ℕ → ℕ} {l : W → List (ℕ × ℕ)}, IsPolyTimeFun key →
      IsPolyTimeFun out → IsPolyTimeFun l →
      IsPolyTimeFun fun p : W × ℕ => lookup key out (l p.1) p.2 :=
      fun {key out l} hkey hout hl => by
    have hh := ((hl.comp id.fst).filter (p := fun (q : W × ℕ) e => decide (key e = q.2))
      ((hkey.comp id.snd).beq id.fst.snd)).head?
    refine (hh.isSome.bite (hout.comp (hh.getD (const (0, 0)))) (const 0)).congr fun p => ?_
    simp only [lookup]
    rcases List.head? _ <;> simp
  exact ((((const 4).mul hD.fst).listRange.map
      (g := fun w (j : ℕ) => (greedyState (D w)).2.1.idxOf j)
      ((hs.snd.fst.comp id.fst).idxOf id.snd))).pair
    ((hD.fst.listRange.map (g := fun w => lookup (·.1 / 4) (·.1 % 4) (greedyState (D w)).2.2.1)
        (hlook (id.fst.natDiv (const 4)) (id.fst.mod (const 4)) hs.snd.snd.fst)).pair
      ((hD.fst.listRange.map (g := fun w => lookup (·.1 / 4) Prod.snd (greedyState (D w)).2.2.1)
          (hlook (id.fst.natDiv (const 4)) id.snd hs.snd.snd.fst)).pair
        (((const 4).mul hD.fst).listRange.map
          (g := fun w => lookup Prod.fst Prod.snd (greedyState (D w)).2.2.2.1)
          (hlook id.fst id.snd hs.snd.snd.snd.fst))))

end IsPolyTimeFun

open LayoutTable

/-- The tables of the greedy layout of the code in a string, with its crossings and partners. -/
def greedyInput (x : Word) : LayoutTable.Input :=
  layoutInput x (LayoutTable.greedy (crossingsIn x, partnersIn x))

/-- The runs of the code in a string. -/
def runsIn (x : Word) : List RunTube.Run :=
  bif decide (crossingsIn x = 0) then
    [((0, 0, 0), (1, 0, 0)), ((1, 0, 0), (1, 1, 0)), ((1, 1, 0), (0, 1, 0)),
      ((0, 1, 0), (0, 0, 0))]
  else (List.range (16 * crossingsIn x)).map fun k =>
    (LayoutTable.corner (greedyInput x) k, LayoutTable.corner (greedyInput x) (k + 1))

/-- A bound on the coordinates of these runs. -/
def runsBound (x : Word) : ℕ :=
  LayoutTable.span (greedyInput x)

/-- The tables and the data of a string are computed in polynomial time. -/
theorem isPolyTimeFun_greedyInput : IsPolyTimeFun greedyInput :=
  isPolyTimeFun_crossingsIn.pair (isPolyTimeFun_partnersIn.pair
    (IsPolyTimeFun.layoutGreedy (isPolyTimeFun_crossingsIn.pair isPolyTimeFun_partnersIn)))

/-- The runs are computed in polynomial time. -/
theorem isPolyTimeFun_runsIn : IsPolyTimeFun runsIn := by
  open IsPolyTimeFun in
  exact (isPolyTimeFun_crossingsIn.beq (const 0)).bite (const _)
    (((const 16).mul isPolyTimeFun_crossingsIn).listRange.map
      (g := fun x (k : ℕ) => (LayoutTable.corner (greedyInput x) k,
        LayoutTable.corner (greedyInput x) (k + 1)))
      ((layoutCorner (isPolyTimeFun_greedyInput.comp id.fst) id.snd).pair
        (layoutCorner (isPolyTimeFun_greedyInput.comp id.fst) id.snd.succ)))

/-- The bound is computed in polynomial time. -/
theorem isPolyTimeFun_runsBound : IsPolyTimeFun runsBound :=
  IsPolyTimeFun.layoutSpan isPolyTimeFun_greedyInput

/-- The bound holds. -/
theorem natAbs_runsIn_le {x : Word} {r : RunTube.Run} (hr : r ∈ runsIn x) {v : ℤ × ℤ × ℤ}
    (hv : v = r.1 ∨ v = r.2) :
    v.1.natAbs ≤ runsBound x ∧ v.2.1.natAbs ≤ runsBound x ∧ v.2.2.natAbs ≤ runsBound x := by
  have hs : 16 ≤ runsBound x := by simp [runsBound, LayoutTable.span]
  rw [runsIn, Bool.cond_decide] at hr
  split_ifs at hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl <;> simp <;> omega
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr
    have a := LayoutTable.abs_corner_le (greedyInput x) k
    have b := LayoutTable.abs_corner_le (greedyInput x) (k + 1)
    simp only [runsBound, abs_le] at a b ⊢
    rcases hv with rfl | rfl <;> dsimp only <;> omega

/-- The runs of a code are those of its greedy layout. -/
theorem runsIn_code (D : UnorientedDiagram) : runsIn ⟨D.code⟩ = D.layoutRuns := by
  have h := layoutInput_code D default
  simp only [layoutInput, Prod.mk.injEq] at h
  rw [runsIn, greedyInput, layoutInput_code, h.1, h.2.1, Bool.cond_decide, layoutRuns]
  by_cases hn : 0 < D.numCrossings
  · rw [if_neg (by omega), dif_pos hn, Layout.runs]
    have hc : ∀ t k, LayoutTable.corner (D.numCrossings, edgeTable D, t) k =
        (toLayout D t).corner (⟨0, hn⟩, 0) k := fun t k => by
      simp [LayoutTable.corner, Layout.corner, visit_eq t hn, passageVertex_eq]
    simp only [hc, toLayout_greedy]
  · rw [if_pos (by omega), dif_neg hn]
    rfl

end Canon.Complexity
