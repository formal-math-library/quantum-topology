/-
The tests of a purge on codes, in polynomial time.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeCodesPolyTime
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeTests

/-!
# The tests of a purge in polynomial time

The chains and plates are tested on listed codes. The numbers of a part of the bundle come from the
census and from the edges at its ports and plates, which are followed as long as the bound on
edges allows, and the codes met there are small.

## Main results

* `CompressedPattern.polyTime_groupEuler`, `CompressedPattern.polyTime_groupMarks`,
  `CompressedPattern.polyTime_isBundledLeaf`, `CompressedPattern.polyTime_isDroppableGroup`.
* `CompressedPattern.polyTime_nodeTable`, `CompressedPattern.polyTime_isNode`.
-/

namespace NormalSurfaces.Knottedness

open OrbitCount Complexity Complexity.PCode

attribute [local instance] intCode

variable {γ α : Type} [PCode γ] [PCode α]

/-- The sides of the plate of a side are listed in polynomial time. -/
theorem polyTime_plateSides {rows : γ → List (Option α × ℕ × Bool)} {i : γ → ℕ}
    (hrows : PolyTime rows) (hi : PolyTime i) :
    PolyTime fun c => plateSides (rows c) (i c) := by
  obtain ⟨q, hq⟩ := exists_size_le (hi.add (polyTime_listSum (PolyTime.map
    (g := fun (_ : γ) (r : Option α × ℕ × Bool) => r.2.1) PolyTime.snd'.snd.fst hrows)))
  have hsucc : PolyTime fun p : γ × ℕ => ((rows p.1)[p.2]?).elim [] fun r => [r.2.1] :=
    polyTime_optionElim (g := fun (_ : γ × ℕ) (r : Option α × ℕ × Bool) => [r.2.1])
      (PolyTime.snd'.snd.fst.cons (polyTime_const []))
      (polyTime_getElem? (hrows.comp PolyTime.fst') PolyTime.snd') (polyTime_const [])
  refine polyTime_closeList (PolyTime.natEq PolyTime.fst' PolyTime.snd') hsucc hrows.length
    (hi.cons (polyTime_const [])) q fun c b hb => hq c b ?_
  obtain ⟨s, hs, hr⟩ := hb
  cases hr.cases_tail with
  | inl h => exact h ▸ (List.mem_singleton.1 hs).le.trans (Nat.le_add_right _ _)
  | inr h =>
    obtain ⟨x, -, hx⟩ := h
    cases hr' : (rows c)[x]? with
    | none => simp [hr'] at hx
    | some r =>
      simp only [hr', Option.elim_some, List.mem_singleton] at hx
      subst hx
      exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem (f := fun r : Option α × ℕ × Bool => r.2.1)
          (List.mem_of_getElem? hr'))).trans (Nat.le_add_left _ _)

/-- The sides of the plates glued at selected darts are listed in polynomial time. -/
theorem polyTime_sidesInto {rows : γ → List (Option α × ℕ × Bool)} {sel : γ → α → Bool}
    (hrows : PolyTime rows) (hsel : PolyTime fun p : γ × α => sel p.1 p.2) :
    PolyTime fun c => sidesInto (rows c) (sel c) := by
  have hglued : PolyTime fun q : (γ × ℕ) × ℕ =>
      ((rows q.1.1)[q.2]?).elim false fun r => r.1.elim false (sel q.1.1) := by
    refine polyTime_optionElim
      (g := fun (q : (γ × ℕ) × ℕ) (r : Option α × ℕ × Bool) => r.1.elim false (sel q.1.1))
      ?_ (polyTime_getElem? (hrows.comp PolyTime.fst'.fst) PolyTime.snd') (polyTime_const false)
    exact polyTime_optionElim
      (g := fun (p : ((γ × ℕ) × ℕ) × (Option α × ℕ × Bool)) a => sel p.1.1.1 a)
      (hsel.comp (PolyTime.fst'.fst.fst.fst.prodMk PolyTime.snd')) PolyTime.snd'.fst
      (polyTime_const false)
  exact PolyTime.filter
    (p := fun c i => (plateSides (rows c) i).any fun k =>
      ((rows c)[k]?).elim false fun r => r.1.elim false (sel c))
    (polyTime_listAny hglued (polyTime_plateSides (hrows.comp PolyTime.fst') PolyTime.snd'))
    (PolyTime.listRange hrows.length)

/-- The codes of the darts of listed plates are written in polynomial time. -/
theorem polyTime_plateDartCodes {sides : γ → List ℕ} (hs : PolyTime sides) :
    PolyTime fun c => plateDartCodes (α := α) (sides c) :=
  PolyTime.flatMap
    (g := fun (_ : γ) i => (List.finRange 6).map fun k => ((none : Option α), i, k))
    (PolyTime.map (g := fun (p : γ × ℕ) (k : Fin 6) => ((none : Option α), p.2, k))
      ((polyTime_const none).prodMk (PolyTime.fst'.snd.prodMk PolyTime.snd'))
      (polyTime_const (List.finRange 6))) hs

/-- The classes met by a list are counted in polynomial time. -/
theorem polyTime_classesCount [DecidableEq α]
    (heq : PolyTime fun p : α × α => decide (p.1 = p.2)) {cls : γ → α → List α} {l : γ → List α}
    (hcls : PolyTime fun p : γ × α => cls p.1 p.2) (hl : PolyTime l) :
    PolyTime fun c => classesCount (cls c) (l c) := by
  have hbefore : PolyTime fun p : γ × α => (l p.1).take ((l p.1).idxOf p.2) :=
    polyTime_takeNat (hl.comp PolyTime.fst')
      (polyTime_idxOf heq (hl.comp PolyTime.fst') PolyTime.snd')
  have hmem : PolyTime fun q : (γ × α) × α => decide (q.2 ∈ cls q.1.1 q.1.2) :=
    polyTime_decideMem heq (hcls.comp PolyTime.fst') PolyTime.snd'
  exact (PolyTime.filter
    (p := fun c x => !((l c).take ((l c).idxOf x)).any fun y => decide (y ∈ cls c x))
    (polyTime_listAny (p := fun (p : γ × α) y => decide (y ∈ cls p.1 p.2)) hmem hbefore).bnot
    hl).natLength

namespace CodeMaps

/-- The codes met along the edges at computed seeds are small. -/
def HasSmallEdges (M : γ → CodeMaps α) : Prop :=
  ∀ {δ : Type} [PCode δ] {k : δ → γ} {S : δ → List α}, PolyTime k → PolyTime S →
    ∃ q : Polynomial ℕ, ∀ d u,
      IsReached (fun x => [(M (k d)).flip x, (M (k d)).glue x]) (S d) u → size u ≤ q.eval (size d)

namespace IsPolyTime

variable [DecidableEq α] {M : γ → CodeMaps α} (hM : IsPolyTime M)
  (heq : PolyTime fun p : α × α => decide (p.1 = p.2))
  {rows : γ → List (Option α × ℕ × Bool)} {inKept : γ → α → Bool}
include hM heq

omit heq [DecidableEq α] in
/-- The darts at the sides of plates are listed in polynomial time. -/
theorem corners (hrows : PolyTime rows) : PolyTime fun c => (M c).corners (rows c) :=
  polyTime_filterMap (g := fun (_ : γ) (o : Option α) => id o) PolyTime.snd'
    (PlateMaps.polyTime_cornerList hM.next
      (PolyTime.map (g := fun (_ : γ) (r : Option α × ℕ × Bool) => r.1) PolyTime.snd'.fst hrows))

/-- Whether plates may be glued into kept darts is decided in polynomial time. -/
theorem isPlating (hrows : PolyTime rows) (hkept : PolyTime fun p : γ × α => inKept p.1 p.2) :
    PolyTime fun c => (M c).isPlating (rows c) (inKept c) := by
  have hquad : PolyTime fun p : γ × α => (M p.1).isQuad p.2 :=
    IsPolyTime.isQuad (M := fun p : γ × α => M p.1)
      ⟨hM.rot.comp (PolyTime.fst'.fst.prodMk PolyTime.snd'),
        hM.flip.comp (PolyTime.fst'.fst.prodMk PolyTime.snd'),
        hM.glue.comp (PolyTime.fst'.fst.prodMk PolyTime.snd'),
        hM.kind.comp (PolyTime.fst'.fst.prodMk PolyTime.snd'),
        hM.mark.comp (PolyTime.fst'.fst.prodMk PolyTime.snd')⟩ heq PolyTime.snd'
  have hglued : PolyTime fun p : γ × α => decide ((M p.1).kind p.2 = 0) :=
    (PolyTime.of_fin fun k : Fin 3 => decide (k = 0)).comp hM.kind
  have hsides : PolyTime fun c => (rows c).filterMap Prod.fst :=
    polyTime_filterMap (g := fun (_ : γ) (r : Option α × ℕ × Bool) => r.1) PolyTime.snd'.fst hrows
  exact ((polyTime_decideNodup heq (hM.corners hrows)).band
    (PolyTime.all (p := fun c a => (M c).isQuad a && decide ((M c).kind a = 0) && inKept c a)
      ((hquad.band hglued).band hkept) hsides)).band
    (PolyTime.all (p := fun c a => !(M c).mark a && !inKept c ((M c).glue a))
      (hM.mark.bnot.band (hkept.comp (PolyTime.fst'.prodMk hM.glue)).bnot) (hM.corners hrows))

/-- Whether listed darts are closed but at corners is decided in polynomial time. -/
theorem isClosedOn {L corners : γ → List α} (hL : PolyTime L)
    (hkept : PolyTime fun p : γ × α => inKept p.1 p.2) (hc : PolyTime corners) :
    PolyTime fun c => (M c).isClosedOn (L c) (inKept c) (corners c) :=
  PolyTime.all
    (p := fun c a => inKept c ((M c).rot a) && inKept c ((M c).flip a) &&
      (inKept c ((M c).glue a) || decide (a ∈ corners c)))
    (((hkept.comp (PolyTime.fst'.prodMk hM.rot)).band
      (hkept.comp (PolyTime.fst'.prodMk hM.flip))).band
      (PolyTime.bor (hkept.comp (PolyTime.fst'.prodMk hM.glue))
        (polyTime_decideMem heq (hc.comp PolyTime.fst') PolyTime.snd'))) hL

/-- **Whether regions make an outer chain is decided in polynomial time.** -/
theorem isChain {bound : γ → ℕ} {out : γ → List α} {closed : γ → Bool}
    (hmate : PolyTime fun p : γ × α => (M p.1).mate (bound p.1) p.2) (hout : PolyTime out)
    (hclosed : PolyTime closed) :
    PolyTime fun c => (M c).isChain (bound c) (out c) (closed c) := by
  have next : ∀ {δ : Type} [PCode δ] {k : δ → γ} {x : δ → α}, PolyTime k → PolyTime x →
      PolyTime fun d => (M (k d)).next (x d) := fun hk hx => hM.next.comp (hk.prodMk hx)
  have mark : ∀ {δ : Type} [PCode δ] {k : δ → γ} {x : δ → α}, PolyTime k → PolyTime x →
      PolyTime fun d => (M (k d)).mark (x d) := fun hk hx => hM.mark.comp (hk.prodMk hx)
  have last : ∀ {δ : Type} [PCode δ] {k : δ → γ} {x y : δ → α}, PolyTime k → PolyTime x →
      PolyTime y → PolyTime fun d => decide ((M (k d)).mate (bound (k d))
        ((M (k d)).next ((M (k d)).next ((M (k d)).next (x d)))) = (M (k d)).next (y d)) :=
    fun hk hx hy => heq.comp ((hmate.comp (hk.prodMk (next hk (next hk (next hk hx))))).prodMk
      (next hk hy))
  have hk : PolyTime fun p : γ × α => p.1 := PolyTime.fst'
  have hx : PolyTime fun p : γ × α => p.2 := PolyTime.snd'
  have hquad : PolyTime fun c => (out c).flatMap (M c).quad :=
    PolyTime.flatMap (g := fun c a => (M c).quad a)
      (hx.cons ((next hk hx).cons ((next hk (next hk hx)).cons
        ((next hk (next hk (next hk hx))).cons (polyTime_const []))))) hout
  have hfour : PolyTime fun p : γ × α => (M p.1).isQuad p.2 :=
    heq.comp ((next hk (next hk (next hk (next hk hx)))).prodMk hx)
  have hlake : PolyTime fun p : γ × α => decide ((M p.1).kind p.2 = 1) :=
    (PolyTime.of_fin fun k : Fin 3 => decide (k = 1)).comp hM.kind
  have hpair : PolyTime fun p : γ × α × α => !(M p.1).mark ((M p.1).next p.2.2) &&
      decide ((M p.1).mate (bound p.1) ((M p.1).next ((M p.1).next ((M p.1).next p.2.1))) =
        (M p.1).next p.2.2) :=
    (mark PolyTime.fst' (next PolyTime.fst' PolyTime.snd'.snd)).bnot.band
      (last PolyTime.fst' PolyTime.snd'.fst PolyTime.snd'.snd)
  have hk₂ : PolyTime fun p : (γ × α) × α => p.1.1 := PolyTime.fst'.fst
  have hends : PolyTime fun c => (out c).head?.elim true fun a =>
      (out c).getLast?.elim true fun z =>
        bif closed c then !(M c).mark ((M c).next a) &&
            decide ((M c).mate (bound c) ((M c).next ((M c).next ((M c).next z))) = (M c).next a)
          else (M c).mark ((M c).next a) &&
            (M c).mark ((M c).next ((M c).next ((M c).next z))) := by
    refine polyTime_optionElim
      (g := fun c a => (out c).getLast?.elim true fun z =>
        bif closed c then !(M c).mark ((M c).next a) &&
            decide ((M c).mate (bound c) ((M c).next ((M c).next ((M c).next z))) = (M c).next a)
          else (M c).mark ((M c).next a) &&
            (M c).mark ((M c).next ((M c).next ((M c).next z)))) ?_ hout.head? (polyTime_const true)
    refine polyTime_optionElim
      (g := fun (p : γ × α) z => bif closed p.1 then !(M p.1).mark ((M p.1).next p.2) &&
            decide ((M p.1).mate (bound p.1) ((M p.1).next ((M p.1).next ((M p.1).next z))) =
              (M p.1).next p.2)
          else (M p.1).mark ((M p.1).next p.2) &&
            (M p.1).mark ((M p.1).next ((M p.1).next ((M p.1).next z)))) ?_
      (((hout.comp PolyTime.fst').reverse.head?).congr fun p => List.head?_reverse)
      (polyTime_const true)
    exact PolyTime.bif (hclosed.comp hk₂)
      ((mark hk₂ (next hk₂ PolyTime.fst'.snd)).bnot.band
        (last hk₂ PolyTime.snd' PolyTime.fst'.snd))
      ((mark hk₂ (next hk₂ PolyTime.fst'.snd)).band
        (mark hk₂ (next hk₂ (next hk₂ (next hk₂ PolyTime.snd')))))
  exact (((hout.isEmpty.bnot.band (polyTime_decideNodup heq hquad)).band
    (PolyTime.all
      (p := fun c o => decide ((M c).kind o = 1) && (M c).isQuad o && (M c).mark o &&
        (M c).mark ((M c).next ((M c).next o)))
      (((hlake.band hfour).band hM.mark).band (mark hk (next hk (next hk hx)))) hout)).band
    (PolyTime.all (p := fun c (p : α × α) => !(M c).mark ((M c).next p.2) &&
      decide ((M c).mate (bound c) ((M c).next ((M c).next ((M c).next p.1))) = (M c).next p.2))
      hpair (PolyTime.zip hout hout.tail))).band hends

end IsPolyTime

end CodeMaps

namespace CompressedPattern

variable {m : γ → CompressedPattern} {group : γ → List ℕ} {a : γ → CutCode}
  {rows : γ → List (Option CutCode × ℕ × Bool)} {M : γ → CodeMaps (PlateCode CutCode)}

/-- The census entries of a group are found in polynomial time. -/
theorem polyTime_groupEntries (hm : PolyTime m) (hg : PolyTime group) :
    PolyTime fun c => (m c).groupEntries (group c) :=
  PolyTime.filter (p := fun c e => ((m c).entryPorts e).any fun j => decide (j ∈ group c))
    (polyTime_listAny (p := fun (p : γ × (ℕ × ℕ × ℕ × ℤ)) j => decide (j ∈ group p.1))
      (polyTime_natMem (hg.comp PolyTime.fst'.fst) PolyTime.snd')
      (polyTime_entryPorts (hm.comp PolyTime.fst') PolyTime.snd')) (polyTime_portEntries hm)

/-- Whether a receiving dart belongs to a group is decided in polynomial time. -/
theorem polyTime_isInGroup (hm : PolyTime m) (hg : PolyTime group) (ha : PolyTime a) :
    PolyTime fun c => (m c).isInGroup (group c) (a c) :=
  ((polyTime_inCore hm ha).bnot.band (polyTime_decide_sort 1 ha)).band
    (polyTime_natMem hg (polyTime_portAt hm ha))

/-- The ports at the plates are listed in polynomial time. -/
theorem polyTime_platePorts (hm : PolyTime m) (hrows : PolyTime rows) :
    PolyTime fun c => (m c).platePorts (rows c) := by
  have hrecv : PolyTime fun p : γ × ℕ => (plateSides (rows p.1) p.2).filterMap fun k =>
      ((rows p.1)[k]?).elim none fun r => r.1 :=
    polyTime_filterMap (g := fun (p : γ × ℕ) k => ((rows p.1)[k]?).elim none fun r => r.1)
      (polyTime_optionElim
        (g := fun (_ : (γ × ℕ) × ℕ) (r : Option CutCode × ℕ × Bool) => r.1) PolyTime.snd'.fst
        (polyTime_getElem? (hrows.comp PolyTime.fst'.fst) PolyTime.snd') (polyTime_const none))
      (polyTime_plateSides (hrows.comp PolyTime.fst') PolyTime.snd')
  have hfil := PolyTime.filter (p := fun (p : γ × ℕ) a => !(m p.1).inCore a)
    (polyTime_inCore (hm.comp PolyTime.fst'.fst) PolyTime.snd').bnot hrecv
  exact PolyTime.map
    (g := fun c i => (((plateSides (rows c) i).filterMap fun k =>
      ((rows c)[k]?).elim none fun r => r.1).filter fun a => !(m c).inCore a).map (m c).portAt)
    (PolyTime.map (g := fun (p : γ × ℕ) a => (m p.1).portAt a)
      (polyTime_portAt (hm.comp PolyTime.fst'.fst) PolyTime.snd') hfil)
    (PolyTime.listRange hrows.length)

/-- **The ports joined through plates are found in polynomial time.** -/
theorem polyTime_joinedGroup {j : γ → ℕ} (hm : PolyTime m) (hrows : PolyTime rows)
    (hj : PolyTime j) : PolyTime fun c => (m c).joinedGroup (rows c) (j c) := by
  have hL : PolyTime fun c =>
      (m c).portEntries.map (m c).entryPorts ++ (m c).platePorts (rows c) :=
    (PolyTime.map (g := fun c e => (m c).entryPorts e)
      (polyTime_entryPorts (hm.comp PolyTime.fst') PolyTime.snd') (polyTime_portEntries hm)).append
      (polyTime_platePorts hm hrows)
  obtain ⟨q, hq⟩ := exists_size_le (hj.add (polyTime_portGaps hm).natLength)
  refine polyTime_closeList (PolyTime.natEq PolyTime.fst' PolyTime.snd')
    ((PolyTime.flatMap (g := fun (_ : γ × ℕ) (l : List ℕ) => l) PolyTime.snd'
      (PolyTime.filter (p := fun (p : γ × ℕ) l => decide (p.2 ∈ l))
        (polyTime_natMem PolyTime.snd'
          PolyTime.fst'.snd) (hL.comp PolyTime.fst'))).congr fun p => List.flatMap_id')
    (((polyTime_portGaps hm).length.append (polyTime_const [()])).congr fun c =>
      List.replicate_succ'.symm) (hj.cons (polyTime_const [])) q fun c b hb => hq c b ?_
  obtain ⟨s, hs, hr⟩ := hb
  cases hr.cases_tail with
  | inl h => exact h ▸ (List.mem_singleton.1 hs).le.trans (Nat.le_add_right _ _)
  | inr h =>
    obtain ⟨x, -, hx⟩ := h
    refine le_trans ?_ (Nat.le_add_left _ _)
    obtain ⟨l, hl, hbl⟩ := List.mem_flatten.1 hx
    rcases List.mem_append.1 (List.mem_filter.1 hl).1 with hl' | hl'
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hl'
      exact (List.mem_range.1 (List.mem_filter.1 hbl).1).le
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl'
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hbl
      exact List.idxOf_le_length

/-- The verticals at the ports and plates of a group are listed in polynomial time. -/
theorem polyTime_groupSeeds (hm : PolyTime m) (hrows : PolyTime rows) (hg : PolyTime group) :
    PolyTime fun c => (m c).groupSeeds (rows c) (group c) := by
  have hports : PolyTime fun c => (group c).filterMap fun j => (m c).portGaps[j]? :=
    polyTime_filterMap (g := fun c j => (m c).portGaps[j]?)
      (polyTime_getElem? ((polyTime_portGaps hm).comp PolyTime.fst') PolyTime.snd') hg
  have hsel : PolyTime fun p : γ × CutCode => (m p.1).isInGroup (group p.1) p.2 :=
    polyTime_isInGroup (hm.comp PolyTime.fst') (hg.comp PolyTime.fst') PolyTime.snd'
  exact (PolyTime.map
    (g := fun (_ : γ) (g : ℕ × ℕ) => ((some ((0 : Fin 3), g), 0, 0) : PlateCode CutCode))
    ((polyTime_optionSome ((polyTime_const 0).prodMk PolyTime.snd')).prodMk (polyTime_const (0, 0)))
    hports).append
    (PolyTime.flatMap
      (g := fun (_ : γ) i => ([(none, i, 1), (none, i, 3)] : List (PlateCode CutCode)))
      (((polyTime_const none).prodMk (PolyTime.snd'.prodMk (polyTime_const 1))).cons
        (((polyTime_const none).prodMk (PolyTime.snd'.prodMk (polyTime_const 3))).cons
          (polyTime_const [])))
      (polyTime_sidesInto hrows hsel))

/-- The verticals in the classes at a group are found in polynomial time. -/
theorem polyTime_touched (hm : PolyTime m) (hM : CodeMaps.IsPolyTime M)
    (hsmall : CodeMaps.HasSmallEdges M) (hrows : PolyTime rows) (hg : PolyTime group) :
    PolyTime fun c => (m c).touched (M c) (rows c) (group c) := by
  have hseeds := polyTime_groupSeeds hm hrows hg
  obtain ⟨q, hq⟩ := hsmall (polyTime_id (α := γ)) hseeds
  have hbound : PolyTime fun c => List.replicate
      (((m c).groupSeeds (rows c) (group c)).length * (m c).edgeBound (rows c)) () :=
    (PolyTime.flatMap (g := fun c (_ : PlateCode CutCode) =>
      List.replicate ((m c).edgeBound (rows c)) ())
      ((polyTime_edgeBound hm hrows).comp PolyTime.fst') hseeds).congr fun c =>
        List.eq_replicate_iff.2 ⟨by simp [List.length_flatMap], fun _ _ => rfl⟩
  have key := @polyTime_closeList γ (PlateCode CutCode) _ _ _
    (polyTime_plateCodeEq polyTime_cutCodeEq) (fun c x => [(M c).flip x, (M c).glue x])
    (fun c => ((m c).groupSeeds (rows c) (group c)).length * (m c).edgeBound (rows c))
    (fun c => (m c).groupSeeds (rows c) (group c))
    (hM.flip.cons (hM.glue.cons (polyTime_const []))) hbound hseeds q
  exact key hq

/-- The runs of gaps at edges are listed in polynomial time. -/
theorem polyTime_runList {g : γ → ℕ × ℕ} (hm : PolyTime m) (hg : PolyTime g) :
    PolyTime fun c => (m c).runList (g c) := by
  have hm' : PolyTime fun p : γ × (ℕ × ℕ) => m p.1 := hm.comp PolyTime.fst'
  obtain ⟨q, hq⟩ := exists_size_le (((polyTime_writtenBound hm).add hg.fst).add hg.snd)
  refine polyTime_closeList polyTime_placeEq
    ((polyTime_flipPlace hm' PolyTime.snd').cons
      ((polyTime_glueInCode hm' ((polyTime_bundleExclusion hm).comp PolyTime.fst')
        PolyTime.snd').cons (polyTime_const [])))
    ((polyTime_table hm).length.append (polyTime_const [()]) |>.congr fun c => by
      simp [← List.replicate_succ'])
    (hg.cons (polyTime_const [])) (2 * q) fun c b hb => ?_
  have hb' : b.1 ≤ (m c).writtenBound + (g c).1 + (g c).2 ∧
      b.2 ≤ (m c).writtenBound + (g c).1 + (g c).2 := by
    obtain ⟨s, hs, hr⟩ := hb
    obtain rfl := List.mem_singleton.1 hs
    induction hr with
    | refl => omega
    | @tail x y _ hy ih =>
      have := (m c).at_le_writtenBound x.1
      have := (m c).countAt_le_writtenBound x.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · simp only [flipPlace]
        omega
      · rw [glueInCode]
        split_ifs
        · dsimp only
          omega
        · exact ih
  have := hq c b.1 hb'.1
  have := hq c b.2 hb'.2
  simp only [size_prod, Polynomial.eval_mul, Polynomial.eval_ofNat]
  omega

variable (hm : PolyTime m) (hM : CodeMaps.IsPolyTime M) (hsmall : CodeMaps.HasSmallEdges M)
  (hrows : PolyTime rows) (hg : PolyTime group)
include hm hM hsmall hrows hg

/-- **The Euler characteristic of a part of the bundle is computed in polynomial time.** -/
theorem polyTime_groupEuler :
    PolyTime fun c => (m c).groupEuler (M c) (rows c) (group c) := by
  have hsides : PolyTime fun c => sidesInto (rows c) ((m c).isInGroup (group c)) :=
    polyTime_sidesInto hrows
      (polyTime_isInGroup (hm.comp PolyTime.fst') (hg.comp PolyTime.fst') PolyTime.snd')
  have htouched := polyTime_touched hm hM hsmall hrows hg
  have hcells : PolyTime fun c => classesCount (plateSides (rows c))
      (sidesInto (rows c) ((m c).isInGroup (group c))) :=
    polyTime_classesCount (PolyTime.natEq PolyTime.fst' PolyTime.snd')
      (cls := fun c => plateSides (rows c))
      (polyTime_plateSides (hrows.comp PolyTime.fst') PolyTime.snd') hsides
  have hlakes : PolyTime fun c =>
      ((sidesInto (rows c) ((m c).isInGroup (group c))).filter fun i =>
        ((rows c)[i]?).elim false fun r => r.1.isNone).length :=
    (PolyTime.filter (p := fun c i => ((rows c)[i]?).elim false fun r => r.1.isNone)
      (polyTime_optionElim (g := fun (_ : γ × ℕ) (r : Option CutCode × ℕ × Bool) => r.1.isNone)
        (PlateMaps.polyTime_isNone PolyTime.snd'.fst)
        (polyTime_getElem? (hrows.comp PolyTime.fst') PolyTime.snd') (polyTime_const false))
      hsides).natLength
  have hedges : PolyTime fun p : γ × PlateCode CutCode =>
      (M p.1).edgeList ((m p.1).edgeBound (rows p.1)) p.2 := by
    obtain ⟨q, hq⟩ := hsmall (k := fun p : γ × PlateCode CutCode => p.1) PolyTime.fst'
      (PolyTime.snd'.cons (polyTime_const []))
    have key := @polyTime_closeList (γ × PlateCode CutCode) (PlateCode CutCode) _ _ _
      (polyTime_plateCodeEq polyTime_cutCodeEq)
      (fun p x => [(M p.1).flip x, (M p.1).glue x])
      (fun p => (m p.1).edgeBound (rows p.1)) (fun p => [p.2])
      ((hM.flip.comp (PolyTime.fst'.fst.prodMk PolyTime.snd')).cons
        ((hM.glue.comp (PolyTime.fst'.fst.prodMk PolyTime.snd')).cons (polyTime_const [])))
      ((polyTime_edgeBound hm hrows).comp PolyTime.fst')
      (PolyTime.snd'.cons (polyTime_const [])) q
    exact key hq
  have hverticals : PolyTime fun c => classesCount ((M c).edgeList ((m c).edgeBound (rows c)))
      ((m c).touched (M c) (rows c) (group c)) :=
    polyTime_classesCount (polyTime_plateCodeEq polyTime_cutCodeEq)
      (cls := fun c => (M c).edgeList ((m c).edgeBound (rows c))) hedges htouched
  have hruns : PolyTime fun c => classesCount (m c).runList
      (((m c).touched (M c) (rows c) (group c)).filterMap fun u => u.1.map Prod.snd) :=
    polyTime_classesCount polyTime_placeEq (cls := fun c => (m c).runList)
      (polyTime_runList (hm.comp PolyTime.fst') PolyTime.snd')
      (polyTime_filterMap (g := fun (_ : γ) (u : PlateCode CutCode) => u.1.map Prod.snd)
        (polyTime_optionMap (g := fun (_ : γ × PlateCode CutCode) (b : CutCode) => b.2)
          PolyTime.snd'.snd PolyTime.snd'.fst) htouched)
  have hsum : PolyTime fun c =>
      (((m c).groupEntries (group c)).map fun e => (e.1 : ℤ) * e.2.2.2).sum :=
    polyTime_intSum (PolyTime.map (g := fun (_ : γ) (e : ℕ × ℕ × ℕ × ℤ) => (e.1 : ℤ) * e.2.2.2)
      ((polyTime_intSMul PolyTime.snd'.fst PolyTime.snd'.snd.snd.snd).congr fun p =>
        nsmul_eq_mul _ _) (polyTime_groupEntries hm hg))
  have hcast : ∀ {f : γ → ℕ}, PolyTime f → PolyTime fun c => (f c : ℤ) := fun hf =>
    (polyTime_intNatDiff hf (polyTime_const 0)).congr fun _ => by simp
  exact (polyTime_intAdd (polyTime_intAdd (polyTime_intAdd (polyTime_intAdd hsum (hcast hcells))
    (polyTime_intNeg (hcast hlakes))) (hcast hverticals))
    (polyTime_intNeg (hcast hruns))).congr fun c => by simp [groupEuler, sub_eq_add_neg]

/-- **The marked verticals of a part of the bundle are counted in polynomial time.** -/
theorem polyTime_groupMarks :
    PolyTime fun c => (m c).groupMarks (M c) (rows c) (group c) := by
  have htouched := polyTime_touched hm hM hsmall hrows hg
  have hsum : PolyTime fun c =>
      ((m c).groupEntries (group c)).map fun e => e.1 * e.2.2.1 :=
    PolyTime.map (g := fun (_ : γ) (e : ℕ × ℕ × ℕ × ℤ) => e.1 * e.2.2.1)
      (PolyTime.snd'.fst.mul PolyTime.snd'.snd.snd.fst) (polyTime_groupEntries hm hg)
  have hnew : PolyTime fun c => (((m c).touched (M c) (rows c) (group c)).filter fun u =>
      decide ((M c).kind u = 1) && (M c).mark u).length :=
    (PolyTime.filter (p := fun c u => decide ((M c).kind u = 1) && (M c).mark u)
      (((PolyTime.of_fin fun k : Fin 3 => decide (k = 1)).comp hM.kind).band hM.mark)
      htouched).natLength
  have hold : PolyTime fun c => (((m c).touched (M c) (rows c) (group c)).filter fun u =>
      u.1.elim false fun a => decide ((m c).kindCode a = 1) && (m c).markCode a).length :=
    (PolyTime.filter
      (p := fun c (u : PlateCode CutCode) =>
        u.1.elim false fun a => decide ((m c).kindCode a = 1) && (m c).markCode a)
      (polyTime_optionElim
        (g := fun (p : γ × PlateCode CutCode) a =>
          decide ((m p.1).kindCode a = 1) && (m p.1).markCode a)
        (((PolyTime.of_fin fun k : Fin 3 => decide (k = 1)).comp
          (polyTime_kindCode (hm.comp PolyTime.fst'.fst) PolyTime.snd')).band
          (polyTime_markCode (hm.comp PolyTime.fst'.fst) PolyTime.snd'))
        PolyTime.snd'.fst (polyTime_const false)) htouched).natLength
  refine (polyTime_intNatDiff ((polyTime_listSum hsum).add hnew) hold).congr fun c => ?_
  unfold groupMarks
  generalize (m c).groupEntries (group c) = es
  generalize (m c).touched (M c) (rows c) (group c) = ts
  rw [Nat.cast_add, Nat.cast_list_sum, List.map_map]
  rfl

/-- Whether the ends of a part are full is decided in polynomial time. -/
theorem polyTime_hasFullGroupEnds :
    PolyTime fun c => (m c).hasFullGroupEnds (M c) (rows c) (group c) :=
  PolyTime.all (p := fun c u => (M c).mark ((M c).next u) == decide ((M c).kind u = 1))
    (polyTime_boolBeq (hM.mark.comp (PolyTime.fst'.prodMk hM.next))
      ((PolyTime.of_fin fun k : Fin 3 => decide (k = 1)).comp hM.kind))
    (polyTime_touched hm hM hsmall hrows hg)

/-- **Whether a part may be dropped is decided in polynomial time.** -/
theorem polyTime_isDroppableGroup :
    PolyTime fun c => (m c).isDroppableGroup (M c) (rows c) (group c) :=
  (polyTime_hasFullGroupEnds hm hM hsmall hrows hg).band
    (PolyTime.bor (polyTime_intLE (polyTime_groupEuler hm hM hsmall hrows hg) (polyTime_const 0))
      ((polyTime_intEq (polyTime_groupEuler hm hM hsmall hrows hg) (polyTime_const 1)).band
        (polyTime_intLE (polyTime_const 8) (polyTime_groupMarks hm hM hsmall hrows hg))))

omit hm hM hsmall hrows hg in
/-- **The codes met along edges of a group with its plates are small.** -/
theorem hasSmallEdges_nodeMaps {inner : γ → List PurgeRecord} {out : γ → List CutCode}
    (hm : PolyTime m) (hinner : PolyTime inner) :
    CodeMaps.HasSmallEdges fun c => (m c).nodeMaps (inner c) (out c) := by
  intro δ _ k S hk hS
  obtain ⟨q, hq⟩ := exists_size_le_plateCode (m := fun d => m (k d))
    (glue := fun d => UnglueMaps.glueCode ((m (k d)).inChain (out (k d))) (m (k d)).glueCode)
    (hm.comp hk) ((polyTime_innerRows hm hinner).comp hk) hS fun d a => by
      cases h : (m (k d)).inChain (out (k d)) a <;> simp [UnglueMaps.glueCode, h]
  refine ⟨q, fun d u hu => hq d u ?_⟩
  simp only [nodeMaps, CodeMaps.plated, CodeMaps.unglued, cutMaps] at hu
  exact hu

section Node

variable {inner : γ → List PurgeRecord} {r : γ → PurgeRecord}

omit hm hM hsmall hrows hg

/-- **Whether a group inside the bundle is a leaf product is decided in polynomial time.** -/
theorem polyTime_isBundledLeaf (hm : PolyTime m) (hr : PolyTime r) :
    PolyTime fun c => (m c).isBundledLeaf (r c) := by
  have hout : PolyTime fun c => (r c).out := hr.snd.fst
  have hgroup := polyTime_recordGroup hm hr
  have hinner : PolyTime fun _ : γ => ([] : List PurgeRecord) := polyTime_const _
  have hrows : PolyTime fun c => (m c).innerRows [] := polyTime_innerRows hm hinner
  have hM := isPolyTime_nodeMaps hm hinner hout
  have hsmall : CodeMaps.HasSmallEdges fun c => (m c).nodeMaps [] (r c).out :=
    @hasSmallEdges_nodeMaps γ _ m (fun _ => []) (fun c => (r c).out) hm hinner
  have hm' : PolyTime fun p : γ × CutCode => m p.1 := hm.comp PolyTime.fst'
  have hsel : PolyTime fun p : γ × CutCode =>
      (m p.1).isInGroup ((m p.1).recordGroup (r p.1)) p.2 :=
    polyTime_isInGroup hm' (hgroup.comp PolyTime.fst') PolyTime.snd'
  have hglue : PolyTime fun p : γ × CutCode => (m p.1).glueCode p.2 :=
    polyTime_glueCode hm' PolyTime.snd'
  have hback : PolyTime fun p : γ × CutCode =>
      decide ((m p.1).glueCode ((m p.1).glueCode p.2) = p.2) :=
    (polyTime_cutCodeEq.comp ((polyTime_glueCode hm' hglue).prodMk PolyTime.snd')).congr
      fun _ => decide_eq_decide.2 Iff.rfl
  have houts : PolyTime fun c => (r c).out.all fun o =>
      (m c).isInGroup ((m c).recordGroup (r c)) o && decide ((m c).kindCode o = 0) &&
        (m c).cutMaps.isQuad o && (m c).inCore ((m c).glueCode o) &&
        decide ((m c).glueCode ((m c).glueCode o) = o) :=
    PolyTime.all
      ((((hsel.band ((PolyTime.of_fin fun k : Fin 3 => decide (k = 0)).comp
        (polyTime_kindCode hm' PolyTime.snd'))).band (polyTime_isQuad hm' PolyTime.snd')).band
        (polyTime_inCore hm' hglue)).band hback) hout
  have hport : PolyTime fun p : γ × ℕ =>
      ((m p.1).portGaps[p.2]?).elim false fun g => (m p.1).inChain (r p.1).out (0, g) := by
    have hchained : PolyTime fun q : (γ × ℕ) × (ℕ × ℕ) =>
        (m q.1.1).inChain (r q.1.1).out (0, q.2) :=
      polyTime_inChain (hm.comp PolyTime.fst'.fst) (hout.comp PolyTime.fst'.fst)
        ((polyTime_const 0).prodMk PolyTime.snd')
    exact polyTime_optionElim (g := fun (p : γ × ℕ) g => (m p.1).inChain (r p.1).out (0, g))
      hchained (polyTime_getElem? ((polyTime_portGaps hm).comp PolyTime.fst') PolyTime.snd')
      (polyTime_const false)
  have hports := PolyTime.all (p := fun c j =>
    ((m c).portGaps[j]?).elim false fun g => (m c).inChain (r c).out (0, g)) hport hgroup
  have hchainList : PolyTime fun c =>
      ((r c).out.map fun o => ((some o, 0, 0) : PlateCode CutCode)) :=
    PolyTime.map (g := fun (_ : γ) o => ((some o, 0, 0) : PlateCode CutCode))
      ((polyTime_optionSome PolyTime.snd').prodMk (polyTime_const (0, 0))) hout
  have hclosed : PolyTime fun c => decide ((r c).lakes = 0) :=
    (PolyTime.of_fin fun k : Fin 3 => decide (k = 0)).comp hr.snd.snd
  have hmate := polyTime_nodeMate hm hinner hout
  have hchain := @CodeMaps.IsPolyTime.isChain γ (PlateCode CutCode) _ _ _
    (fun c => (m c).nodeMaps [] (r c).out) hM (polyTime_plateCodeEq polyTime_cutCodeEq)
    (fun c => (m c).edgeBound ((m c).innerRows [])) _ _ hmate hchainList hclosed
  have hends := polyTime_hasFullGroupEnds hm hM hsmall hrows hgroup
  have heuler := polyTime_intEq (polyTime_groupEuler hm hM hsmall hrows hgroup) (polyTime_const 1)
  have hmarks := polyTime_intEq (polyTime_groupMarks hm hM hsmall hrows hgroup)
    ((PolyTime.of_fin (![0, 4, 6] : Fin 3 → ℤ)).comp hr.snd.snd)
  refine (((((houts.band hports).band hchain).band hends).band heuler).band hmarks).congr
    fun c => ?_
  simp only [isBundledLeaf, PurgeRecord.lakes, innerRows, List.map_nil, plateRows]
  congr

/-- The codes of a group with its plates are listed in polynomial time. -/
theorem polyTime_nodeCodes (hm : PolyTime m) (hinner : PolyTime inner) (hr : PolyTime r) :
    PolyTime fun c => (m c).nodeCodes (inner c) (r c) :=
  (PolyTime.map (g := fun (_ : γ) a => ((some a, 0, 0) : PlateCode CutCode))
    ((polyTime_optionSome PolyTime.snd').prodMk (polyTime_const (0, 0))) hr.fst).append
    (polyTime_plateDartCodes (PolyTime.listRange (polyTime_innerRows hm hinner).length))

/-- **The table of a group with its plates is written in polynomial time.** -/
theorem polyTime_nodeTable (hm : PolyTime m) (hinner : PolyTime inner) (hr : PolyTime r) :
    PolyTime fun c => (m c).nodeTable (inner c) (r c) :=
  have hM := isPolyTime_nodeMaps hm hinner (out := fun c => (r c).out) hr.snd.fst
  DartTable.polyTime_ofCodes (polyTime_plateCodeEq polyTime_cutCodeEq)
    (polyTime_nodeCodes hm hinner hr) hM.rot hM.flip hM.glue hM.kind hM.mark

/-- The places of a chain in that table are listed in polynomial time. -/
theorem polyTime_nodeChain (hm : PolyTime m) (hinner : PolyTime inner) (hr : PolyTime r) :
    PolyTime fun c => (m c).nodeChain (inner c) (r c) :=
  PolyTime.map (g := fun c o => ((m c).nodeCodes (inner c) (r c)).idxOf (some o, 0, 0))
    ((polyTime_idxOf (polyTime_plateCodeEq polyTime_cutCodeEq)
      ((polyTime_nodeCodes hm hinner hr).comp PolyTime.fst')
      ((polyTime_optionSome PolyTime.snd').prodMk (polyTime_const (0, 0)))).congr fun p => by
        unfold List.idxOf
        congr 1
        funext x
        exact Bool.eq_iff_iff.2 (by simp)) hr.snd.fst

/-- **Whether a group outside the bundle makes a complex is decided in polynomial time.** -/
theorem polyTime_isNode (hm : PolyTime m) (hinner : PolyTime inner) (hr : PolyTime r) :
    PolyTime fun c => (m c).isNode (inner c) (r c) := by
  have hnode : PolyTime fun c => (r c).node := hr.fst
  have hout : PolyTime fun c => (r c).out := hr.snd.fst
  have hm' : PolyTime fun p : γ × CutCode => m p.1 := hm.comp PolyTime.fst'
  have hin : PolyTime fun p : γ × CutCode => decide (p.2 ∈ (r p.1).node) :=
    polyTime_codeMem (hnode.comp PolyTime.fst') PolyTime.snd'
  have hU := isPolyTime_unglued hm hout
  have hrows := polyTime_innerRows hm hinner
  exact ((((polyTime_decideNodup polyTime_cutCodeEq hnode).band
    (PolyTime.all (p := fun c a => (m c).inCore a) (polyTime_inCore hm' PolyTime.snd') hnode)).band
    (PolyTime.all
      (p := fun c o => decide (o ∈ (r c).node) && decide ((m c).kindCode o = 0) &&
        (m c).cutMaps.isQuad o && !decide ((m c).glueCode o ∈ (r c).node))
      (((hin.band ((PolyTime.of_fin fun k : Fin 3 => decide (k = 0)).comp
        (polyTime_kindCode hm' PolyTime.snd'))).band (polyTime_isQuad hm' PolyTime.snd')).band
        (hin.comp (PolyTime.fst'.prodMk (polyTime_glueCode hm' PolyTime.snd'))).bnot) hout)).band
    (hU.isPlating polyTime_cutCodeEq hrows hin)).band
    (hU.isClosedOn polyTime_cutCodeEq hnode hin (hU.corners hrows))

end Node

end CompressedPattern

end NormalSurfaces.Knottedness
