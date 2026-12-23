import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Arcs at two saddles

Two saddles of a level curve have four half edges each, and the curve off the saddles joins some
of them in pairs; the others run to ends. Near the double level there are four regular ones, one
for each way of resolving the two saddles.

Give each end two labels. If two opposite regular levels have arcs through both saddles whose two
ends agree in the second label but not in the first, and the other two have such arcs with ends
that agree in the first label, then the first two arcs have the same pair of first labels or the
last two the same pair of second labels.

## Main definitions

* `Canon.GordonLuecke.SaddleJoins.IsThrough`

## Main results

* `Canon.GordonLuecke.SaddleJoins.sym2_eq_or_sym2_eq`
-/

namespace Canon.GordonLuecke

/-- A half edge at one of two saddles: the saddle, and the place of the half edge about it. -/
abbrev HalfEdge := Bool × Fin 4

/-- The half edge that a resolution joins to one at the same saddle: the neighbour on one side in
one resolution and on the other side in the other. -/
def resolve (res : Bool → Bool) (h : HalfEdge) : HalfEdge :=
  (h.1, bif res h.1 then ![3, 2, 1, 0] h.2 else ![1, 0, 3, 2] h.2)

namespace SaddleJoins

variable (next : HalfEdge → Option HalfEdge) (res : Bool → Bool)

/-- The half edges by which the curve of a resolution from a half edge comes into saddles, at most
the given number of them. -/
def follow : ℕ → HalfEdge → List HalfEdge
  | 0, _ => []
  | n + 1, h => h :: ((next (resolve res h)).map (follow n)).getD []

/-- An arc of a resolution from an end to an end that passes both saddles: `s` is the half edge at
which it first comes in and `o` the one at which it last goes out. -/
structure IsThrough (s o : HalfEdge) : Prop where
  next_left : next s = none
  next_right : next o = none
  getLast : (follow next res 4 s).getLast?.map (resolve res) = some o
  passes : ∀ c, ∃ h ∈ follow next res 4 s, h.1 = c

/-- The ways in which arcs through both saddles in the four regions can have their pairs of
ends: two neighbouring regions share a pair, or two opposite ones do, or the pairs of the second
two regions match the ends of the first two. -/
def EndPattern (sW oW sN oN sE oE sS oS : HalfEdge) : Prop :=
  (s(sW, oW) = s(sN, oN) ∨ s(sW, oW) = s(sS, oS) ∨ s(sE, oE) = s(sN, oN) ∨
    s(sE, oE) = s(sS, oS)) ∨
  s(sW, oW) = s(sE, oE) ∨ s(sN, oN) = s(sS, oS) ∨
  (s(sW, sE) = s(sN, oN) ∧ s(oW, oE) = s(sS, oS) ∨
    s(sW, sE) = s(sS, oS) ∧ s(oW, oE) = s(sN, oN) ∨
    s(sW, oE) = s(sN, oN) ∧ s(oW, sE) = s(sS, oS) ∨
    s(sW, oE) = s(sS, oS) ∧ s(oW, sE) = s(sN, oN))

/-! ### The finite check

Half edges are coded by `0, ..., 7` and a way of joining by the list of partners, `8` for none, so
that the kernel works on numerals alone. -/

/-- The code of a half edge. -/
private def code (h : HalfEdge) : ℕ := (bif h.1 then 4 else 0) + h.2

private theorem code_lt (h : HalfEdge) : code h < 8 := by revert h; decide

private theorem code_injective : Function.Injective code := by decide

/-- A resolution on codes: `1` and `3` are the masks of its two values. -/
private def mask (b : Bool) : ℕ := bif b then 3 else 1

/-- The neighbour in a resolution, on codes. -/
private def resolveCode (m₀ m₁ x : ℕ) : ℕ := x ^^^ (bif Nat.blt x 4 then m₀ else m₁)

private theorem code_resolve (h : HalfEdge) :
    code (resolve res h) = resolveCode (mask (res false)) (mask (res true)) (code h) := by
  obtain ⟨c, i⟩ := h
  cases hF : res false <;> cases hT : res true <;> cases c <;> fin_cases i <;>
    simp only [resolve, hF, hT] <;> rfl

/-- The codes of the partners. -/
private def joins : List ℕ :=
  [(false, 0), (false, 1), (false, 2), (false, 3), (true, 0), (true, 1), (true, 2), (true, 3)].map
    fun h => ((next h).map code).getD 8

private theorem joins_getD (h : HalfEdge) :
    (joins next).getD (code h) 8 = ((next h).map code).getD 8 := by
  obtain ⟨c, i⟩ := h
  cases c <;> fin_cases i <;> rfl

/-- The saddle of a half edge as a set of saddles, on codes. -/
private def saddle (x : ℕ) : ℕ := bif Nat.blt x 4 then 1 else 2

/-- The far end of an arc from `x` that has been at the saddles `seen`, if it gets to both. -/
private def farEnd (l : List ℕ) (m₀ m₁ : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | n + 1, seen, x =>
    bif (l.getD (resolveCode m₀ m₁ x) 8).beq 8 then
      bif (seen ||| saddle x).beq 3 then some (resolveCode m₀ m₁ x) else none
    else farEnd l m₀ m₁ n (seen ||| saddle x) (l.getD (resolveCode m₀ m₁ x) 8)

private theorem farEnd_eq {o : HalfEdge} (ho : next o = none) :
    ∀ n s seen, (follow next res n s).getLast?.map (resolve res) = some o →
      (follow next res n s).foldl (fun u h => u ||| saddle (code h)) seen = 3 →
      farEnd (joins next) (mask (res false)) (mask (res true)) n seen (code s) = some (code o) := by
  intro n
  induction n with
  | zero => intro s seen hl; simp [follow] at hl
  | succ n ih =>
    intro s seen hl hf
    rw [farEnd, ← code_resolve, joins_getD]
    cases hy : next (resolve res s) with
    | none =>
      simp only [follow, hy, Option.map_none, Option.getD_none, List.getLast?_singleton,
        Option.map_some, Option.some.injEq, List.foldl_cons, List.foldl_nil] at hl hf
      simp [hf, hl]
    | some y =>
      simp only [follow, hy, Option.map_some, Option.getD_some, List.foldl_cons] at hl hf ⊢
      rw [show (code y).beq 8 = false from
        Bool.eq_false_iff.2 fun e => (code_lt y).ne (Nat.eq_of_beq_eq_true e), cond_false]
      refine ih y _ ?_ hf
      rcases hq : follow next res n y with _ | ⟨q, r⟩
      · simp [hq] at hl
        simp [hl, ho] at hy
      · simpa [hq, List.getLast?_cons_cons] using hl

private theorem foldl_saddle : ∀ (L : List HalfEdge) (u : ℕ), u < 4 →
    (∀ c, u ||| saddle (code (c, 0)) = u ∨ ∃ h ∈ L, h.1 = c) →
    L.foldl (fun u h => u ||| saddle (code h)) u = 3
  | [], u, hu, h => by
    have hF := (h false).resolve_right (by simp)
    have hT := (h true).resolve_right (by simp)
    exact (by decide : ∀ u < 4, u ||| saddle (code (false, 0)) = u →
      u ||| saddle (code (true, 0)) = u → u = 3) u hu hF hT
  | q :: L, u, hu, h => by
    have hq : saddle (code q) = saddle (code (q.1, 0)) :=
      (by decide : ∀ q, saddle (code q) = saddle (code (q.1, 0))) q
    refine foldl_saddle L _ (Nat.or_lt_two_pow (n := 2) hu
      ((by decide : ∀ q, saddle (code q) < 4) q)) fun c => ?_
    rcases h c with hc | ⟨e, he, hec⟩
    · refine .inl ?_
      show (u ||| _) ||| _ = u ||| _
      rw [Nat.or_assoc, Nat.or_comm (saddle _), ← Nat.or_assoc, hc]
    · rcases List.mem_cons.1 he with rfl | he
      · refine .inl ?_
        show (u ||| _) ||| _ = u ||| _
        rw [Nat.or_assoc, hq, hec, Nat.or_self]
      · exact .inr ⟨e, he, hec⟩

/-- All pairs of ends of arcs through both saddles in a resolution, on codes. -/
private def throughArcs (l : List ℕ) (m₀ m₁ : ℕ) : List (ℕ × ℕ) :=
  (List.range 8).filterMap fun s =>
    bif (l.getD s 8).beq 8 then (farEnd l m₀ m₁ 4 0 s).map (Prod.mk s) else none

private theorem mem_throughArcs {s o : HalfEdge} (h : IsThrough next res s o) :
    (code s, code o) ∈ throughArcs (joins next) (mask (res false)) (mask (res true)) := by
  refine List.mem_filterMap.2 ⟨code s, List.mem_range.2 (code_lt s), ?_⟩
  rw [joins_getD, h.next_left, farEnd_eq next res h.next_right 4 s 0 h.getLast
    (foldl_saddle _ 0 (by decide) fun c => .inr (h.passes c))]
  rfl

/-- An unordered pair of codes. -/
private def pair (x y : ℕ) : ℕ := bif Nat.blt x y then 8 * x + y else 8 * y + x

private theorem sym2_eq_of_pair_eq {a b c d : HalfEdge}
    (h : pair (code a) (code b) = pair (code c) (code d)) : s(a, b) = s(c, d) := by
  have := code_lt a; have := code_lt b; have := code_lt c; have := code_lt d
  simp only [pair, Bool.cond_eq_ite, Nat.blt_eq] at h
  rw [Sym2.eq_iff]
  simp only [← code_injective.eq_iff]
  split_ifs at h <;> omega

/-- The check of `EndPattern`, on codes. -/
private def endPatternCheck (w n e s : ℕ × ℕ) : Bool :=
  let p (a b : ℕ × ℕ) : Bool := (pair a.1 a.2).beq (pair b.1 b.2)
  p w n || p w s || p e n || p e s || p w e || p n s ||
    p (w.1, e.1) n && p (w.2, e.2) s || p (w.1, e.1) s && p (w.2, e.2) n ||
    p (w.1, e.2) n && p (w.2, e.1) s || p (w.1, e.2) s && p (w.2, e.1) n

/-- The check for one way of joining. -/
private def hasPatterns (l : List ℕ) : Bool :=
  (throughArcs l 1 1).all fun w => (throughArcs l 1 3).all fun n =>
    (throughArcs l 3 3).all fun e => (throughArcs l 3 1).all fun s => endPatternCheck w n e s

/-- The check for all ways of joining some of the half edges `rest` in pairs, with those of `l`
kept. -/
private def checkFrom : ℕ → List ℕ → List ℕ → Bool
  | _, [], l => hasPatterns l
  | 0, _ :: _, _ => false
  | n + 1, x :: r, l => checkFrom n r l &&
      r.all fun y => checkFrom n (r.erase y) ((l.set x y).set y x)

/-- The enumeration of all ways of joining two saddles. -/
private theorem checkFrom_univ :
    checkFrom 8 [0, 1, 2, 3, 4, 5, 6, 7] (List.replicate 8 8) = true := by
  decide +kernel

/-- `rest` is closed under the joins `L`, and `l` is `L` off it. -/
private structure Remains (L rest l : List ℕ) : Prop where
  length : l.length = L.length
  nodup : rest.Nodup
  lt : ∀ x ∈ rest, x < L.length
  unset : ∀ x ∈ rest, l.getD x 8 = 8
  kept : ∀ x, x ∉ rest → l.getD x 8 = L.getD x 8
  closed : ∀ x ∈ rest, L.getD x 8 = 8 ∨ L.getD x 8 ∈ rest

private theorem hasPatterns_of_checkFrom {L : List ℕ} (hlen : L.length ≤ 8)
    (hsymm : ∀ x y, y < L.length → L.getD x 8 = y → L.getD y 8 = x ∧ x ≠ y) :
    ∀ n rest l, Remains L rest l → checkFrom n rest l = true → hasPatterns L = true
  | n, [], l, hr, h => by
    have : l = L := List.ext_getElem hr.length fun i h₁ h₂ => by
      simpa [List.getD, h₁, h₂] using hr.kept i (by simp)
    cases n <;> exact this ▸ h
  | 0, _ :: _, _, _, h => by simp [checkFrom] at h
  | n + 1, x :: r, l, hr, h => by
    simp only [checkFrom, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hxr, hnd⟩ := List.nodup_cons.1 hr.nodup
    rcases hr.closed x (by simp) with hx | hy
    · refine hasPatterns_of_checkFrom hlen hsymm n r l ⟨hr.length, hnd,
        fun z hz => hr.lt z (List.mem_cons_of_mem _ hz),
        fun z hz => hr.unset z (List.mem_cons_of_mem _ hz), fun z hz => ?_, fun z hz => ?_⟩ h.1
      · by_cases hzx : z = x
        · subst hzx; rw [hr.unset z (by simp), hx]
        · exact hr.kept z (by simp [hzx, hz])
      · rcases hr.closed z (List.mem_cons_of_mem _ hz) with hz' | hz'
        · exact .inl hz'
        · refine .inr ((List.mem_cons.1 hz').resolve_left fun e => ?_)
          have := (hsymm z x (hr.lt x (by simp)) e).1
          have := hr.lt z (List.mem_cons_of_mem _ hz)
          omega
    · obtain ⟨y, hy'⟩ : ∃ y, L.getD x 8 = y := ⟨_, rfl⟩
      rw [hy'] at hy
      have hyl := hr.lt y hy
      obtain ⟨hyx, hne⟩ := hsymm x y hyl hy'
      have hyr : y ∈ r := (List.mem_cons.1 hy).resolve_left (Ne.symm hne)
      have hxl := hr.lt x (by simp)
      have get : ∀ z, ((l.set x y).set y x).getD z 8 =
          if z = y then x else if z = x then y else l.getD z 8 := fun z => by
        simp only [List.getD, List.getElem?_set, List.length_set, hr.length, hxl, hyl, if_true,
          eq_comm (a := y), eq_comm (a := x)]
        by_cases h₁ : z = y
        · simp only [h₁, if_true, Option.getD_some]
        · by_cases h₂ : z = x
          · simp only [h₂, if_true, if_neg (h₂ ▸ h₁), Option.getD_some]
          · simp only [h₁, h₂, if_false]
      refine hasPatterns_of_checkFrom hlen hsymm n (r.erase y) _ ⟨by simp [hr.length],
        hnd.erase y,
        fun z hz => hr.lt z (List.mem_cons_of_mem _ (List.mem_of_mem_erase hz)),
        fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩ (h.2 y hyr)
      · obtain ⟨hzy, hzr⟩ := hnd.mem_erase_iff.1 hz
        rw [get, if_neg hzy, if_neg fun e : z = x => hxr (by rwa [← e])]
        exact hr.unset z (List.mem_cons_of_mem _ hzr)
      · rw [get]
        split_ifs with h₁ h₂
        · rw [h₁, hyx]
        · rw [h₂, hy']
        · have : z ∉ r := fun e => hz (hnd.mem_erase_iff.2 ⟨h₁, e⟩)
          exact hr.kept z (by simp [h₂, this])
      · obtain ⟨hzy, hzr⟩ := hnd.mem_erase_iff.1 hz
        rcases hr.closed z (List.mem_cons_of_mem _ hzr) with hz' | hz'
        · exact .inl hz'
        · have hw := hr.lt _ hz'
          obtain ⟨e, -⟩ := hsymm z _ hw rfl
          refine .inr (hnd.mem_erase_iff.2 ⟨fun e' => ?_, ?_⟩)
          · rw [e', hyx] at e; exact hxr (e ▸ hzr)
          · refine (List.mem_cons.1 hz').resolve_left fun e' => ?_
            rw [e', hy'] at e; exact hzy e.symm

private theorem joins_symm (hsymm : ∀ a b, next a = some b → next b = some a)
    (hirr : ∀ a, next a ≠ some a) (x y : ℕ) (hy : y < (joins next).length)
    (h : (joins next).getD x 8 = y) : (joins next).getD y 8 = x ∧ x ≠ y := by
  have surj : ∀ k < 8, ∃ g, code g = k := by decide
  have hl : (joins next).length = 8 := rfl
  rw [hl] at hy
  have hx : x < 8 := by
    by_contra hc
    rw [List.getD, List.getElem?_eq_none (by omega), Option.getD_none] at h
    omega
  obtain ⟨a, rfl⟩ := surj x hx
  obtain ⟨b, rfl⟩ := surj y hy
  have val : ∀ g g', (joins next).getD (code g) 8 = code g' ↔ next g = some g' := fun g g' => by
    rw [joins_getD]
    cases next g with
    | none => simp [(code_lt g').ne']
    | some q => simp [code_injective.eq_iff]
  rw [val] at h ⊢
  exact ⟨hsymm a b h, fun e => hirr a (by rw [code_injective e] at h ⊢; exact h)⟩

private theorem remains_joins : Remains (joins next) [0, 1, 2, 3, 4, 5, 6, 7]
    (List.replicate 8 8) := by
  have mem : ∀ x, x ∈ [0, 1, 2, 3, 4, 5, 6, 7] ↔ x < 8 := fun x => by simp; omega
  refine ⟨rfl, by decide, fun x hx => (mem x).1 hx, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [List.getD, List.getElem?_replicate, if_pos ((mem x).1 hx), Option.getD_some]
  · have : ¬ x < 8 := fun h => hx ((mem x).2 h)
    rw [List.getD, List.getD, List.getElem?_eq_none (by simp; omega),
      List.getElem?_eq_none (show (joins next).length ≤ x from Nat.le_of_not_lt this)]
  · obtain ⟨g, rfl⟩ := (by decide : ∀ k < 8, ∃ g, code g = k) x ((mem x).1 hx)
    rw [joins_getD]
    cases next g with
    | none => exact .inl rfl
    | some q => exact .inr ((mem _).2 (code_lt q))

/-- The ways in which the arcs through both saddles in the four regions can have their ends. -/
theorem endPattern (hsymm : ∀ a b, next a = some b → next b = some a)
    (hirr : ∀ a, next a ≠ some a) {sW oW sN oN sE oE sS oS : HalfEdge}
    (hW : IsThrough next (fun _ => false) sW oW) (hN : IsThrough next id sN oN)
    (hE : IsThrough next (fun _ => true) sE oE) (hS : IsThrough next not sS oS) :
    EndPattern sW oW sN oN sE oE sS oS := by
  have h := hasPatterns_of_checkFrom (L := joins next) (by rfl) (joins_symm next hsymm hirr)
    8 _ _ (remains_joins next) checkFrom_univ
  have mW := mem_throughArcs next _ hW
  have mN := mem_throughArcs next _ hN
  have mE := mem_throughArcs next _ hE
  have mS := mem_throughArcs next _ hS
  simp only [mask, id, Bool.not_false, Bool.not_true, cond_true, cond_false] at mW mN mE mS
  simp only [hasPatterns, List.all_eq_true] at h
  have h := h _ mW _ mN _ mE _ mS
  simp only [endPatternCheck, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  all_goals first
    | have := sym2_eq_of_pair_eq h; simp [EndPattern, this]
    | have h₁ := sym2_eq_of_pair_eq h.1; have h₂ := sym2_eq_of_pair_eq h.2
      simp [EndPattern, h₁, h₂]

/-- Two opposite regions with arcs through both saddles whose ends share the second label only,
and two with arcs whose ends share the first: one pair of opposite arcs has the same labels at
its ends. -/
theorem sym2_eq_or_sym2_eq (hsymm : ∀ a b, next a = some b → next b = some a)
    (hirr : ∀ a, next a ≠ some a) {Z W : Type*} {z : HalfEdge → Z} {w : HalfEdge → W}
    {sW oW sN oN sE oE sS oS : HalfEdge}
    (hW : IsThrough next (fun _ => false) sW oW) (hN : IsThrough next id sN oN)
    (hE : IsThrough next (fun _ => true) sE oE) (hS : IsThrough next not sS oS)
    (zW : z sW ≠ z oW) (zE : z sE ≠ z oE) (zN : z sN = z oN) (zS : z sS = z oS) :
    s(z sW, z oW) = s(z sE, z oE) ∨ s(w sN, w oN) = s(w sS, w oS) := by
  have hz : ∀ {a b a' b' : HalfEdge}, s(a, b) = s(a', b') → z a' = z b' → z a = z b := by
    intro a b a' b' h h'
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h', h'.symm]
  rcases endPattern next hsymm hirr hW hN hE hS with h | h | h | h
  · rcases h with h | h | h | h
    exacts [(zW (hz h zN)).elim, (zW (hz h zS)).elim, (zE (hz h zN)).elim, (zE (hz h zS)).elim]
  · exact .inl (congrArg (Sym2.map z) h)
  · exact .inr (congrArg (Sym2.map w) h)
  · rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact .inl (by rw [hz h zN, hz h' zS])
    · exact .inl (by rw [hz h zS, hz h' zN])
    · exact .inl (by rw [hz h zN, hz h' zS, Sym2.eq_swap])
    · exact .inl (by rw [hz h zS, hz h' zN, Sym2.eq_swap])

end SaddleJoins

end Canon.GordonLuecke
