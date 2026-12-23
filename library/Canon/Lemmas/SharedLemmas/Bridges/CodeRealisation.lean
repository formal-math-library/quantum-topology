import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Virtual.Arrow.MoveSum

/-!
# Every signed Gauss code is that of a virtual link diagram

The crossings of the code are put side by side in the first row of a closed braid.  Below them the
strands are permuted by virtual crossings, so that the strand that leaves a passage comes back at
the passage that follows it in the code.

## Main results

* `SharedLemmas.CodeRealisation.skipList_eq_of_rank`: removing the virtual passages from the cycles
  of the successor permutation.
* `SharedLemmas.CodeRealisation.iso_diagramCode_closedPicture`: the code of such a closed braid.
* `SharedLemmas.CodeRealisation.exists_diagramCode_eq_map`: the realisation.
-/

open Equiv Diagram Reidemeister Virtual Braid

namespace SharedLemmas.CodeRealisation

/-! ### Removing points along which a rank falls -/

/-- If a rank falls along the points of a list, then removing them from the cycles of `σ` sends
each other point to the first later point outside the list, told by a function `f` that is
constant along the removed points, and no removed point is ever alone on its cycle. -/
theorem skipList_eq_of_rank {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {σ : Perm α} {f : α → α} {ρ : α → ℕ} (hf : ∀ p ∉ l, f p = p)
    (hσ : ∀ p ∈ l, f (σ p) = f p ∧ ρ (σ p) < ρ p) :
    (∀ p ∉ l, skipList σ l p = f (σ p)) ∧ skipCount σ l = 0 := by
  induction l using List.reverseRecOn generalizing σ f with
  | nil => exact ⟨fun p _ => (hf _ List.not_mem_nil).symm, rfl⟩
  | append_singleton l a ih =>
    obtain ⟨hl', -, hla⟩ := List.nodup_append.1 hl
    have ha : a ∉ l := fun h => hla a h a (List.mem_singleton_self a) rfl
    have hfa := hσ a (by simp)
    have hσa : σ a ≠ a := fun h => by
      have := hfa.2
      rw [h] at this
      exact lt_irrefl _ this
    have hstep : ∀ p, p ≠ a → (if skipPoint σ a p = a then a else f (skipPoint σ a p)) =
        f (σ p) := fun p hp => by
      by_cases hpa : σ p = a
      · rw [skipPoint_apply_of_eq σ hpa, if_neg hσa, hpa, hfa.1]
      · rw [skipPoint_apply_of_ne σ hpa hp, if_neg hpa]
    obtain ⟨h1, h2⟩ := ih hl' (σ := skipPoint σ a) (f := fun p => if p = a then a else f p)
      (fun p hp => by
        by_cases hpa : p = a
        · simp [hpa]
        · simp only [if_neg hpa]
          exact hf p (by simp [hp, hpa]))
      (fun p hp => by
        have hpa : p ≠ a := fun h => ha (h ▸ hp)
        have hp' := hσ p (by simp [hp])
        refine ⟨by simp only [hstep p hpa, if_neg hpa, hp'.1], ?_⟩
        by_cases h : σ p = a
        · rw [skipPoint_apply_of_eq σ h]
          rw [h] at hp'
          exact hfa.2.trans hp'.2
        · rw [skipPoint_apply_of_ne σ h hpa]
          exact hp'.2)
    refine ⟨fun p hp => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or] at hp
      rw [skipList_append]
      exact (h1 p hp.1).trans (hstep p hp.2)
    · rw [skipCount_append]
      have h3 : skipCount (skipList σ [a]) l = 0 := h2
      rw [h3]
      simp [skipCount, skipList, hσa]

/-! ### Following a strand down a braid word -/

variable {n : ℕ}

/-- The position at the bottom of the strand that enters a braid word at the position `p`. -/
def bottom (v : List (Fin (n - 1) × Bool)) (p : Fin n) : Fin n :=
  v.foldl (fun q a => BraidGroup.adjSwap n a.1 q) p

/-- Letters that do not cross at the position of a strand can be left out. -/
theorem bottom_drop_eq {w : List (Fin (n - 1) × Bool)} {p : Fin n} {i k : ℕ} (hik : i ≤ k)
    (h : ∀ j : Fin w.length, i ≤ j.val → j.val < k → ¬ Touches w p.val j) :
    bottom (w.drop i) p = bottom (w.drop k) p := by
  induction k, hik using Nat.le_induction with
  | base => rfl
  | succ k hik ih =>
    rw [ih fun j hj hjk => h j hj (hjk.trans (Nat.lt_succ_self k))]
    by_cases hk : k < w.length
    · rw [List.drop_eq_getElem_cons hk]
      have := adjSwap_of_not_touches w ⟨k, hk⟩ p (h ⟨k, hk⟩ hik (Nat.lt_succ_self k))
      exact congrArg (bottom (w.drop (k + 1))) this
    · rw [List.drop_eq_nil_of_le (not_lt.1 hk), List.drop_eq_nil_of_le (by omega)]

/-- Every permutation of the positions is that of a braid word of letters with sign `false`. -/
theorem exists_bottom_eq (π : Perm (Fin n)) :
    ∃ v : List (Fin (n - 1) × Bool), (∀ a ∈ v, a.2 = false) ∧ ∀ p, bottom v p = π p := by
  cases n with
  | zero => exact ⟨[], by simp, fun p => p.elim0⟩
  | succ n =>
    have h : π⁻¹ ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]; trivial
    obtain ⟨π', rfl⟩ : ∃ π', π'⁻¹ = π := ⟨π⁻¹, inv_inv π⟩
    rw [inv_inv] at h
    induction h using Submonoid.closure_induction_left with
    | one => exact ⟨[], by simp, fun p => rfl⟩
    | mul_left x hx y _ ih =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨v, hv, hp⟩ := ih
      refine ⟨(i, false) :: v, by simpa using hv, fun p => ?_⟩
      have h1 : BraidGroup.adjSwap (n + 1) i p = swap i.castSucc i.succ p := rfl
      show bottom v (BraidGroup.adjSwap (n + 1) i p) = _
      rw [h1, hp, mul_inv_rev, Perm.mul_apply, swap_inv]

/-! ### The passages of a closed braid -/

/-- The closure of a braid word, directed down the braid, with the marked letters virtual and with
`l` further curves without crossings. -/
def closedPicture (w : List (Fin (n - 1) × Bool)) (V : Fin w.length → Bool)
    (hV : ∀ j, V j = true → (w.get j).2 = false) (l : ℕ) : OrientedDiagram where
  code := { closureDiagram w with loops := l }
  isVirtual := V
  oddOver_of_isVirtual j h := by
    show (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == (w.get j).2) = false
    rw [hV j h]
    rfl
  orientation :=
    { out := (closureOrientation w).out
      out_edge := (closureOrientation w).out_edge
      out_opp := (closureOrientation w).out_opp
      loopDir := fun _ => true }

/-- The signed Gauss code of the closure of a braid word, with all its letters. -/
def closedCode (w : List (Fin (n - 1) × Bool)) (V : Fin w.length → Bool)
    (hV : ∀ j, V j = true → (w.get j).2 = false) (l : ℕ) : GaussCode (Fin w.length) :=
  gaussOfPD (closedPicture w V hV l).code (closedPicture w V hV l).orientation

variable (w : List (Fin (n - 1) × Bool))

/-- The position at which the strand of a passage arrives at its letter from above. -/
def arrival (r : Fin w.length × Bool) : Fin n :=
  if r.2 = (w.get r.1).2 then ⟨(w.get r.1).1.val + 1, by have := (w.get r.1).1.isLt; omega⟩
  else ⟨(w.get r.1).1.val, by have := (w.get r.1).1.isLt; omega⟩

/-- The value of the position of a passage. -/
theorem val_arrival (r : Fin w.length × Bool) :
    (arrival w r).val = (w.get r.1).1.val + if r.2 = (w.get r.1).2 then 1 else 0 := by
  unfold arrival
  split_ifs <;> rfl

/-- A passage arrives at a position at which its letter crosses. -/
theorem touches_arrival (r : Fin w.length × Bool) : Touches w (arrival w r).val r.1 := by
  unfold arrival Touches
  split_ifs <;> simp

/-- The passage that arrives at a letter at a given position. -/
def passageAt (j : Fin w.length) (q : Fin n) : Fin w.length × Bool :=
  (j, if q.val = (w.get j).1.val then !(w.get j).2 else (w.get j).2)

/-- A passage is told by its position. -/
theorem passageAt_arrival (r : Fin w.length × Bool) : passageAt w r.1 (arrival w r) = r := by
  obtain ⟨j, b⟩ := r
  unfold passageAt arrival
  cases b <;> cases h : (w.get j).2 <;> simp

/-- The position of the passage at a given position. -/
theorem arrival_passageAt {j : Fin w.length} {q : Fin n} (h : Touches w q.val j) :
    arrival w (passageAt w j q) = q := by
  unfold passageAt arrival Touches at *
  refine Fin.ext ?_
  rcases h with h | h <;> cases (w.get j).2 <;> simp [h]

variable {w} {V : Fin w.length → Bool} {hV : ∀ j, V j = true → (w.get j).2 = false} {l : ℕ}

/-- The passage of a dart above a letter. -/
theorem pdPassage_above (j : Fin w.length) (q : Fin n) :
    pdPassage (closedPicture w V hV l).code (j, dartAt w j q.val false) = passageAt w j q := by
  refine Prod.ext rfl ?_
  show (decide (dartAt w j q.val false = 1 ∨ dartAt w j q.val false = 3) == (w.get j).2) = _
  have h2 : ∀ b, (decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) == b) = !b := by decide
  have h1 : ∀ b, (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == b) = b := by decide
  unfold passageAt dartAt
  by_cases hq : q.val = (w.get j).1.val
  · rw [if_pos hq, if_pos hq]
    exact h2 _
  · rw [if_neg hq, if_neg hq]
    exact h1 _

/-- A strand goes down from a letter to the next letter that crosses at its position. -/
theorem nxt_closedPicture (r : Fin w.length × Bool) {q : Fin n} {k : Fin w.length}
    (hq : BraidGroup.adjSwap n (w.get r.1).1 (arrival w r) = q)
    (hk : IsCyclicNext (Touches w q.val) r.1 k) :
    (closedCode w V hV l).nxt r = passageAt w k q := by
  set X := closedPicture w V hV l with hX
  have ht := touches_arrival w r
  have hq' : Touches w q.val r.1 := hq ▸ touches_adjSwap w r.1 _ ht
  set d : X.code.Dart := (r.1, dartAt w r.1 q.val true) with hd
  have hpass : pdPassage X.code d = r := by
    refine Eq.trans ?_ ((pdPassage_above r.1 _).trans (passageAt_arrival w r))
    have h2 := dartAt_add_two ht false
    rw [hq] at h2
    have h3 : ∀ (i : ZMod 4) (b : Bool), (decide (i + 2 = 1 ∨ i + 2 = 3) == b) =
        (decide (i = 1 ∨ i = 3) == b) := by decide
    refine Prod.ext rfl ?_
    show (decide (dartAt w r.1 q.val true = 1 ∨ dartAt w r.1 q.val true = 3) == (w.get r.1).2) =
      (decide (dartAt w r.1 (arrival w r).val false = 1 ∨
        dartAt w r.1 (arrival w r).val false = 3) == (w.get r.1).2)
    rw [← h3 (dartAt w r.1 (arrival w r).val false), h2]
    rfl
  have hout : X.orientation.out d = true :=
    decide_eq_true ((dartAt_below_iff w r.1 q.val true).2 rfl)
  have h := gaussOfPD_nxt_pdPassage X.code X.orientation d hout
  rw [hpass] at h
  exact h.trans ((congrArg (pdPassage X.code) (closureEdge_below hq' hk)).trans
    (pdPassage_above k q))

/-! ### The closed braid of a code -/

section Trace

variable {m : ℕ} {w : List (Fin (m * 2 - 1) × Bool)} (hm : m ≤ w.length)

/-- The passage in the first row at a given position. -/
def topPassage (q : Fin (m * 2)) : Fin w.length × Bool :=
  passageAt w ⟨q.val / 2, by omega⟩ q

/-- The passage of the first row, the letters `0, …, m - 1`, that a strand reaches next when it
enters a passage below that row; a passage of the first row is left as it is. -/
def landing (r : Fin w.length × Bool) : Fin w.length × Bool :=
  if r.1.val < m then r else topPassage hm (bottom (w.drop r.1) (arrival w r))

/-- How far the letter of a passage is from the bottom, and `0` in the first row. -/
def height (m : ℕ) (r : Fin w.length × Bool) : ℕ := if r.1.val < m then 0 else w.length - r.1

variable (hw : ∀ j : Fin w.length, j.val < m → (w.get j).1.val = 2 * j.val)
include hw

/-- In the first row a position is met by one letter alone. -/
theorem touches_top_iff {q : Fin (m * 2)} {j : Fin w.length} (hj : j.val < m) :
    Touches w q.val j ↔ j.val = q.val / 2 := by
  unfold Touches
  rw [hw j hj]
  omega

/-- Below a passage the strand lands where its position leads it through the letters below. -/
theorem landing_nxt {V : Fin w.length → Bool} {hV : ∀ j, V j = true → (w.get j).2 = false} {l : ℕ}
    (r : Fin w.length × Bool) {q : Fin (m * 2)}
    (hq : BraidGroup.adjSwap (m * 2) (w.get r.1).1 (arrival w r) = q) :
    landing hm ((closedCode w V hV l).nxt r) =
      topPassage hm (bottom (w.drop (max (r.1.val + 1) m)) q) ∧
    (m ≤ r.1.val → height m ((closedCode w V hV l).nxt r) < height m r) := by
  have hr : Touches w q.val r.1 := hq ▸ touches_adjSwap w r.1 _ (touches_arrival w r)
  have hk := isCyclicNext_nextLetterAt w hr
  set k := nextLetterAt w q.val r.1
  rw [nxt_closedPicture r hq hk]
  have hr' := r.1.isLt
  have hk' := k.isLt
  have h1 : (passageAt w k q).1 = k := rfl
  unfold landing height
  rw [h1, arrival_passageAt w hk.1]
  obtain ⟨hkq, ⟨hlt, hbetween⟩ | ⟨hle, hafter, hbefore⟩⟩ := hk
  · have hlt' : r.1.val < k.val := hlt
    have hmk : ¬ k.val < m := fun hkm => by
      have e1 := (touches_top_iff hw hkm).1 hkq
      have e2 := (touches_top_iff hw (hlt'.trans hkm)).1 hr
      omega
    rw [if_neg hmk, if_neg hmk]
    refine ⟨congrArg (topPassage hm) (bottom_drop_eq (by omega) fun j hj hjk =>
      hbetween j (Fin.lt_def.2 (by omega)) (Fin.lt_def.2 hjk)).symm, fun hmr => ?_⟩
    rw [if_neg (by omega)]
    omega
  · have hq2 : q.val / 2 < m := by omega
    have hc : Touches w q.val ⟨q.val / 2, by omega⟩ := (touches_top_iff hw hq2).2 rfl
    have hkc : k.val ≤ q.val / 2 := by
      by_contra h
      exact hbefore _ (Fin.lt_def.2 (not_le.1 h)) hc
    have hkm : k.val < m := by omega
    have hkv := (touches_top_iff hw hkm).1 hkq
    rw [if_pos hkm, if_pos hkm]
    refine ⟨?_, fun hmr => by rw [if_neg (by omega)]; omega⟩
    have hb : bottom (w.drop (max (r.1.val + 1) m)) q = q := by
      rw [bottom_drop_eq (k := max (r.1.val + 1) w.length) (by omega) fun j hj _ =>
        hafter j (Fin.lt_def.2 (by omega)), List.drop_eq_nil_of_le (le_max_right _ _)]
      rfl
    rw [hb]
    exact congrArg (passageAt w · q) (Fin.ext hkv)

/-- With the letters below the first row virtual, the strand that leaves a passage of the first
row at the position `q` comes back at the passage at the position to which these letters lead, and
every component meets the first row. -/
theorem skipList_nxt_closedPicture {V : Fin w.length → Bool}
    {hV : ∀ j, V j = true → (w.get j).2 = false} {l : ℕ} (hVm : ∀ j, V j = true ↔ m ≤ j.val) :
    (∀ r : Fin w.length × Bool, r.1.val < m →
      ((closedCode w V hV l).killList (GaussCode.virtualList V)).nxt r =
        topPassage hm (bottom (w.drop m)
          (BraidGroup.adjSwap (m * 2) (w.get r.1).1 (arrival w r)))) ∧
    ((closedCode w V hV l).killList (GaussCode.virtualList V)).loops = l := by
  have hmem : ∀ r : Fin w.length × Bool,
      r ∈ GaussCode.passagesOf (GaussCode.virtualList V) ↔ m ≤ r.1.val := fun r => by
    rw [GaussCode.mem_passagesOf, GaussCode.mem_virtualList, hVm]
  have key := skipList_eq_of_rank (σ := (closedCode w V hV l).nxt) (f := landing hm) (ρ := height m)
    (GaussCode.nodup_passagesOf (cs := GaussCode.virtualList V) (Finset.nodup_toList _))
    (fun r hr => if_pos (not_le.1 ((hmem r).not.1 hr))) fun r hr => by
      have hr' := (hmem r).1 hr
      obtain ⟨h1, h2⟩ := landing_nxt hm hw (V := V) (hV := hV) (l := l) r rfl
      refine ⟨h1.trans ?_, h2 hr'⟩
      have h3 : landing hm r = topPassage hm (bottom (w.drop r.1) (arrival w r)) :=
        if_neg (not_lt.2 hr')
      rw [h3, max_eq_left (by omega), List.drop_eq_getElem_cons r.1.isLt]
      rfl
  refine ⟨fun r hr => ?_, ?_⟩
  · rw [GaussCode.killList_nxt]
    refine (key.1 r ((hmem r).not.2 (not_le.2 hr))).trans ?_
    rw [(landing_nxt hm hw (V := V) (hV := hV) (l := l) r rfl).1, max_eq_right (by omega)]
  · rw [GaussCode.killList_loops, key.2]
    rfl

end Trace

/-! ### Realisation -/

/-- The positions of the passages of a row of `m` letters: twice the number of the letter, plus
one on one of its two strands, told by the signs `s`. -/
theorem exists_row_equiv {m : ℕ} (s : Fin m → Bool) :
    ∃ e : Fin m × Bool ≃ Fin (m * 2),
      ∀ r, (e r).val = 2 * r.1.val + if r.2 = s r.1 then 1 else 0 := by
  have hb : Function.Bijective fun r : Fin m × Bool =>
      (⟨2 * r.1.val + if r.2 = s r.1 then 1 else 0, by split_ifs <;> omega⟩ : Fin (m * 2)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp⟩
    rintro ⟨c, o⟩ ⟨c', o'⟩ h
    have h' := congrArg Fin.val h
    simp only at h'
    have hc : c = c' := Fin.ext (by split_ifs at h' <;> omega)
    subst hc
    refine Prod.ext rfl ?_
    show o = o'
    cases o <;> cases o' <;> cases hs : s c <;> simp [hs] at h' ⊢
  exact ⟨Equiv.ofBijective _ hb, fun _ => rfl⟩

/-- A closed braid whose first row carries the crossings of a signed Gauss code and whose further
letters are virtual and lead from every passage to the next one has this code. -/
theorem iso_diagramCode_closedPicture {m : ℕ} (G : GaussCode (Fin m))
    {A D : Fin m × Bool ≃ Fin (m * 2)}
    (hA : ∀ r, (A r).val = 2 * r.1.val + if r.2 = G.sgn r.1 then 1 else 0)
    (hD : ∀ r, (D r).val = 2 * r.1.val + if r.2 = !G.sgn r.1 then 1 else 0)
    {w : List (Fin (m * 2 - 1) × Bool)} (hm : m ≤ w.length)
    (hget : ∀ (j : Fin w.length) (hj : j.val < m),
      w.get j = ((⟨2 * j.val, by omega⟩ : Fin (m * 2 - 1)), G.sgn ⟨j.val, hj⟩))
    (hπ : ∀ r, bottom (w.drop m) (D r) = A (G.nxt r))
    {V : Fin w.length → Bool} (hV : ∀ j, V j = true → (w.get j).2 = false)
    (hVm : ∀ j, V j = true ↔ m ≤ j.val) :
    G.Iso (Arrow.diagramCode (closedPicture w V hV G.loops)) := by
  have hw : ∀ j : Fin w.length, j.val < m → (w.get j).1.val = 2 * j.val := fun j hj => by
    rw [hget j hj]
  obtain ⟨h1, h2⟩ := skipList_nxt_closedPicture hm hw (hV := hV) (l := G.loops) hVm
  let φ : Fin m → Fin w.length := fun c => ⟨c.val, by omega⟩
  have harr : ∀ r : Fin m × Bool, arrival w (φ r.1, r.2) = A r := fun r => by
    refine Fin.ext ?_
    rw [hA, val_arrival, hget (φ r.1) r.1.isLt]
  have hdep : ∀ r : Fin m × Bool,
      BraidGroup.adjSwap (m * 2) (w.get (φ r.1)).1 (arrival w (φ r.1, r.2)) = D r := fun r => by
    have hD' := hD r
    have hA' := hA r
    rw [harr, hget (φ r.1) r.1.isLt]
    unfold BraidGroup.adjSwap
    by_cases hr : r.2 = G.sgn r.1
    · rw [if_pos hr] at hA'
      rw [if_neg (by rw [hr]; cases G.sgn r.1 <;> simp)] at hD'
      rw [show A r = ⟨2 * r.1.val + 1, by omega⟩ from Fin.ext hA', Equiv.swap_apply_right]
      exact Fin.ext hD'.symm
    · rw [if_neg hr] at hA'
      rw [if_pos (Bool.eq_not.2 hr)] at hD'
      rw [show A r = ⟨2 * r.1.val, by omega⟩ from Fin.ext hA', Equiv.swap_apply_left]
      exact Fin.ext hD'.symm
  have htop : ∀ r : Fin m × Bool, topPassage hm (A r) = (φ r.1, r.2) := fun r => by
    have h2 : (A r).val / 2 = r.1.val := by
      rw [hA]
      split_ifs <;> omega
    have hφ : (⟨(A r).val / 2, by omega⟩ : Fin w.length) = φ r.1 := Fin.ext h2
    unfold topPassage
    rw [hφ, ← harr]
    exact passageAt_arrival w (φ r.1, r.2)
  have hemb : G.Embeds ((closedCode w V hV G.loops).killList (GaussCode.virtualList V)) φ := by
    refine ⟨fun c c' h => Fin.ext (congrArg Fin.val h :), fun r => ?_, fun c => ?_, h2.symm⟩
    · rw [h1 (φ r.1, r.2) r.1.isLt, hdep, hπ]
      exact htop _
    · rw [GaussCode.killList_sgn]
      have h : (closedCode w V hV G.loops).sgn (φ c) = (w.get (φ c)).2 := by
        show ((decide ((0 : ZMod 4) = 0 ∨ (0 : ZMod 4) = 3) ==
          decide ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 3)) !=
            (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == (w.get (φ c)).2)) = _
        generalize (w.get (φ c)).2 = b
        revert b
        decide
      rw [h, hget (φ c) c.isLt]
  have hφ : ∀ c, V (φ c) = false := fun c =>
    Bool.eq_false_iff.2 fun h => not_le.2 c.isLt ((hVm _).1 h)
  have hX' : (Arrow.diagramCode (closedPicture w V hV G.loops)).Embeds
      ((closedCode w V hV G.loops).killList (GaussCode.virtualList V)) Subtype.val :=
    GaussCode.classicalCode_embeds _ _
  have hg : G.Embeds (Arrow.diagramCode (closedPicture w V hV G.loops)) fun c => ⟨φ c, hφ c⟩ :=
    GaussCode.Embeds.of_embeds hemb hX'
  exact hg.eq_map fun j =>
    ⟨⟨j.1.val, not_le.1 fun h => Bool.false_ne_true (j.2.symm.trans ((hVm _).2 h))⟩,
      Subtype.ext (Fin.ext rfl)⟩

/-- Every signed Gauss code on `m` numbered crossings is, up to the names of the crossings, the
code of the classical crossings of a virtual link diagram. -/
theorem exists_diagramCode_eq_map_fin {m : ℕ} (G : GaussCode (Fin m)) :
    ∃ X : OrientedDiagram, G.Iso (Arrow.diagramCode X) := by
  obtain ⟨A, hA⟩ := exists_row_equiv G.sgn
  obtain ⟨D, hD⟩ := exists_row_equiv fun c => !G.sgn c
  obtain ⟨v, hv, hπ⟩ := exists_bottom_eq (D.symm.trans (G.nxt.trans A))
  set w : List (Fin (m * 2 - 1) × Bool) :=
    List.ofFn (fun c : Fin m => ((⟨2 * c.val, by omega⟩ : Fin (m * 2 - 1)), G.sgn c)) ++ v
    with hwdef
  have hlen : w.length = m + v.length := by simp [hwdef]
  have hV : ∀ j : Fin w.length, decide (m ≤ j.val) = true → (w.get j).2 = false := fun j hj => by
    have hj' := of_decide_eq_true hj
    refine hv _ ?_
    have h : w.get j = v[j.val - m]'(by omega) := by
      simp [hwdef, List.getElem_append_right, hj']
    rw [h]
    exact List.getElem_mem _
  refine ⟨closedPicture w (fun j => decide (m ≤ j.val)) hV G.loops,
    iso_diagramCode_closedPicture G hA hD (by omega) (fun j hj => ?_) (fun r => ?_) hV fun j =>
      decide_eq_true_iff⟩
  · simp [hwdef, List.getElem_append_left, hj]
  · have hdrop : w.drop m = v := by simp [hwdef]
    rw [hdrop, hπ]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Every signed Gauss code on finitely many crossings is, up to the names of the crossings, the
code of the classical crossings of a virtual link diagram. -/
theorem exists_diagramCode_eq_map {C : Type*} [Finite C] (G : GaussCode C) :
    ∃ (X : OrientedDiagram) (e : C ≃ X.ClassicalCrossing), Arrow.diagramCode X = G.map e := by
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin C
  obtain ⟨X, e, he⟩ := exists_diagramCode_eq_map_fin (G.map f)
  exact ⟨X, f.trans e, he⟩

end SharedLemmas.CodeRealisation
