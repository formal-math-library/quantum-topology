import Canon.Lemmas.WFoam.SKTG.FlowParityGlue
import Canon.Lemmas.WFoam.CongParity

/-!
# The linking pairing of two flows modulo two on w-tangled foams

Give every edge of a foam diagram two values modulo two, by two flows `f` and `h`: functions on
the ends of the edges that are constant on each edge and satisfy the law of Kirchhoff at every
vertex, with `h` zero at every cap. The pairing adds, over the crossings, the product of the
value of `f` at the over passage and of the value of `h` at the under passage; closed components
count with the value zero. The pairing is unchanged by every relation of w-tangled foams: at a
cap only an under passage can be pulled out, and there `h` vanishes; the wens and the signs are
not seen. This file proves this for the relations and gives the rules for disjoint unions,
renamings of the ends and the doubling of an edge; the operations follow in
`Canon.Lemmas.WFoam.FlowPairingCong`.

## Main definitions

* `WFoamB.FlowPairing.pairing`: the pairing of two flows on a diagram.
* `WFoamB.FlowPairing.Agrees`: two diagrams with the same edges on which all pairs of flows
  have the same pairing.

## Main results

* `WFoamB.FlowPairing.agrees_of_wRel`: the relations of w-tangled foams keep the pairing.
-/

namespace WFoamB

namespace FlowPairing

open Diagram SKTG.Parity

variable {σ τ : Type}

theorem over_eq_over {p q : ℕ} : Mark.over p = Mark.over q ↔ p = q :=
  ⟨fun e => Sum.inl.inj (Sum.inl.inj e), congrArg Mark.over⟩

theorem under_eq_under {p q : ℕ} : Mark.under p = Mark.under q ↔ p = q :=
  ⟨fun e => Sum.inr.inj (Sum.inl.inj e), congrArg Mark.under⟩

theorem over_ne_under (p q : ℕ) : Mark.over p ≠ Mark.under q :=
  fun e => by cases e

theorem ind_under_under (p q : ℕ) :
    ind (Mark.under p) (Mark.under q) = if q = p then 1 else 0 :=
  if_congr under_eq_under rfl rfl

theorem ind_under_over (p q : ℕ) : ind (Mark.under p) (Mark.over q) = 0 :=
  if_neg (over_ne_under q p)

theorem ind_under_wen (p : ℕ) : ind (Mark.under p) Mark.wen = 0 :=
  if_neg (Ne.symm (under_ne_wen p))

/-- The value that a mark gets from the flow `h`: at an over passage the value of `h` at the
under passage of the same crossing, zero at the other marks. -/
def overValue (h : End → ZMod 2) (d : Diagram σ) : Mark → ZMod 2
  | Mark.over c => weigh h 0 d (ind (Mark.under c))
  | Mark.under _ => 0
  | Mark.wen => 0

/-- The pairing of `f` and `h`: the sum over the crossings of the value of `f` at the over
passage times the value of `h` at the under passage. -/
def pairing (f h : End → ZMod 2) (d : Diagram σ) : ZMod 2 :=
  weigh f 0 d (overValue h d)

/-- Two diagrams have the same edges, and every two flows, of which the second vanishes at the
caps, have the same pairing on both. -/
def Agrees (V : ℕ → Prop) (a b : Diagram σ) : Prop :=
  (pairs b).Perm (pairs a) ∧ ∀ f h, IsFlow V a f → IsFlow V a h →
    (∀ c, h (End.cap c) = 0) → pairing f h a = pairing f h b

theorem Agrees.refl (V : ℕ → Prop) (a : Diagram σ) : Agrees V a a :=
  ⟨List.Perm.refl _, fun _ _ _ _ _ => rfl⟩

theorem Agrees.symm {V : ℕ → Prop} {a b : Diagram σ} (h : Agrees V a b) : Agrees V b a :=
  ⟨h.1.symm, fun f g hf hg hc => (h.2 f g (hf.congr h.1.symm) (hg.congr h.1.symm) hc).symm⟩

theorem Agrees.trans {V : ℕ → Prop} {a b c : Diagram σ} (h : Agrees V a b)
    (h' : Agrees V b c) : Agrees V a c :=
  ⟨h'.1.trans h.1,
    fun f g hf hg hc => (h.2 f g hf hg hc).trans (h'.2 f g (hf.congr h.1) (hg.congr h.1) hc)⟩

/-! ### Linearity -/

theorem total_loopsVals_zero (φ : Mark → ZMod 2) :
    ∀ L : List (List Mark), total φ (loopsVals 0 L) = 0
  | [] => rfl
  | w :: L => by
    show (0 : ZMod 2) * wordSum φ w + total φ (loopsVals 0 L) = 0
    rw [total_loopsVals_zero φ L, zero_mul, add_zero]

/-- With the value zero on the closed components only the edges count. -/
theorem weigh_zero (f : End → ZMod 2) (d : Diagram σ) (φ : Mark → ZMod 2) :
    weigh f 0 d φ = total φ (strandsVals f d.strands) := by
  rw [weigh_eq, total_loopsVals_zero, add_zero]

theorem wordSum_add_mul (φ ψ : Mark → ZMod 2) (k : ZMod 2) :
    ∀ w : List Mark, wordSum (fun x => φ x + k * ψ x) w = wordSum φ w + k * wordSum ψ w
  | [] => by simp [wordSum]
  | a :: w => by
    show φ a + k * ψ a + wordSum (fun x => φ x + k * ψ x) w =
      φ a + wordSum φ w + k * (ψ a + wordSum ψ w)
    rw [wordSum_add_mul φ ψ k w]
    ring

/-- The weight is linear in the function on the marks. -/
theorem weigh_add_mul (f : End → ZMod 2) (g : ℕ → ZMod 2) (d : Diagram σ)
    (φ ψ : Mark → ZMod 2) (k : ZMod 2) :
    weigh f g d (fun x => φ x + k * ψ x) = weigh f g d φ + k * weigh f g d ψ := by
  unfold weigh
  induction valued f g d with
  | nil => simp [total]
  | cons p L ih =>
    rw [total_cons, total_cons, total_cons, ih, wordSum_add_mul]
    ring

/-- The pairing depends only on the weights of the functions that vanish at the wens. -/
theorem pairing_congr {a : Diagram σ} {b : Diagram τ} {f f' h h' : End → ZMod 2}
    (hf : ∀ φ, φ Mark.wen = 0 → weigh f 0 a φ = weigh f' 0 b φ)
    (hh : ∀ φ, φ Mark.wen = 0 → weigh h 0 a φ = weigh h' 0 b φ) :
    pairing f h a = pairing f' h' b := by
  have e : overValue h a = overValue h' b := by
    funext x
    rcases x with (c | c) | u
    · exact hh _ (if_neg (Ne.symm (under_ne_wen c)))
    · rfl
    · rfl
  unfold pairing
  rw [e]
  exact hf _ rfl

/-! ### Renaming the marks -/

/-- Renaming the crossings keeps the pairing when different crossings of the diagram get
different numbers. -/
theorem pairing_map {d : Diagram σ} {d' : Diagram τ} {f h : End → ZMod 2} (S : ℕ → ℕ)
    (hw : ∀ (k : End → ZMod 2) φ, weigh k 0 d' φ = weigh k 0 d (φ ∘ Mark.map S))
    (hS : ∀ x ∈ d.marks, ∀ y ∈ d.marks, ∀ i j, x.chord = some i → y.chord = some j →
      S i = S j → i = j) :
    pairing f h d' = pairing f h d := by
  unfold pairing
  rw [hw f]
  refine weigh_congr (fun x hx => ?_) f 0
  rcases x with (i | i) | u
  · show weigh h 0 d' (ind (Mark.under (S i))) = weigh h 0 d (ind (Mark.under i))
    rw [hw h]
    refine weigh_congr (fun y hy => if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl) h 0
    · rcases y with (j | j) | u
      · exact absurd (Sum.inl.inj e) fun e => by cases e
      · exact congrArg Mark.under (hS _ hy _ hx j i rfl rfl (Sum.inr.inj (Sum.inl.inj e)))
      · exact absurd e fun e => by cases e
    · subst e
      rfl
  · rfl
  · rfl

/-- Striking out numbers is injective on the other numbers. -/
theorem shiftDown_inj {R : List ℕ} (hn : R.Nodup) {i j : ℕ} (hi : i ∉ R) (hj : j ∉ R)
    (h : shiftDown R i = shiftDown R j) : i = j := by
  have key : ∀ k l, k < l → k ∉ R → shiftDown R k < shiftDown R l := by
    intro k l hkl hk
    have hlen : ∀ m, (R.filter fun r => decide (r < m)).length =
        (R.toFinset.filter (· < m)).card := fun m => by
      rw [← List.toFinset_card_of_nodup (hn.filter _), List.toFinset_filter]
      simp
    have hsub : R.toFinset.filter (· < l) ⊆
        R.toFinset.filter (· < k) ∪ Finset.Ioo k l := by
      intro r hr
      simp only [Finset.mem_filter, List.mem_toFinset] at hr
      simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, Finset.mem_Ioo]
      rcases Nat.lt_trichotomy r k with h | h | h
      · exact Or.inl ⟨hr.1, h⟩
      · exact absurd (h ▸ hr.1) hk
      · exact Or.inr ⟨h, hr.2⟩
    have hk' : R.toFinset.filter (· < k) ⊆ Finset.range k := fun r hr =>
      Finset.mem_range.2 (Finset.mem_filter.1 hr).2
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_le_card hk'
    rw [Nat.card_Ioo] at h1
    rw [Finset.card_range] at h2
    unfold shiftDown
    rw [hlen, hlen]
    omega
  rcases Nat.lt_trichotomy i j with hl | hl | hl
  · exact absurd h (key i j hl hi).ne
  · exact hl
  · exact absurd h (key j i hl hj).ne'

/-- Forgetting the crossings without marks keeps the pairing. -/
theorem pairing_compact (d : Diagram σ) (f h : End → ZMod 2) :
    pairing f h (compact d) = pairing f h d := by
  refine pairing_map
    (shiftDown ((List.range d.chords.length).filter
      fun c => decide (Mark.over c ∉ d.marks ∧ Mark.under c ∉ d.marks)))
    (fun k φ => weigh_mapMarks _ d k 0 φ) fun x hx y hy i j hi hj e => ?_
  have hn : ∀ (z : Mark) (c : ℕ), z ∈ d.marks → z.chord = some c → c ∉
      (List.range d.chords.length).filter
        fun c => decide (Mark.over c ∉ d.marks ∧ Mark.under c ∉ d.marks) := by
    intro z c hz hc hm
    have hm' := of_decide_eq_true (List.mem_filter.1 hm).2
    rcases z with (k | k) | u
    · obtain rfl : k = c := by simpa [Mark.chord] using hc
      exact hm'.1 hz
    · obtain rfl : k = c := by simpa [Mark.chord] using hc
      exact hm'.2 hz
    · simp [Mark.chord] at hc
  exact shiftDown_inj (List.nodup_range.filter _) (hn x i hx hi) (hn y j hy hj) e

/-! ### Words -/

/-- A change of the words keeps the weights when it keeps the sum over each word. -/
theorem weigh_mapWords (G : List Mark → List Mark) {φ : Mark → ZMod 2}
    (hG : ∀ w, wordSum φ (G w) = wordSum φ w) (d : Diagram σ) (f : End → ZMod 2) :
    weigh f 0 (d.mapWords G) φ = weigh f 0 d φ := by
  unfold weigh
  rw [valued_mapWords (d := d) (d' := d.mapWords G) G rfl rfl]
  simp [total, List.map_map, Function.comp_def, hG]

theorem wordSum_perm (φ : Mark → ZMod 2) {u w : List Mark} (h : u.Perm w) :
    wordSum φ u = wordSum φ w :=
  (h.map φ).sum_eq

theorem wordSum_dropWens {φ : Mark → ZMod 2} (hφ : φ Mark.wen = 0) :
    ∀ w : List Mark, wordSum φ (dropWens w) = wordSum φ w
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    unfold dropWens
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      show wordSum φ t = φ Mark.wen + (φ Mark.wen + wordSum φ t)
      rw [hφ, zero_add, zero_add]
    · show φ a + wordSum φ (dropWens (b :: t)) = φ a + wordSum φ (b :: t)
      rw [wordSum_dropWens hφ (b :: t)]

/-- Removing a wen next to an end keeps the weights of the functions that vanish at wens. -/
theorem weigh_dropAt {d : Diagram σ} (hd : d.HasSkeleton) {ε : End}
    (hn : NextTo Mark.wen ε d) {φ : Mark → ZMod 2} (hφ : φ Mark.wen = 0) (f : End → ZMod 2) :
    weigh f 0 (dropAt ε d) φ = weigh f 0 d φ := by
  rw [weigh_zero, weigh_zero]
  unfold total strandsVals dropAt
  simp only [setStrands, strands_mk, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
  obtain ⟨t, ht, hte⟩ := hn
  simp only [Function.comp_apply]
  by_cases h1 : s.1 = ε
  · have est : s = t := SKTG.eq_of_at hd hs ht (Or.inl h1) (hte.imp And.left And.left)
    subst est
    rw [if_pos h1]
    rcases hte with ⟨-, h⟩ | ⟨h2, -⟩
    · obtain ⟨r, hr⟩ := List.head?_eq_some_iff.1 h
      rw [hr]
      show f s.1 * wordSum φ r = f s.1 * (φ Mark.wen + wordSum φ r)
      rw [hφ, zero_add]
    · exact absurd (List.mem_map.2 ⟨s, hs, h2⟩)
        (HasSkeleton.not_mem_stops hd (List.mem_map.2 ⟨s, hs, h1⟩))
  · rw [if_neg h1]
    by_cases h2 : s.2.2 = ε
    · have est : s = t := SKTG.eq_of_at hd hs ht (Or.inr h2) (hte.imp And.left And.left)
      subst est
      rw [if_pos h2]
      rcases hte with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h h1
      · obtain ⟨r, hr⟩ := List.getLast?_eq_some_iff.1 h
        rw [hr, List.dropLast_concat]
        show f s.1 * wordSum φ r = f s.1 * wordSum φ (r ++ [Mark.wen])
        rw [wordSum_append]
        simp [wordSum, hφ]
    · rw [if_neg h2]

/-- Exchanging two marks of one value keeps all weights. -/
theorem weigh_swapMarks {d : Diagram σ} {x y : Mark} {f : End → ZMod 2}
    (h : weigh f 0 d (ind x) = weigh f 0 d (ind y)) (φ : Mark → ZMod 2) :
    weigh f 0 (d.swapMarks x y) φ = weigh f 0 d φ := by
  rw [Diagram.swapMarks, weigh_mapMarks]
  by_cases hxy : x = y
  · subst hxy
    refine congrArg _ (funext fun z => ?_)
    show φ (if z = x then x else if z = x then x else z) = φ z
    split_ifs with hz
    · rw [hz]
    · rfl
  have e : (φ ∘ fun z => if z = x then y else if z = y then x else z) =
      fun z => (φ z + (φ x + φ y) * ind x z) + (φ x + φ y) * ind y z := by
    funext z
    simp only [Function.comp_apply, ind]
    by_cases h1 : z = x
    · subst h1
      rw [if_pos rfl, if_pos rfl, if_neg hxy, mul_one, mul_zero, add_zero, ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add]
    · by_cases h2 : z = y
      · subst h2
        rw [if_neg h1, if_pos rfl, if_neg h1, if_pos rfl, mul_zero, add_zero, mul_one,
          add_comm (φ x), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      · simp [h1, h2]
  rw [e, weigh_add_mul, weigh_add_mul, h, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-! ### Removing crossings -/

/-- The pairing after the removal of some crossings: the crossings that remain count as
before. -/
theorem pairing_removeChords (cs : List ℕ) (d : Diagram σ) (f h : End → ZMod 2) :
    pairing f h (d.removeChords cs) = weigh f 0 d
      (fun x => if ∀ c ∈ cs, x.chord ≠ some c then overValue h d x else 0) := by
  set q : Mark → Bool := fun x => decide (∀ c ∈ cs, x.chord ≠ some c) with hq
  set e : Diagram σ := (d.setStrands (d.strands.map fun s =>
    (s.1, s.2.1.filter q, s.2.2))).setLoops (d.loops.map fun w => w.filter q) with he
  show pairing f h (compact e) = _
  have hfilter : ∀ (φ : Mark → ZMod 2) (w : List Mark),
      wordSum φ (w.filter q) = wordSum (fun x => if q x then φ x else 0) w := fun φ w => by
    induction w with
    | nil => rfl
    | cons x w ih =>
      have e2 : wordSum (fun x => if q x then φ x else 0) (x :: w) = (if q x then φ x else 0) +
          wordSum (fun x => if q x then φ x else 0) w := rfl
      rw [e2, ← ih, List.filter_cons]
      split_ifs <;> simp [wordSum]
  have hw : ∀ (k : End → ZMod 2) φ,
      weigh k 0 e φ = weigh k 0 d (fun x => if q x then φ x else 0) := fun k φ => by
    unfold weigh total
    rw [valued_mapWords (d := d) (d' := e) (List.filter q) rfl rfl]
    simp [List.map_map, Function.comp_def, hfilter]
  rw [pairing_compact, pairing, hw]
  refine weigh_congr (fun x _ => ?_) f 0
  simp only [hq, decide_eq_true_eq]
  split_ifs with hx
  · rcases x with (i | i) | u
    · show weigh h 0 e (ind (Mark.under i)) = weigh h 0 d (ind (Mark.under i))
      rw [hw]
      refine weigh_congr (fun y _ => ?_) h 0
      by_cases hy : y = Mark.under i
      · subst hy
        rw [if_pos]
        exact decide_eq_true fun c hc => hx c hc
      · simp [ind, hy]
    · rfl
    · rfl
  · rfl

/-- Removing two crossings whose over passages have one value and whose under passages have
one value keeps the pairing. -/
theorem pairing_removeChords_pair {d : Diagram σ} {a b : ℕ} (hab : a ≠ b) {f h : End → ZMod 2}
    (hf : weigh f 0 d (ind (Mark.over a)) = weigh f 0 d (ind (Mark.over b)))
    (hh : weigh h 0 d (ind (Mark.under a)) = weigh h 0 d (ind (Mark.under b))) :
    pairing f h (d.removeChords [a, b]) = pairing f h d := by
  rw [pairing_removeChords]
  set H := weigh h 0 d (ind (Mark.under a))
  have e : overValue h d = fun x =>
      ((if ∀ c ∈ [a, b], x.chord ≠ some c then overValue h d x else 0) +
        H * ind (Mark.over a) x) + H * ind (Mark.over b) x := by
    funext x
    rcases x with (i | i) | u
    · show overValue h d (Mark.over i) =
        (if ∀ c ∈ [a, b], (Mark.over i).chord ≠ some c then overValue h d (Mark.over i) else 0) +
          H * (if Mark.over i = Mark.over a then 1 else 0) +
          H * (if Mark.over i = Mark.over b then 1 else 0)
      simp only [over_eq_over]
      by_cases h1 : i = a
      · subst h1
        simp [Mark.chord, hab, overValue, H]
      · by_cases h2 : i = b
        · subst h2
          simp [Mark.chord, h1, overValue, hh, H]
        · simp [Mark.chord, h1, h2]
    · show (0 : ZMod 2) = (if _ then (0 : ZMod 2) else 0) +
        H * (if Mark.under i = Mark.over a then 1 else 0) +
        H * (if Mark.under i = Mark.over b then 1 else 0)
      simp [(over_ne_under _ i).symm]
    · show (0 : ZMod 2) = (if _ then (0 : ZMod 2) else 0) +
        H * (if Mark.wen = Mark.over a then 1 else 0) +
        H * (if Mark.wen = Mark.over b then 1 else 0)
      simp [Ne.symm (over_ne_wen _)]
  conv_rhs => rw [pairing, e, weigh_add_mul, weigh_add_mul, hf, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

/-- Removing a crossing whose under passage has the value zero keeps the pairing. -/
theorem pairing_removeChords_one {d : Diagram σ} {a : ℕ} {f h : End → ZMod 2}
    (hh : weigh h 0 d (ind (Mark.under a)) = 0) :
    pairing f h (d.removeChords [a]) = pairing f h d := by
  rw [pairing_removeChords]
  refine weigh_congr (fun x _ => ?_) f 0
  split_ifs with hx
  · rfl
  · rcases x with (i | i) | u
    · obtain rfl : i = a := by simpa [Mark.chord] using hx
      exact hh.symm
    · rfl
    · rfl

/-! ### The fourth move -/

/-- Changing the crossings only, not their passages, keeps the weights. -/
theorem weigh_setChords (f : End → ZMod 2) (g : ℕ → ZMod 2) (d : Diagram σ) (cs : List τ)
    (φ : Mark → ZMod 2) : weigh f g (d.setChords cs) φ = weigh f g d φ :=
  rfl

theorem leg_mem_strandEnds {d : Diagram σ} (hd : d.HasSkeleton) {v : ℕ}
    (hv : v < d.vertices.length) (l : Leg) : End.leg v l ∈ d.strandEnds := by
  refine hd.symm.subset ?_
  simp only [skeletonEnds, List.mem_append, List.mem_flatMap, List.mem_range]
  refine Or.inl (Or.inr ⟨v, hv, ?_⟩)
  fin_cases l <;> simp

theorem strandEnds_insertAt (ε : End) (x : Mark) (d : Diagram σ) :
    (insertAt ε x d).strandEnds = d.strandEnds := by
  simp only [Diagram.insertAt, Diagram.strandEnds, setStrands, strands_mk, List.flatMap_map]
  refine List.flatMap_congr fun t _ => ?_
  split_ifs <;> rfl

theorem pairs_moveR4 (up : Bool) (v c : ℕ) (d : Diagram Bool) :
    pairs (moveR4 up v c d) = pairs d := by
  have hset : ∀ (X : Diagram Bool) (cs : List Bool), pairs (X.setChords cs) = pairs X :=
    fun _ _ => rfl
  simp only [moveR4, hset, pairs_insertAt]
  exact pairs_reword (fun s => s.2.1.flatMap _) rfl

/-- The weights after the fourth move. -/
theorem weigh_moveR4 {d : Diagram Bool} (hd : d.HasSkeleton) (up : Bool) {v : ℕ}
    (hv : v < d.vertices.length) (c : ℕ) {k : End → ZMod 2}
    (hk : ∀ s ∈ d.strands, k s.1 = k s.2.2) (φ : Mark → ZMod 2) :
    weigh k 0 (moveR4 up v c d) φ =
      weigh k 0 d (fun x =>
        if x = (if up then Mark.under c else Mark.over c) then 0
        else if x = (if up then Mark.over c else Mark.under c) then
          φ (if up then Mark.over c else Mark.under c) +
            φ (if up then Mark.over d.chords.length else Mark.under d.chords.length)
        else φ x) +
      k (End.leg v 1) * φ (if up then Mark.under c else Mark.over c) +
      k (End.leg v 2) *
        φ (if up then Mark.under d.chords.length else Mark.over d.chords.length) := by
  unfold moveR4
  dsimp only
  generalize hB : (up || (sgn d c == (d.strandFrom (End.leg v 0)).isSome) ==
    d.vertices.getD v true) = B
  generalize hF : (fun z => if z = (if up then Mark.under c else Mark.over c) then []
    else if z = (if up then Mark.over c else Mark.under c) then
      (if B then [(if up then Mark.over c else Mark.under c),
          (if up then Mark.over d.chords.length else Mark.under d.chords.length)]
        else [(if up then Mark.over d.chords.length else Mark.under d.chords.length),
          (if up then Mark.over c else Mark.under c)])
    else [z] : Mark → List Mark) = F
  have hd₁ : (d.bindMarks F).HasSkeleton := by
    unfold HasSkeleton
    rw [strandEnds_bindMarks]
    exact hd
  have hb₁ : ∀ s ∈ (d.bindMarks F).strands, k s.1 = k s.2.2 := fun s hs => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    exact hk t ht
  have hd₂ : ∀ x, (insertAt (End.leg v 1) x (d.bindMarks F)).HasSkeleton := fun x => by
    unfold HasSkeleton
    rw [strandEnds_insertAt, strandEnds_bindMarks]
    exact hd
  have hb₂ : ∀ x, ∀ s ∈ (insertAt (End.leg v 1) x (d.bindMarks F)).strands,
      k s.1 = k s.2.2 := fun x s hs => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    split_ifs <;> exact hb₁ t ht
  rw [weigh_setChords, weigh_insertAt (hd₂ _) (by
      rw [strandEnds_insertAt, strandEnds_bindMarks]
      exact leg_mem_strandEnds hd hv 2) _ (hb₂ _),
    weigh_insertAt hd₁ (by
      rw [strandEnds_bindMarks]
      exact leg_mem_strandEnds hd hv 1) _ hb₁, weigh_bindMarks]
  refine congrArg (· + _ + _) (weigh_congr (fun x _ => ?_) k 0)
  subst hF
  simp only
  split_ifs <;> simp [wordSum, add_comm]

/-- The fourth move keeps the pairing of flows. -/
theorem pairing_moveR4 {d : Diagram Bool} (hd : d.Valid) {up : Bool} {v c : ℕ}
    (hv : v < d.vertices.length) (hc : c < d.chords.length)
    (hn : NextTo (if up then Mark.under c else Mark.over c) (End.leg v 0) d)
    {f h : End → ZMod 2} (hf : IsFlow (vertexSet d) d f) (hh : IsFlow (vertexSet d) d h) :
    pairing f h (moveR4 up v c d) = pairing f h d := by
  have wf := weigh_moveR4 hd.1 up hv c (k := f) fun s hs => hf.eq hs
  have wh := weigh_moveR4 hd.1 up hv c (k := h) fun s hs => hh.eq hs
  have hlt : ∀ x ∈ d.marks, x ≠ Mark.over d.chords.length ∧ x ≠ Mark.under d.chords.length :=
    fun x hx => ⟨fun e => Nat.lt_irrefl _ (chord_lt hd hx (e ▸ rfl)),
      fun e => Nat.lt_irrefl _ (chord_lt hd hx (e ▸ rfl))⟩
  have oi : ∀ {p q : ℕ}, Mark.over p = Mark.over q → p = q :=
    fun e => Sum.inl.inj (Sum.inl.inj e)
  have ui : ∀ {p q : ℕ}, Mark.under p = Mark.under q → p = q :=
    fun e => Sum.inr.inj (Sum.inl.inj e)
  have ou : ∀ {p q : ℕ}, Mark.over p ≠ Mark.under q := fun e => by cases e
  have uo : ∀ {p q : ℕ}, Mark.under p ≠ Mark.over q := fun e => by cases e
  have hcn : c ≠ d.chords.length := Nat.ne_of_lt hc
  have hkir : ∀ {k : End → ZMod 2}, IsFlow (vertexSet d) d k →
      k (End.leg v 1) + k (End.leg v 2) = k (End.leg v 0) := fun {k} hk => by
    have := hk.2 v hv
    linear_combination this - CharTwo.add_self_eq_zero (k (End.leg v 0))
  set n := d.chords.length with hn'
  set φ' := overValue h (moveR4 up v c d) with hφ'
  show weigh f 0 (moveR4 up v c d) φ' = weigh f 0 d (overValue h d)
  rw [wf]
  cases up
  · -- the moved piece passes under
    simp only [Bool.false_eq_true, if_false] at hn wh ⊢
    have hH : ∀ k, φ' (Mark.over k) =
        weigh h 0 d (ind (Mark.under (if k = n then c else k))) := fun k => by
      show weigh h 0 (moveR4 false v c d) (ind (Mark.under k)) = _
      rw [wh]
      simp only [ind_under_over, mul_zero, add_zero]
      refine weigh_congr (fun x hx => ?_) h 0
      rcases x with (i | i) | u
      · show (if Mark.over i = Mark.over c then 0 else if Mark.over i = Mark.under c then
          ind (Mark.under k) (Mark.under c) + ind (Mark.under k) (Mark.under n)
          else ind (Mark.under k) (Mark.over i)) = ind (Mark.under _) (Mark.over i)
        simp only [over_ne_under, if_false, ind_under_over]
        exact ite_self 0
      · have hin : i ≠ n := fun e => (hlt _ hx).2 (congrArg Mark.under e)
        show (if Mark.under i = Mark.over c then 0 else if Mark.under i = Mark.under c then
          ind (Mark.under k) (Mark.under c) + ind (Mark.under k) (Mark.under n)
          else ind (Mark.under k) (Mark.under i)) = ind (Mark.under _) (Mark.under i)
        simp only [(over_ne_under c i).symm, if_false, under_eq_under, ind_under_under]
        split_ifs <;> first | rfl | omega
      · show (if Mark.wen = Mark.over c then 0 else if Mark.wen = Mark.under c then
          ind (Mark.under k) (Mark.under c) + ind (Mark.under k) (Mark.under n)
          else ind (Mark.under k) Mark.wen) = ind (Mark.under _) Mark.wen
        simp only [Ne.symm (over_ne_wen c), Ne.symm (under_ne_wen c), if_false, ind_under_wen]
    have hFc : weigh f 0 d (ind (Mark.over c)) = f (End.leg v 0) :=
      weigh_ind_nextTo (count_mark hd hc).1 hn (fun s hs => hf.eq hs) 0
    set Hc := weigh h 0 d (ind (Mark.under c)) with hHc
    rw [hH c, hH n, if_neg hcn, if_pos rfl]
    have e : weigh f 0 d (overValue h d) = weigh f 0 d (fun x =>
        if x = Mark.over c then 0 else if x = Mark.under c then
          φ' (Mark.under c) + φ' (Mark.under n) else φ' x) + Hc * f (End.leg v 0) := by
      rw [← hFc, ← weigh_add_mul]
      refine weigh_congr (fun x hx => ?_) f 0
      simp only [ind]
      rcases x with (i | i) | u
      · show weigh h 0 d (ind (Mark.under i)) =
          (if Mark.over i = Mark.over c then 0 else
            if Mark.over i = Mark.under c then _ else φ' (Mark.over i)) +
            Hc * (if Mark.over i = Mark.over c then 1 else 0)
        by_cases hi : i = c
        · subst hi
          simp [hHc]
        · have hin : i ≠ n := fun e => (hlt _ hx).1 (e ▸ rfl)
          rw [if_neg fun e => hi (oi e), if_neg ou, if_neg fun e => hi (oi e), hH,
            if_neg hin, mul_zero, add_zero]
      · show (0 : ZMod 2) = (if Mark.under i = Mark.over c then 0 else
            if Mark.under i = Mark.under c then φ' (Mark.under c) + φ' (Mark.under n)
            else φ' (Mark.under i)) + Hc * (if Mark.under i = Mark.over c then 1 else 0)
        rw [if_neg uo, if_neg uo, mul_zero, add_zero]
        split_ifs
        · exact (add_zero 0).symm
        · rfl
      · show (0 : ZMod 2) = (if Mark.wen = Mark.over c then 0 else
            if Mark.wen = Mark.under c then φ' (Mark.under c) + φ' (Mark.under n)
            else φ' Mark.wen) + Hc * (if Mark.wen = Mark.over c then 1 else 0)
        rw [if_neg fun e => (by cases e), if_neg fun e => (by cases e),
          if_neg fun e => (by cases e), mul_zero, add_zero]
        rfl
    rw [e, ← hkir hf]
    ring
  · -- the moved piece passes over
    simp only [if_true] at hn wh ⊢
    have hH : ∀ k, φ' (Mark.over k) = if k = c then h (End.leg v 1)
        else if k = n then h (End.leg v 2) else weigh h 0 d (ind (Mark.under k)) := fun k => by
      show weigh h 0 (moveR4 true v c d) (ind (Mark.under k)) = _
      rw [wh]
      simp only [ind_under_under]
      have hz : ∀ x ∈ d.marks, (if x = Mark.under c then 0 else if x = Mark.over c then
          ind (Mark.under k) (Mark.over c) + ind (Mark.under k) (Mark.over n)
          else ind (Mark.under k) x) =
            if k = c ∨ k = n then 0 else ind (Mark.under k) x := fun x hx => by
        rcases x with (i | i) | u
        · show (if Mark.over i = Mark.under c then 0 else if Mark.over i = Mark.over c then
            ind (Mark.under k) (Mark.over c) + ind (Mark.under k) (Mark.over n)
            else ind (Mark.under k) (Mark.over i)) =
              if k = c ∨ k = n then 0 else ind (Mark.under k) (Mark.over i)
          simp only [over_ne_under, if_false, ind_under_over, add_zero]
          simp
        · have hin : i ≠ n := fun e => (hlt _ hx).2 (congrArg Mark.under e)
          show (if Mark.under i = Mark.under c then 0 else if Mark.under i = Mark.over c then
            ind (Mark.under k) (Mark.over c) + ind (Mark.under k) (Mark.over n)
            else ind (Mark.under k) (Mark.under i)) =
              if k = c ∨ k = n then 0 else ind (Mark.under k) (Mark.under i)
          simp only [(over_ne_under c i).symm, if_false, under_eq_under, ind_under_under]
          split_ifs <;> first | rfl | omega
        · show (if Mark.wen = Mark.under c then 0 else if Mark.wen = Mark.over c then
            ind (Mark.under k) (Mark.over c) + ind (Mark.under k) (Mark.over n)
            else ind (Mark.under k) Mark.wen) =
              if k = c ∨ k = n then 0 else ind (Mark.under k) Mark.wen
          simp only [Ne.symm (over_ne_wen c), Ne.symm (under_ne_wen c), if_false, ind_under_wen]
          exact (ite_self 0).symm
      rw [weigh_congr hz h 0]
      by_cases hk : k = c
      · subst hk
        rw [weigh_eq_zero fun x _ => if_pos (Or.inl rfl)]
        simp [Ne.symm hcn]
      · by_cases hkn : k = n
        · subst hkn
          rw [weigh_eq_zero fun x _ => if_pos (Or.inr rfl)]
          simp [Ne.symm hcn, hcn]
        · simp [hk, hkn, Ne.symm hk, Ne.symm hkn]
    have hHc : weigh h 0 d (ind (Mark.under c)) = h (End.leg v 0) :=
      weigh_ind_nextTo (count_mark hd hc).2 hn (fun s hs => hh.eq hs) 0
    show weigh f 0 d _ + f (End.leg v 1) * (0 : ZMod 2) + f (End.leg v 2) * (0 : ZMod 2) = _
    rw [mul_zero, mul_zero, add_zero, add_zero]
    refine weigh_congr (fun x hx => ?_) f 0
    rcases x with (i | i) | u
    · show (if Mark.over i = Mark.under c then 0 else if Mark.over i = Mark.over c then
        φ' (Mark.over c) + φ' (Mark.over n) else φ' (Mark.over i)) = _
      rw [if_neg ou]
      by_cases hi : i = c
      · subst hi
        rw [if_pos rfl, hH, hH, if_pos rfl, if_neg (Ne.symm hcn), if_pos rfl, hkir hh, ← hHc]
        rfl
      · rw [if_neg fun e => hi (oi e), hH, if_neg hi,
          if_neg fun (e : i = n) => (hlt _ hx).1 (congrArg Mark.over e)]
        rfl
    · show (if Mark.under i = Mark.under c then 0 else if Mark.under i = Mark.over c then
        φ' (Mark.over c) + φ' (Mark.over n) else φ' (Mark.under i)) = 0
      rw [if_neg uo]
      split_ifs <;> rfl
    · show (if Mark.wen = Mark.under c then 0 else if Mark.wen = Mark.over c then
        φ' (Mark.over c) + φ' (Mark.over n) else φ' Mark.wen) = 0
      rw [if_neg fun e => (by cases e), if_neg fun e => (by cases e)]
      rfl

/-! ### The relations -/

theorem pairs_mapWords (G : List Mark → List Mark) (d : Diagram σ) :
    pairs (d.mapWords G) = pairs d :=
  pairs_reword (fun s => G s.2.1) rfl

theorem pairs_dropAt (ε : End) (d : Diagram σ) : pairs (dropAt ε d) = pairs d := by
  refine pairs_reword (fun s => if s.1 = ε then s.2.1.tail else
    if s.2.2 = ε then s.2.1.dropLast else s.2.1) (List.map_congr_left fun s _ => ?_)
  by_cases h1 : s.1 = ε <;> by_cases h2 : s.2.2 = ε <;> simp [h1, h2]

theorem pairs_removeChords (cs : List ℕ) (d : Diagram σ) :
    pairs (d.removeChords cs) = pairs d := by
  simp [pairs, removeChords, compact, Diagram.mapMarks, List.map_map, Function.comp_def]

/-- A relation of orientable w-tangled foams keeps the pairing of flows. -/
theorem agrees_of_oRel {d d' : Diagram Bool} (h : ORel d d') :
    Agrees (vertexSet d) d d' := by
  obtain ⟨hd, -, h | ⟨a, ha, b, hb, rfl⟩ | ⟨c, hc, hadj, rfl⟩ |
    ⟨a, ha, b, hb, hs, ho, hu, rfl⟩ |
    ⟨a, ha, b, hb, c, hc, -, hab, hac, hbc, -, -, rfl⟩ |
    ⟨up, v, hv, c, hc, hn, rfl⟩ | ⟨a, ha, b, hb, hadj, rfl⟩ | ⟨c, hc, k, hk, hn, rfl⟩⟩ := h
  · obtain ⟨-, -, -, -, h5, -⟩ := h
    refine ⟨h5.map _, fun f g _ _ _ => ?_⟩
    refine pairing_congr (fun φ _ => ?_) fun φ _ => ?_ <;>
      rw [weigh_zero, weigh_zero, total_strandsVals_perm φ _ h5]
  · refine ⟨List.Perm.of_eq (pairs_reword (fun s => s.2.1.map _) rfl),
      fun f g _ _ _ => (pairing_map (fun c => if c = a then b else if c = b then a else c)
        (fun k φ => weigh_mapMarks _ d k 0 φ) fun _ _ _ _ i j _ _ e => ?_).symm⟩
    have := congrArg (fun c => if c = a then b else if c = b then a else c) e
    split_ifs at this e <;> omega
  · refine ⟨List.Perm.of_eq (pairs_reword (fun s => s.2.1.map _) rfl), fun f g _ _ _ => ?_⟩
    obtain ⟨h1, h2⟩ := count_mark hd (List.mem_range.1 hc)
    exact (pairing_congr (fun φ _ => weigh_swapMarks (weigh_ind_eq_of_adjacent h1 h2 hadj _ 0) φ)
      (fun φ _ => weigh_swapMarks (weigh_ind_eq_of_adjacent h1 h2 hadj _ 0) φ)).symm
  · refine ⟨List.Perm.of_eq (pairs_removeChords _ _), fun f g _ _ _ => ?_⟩
    obtain ⟨a1, a2⟩ := count_mark hd (List.mem_range.1 ha)
    obtain ⟨b1, b2⟩ := count_mark hd (List.mem_range.1 hb)
    exact (pairing_removeChords_pair (fun e => hs (by rw [e]))
      (weigh_ind_eq_of_adjacent a1 b1 ho f 0) (weigh_ind_eq_of_adjacent a2 b2 hu g 0)).symm
  · refine ⟨List.Perm.of_eq ?_, fun f g _ _ _ => ?_⟩
    · simp [pairs, Diagram.swapMarks, Diagram.mapMarks, List.map_map, Function.comp_def]
    have ca := count_mark hd (List.mem_range.1 ha)
    have cb := count_mark hd (List.mem_range.1 hb)
    have cc := count_mark hd (List.mem_range.1 hc)
    have key : ∀ (k : End → ZMod 2) φ,
        weigh k 0 (((d.swapMarks (Mark.over a) (Mark.over b)).swapMarks (Mark.under a)
          (Mark.over c)).swapMarks (Mark.under b) (Mark.under c)) φ = weigh k 0 d φ := by
      intro k φ
      have e1 : ∀ ψ, weigh k 0 (d.swapMarks (Mark.over a) (Mark.over b)) ψ = weigh k 0 d ψ :=
        weigh_swapMarks (weigh_ind_eq_of_adjacent ca.1 cb.1 hab k 0)
      have e2 : ∀ ψ, weigh k 0 ((d.swapMarks (Mark.over a) (Mark.over b)).swapMarks (Mark.under a)
          (Mark.over c)) ψ = weigh k 0 d ψ := fun ψ =>
        (weigh_swapMarks (by rw [e1, e1, weigh_ind_eq_of_adjacent ca.2 cc.1 hac]) ψ).trans (e1 ψ)
      exact (weigh_swapMarks (by rw [e2, e2, weigh_ind_eq_of_adjacent cb.2 cc.2 hbc]) φ).trans
        (e2 φ)
    exact (pairing_congr (fun φ _ => key f φ) (fun φ _ => key g φ)).symm
  · exact ⟨List.Perm.of_eq (pairs_moveR4 up v c d), fun f g hf hg _ =>
      (pairing_moveR4 hd (List.mem_range.1 hv) (List.mem_range.1 hc) hn hf hg).symm⟩
  · refine ⟨List.Perm.of_eq (pairs_reword (fun s => s.2.1.map _) rfl), fun f g _ _ _ => ?_⟩
    obtain ⟨a1, -⟩ := count_mark hd (List.mem_range.1 ha)
    obtain ⟨b1, -⟩ := count_mark hd (List.mem_range.1 hb)
    exact (pairing_congr (fun φ _ => weigh_swapMarks (weigh_ind_eq_of_adjacent a1 b1 hadj _ 0) φ)
      (fun φ _ => weigh_swapMarks (weigh_ind_eq_of_adjacent a1 b1 hadj _ 0) φ)).symm
  · refine ⟨List.Perm.of_eq (pairs_removeChords _ _), fun f g _ hg h0 => ?_⟩
    exact (pairing_removeChords_one ((weigh_ind_nextTo (count_mark hd (List.mem_range.1 hc)).2 hn
      (fun s hs => hg.eq hs) 0).trans (h0 k))).symm

/-- A relation of w-tangled foams keeps the pairing of flows. -/
theorem agrees_of_wRel {d d' : Diagram Bool} (h : WRel d d') :
    Agrees (vertexSet d) d d' := by
  rcases h with h | ⟨hd, -, h⟩
  · exact agrees_of_oRel h
  rcases h with ⟨c, -, rfl | ⟨-, rfl⟩⟩ | rfl | ⟨k, -, hn, rfl⟩ |
    ⟨v, -, hn0, hn1, hn2, rfl⟩
  · refine ⟨List.Perm.of_eq (pairs_mapWords _ _), fun f g _ _ _ => (pairing_congr ?_ ?_).symm⟩ <;>
      exact fun φ _ => weigh_mapWords _ (fun w => wordSum_perm φ (swapAdj_perm _ _ w)) d _
  · refine ⟨List.Perm.of_eq (pairs_mapWords _ _), fun f g _ _ _ => (pairing_congr ?_ ?_).symm⟩ <;>
      exact fun φ _ => (weigh_setChords _ 0 _ _ φ).trans
        (weigh_mapWords _ (fun w => wordSum_perm φ (swapAdj_perm _ _ w)) d _)
  · refine ⟨List.Perm.of_eq (pairs_mapWords _ _), fun f g _ _ _ => (pairing_congr ?_ ?_).symm⟩ <;>
      exact fun φ hφ => weigh_mapWords _ (wordSum_dropWens hφ) d _
  · refine ⟨List.Perm.of_eq (pairs_dropAt _ _), fun f g _ _ _ => (pairing_congr ?_ ?_).symm⟩ <;>
      exact fun φ hφ => weigh_dropAt hd.1 hn hφ _
  · have hp : ∀ (X : Diagram Bool) (vs : List Bool), pairs (X.setVertices vs) = pairs X :=
      fun _ _ => rfl
    refine ⟨List.Perm.of_eq (by rw [hp, pairs_dropAt, pairs_dropAt, pairs_dropAt]),
      fun f g _ _ _ => (pairing_congr ?_ ?_).symm⟩ <;>
    · intro φ hφ
      have h1 : (dropAt (End.leg v 0) d).HasSkeleton := by
        unfold HasSkeleton
        rw [strandEnds_dropAt]
        exact hd.1
      have h2 : (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)).HasSkeleton := by
        unfold HasSkeleton
        rw [strandEnds_dropAt]
        exact h1
      show weigh _ 0 (dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))) φ = _
      rw [weigh_dropAt h2 hn2 hφ, weigh_dropAt h1 hn1 hφ, weigh_dropAt hd.1 hn0 hφ]

/-! ### Disjoint unions, renamings of the ends -/

theorem weigh_juxt (k : End → ZMod 2) (T S : Diagram σ) (φ : Mark → ZMod 2) :
    weigh k 0 (juxt T S) φ = weigh k 0 T φ +
      weigh (k ∘ shift T) 0 S (φ ∘ Mark.map (· + T.chords.length)) := by
  rw [weigh_zero, weigh_zero, weigh_zero]
  simp [total, strandsVals, juxt, shift, List.map_map, Function.comp_def, wordSum_map]

/-- The pairing on a disjoint union is the sum of those on the two diagrams. -/
theorem pairing_juxt {T : Diagram σ} (hT : T.Valid) (S : Diagram σ) (f h : End → ZMod 2) :
    pairing f h (juxt T S) = pairing f h T + pairing (f ∘ shift T) (h ∘ shift T) S := by
  unfold pairing
  rw [weigh_juxt]
  refine congrArg₂ (· + ·) (weigh_congr (fun x hx => ?_) f 0)
    (weigh_congr (fun x _ => ?_) (f ∘ shift T) 0)
  · rcases x with (i | i) | u
    · show weigh h 0 (juxt T S) (ind (Mark.under i)) = weigh h 0 T (ind (Mark.under i))
      rw [weigh_juxt, weigh_eq_zero (φ := ind (Mark.under i) ∘ _) fun y _ => if_neg fun e => ?_,
        add_zero]
      have hi : i < T.chords.length := chord_lt hT hx (c := i) rfl
      rcases y with (j | j) | u
      · cases e
      · have := Sum.inr.inj (Sum.inl.inj e : (Sum.inr _ : ℕ ⊕ ℕ) = Sum.inr i)
        dsimp only at this
        omega
      · cases e
    · rfl
    · rfl
  · rcases x with (i | i) | u
    · show weigh h 0 (juxt T S) (ind (Mark.under (i + T.chords.length))) =
        weigh (h ∘ shift T) 0 S (ind (Mark.under i))
      rw [weigh_juxt, weigh_eq_zero (φ := ind (Mark.under (i + T.chords.length))) fun y hy =>
        if_neg fun e => ?_, zero_add]
      · refine weigh_congr (fun y _ => if_congr ⟨fun e => ?_, fun e => by subst e; rfl⟩ rfl rfl)
          (h ∘ shift T) 0
        rcases y with (j | j) | u
        · cases e
        · have := Sum.inr.inj (Sum.inl.inj e : (Sum.inr _ : ℕ ⊕ ℕ) = Sum.inr _)
          dsimp only at this
          exact congrArg Mark.under (by omega)
        · cases e
      · have := chord_lt hT hy (c := i + T.chords.length) (by rw [e]; rfl)
        omega
    · rfl
    · rfl

/-- Renaming the ends carries the flows back. -/
theorem pairing_mapEnds (e : End → End) (d : Diagram σ) (f h : End → ZMod 2) :
    pairing f h (d.mapEnds e) = pairing (f ∘ e) (h ∘ e) d :=
  pairing_congr (fun φ _ => weigh_mapEnds e d f 0 φ) fun φ _ => weigh_mapEnds e d h 0 φ

/-! ### Doubling an edge -/

/-- The sum over the copies of a mark, in terms of the copies of its crossing. -/
theorem wordSum_unzipMark (φ : Mark → ZMod 2) (signs : List Bool) (t : Bool) (w : List Mark)
    (o : Bool) (c : ℕ) :
    wordSum φ (unzipMark signs t w o (Mark.over c)) =
        φ (Mark.over (c + if o then signs.length else 0)) +
          (if Mark.under c ∈ w then
            φ (Mark.over (c + (if o then signs.length else 0) + 2 * signs.length)) else 0) ∧
    wordSum φ (unzipMark signs t w o (Mark.under c)) =
        φ (Mark.under (c + if o then 2 * signs.length else 0)) +
          (if Mark.over c ∈ w then
            φ (Mark.under (c + (if o then 2 * signs.length else 0) + signs.length)) else 0) := by
  constructor <;> unfold unzipMark <;> dsimp only <;> split_ifs <;> simp [wordSum, add_comm]

/-- The pairing after an edge with the word `w` is doubled, its copies having the values `A`
and `B`, is the pairing before with the value `A + B` on the edge. The diagram is given by
the words `L` of its other edges with their values. -/
theorem total_doubled (signs : List Bool) (t : Bool) (w : List Mark) {A B A' B' : ZMod 2}
    (L L' : List (ZMod 2 × List Mark))
    (hw : ∀ x ∈ w, ∀ c, x.chord = some c → c < signs.length)
    (hL : ∀ p ∈ L, ∀ x ∈ p.2, ∀ c, x.chord = some c → c < signs.length)
    (hL' : ∀ p ∈ L', ∀ x ∈ p.2, ∀ c, x.chord = some c → c < signs.length)
    (H H₀ : Mark → ZMod 2) (hHu : ∀ c, H (Mark.under c) = 0) (hHw : H Mark.wen = 0)
    (hH₀u : ∀ c, H₀ (Mark.under c) = 0) (hH₀w : H₀ Mark.wen = 0)
    (hH₀ : ∀ c, H₀ (Mark.over c) = total (ind (Mark.under c)) ((A' + B', w) :: L'))
    (hH : ∀ j, H (Mark.over j) =
      total (fun x => wordSum (ind (Mark.under j)) (unzipMark signs t w false x)) L' +
        A' * wordSum (fun x => wordSum (ind (Mark.under j)) (unzipMark signs t w false x)) w +
        B' * wordSum (fun x => wordSum (ind (Mark.under j)) (unzipMark signs t w true x)) w) :
    total (fun x => wordSum H (unzipMark signs t w false x)) L +
        A * wordSum (fun x => wordSum H (unzipMark signs t w false x)) w +
        B * wordSum (fun x => wordSum H (unzipMark signs t w true x)) w =
      total H₀ ((A + B, w) :: L) := by
  set n := signs.length with hn
  have hlin : ∀ (k : ZMod 2) (ψ : Mark → ZMod 2) (u : List Mark),
      wordSum (fun x => k * ψ x) u = k * wordSum ψ u := fun k ψ u => by
    simp [wordSum, List.sum_map_mul_left]
  have htot : ∀ (k : ZMod 2) (ψ : Mark → ZMod 2),
      total (fun x => k * ψ x) L' = k * total ψ L' := fun k ψ => by
    unfold total
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun p _ => by rw [hlin]; ring)
  -- the value of `H` on the copies numbered `j` of a crossing
  have hev : ∀ (j : ℕ) (m : Mark) (a b : ZMod 2),
      (∀ x, (∀ i, x.chord = some i → i < n) →
        wordSum (ind (Mark.under j)) (unzipMark signs t w false x) = a * ind m x ∧
        wordSum (ind (Mark.under j)) (unzipMark signs t w true x) = b * ind m x) →
      H (Mark.over j) = a * (total (ind m) L' + A' * wordSum (ind m) w) +
        b * (B' * wordSum (ind m) w) := fun j m a b h => by
    rw [hH]
    have e1 : total (fun x => wordSum (ind (Mark.under j)) (unzipMark signs t w false x)) L' =
        total (fun x => a * ind m x) L' :=
      congrArg List.sum (List.map_congr_left fun p hp => congrArg (p.1 * ·)
        (wordSum_congr fun x hx => (h x (hL' p hp x hx)).1))
    rw [e1, htot, wordSum_congr fun x hx => (h x (hw x hx)).1, hlin,
      wordSum_congr fun x hx => (h x (hw x hx)).2, hlin]
    ring
  have four : ∀ c, c < n →
      H (Mark.over c) = total (ind (Mark.under c)) L' + A' * wordSum (ind (Mark.under c)) w ∧
      H (Mark.over (c + n)) = (if Mark.over c ∈ w then 1 else 0) *
        (total (ind (Mark.under c)) L' + A' * wordSum (ind (Mark.under c)) w) ∧
      H (Mark.over (c + 2 * n)) = B' * wordSum (ind (Mark.under c)) w ∧
      H (Mark.over (c + n + 2 * n)) = (if Mark.over c ∈ w then 1 else 0) *
        (B' * wordSum (ind (Mark.under c)) w) := by
    intro c hc
    set co : ZMod 2 := if Mark.over c ∈ w then 1 else 0 with hco
    have hunder : ∀ (j : ℕ) (a b : ZMod 2),
        (j = c ∧ a = 1 ∧ b = 0) ∨ (j = c + n ∧ a = co ∧ b = 0) ∨
          (j = c + 2 * n ∧ a = 0 ∧ b = 1) ∨ (j = c + n + 2 * n ∧ a = 0 ∧ b = co) →
        ∀ x, (∀ i, x.chord = some i → i < n) →
          wordSum (ind (Mark.under j)) (unzipMark signs t w false x) =
              a * ind (Mark.under c) x ∧
          wordSum (ind (Mark.under j)) (unzipMark signs t w true x) =
              b * ind (Mark.under c) x := by
      intro j a b hj x hx
      have hinj : ∀ p q : ℕ, Mark.under p = Mark.under q ↔ p = q :=
        fun p q => ⟨fun e => Sum.inr.inj (Sum.inl.inj e), congrArg Mark.under⟩
      rcases x with (i | i) | u
      · have hne : ∀ p q, Mark.over p ≠ Mark.under q := fun p q e => by cases e
        show wordSum _ (unzipMark signs t w false (Mark.over i)) = _ * ind _ (Mark.over i) ∧
          wordSum _ (unzipMark signs t w true (Mark.over i)) = _ * ind _ (Mark.over i)
        rw [(wordSum_unzipMark _ _ _ _ _ i).1, (wordSum_unzipMark _ _ _ _ _ i).1]
        simp [ind, hne]
      · have hi : i < n := hx i rfl
        show wordSum _ (unzipMark signs t w false (Mark.under i)) = _ * ind _ (Mark.under i) ∧
          wordSum _ (unzipMark signs t w true (Mark.under i)) = _ * ind _ (Mark.under i)
        rw [(wordSum_unzipMark _ _ _ _ _ i).2, (wordSum_unzipMark _ _ _ _ _ i).2]
        simp only [ind, hinj, Bool.false_eq_true, if_false, if_true, Nat.add_zero, ← hn]
        by_cases hic : i = c
        on_goal 1 => subst hic
        all_goals rcases hj with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        all_goals (try simp only [hco])
        all_goals constructor <;> split_ifs <;> first
          | (exfalso; omega)
          | simp
      · have hne : ∀ q, Mark.wen ≠ Mark.under q := fun q e => by cases e
        show wordSum _ (unzipMark signs t w false Mark.wen) = _ * ind _ Mark.wen ∧
          wordSum _ (unzipMark signs t w true Mark.wen) = _ * ind _ Mark.wen
        constructor <;> simp [unzipMark, wordSum, ind, hne]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hev c (Mark.under c) 1 0 (hunder c 1 0 (Or.inl ⟨rfl, rfl, rfl⟩))]
      ring
    · rw [hev _ (Mark.under c) co 0 (hunder _ co 0 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))]
      ring
    · rw [hev _ (Mark.under c) 0 1 (hunder _ 0 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))]
      ring
    · rw [hev _ (Mark.under c) 0 co (hunder _ 0 co (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))]
      ring
  -- the copies of a mark together count as the mark before
  have copies : ∀ x, (∀ i, x.chord = some i → i < n) →
      wordSum H (unzipMark signs t w false x) = H₀ x ∧
      (x ∈ w → wordSum H (unzipMark signs t w true x) = H₀ x) := by
    rintro ((i | i) | u) hx
    · obtain ⟨f1, f2, f3, f4⟩ := four i (hx i rfl)
      have hu : ∀ z : ZMod 2, (if Mark.under i ∈ w then z * wordSum (ind (Mark.under i)) w else 0)
          = z * wordSum (ind (Mark.under i)) w := fun z => by
        split_ifs with h
        · rfl
        · rw [wordSum_eq_zero, mul_zero]
          exact fun x hx => if_neg fun (e : x = Mark.under i) => h (e ▸ hx)
      refine ⟨?_, fun hm => ?_⟩
      · show wordSum H (unzipMark signs t w false (Mark.over i)) = H₀ (Mark.over i)
        rw [(wordSum_unzipMark H _ _ _ _ i).1, hH₀, total_cons]
        simp only [Bool.false_eq_true, if_false, Nat.add_zero, ← hn]
        rw [f1, f3, hu]
        ring
      · show wordSum H (unzipMark signs t w true (Mark.over i)) = H₀ (Mark.over i)
        rw [(wordSum_unzipMark H _ _ _ _ i).1, hH₀, total_cons]
        simp only [if_true, ← hn]
        rw [f2, f4, if_pos (show Mark.over i ∈ w from hm), one_mul, one_mul, hu]
        ring
    · have e : ∀ o, wordSum H (unzipMark signs t w o (Mark.under i)) = 0 := fun o => by
        rw [(wordSum_unzipMark H _ _ _ o i).2, hHu, hHu]
        simp
      exact ⟨(e false).trans (hH₀u i).symm, fun _ => (e true).trans (hH₀u i).symm⟩
    · have e : ∀ o, wordSum H (unzipMark signs t w o Mark.wen) = 0 := fun o => by
        simp [unzipMark, wordSum, hHw]
      exact ⟨(e false).trans hH₀w.symm, fun _ => (e true).trans hH₀w.symm⟩
  have eL : total (fun x => wordSum H (unzipMark signs t w false x)) L = total H₀ L :=
    congrArg List.sum (List.map_congr_left fun p hp => congrArg (p.1 * ·)
      (wordSum_congr fun x hx => (copies x (hL p hp x hx)).1))
  rw [eL, wordSum_congr fun x hx => (copies x (hw x hx)).1,
    wordSum_congr fun x hx => (copies x (hw x hx)).2 hx, total_cons]
  ring

end FlowPairing

end WFoamB
