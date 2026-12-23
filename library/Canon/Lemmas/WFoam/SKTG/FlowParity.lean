import Canon.Lemmas.WFoam.Renumber
import Canon.Lemmas.WFoam.SKTG.Chords
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# The framing parity of flows modulo two on diagrams of knotted graphs

Give every edge and closed component of a Gauss diagram a value modulo two, such that the three
values at every vertex have sum zero. The sum over the crossings of the value of the over
piece times the value of the under piece is the parity of the framing of the cycle that the
values cut out. It does not change under the spun first, the second, the third and the fourth
Reidemeister move, and so it is an invariant of isotopy.

## Main definitions

* `WFoamB.SKTG.Parity.selfPairing`: the sum over the crossings.
* `WFoamB.SKTG.Parity.Agree`: two diagrams with the same edges on which all flows have one
  self-pairing.

## Main results

* `WFoamB.SKTG.Parity.agree_of_move`: Reidemeister moves keep the self-pairing of every flow.
* `WFoamB.SKTG.Parity.selfPairing_eq_of_isotopic`: it is an invariant of isotopy.
-/

namespace WFoamB

namespace SKTG

namespace Parity

open Diagram

variable {σ τ : Type}

/-- The sum of a function over the marks of a word. -/
def wordSum (φ : Mark → ZMod 2) (w : List Mark) : ZMod 2 :=
  (w.map φ).sum

/-- The indicator function of a mark. -/
def ind (m : Mark) : Mark → ZMod 2 :=
  fun x => if x = m then 1 else 0

/-- The closed components with their values, the component number `k` having the value
`g k`. -/
def loopsVals : (ℕ → ZMod 2) → List (List Mark) → List (ZMod 2 × List Mark)
  | _, [] => []
  | g, w :: L => (g 0, w) :: loopsVals (fun k => g (k + 1)) L

/-- The sum of a function over the marks of valued words, each word counted with its value. -/
def total (φ : Mark → ZMod 2) (L : List (ZMod 2 × List Mark)) : ZMod 2 :=
  (L.map fun p => p.1 * wordSum φ p.2).sum

/-- The words of a diagram with their values: an edge has the value of `f` at its start. -/
def valued (f : End → ZMod 2) (g : ℕ → ZMod 2) (d : Diagram σ) : List (ZMod 2 × List Mark) :=
  (d.strands.map fun s => (f s.1, s.2.1)) ++ loopsVals g d.loops

/-- The sum of a function over the marks of a diagram, each counted with the value of its edge
or closed component. -/
def weigh (f : End → ZMod 2) (g : ℕ → ZMod 2) (d : Diagram σ) (φ : Mark → ZMod 2) : ZMod 2 :=
  total φ (valued f g d)

/-- The self-pairing of the values: the sum over the crossings of the value at the over
passage times the value at the under passage. -/
def selfPairing (f : End → ZMod 2) (g : ℕ → ZMod 2) (d : Diagram σ) : ZMod 2 :=
  ∑ c ∈ Finset.range d.chords.length,
    weigh f g d (ind (Mark.over c)) * weigh f g d (ind (Mark.under c))

/-- The pairs of ends of the edges. -/
def pairs (d : Diagram σ) : List (End × End) :=
  d.strands.map fun s => (s.1, s.2.2)

/-- A flow modulo two: the values at the two ends of every edge are equal, and those at the
three legs of each vertex in `V` have sum zero. -/
def IsFlow (V : ℕ → Prop) (d : Diagram σ) (f : End → ZMod 2) : Prop :=
  (∀ p ∈ pairs d, f p.1 = f p.2) ∧
    ∀ v, V v → f (End.leg v 0) + f (End.leg v 1) + f (End.leg v 2) = 0

/-- Two diagrams have the same edges and closed components, and every flow has the same
self-pairing on both. -/
def Agree (V : ℕ → Prop) (a b : Diagram σ) : Prop :=
  (pairs b).Perm (pairs a) ∧ b.loops.length = a.loops.length ∧
    ∀ f g, IsFlow V a f → selfPairing f g a = selfPairing f g b

/-- The vertices of a diagram. -/
abbrev vertexSet (d : Diagram σ) : ℕ → Prop :=
  fun v => v < d.vertices.length

theorem IsFlow.congr {V : ℕ → Prop} {a : Diagram σ} {b : Diagram τ} {f : End → ZMod 2}
    (h : (pairs b).Perm (pairs a)) (hf : IsFlow V a f) : IsFlow V b f :=
  ⟨fun p hp => hf.1 p (h.subset hp), hf.2⟩

theorem Agree.refl (V : ℕ → Prop) (a : Diagram σ) : Agree V a a :=
  ⟨List.Perm.refl _, rfl, fun _ _ _ => rfl⟩

theorem Agree.symm {V : ℕ → Prop} {a b : Diagram σ} (h : Agree V a b) : Agree V b a :=
  ⟨h.1.symm, h.2.1.symm, fun f g hf => (h.2.2 f g (hf.congr h.1.symm)).symm⟩

theorem Agree.trans {V : ℕ → Prop} {a b c : Diagram σ} (h : Agree V a b) (h' : Agree V b c) :
    Agree V a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1,
    fun f g hf => (h.2.2 f g hf).trans (h'.2.2 f g (hf.congr h.1))⟩

theorem IsFlow.eq {V : ℕ → Prop} {d : Diagram σ} {f : End → ZMod 2} (hf : IsFlow V d f)
    {s : Strand} (hs : s ∈ d.strands) : f s.1 = f s.2.2 :=
  hf.1 (s.1, s.2.2) (List.mem_map.2 ⟨s, hs, rfl⟩)

/-! ### Sums over valued words -/

theorem wordSum_append (φ : Mark → ZMod 2) (u w : List Mark) :
    wordSum φ (u ++ w) = wordSum φ u + wordSum φ w := by
  simp [wordSum]

theorem wordSum_flatMap (φ : Mark → ZMod 2) (F : Mark → List Mark) (w : List Mark) :
    wordSum φ (w.flatMap F) = wordSum (fun x => wordSum φ (F x)) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.flatMap_cons, wordSum_append, ih]
    simp [wordSum]

theorem wordSum_map (φ : Mark → ZMod 2) (F : Mark → Mark) (w : List Mark) :
    wordSum φ (w.map F) = wordSum (φ ∘ F) w := by
  simp [wordSum, List.map_map]

theorem wordSum_congr {φ ψ : Mark → ZMod 2} {w : List Mark} (h : ∀ x ∈ w, φ x = ψ x) :
    wordSum φ w = wordSum ψ w := by
  unfold wordSum
  rw [List.map_congr_left h]

theorem wordSum_eq_zero {φ : Mark → ZMod 2} {w : List Mark} (h : ∀ x ∈ w, φ x = 0) :
    wordSum φ w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [wordSum, List.map_cons, List.sum_cons, h a List.mem_cons_self]
    simpa [wordSum] using ih fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem loopsVals_map_snd : ∀ (g : ℕ → ZMod 2) (L : List (List Mark)),
    (loopsVals g L).map Prod.snd = L
  | _, [] => rfl
  | g, w :: L => by rw [loopsVals, List.map_cons, loopsVals_map_snd]

theorem valued_map_snd (f : End → ZMod 2) (g : ℕ → ZMod 2) (d : Diagram σ) :
    (valued f g d).map Prod.snd = d.words := by
  simp [valued, Diagram.words, loopsVals_map_snd, List.map_map, Function.comp_def]

theorem loopsVals_map (F : List Mark → List Mark) : ∀ (g : ℕ → ZMod 2) (L : List (List Mark)),
    loopsVals g (L.map F) = (loopsVals g L).map fun p => (p.1, F p.2)
  | _, [] => rfl
  | g, w :: L => by rw [List.map_cons, loopsVals, loopsVals, List.map_cons, loopsVals_map F]

theorem loopsVals_append : ∀ (g : ℕ → ZMod 2) (A B : List (List Mark)),
    loopsVals g (A ++ B) = loopsVals g A ++ loopsVals (fun k => g (A.length + k)) B
  | g, [], B => by simp [loopsVals]
  | g, w :: A, B => by
    rw [List.cons_append, loopsVals, loopsVals_append, loopsVals, List.cons_append]
    simp [Nat.add_right_comm]

theorem valued_mapWords {d d' : Diagram σ} (F : List Mark → List Mark)
    (hs : d'.strands = d.strands.map fun s => (s.1, F s.2.1, s.2.2))
    (hl : d'.loops = d.loops.map F) (f : End → ZMod 2) (g : ℕ → ZMod 2) :
    valued f g d' = (valued f g d).map fun p => (p.1, F p.2) := by
  simp [valued, hs, hl, loopsVals_map, List.map_map, Function.comp_def]

theorem weigh_mapMarks (F : Mark → Mark) (d : Diagram σ) (f : End → ZMod 2) (g : ℕ → ZMod 2)
    (φ : Mark → ZMod 2) : weigh f g (d.mapMarks F) φ = weigh f g d (φ ∘ F) := by
  unfold weigh total
  rw [valued_mapWords (d := d) (d' := d.mapMarks F) (List.map F) rfl rfl]
  simp [List.map_map, Function.comp_def, wordSum_map]

theorem weigh_bindMarks (F : Mark → List Mark) (d : Diagram σ) (f : End → ZMod 2)
    (g : ℕ → ZMod 2) (φ : Mark → ZMod 2) :
    weigh f g (d.bindMarks F) φ = weigh f g d (fun x => wordSum φ (F x)) := by
  unfold weigh total
  rw [valued_mapWords (d := d) (d' := d.bindMarks F) (fun w => w.flatMap F) rfl rfl]
  simp [List.map_map, Function.comp_def, wordSum_flatMap]

theorem weigh_congr {d : Diagram σ} {φ ψ : Mark → ZMod 2} (h : ∀ x ∈ d.marks, φ x = ψ x)
    (f : End → ZMod 2) (g : ℕ → ZMod 2) : weigh f g d φ = weigh f g d ψ := by
  unfold weigh total
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  rw [wordSum_congr fun x hx => h x (List.mem_flatten.2 ⟨p.2, ?_, hx⟩)]
  rw [← valued_map_snd f g d]
  exact List.mem_map_of_mem hp

theorem weigh_eq_zero {d : Diagram σ} {φ : Mark → ZMod 2} (h : ∀ x ∈ d.marks, φ x = 0)
    (f : End → ZMod 2) (g : ℕ → ZMod 2) : weigh f g d φ = 0 := by
  rw [weigh_congr (ψ := fun _ => 0) h]
  unfold weigh total
  rw [List.map_congr_left (g := fun _ => (0 : ZMod 2)) fun p _ => by
    rw [wordSum_eq_zero fun _ _ => rfl, mul_zero]]
  simp

theorem selfPairing_congr {d : Diagram σ} {d' : Diagram τ} {f f' : End → ZMod 2}
    {g g' : ℕ → ZMod 2} (hn : d'.chords.length = d.chords.length)
    (h : ∀ φ, weigh f' g' d' φ = weigh f g d φ) :
    selfPairing f' g' d' = selfPairing f g d := by
  simp [selfPairing, hn, h]

/-- When a mark occurs once, its value is that of the word in which it occurs. -/
theorem total_ind_of_count_eq_one {m : Mark} : ∀ {L : List (ZMod 2 × List Mark)},
    (L.map Prod.snd).flatten.count m = 1 → ∀ p ∈ L, m ∈ p.2 → total (ind m) L = p.1
  | [], _, _, h, _ => absurd h (List.not_mem_nil)
  | q :: L, hc, p, hp, hm => by
    have hcount : ∀ w : List Mark, wordSum (ind m) w = (w.count m : ℕ) := fun w => by
      induction w with
      | nil => rfl
      | cons a w ih =>
        have e : wordSum (ind m) (a :: w) = ind m a + wordSum (ind m) w := rfl
        rw [e, ih, List.count_cons]
        by_cases ha : a = m <;> simp [ind, ha, add_comm]
    simp only [List.map_cons, List.flatten_cons, List.count_append] at hc
    have hz : total (ind m) (q :: L) = q.1 * wordSum (ind m) q.2 + total (ind m) L := rfl
    rw [hz, hcount]
    rcases List.mem_cons.1 hp with rfl | hp
    · have h1 : 0 < p.2.count m := List.count_pos_iff.2 hm
      have h2 : (L.map Prod.snd).flatten.count m = 0 := by omega
      have h3 : total (ind m) L = 0 := by
        unfold total
        rw [List.map_congr_left (g := fun _ => (0 : ZMod 2)) fun r hr => by
          rw [wordSum_eq_zero, mul_zero]
          intro x hx
          rw [ind, if_neg]
          rintro rfl
          exact List.count_eq_zero.1 h2 (List.mem_flatten.2 ⟨r.2, List.mem_map_of_mem hr, hx⟩)]
        simp
      rw [h3, show p.2.count m = 1 by omega]
      simp
    · have h1 : 0 < (L.map Prod.snd).flatten.count m :=
        List.count_pos_iff.2 (List.mem_flatten.2 ⟨p.2, List.mem_map_of_mem hp, hm⟩)
      rw [show q.2.count m = 0 by omega, total_ind_of_count_eq_one (by omega) p hp hm]
      simp

/-- Every passage of a crossing occurs once among the marks of a valid diagram. -/
theorem count_mark {d : Diagram σ} (hd : d.Valid) {c : ℕ} (hc : c < d.chords.length) :
    d.marks.count (Mark.over c) = 1 ∧ d.marks.count (Mark.under c) = 1 := by
  have key : ∀ m : Mark, m ≠ Mark.wen →
      m ∈ (List.range d.chords.length).flatMap (fun c => [Mark.over c, Mark.under c]) →
      d.marks.count m = 1 := fun m hm hmem => by
    rw [← List.count_filter (p := fun x => decide (x ≠ Mark.wen)) (decide_eq_true hm),
      hd.2.count_eq]
    exact List.count_eq_one_of_mem (nodup_flatMap_passages List.nodup_range) hmem
  exact ⟨key _ (fun e => by cases e) (List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, by simp⟩),
    key _ (fun e => by cases e) (List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, by simp⟩)⟩

/-- The crossing of a mark of a valid diagram is one of its crossings. -/
theorem chord_lt {d : Diagram σ} (hd : d.Valid) {x : Mark} (hx : x ∈ d.marks) {c : ℕ}
    (hc : x.chord = some c) : c < d.chords.length := by
  rcases hd.mark_lt hx with rfl | ⟨j, hj, rfl | rfl⟩ <;>
    simp [Mark.chord] at hc <;> omega

/-- Two passages in one word have one value. -/
theorem weigh_ind_eq_of_adjacent {d : Diagram σ} {x y : Mark} (hx : d.marks.count x = 1)
    (hy : d.marks.count y = 1) (h : Adjacent x y d) (f : End → ZMod 2) (g : ℕ → ZMod 2) :
    weigh f g d (ind x) = weigh f g d (ind y) := by
  obtain ⟨w, hw, hxw, hyw⟩ : ∃ w ∈ d.words, x ∈ w ∧ y ∈ w := by
    rcases h with ⟨w, hw, hi⟩ | ⟨w, hw, hi⟩ <;>
      exact ⟨w, hw, hi.subset (by simp), hi.subset (by simp)⟩
  rw [← valued_map_snd f g d] at hw
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
  have e : d.marks = ((valued f g d).map Prod.snd).flatten := by rw [valued_map_snd]; rfl
  rw [e] at hx hy
  exact (total_ind_of_count_eq_one hx p hp hxw).trans
    (total_ind_of_count_eq_one hy p hp hyw).symm

/-- An indicator function composed with an involution is an indicator function. -/
theorem ind_comp {F : Mark → Mark} (hF : ∀ z, F (F z) = z) (m : Mark) :
    ind m ∘ F = ind (F m) :=
  funext fun z => if_congr ⟨fun h => by rw [← h, hF], fun h => by rw [h, hF]⟩ rfl rfl

theorem pairs_reword {d d' : Diagram σ} (F : Strand → List Mark)
    (hs : d'.strands = d.strands.map fun s => (s.1, F s, s.2.2)) : pairs d' = pairs d := by
  simp [pairs, hs, List.map_map, Function.comp_def]

theorem pairs_insertAt (ε : End) (x : Mark) (d : Diagram σ) :
    pairs (insertAt ε x d) = pairs d := by
  refine pairs_reword (fun s => if s.1 = ε then x :: s.2.1 else
    if s.2.2 = ε then s.2.1 ++ [x] else s.2.1) (List.map_congr_left fun s _ => ?_)
  by_cases h1 : s.1 = ε <;> by_cases h2 : s.2.2 = ε <;> simp [h1, h2]

/-! ### The spun first and the third move, renumberings -/

/-- Exchanging two marks with one value keeps all values. -/
theorem weigh_ind_swapMarks {d : Diagram σ} {x y : Mark} {f : End → ZMod 2} {g : ℕ → ZMod 2}
    (h : weigh f g d (ind x) = weigh f g d (ind y)) (m : Mark) :
    weigh f g (d.swapMarks x y) (ind m) = weigh f g d (ind m) := by
  rw [Diagram.swapMarks, weigh_mapMarks]
  rw [ind_comp (fun z => by split_ifs <;> simp_all)]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

/-- Exchanging the numbers of two crossings keeps the self-pairing. -/
theorem selfPairing_swapChords {d : Diagram σ} {a b : ℕ} (ha : a < d.chords.length)
    (hb : b < d.chords.length) (f : End → ZMod 2) (g : ℕ → ZMod 2) :
    selfPairing f g (d.swapChords a b) = selfPairing f g d := by
  have hlt : ∀ i, i < d.chords.length → Equiv.swap a b i < d.chords.length := fun i hi => by
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  have hlen : (d.swapChords a b).chords.length = d.chords.length := by
    have h0 : ∀ i ∈ List.range d.chords.length,
        d.chords[if i = a then b else if i = b then a else i]?.isSome := fun i hi => by
      have := hlt i (List.mem_range.1 hi)
      rw [Equiv.swap_apply_def] at this
      simpa using this
    show (List.filterMap _ _).length = _
    rw [List.length_filterMap_eq_countP, List.countP_eq_length.2 h0, List.length_range]
  have hw : ∀ φ, weigh f g (d.swapChords a b) φ =
      weigh f g d (φ ∘ Mark.map (Equiv.swap a b)) := fun φ => by
    have e : (fun c => if c = a then b else if c = b then a else c) = ⇑(Equiv.swap a b) :=
      funext fun c => (Equiv.swap_apply_def a b c).symm
    rw [← e, ← weigh_mapMarks]
    rfl
  have hinv : ∀ z, Mark.map (Equiv.swap a b) (Mark.map (Equiv.swap a b) z) = z := by
    rintro ((k | k) | u)
    · exact congrArg Mark.over (Equiv.swap_apply_self a b k)
    · exact congrArg Mark.under (Equiv.swap_apply_self a b k)
    · rfl
  have hm : ∀ c, ind (Mark.over c) ∘ Mark.map (Equiv.swap a b) =
      ind (Mark.over (Equiv.swap a b c)) ∧ ind (Mark.under c) ∘ Mark.map (Equiv.swap a b) =
      ind (Mark.under (Equiv.swap a b c)) :=
    fun c => ⟨ind_comp hinv _, ind_comp hinv _⟩
  unfold selfPairing
  simp only [hlen, hw, (hm _).1, (hm _).2]
  exact Finset.sum_nbij' (Equiv.swap a b) (Equiv.swap a b)
    (fun i hi => Finset.mem_range.2 (hlt i (Finset.mem_range.1 hi)))
    (fun i hi => Finset.mem_range.2 (hlt i (Finset.mem_range.1 hi)))
    (fun i _ => Equiv.swap_apply_self a b i) (fun i _ => Equiv.swap_apply_self a b i)
    (fun i _ => rfl)

theorem selfPairing_eq_of_forall {d d' : Diagram σ} {f : End → ZMod 2} {g : ℕ → ZMod 2}
    (hn : d'.chords.length = d.chords.length)
    (h : ∀ m, weigh f g d' (ind m) = weigh f g d (ind m)) :
    selfPairing f g d' = selfPairing f g d := by
  simp [selfPairing, hn, h]

/-! ### Removing crossings -/

/-- Forgetting crossings without marks keeps the self-pairing. -/
theorem selfPairing_compact {d : Diagram σ}
    (hb : ∀ x ∈ d.marks, ∀ c, x.chord = some c → c < d.chords.length) (f : End → ZMod 2)
    (g : ℕ → ZMod 2) : selfPairing f g (compact d) = selfPairing f g d := by
  set p : ℕ → Bool := fun c => decide (Mark.over c ∉ d.marks ∧ Mark.under c ∉ d.marks) with hp
  set n := d.chords.length
  set S := shiftDown ((List.range n).filter p) with hS
  have hperm : (((List.range n).filter fun c => !p c).map S).Perm
      (List.range ((List.range n).filter fun c => !p c).length) := by
    rw [hS]
    simpa using List.Perm.of_eq (map_shiftDown_filter (fun c => !p c) n)
  have hlen : (compact d).chords.length = ((List.range n).filter fun c => !p c).length := by
    show ((d.chords.zipIdx.filter fun a => decide (a.2 ∉ (List.range n).filter p)).map
      Prod.fst).length = _
    rw [List.length_map, length_filter_zipIdx d.chords
      (fun c => decide (c ∉ (List.range n).filter p))]
    refine congrArg List.length (List.filter_congr fun c hc => ?_)
    have hc' : c < n := List.mem_range.1 hc
    simp [List.mem_filter, hc']
  have hinj : ∀ i ∈ (List.range n).filter (fun c => !p c),
      ∀ j ∈ (List.range n).filter (fun c => !p c), S i = S j → i = j :=
    fun i hi j hj e => List.inj_on_of_nodup_map (hperm.nodup_iff.2 List.nodup_range) hi hj e
  have hused : ∀ x ∈ d.marks, ∀ c, x.chord = some c →
      c ∈ (List.range n).filter fun c => !p c := fun x hx c hc => by
    refine List.mem_filter.2 ⟨List.mem_range.2 (hb x hx c hc), ?_⟩
    rcases x with (k | k) | u
    · obtain rfl : k = c := by simpa [Mark.chord] using hc
      simp [hp]
      exact Or.inl hx
    · obtain rfl : k = c := by simpa [Mark.chord] using hc
      simp [hp]
      exact Or.inr hx
    · simp [Mark.chord] at hc
  have hw : ∀ i ∈ (List.range n).filter (fun c => !p c),
      weigh f g (compact d) (ind (Mark.over (S i))) = weigh f g d (ind (Mark.over i)) ∧
      weigh f g (compact d) (ind (Mark.under (S i))) = weigh f g d (ind (Mark.under i)) :=
    fun i hi => by
    have e : ∀ φ, weigh f g (compact d) φ = weigh f g d (φ ∘ Mark.map S) := fun φ => by
      rw [← weigh_mapMarks]
      rfl
    rw [e, e]
    constructor <;> refine weigh_congr (fun x hx => ?_) f g <;>
      refine if_congr ⟨fun h => ?_, fun h => by subst h; rfl⟩ rfl rfl
    · rcases x with (k | k) | u
      · exact congrArg Mark.over (hinj k (hused _ hx k rfl) i hi (Sum.inl.inj (Sum.inl.inj h)))
      · exact absurd (Sum.inl.inj h) fun e => by cases e
      · exact absurd h fun e => by cases e
    · rcases x with (k | k) | u
      · exact absurd (Sum.inl.inj h) fun e => by cases e
      · exact congrArg Mark.under (hinj k (hused _ hx k rfl) i hi (Sum.inr.inj (Sum.inl.inj h)))
      · exact absurd h fun e => by cases e
  unfold selfPairing
  rw [hlen]
  have hsum : ∀ (F : ℕ → ZMod 2) (k : ℕ),
      ∑ c ∈ Finset.range k, F c = ((List.range k).map F).sum := fun F k => rfl
  rw [hsum, hsum, ← ((hperm.map _).sum_eq), List.map_map,
    List.map_congr_left (g := fun i => weigh f g d (ind (Mark.over i)) *
      weigh f g d (ind (Mark.under i))) fun i hi => by
        rw [Function.comp_apply, (hw i hi).1, (hw i hi).2]]
  have hzero : ∀ i ∈ (List.range n).filter p,
      weigh f g d (ind (Mark.over i)) * weigh f g d (ind (Mark.under i)) = 0 := fun i hi => by
    have hi' := of_decide_eq_true (List.mem_filter.1 hi).2
    rw [weigh_eq_zero (φ := ind (Mark.over i)) (fun x hx =>
      if_neg fun (e : x = Mark.over i) => hi'.1 (e ▸ hx)), zero_mul]
  rw [← ((List.filter_append_perm (fun c => !p c) (List.range n)).map _).sum_eq,
    List.map_append, List.sum_append]
  simp only [Bool.not_not]
  rw [List.map_congr_left (g := fun _ => (0 : ZMod 2)) hzero]
  simp

/-- The second move keeps the self-pairing. -/
theorem selfPairing_removeChords {d : Diagram Bool} (hd : d.Valid) {a b : ℕ}
    (ha : a < d.chords.length) (hb : b < d.chords.length) (hab : a ≠ b)
    (ho : Adjacent (Mark.over a) (Mark.over b) d)
    (hu : Adjacent (Mark.under a) (Mark.under b) d) (f : End → ZMod 2) (g : ℕ → ZMod 2) :
    selfPairing f g (d.removeChords [a, b]) = selfPairing f g d := by
  set q : Mark → Bool := fun x => decide (∀ c ∈ [a, b], x.chord ≠ some c) with hq
  set e : Diagram Bool := (d.setStrands (d.strands.map fun s =>
    (s.1, s.2.1.filter q, s.2.2))).setLoops (d.loops.map fun w => w.filter q) with he
  have hmarks : ∀ x ∈ e.marks, x ∈ d.marks := fun x hx => by
    rw [he, marks_filterWords] at hx
    exact List.mem_of_mem_filter hx
  show selfPairing f g (compact e) = _
  rw [selfPairing_compact (fun x hx c hc => chord_lt hd (hmarks x hx) hc)]
  have hfilter : ∀ (φ : Mark → ZMod 2) (w : List Mark),
      wordSum φ (w.filter q) = wordSum (fun x => if q x then φ x else 0) w := fun φ w => by
    induction w with
    | nil => rfl
    | cons x w ih =>
      have e2 : wordSum (fun x => if q x then φ x else 0) (x :: w) = (if q x then φ x else 0) +
          wordSum (fun x => if q x then φ x else 0) w := rfl
      rw [e2, ← ih, List.filter_cons]
      split_ifs <;> simp [wordSum]
  have hw : ∀ φ, weigh f g e φ = weigh f g d (fun x => if q x then φ x else 0) := fun φ => by
    unfold weigh total
    rw [valued_mapWords (d := d) (d' := e) (List.filter q) rfl rfl]
    simp [List.map_map, Function.comp_def, hfilter]
  set F : ℕ → ZMod 2 := fun c =>
    weigh f g d (ind (Mark.over c)) * weigh f g d (ind (Mark.under c))
  have hval : ∀ c, weigh f g e (ind (Mark.over c)) * weigh f g e (ind (Mark.under c)) =
      if c = a ∨ c = b then 0 else F c := fun c => by
    rw [hw, hw]
    by_cases hc : c = a ∨ c = b
    · rw [if_pos hc, weigh_eq_zero (φ := fun x => if q x then ind (Mark.over c) x else 0)
        (fun x _ => ?_), zero_mul]
      by_cases hx : x = Mark.over c
      · subst hx
        rcases hc with rfl | rfl <;> simp [hq, Mark.chord, Mark.over]
      · simp [ind, hx]
    · rw [if_neg hc]
      have hne := not_or.1 hc
      have hq' : ∀ m : Mark, m.chord = some c → (fun x => if q x then ind m x else 0) = ind m :=
        fun m hm => funext fun x => by
          by_cases hx : x = m
          · subst hx
            simp [hq, hm, hne.1, hne.2]
          · simp [ind, hx]
      rw [hq' _ rfl, hq' _ rfl]
  have hFab : F a = F b := by
    show _ * _ = _ * _
    rw [weigh_ind_eq_of_adjacent (count_mark hd ha).1 (count_mark hd hb).1 ho,
      weigh_ind_eq_of_adjacent (count_mark hd ha).2 (count_mark hd hb).2 hu]
  unfold selfPairing
  rw [show e.chords = d.chords from rfl, Finset.sum_congr rfl fun c _ => hval c]
  show _ = ∑ c ∈ Finset.range d.chords.length, F c
  have hsub : ({a, b} : Finset ℕ) ⊆ Finset.range d.chords.length := by
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact Finset.mem_range.2 ha
    · exact Finset.mem_range.2 ((Finset.mem_singleton.1 hc) ▸ hb)
  rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub (f := F), Finset.sum_pair hab,
    Finset.sum_pair hab, hFab]
  simp only [true_or, or_true, if_true, add_zero, CharTwo.add_self_eq_zero]
  refine Finset.sum_congr rfl fun c hc => if_neg ?_
  simpa using (Finset.mem_sdiff.1 hc).2

/-! ### The fourth move -/

/-- A mark put on the edge at an end counts with the value at that end. -/
theorem weigh_insertAt {d : Diagram σ} (hd : d.HasSkeleton) {ε : End} (he : ε ∈ d.strandEnds)
    (x : Mark) {f : End → ZMod 2} (hf : ∀ s ∈ d.strands, f s.1 = f s.2.2) (g : ℕ → ZMod 2)
    (φ : Mark → ZMod 2) :
    weigh f g (insertAt ε x d) φ = weigh f g d φ + f ε * φ x := by
  obtain ⟨s, hs, hse⟩ := List.mem_flatMap.1 he
  have hse' : s.1 = ε ∨ s.2.2 = ε := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hse
    exact hse.imp Eq.symm Eq.symm
  have hp := List.perm_cons_erase hs
  have key : ∀ (L : List Strand), total φ ((L.map fun t => (f t.1, t.2.1)) ++ loopsVals g d.loops)
      = (L.map fun t => f t.1 * wordSum φ t.2.1).sum + total φ (loopsVals g d.loops) := fun L => by
    simp [total, List.map_map, Function.comp_def]
  set G : Strand → Strand := fun t =>
    if t.1 = ε then (t.1, x :: t.2.1, t.2.2)
    else if t.2.2 = ε then (t.1, t.2.1 ++ [x], t.2.2) else t with hG
  show total φ (((d.strands.map G).map fun t => (f t.1, t.2.1)) ++ loopsVals g d.loops) =
    total φ ((d.strands.map fun t => (f t.1, t.2.1)) ++ loopsVals g d.loops) + f ε * φ x
  rw [key, key, List.map_map, ((hp.map _).sum_eq), ((hp.map _).sum_eq)]
  have hrest : ∀ t ∈ d.strands.erase s, G t = t := fun t ht => by
    have hnd : d.strands.Nodup := List.Nodup.of_map _ (HasSkeleton.nodup_starts hd)
    obtain ⟨hne, htm⟩ := (List.Nodup.mem_erase_iff hnd).1 ht
    have h1 : ¬ (t.1 = ε ∨ t.2.2 = ε) := fun h => hne (eq_of_at hd htm hs h hse')
    simp [hG, not_or.1 h1]
  have hs' : f (G s).1 * wordSum φ (G s).2.1 = f s.1 * wordSum φ s.2.1 + f ε * φ x := by
    by_cases h1 : s.1 = ε
    · rw [show G s = (s.1, x :: s.2.1, s.2.2) from if_pos h1, ← h1]
      show f s.1 * (φ x + wordSum φ s.2.1) = _
      ring
    · have h2 := hse'.resolve_left h1
      rw [show G s = (s.1, s.2.1 ++ [x], s.2.2) from (if_neg h1).trans (if_pos h2), ← h2, ← hf s hs,
        wordSum_append]
      simp [wordSum, mul_add]
  simp only [List.map_cons, List.sum_cons, Function.comp_apply, hs']
  rw [List.map_congr_left (g := fun t => f t.1 * wordSum φ t.2.1) fun t ht => by
    simp only [Function.comp_apply, hrest t ht]]
  ring

/-- The value of a mark next to an end is the value at that end. -/
theorem weigh_ind_nextTo {d : Diagram σ} {m : Mark} (hc : d.marks.count m = 1) {ε : End}
    (h : NextTo m ε d) {f : End → ZMod 2} (hf : ∀ s ∈ d.strands, f s.1 = f s.2.2)
    (g : ℕ → ZMod 2) : weigh f g d (ind m) = f ε := by
  obtain ⟨s, hs, hse⟩ := h
  have hp : (f s.1, s.2.1) ∈ valued f g d :=
    List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩)
  have e : d.marks = ((valued f g d).map Prod.snd).flatten := by rw [valued_map_snd]; rfl
  rw [e] at hc
  rcases hse with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1]
    exact total_ind_of_count_eq_one hc _ hp (List.mem_of_head? h2)
  · rw [← h1, ← hf s hs]
    exact total_ind_of_count_eq_one hc _ hp (List.mem_of_getLast? h2)

/-- The values after a crossing `c` of a piece with a leg is replaced by two crossings with
the two other legs, for the marks `P k` on the pieces and `L k` on the legs. -/
theorem sum_split_crossing {d d' : Diagram σ} {c n : ℕ} (hc : c < n)
    (hlt : ∀ x ∈ d.marks, ∀ k, x.chord = some k → k < n)
    {P L : ℕ → Mark} (hPL : ∀ j k, P j ≠ L k) (hP : Function.Injective P)
    (hL : Function.Injective L) (hPc : ∀ k, (P k).chord = some k)
    (hLc : ∀ k, (L k).chord = some k) {a b : ZMod 2}
    (f : End → ZMod 2) (g : ℕ → ZMod 2)
    (hw : ∀ φ, weigh f g d' φ =
      weigh f g d (fun x => if x = L c then 0 else if x = P c then φ (P c) + φ (P n) else φ x) +
        a * φ (L c) + b * φ (L n))
    (ha : weigh f g d (ind (L c)) + a + b = 0) :
    ∑ k ∈ Finset.range (n + 1), weigh f g d' (ind (P k)) * weigh f g d' (ind (L k)) =
      ∑ k ∈ Finset.range n, weigh f g d (ind (P k)) * weigh f g d (ind (L k)) := by
  have hfresh : ∀ x ∈ d.marks, x ≠ P n ∧ x ≠ L n := fun x hx =>
    ⟨fun e => Nat.lt_irrefl n (hlt x hx n (e ▸ hPc n)),
      fun e => Nat.lt_irrefl n (hlt x hx n (e ▸ hLc n))⟩
  have hcn : c ≠ n := Nat.ne_of_lt hc
  have hself : ∀ m, ind m m = 1 := fun m => if_pos rfl
  have hother : ∀ {m x : Mark}, x ≠ m → ind m x = 0 := fun h => if_neg h
  have hP' : ∀ k, weigh f g d' (ind (P k)) =
      weigh f g d (ind (if k = n then P c else P k)) := fun k => by
    rw [hw, hother (hPL k c).symm, hother (hPL k n).symm, mul_zero, mul_zero, add_zero, add_zero]
    refine weigh_congr (fun x hx => ?_) f g
    by_cases h1 : x = L c
    · subst h1
      rw [if_pos rfl, hother]
      split_ifs <;> exact (hPL _ _).symm
    · rw [if_neg h1]
      by_cases h2 : x = P c
      · subst h2
        by_cases hk : k = n
        · subst hk
          rw [if_pos rfl, if_pos rfl, hself, hself, hother (fun e => hcn (hP e)), zero_add]
        · rw [if_pos rfl, if_neg hk, hother (fun e => hk (hP e).symm), add_zero]
      · rw [if_neg h2]
        by_cases hk : k = n
        · subst hk
          rw [if_pos rfl, hother (hfresh x hx).1, hother h2]
        · rw [if_neg hk]
  have hL' : ∀ k, k ≠ c → k ≠ n →
      weigh f g d' (ind (L k)) = weigh f g d (ind (L k)) := fun k h h' => by
    rw [hw, hother (fun e => h (hL e).symm), hother (fun e => h' (hL e).symm), mul_zero,
      mul_zero, add_zero, add_zero]
    refine weigh_congr (fun x _ => ?_) f g
    by_cases h1 : x = L c
    · subst h1
      rw [if_pos rfl, hother (fun e => h (hL e).symm)]
    · rw [if_neg h1]
      by_cases h2 : x = P c
      · subst h2
        rw [if_pos rfl, hother (hPL c k), hother (hPL n k), add_zero]
      · rw [if_neg h2]
  have hz : ∀ k, k = c ∨ k = n → weigh f g d
      (fun x => if x = L c then 0 else if x = P c then ind (L k) (P c) + ind (L k) (P n)
        else ind (L k) x) = 0 := fun k hk => by
    refine weigh_eq_zero (fun x hx => ?_) f g
    rw [hother (hPL c k), hother (hPL n k), add_zero]
    split_ifs with h1 h2
    · rfl
    · rfl
    · refine hother ?_
      rcases hk with rfl | rfl
      · exact h1
      · exact (hfresh x hx).2
  have hLc' : weigh f g d' (ind (L c)) = a := by
    rw [hw, hz c (Or.inl rfl), hself, hother (fun e => hcn (hL e).symm)]
    simp
  have hLn : weigh f g d' (ind (L n)) = b := by
    rw [hw, hz n (Or.inr rfl), hself, hother (fun e => hcn (hL e))]
    simp
  have hterm : ∀ k ∈ Finset.range n, weigh f g d' (ind (P k)) * weigh f g d' (ind (L k)) =
      weigh f g d (ind (P k)) * weigh f g d (ind (L k)) +
        if k = c then weigh f g d (ind (P c)) * (a + weigh f g d (ind (L c))) else 0 :=
    fun k hk => by
    have hkn := Nat.ne_of_lt (Finset.mem_range.1 hk)
    rw [hP', if_neg hkn]
    by_cases h : k = c
    · subst h
      rw [if_pos rfl, hLc', mul_add, add_comm (weigh f g d (ind (P k)) * a), ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add]
    · rw [if_neg h, add_zero, hL' k h hkn]
  rw [Finset.sum_range_succ, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hc), hP', if_pos rfl, hLn, add_assoc,
    ← mul_add]
  rw [show a + weigh f g d (ind (L c)) + b = 0 by rw [← ha]; ring, mul_zero, add_zero]

/-- The fourth move keeps the self-pairing of flows. -/
theorem selfPairing_slide {d : Diagram Bool} (hd : d.Valid) {up : Bool} {v : ℕ} {l : Leg}
    {c : ℕ} (hv : v < d.vertices.length) (hc : c < d.chords.length)
    (hn : NextTo (if up then Mark.under c else Mark.over c) (End.leg v l) d)
    {f : End → ZMod 2} (hf : IsFlow (vertexSet d) d f) (g : ℕ → ZMod 2) :
    selfPairing f g (slide up v l c d) = selfPairing f g d := by
  let L : ℕ → Mark := fun k => if up then Mark.under k else Mark.over k
  let P : ℕ → Mark := fun k => if up then Mark.over k else Mark.under k
  let n := d.chords.length
  let B : Bool := (sgn d c == (d.strandFrom (End.leg v l)).isSome) == up
  let F : Mark → List Mark := fun z =>
    if z = L c then []
    else if z = P c then (if B then [P c, P n] else [P n, P c]) else [z]
  have hends : ∀ k : Leg, End.leg v k ∈ d.strandEnds := fun k => by
    refine hd.1.symm.subset ?_
    simp only [skeletonEnds, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Or.inr ⟨v, hv, ?_⟩)
    fin_cases k <;> simp
  have hd₁ : (d.bindMarks F).HasSkeleton := by
    unfold HasSkeleton
    rw [strandEnds_bindMarks]
    exact hd.1
  have hb₁ : ∀ s ∈ (d.bindMarks F).strands, f s.1 = f s.2.2 := fun s hs => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    exact (hf.eq ht : f t.1 = f t.2.2)
  have he₂ : (insertAt (End.leg v (l + 1)) (L c) (d.bindMarks F)).strandEnds = d.strandEnds := by
    rw [← strandEnds_bindMarks F d]
    simp only [Diagram.insertAt, Diagram.strandEnds, setStrands, strands_mk, List.flatMap_map]
    refine List.flatMap_congr fun t _ => ?_
    split_ifs <;> rfl
  have hd₂ : (insertAt (End.leg v (l + 1)) (L c) (d.bindMarks F)).HasSkeleton := by
    unfold HasSkeleton
    rw [he₂]
    exact hd.1
  have hb₂ : ∀ s ∈ (insertAt (End.leg v (l + 1)) (L c) (d.bindMarks F)).strands,
      f s.1 = f s.2.2 := fun s hs => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    split_ifs <;> exact hb₁ t ht
  have hw : ∀ φ, weigh f g (slide up v l c d) φ =
      weigh f g d (fun x => if x = L c then 0 else if x = P c then φ (P c) + φ (P n) else φ x) +
        f (End.leg v (l + 1)) * φ (L c) + f (End.leg v (l + 2)) * φ (L n) := fun φ => by
    show weigh f g (insertAt (End.leg v (l + 2)) (L n)
      (insertAt (End.leg v (l + 1)) (L c) (d.bindMarks F))) φ = _
    rw [weigh_insertAt hd₂ (by rw [he₂]; exact hends _) _ hb₂,
      weigh_insertAt hd₁ (by rw [strandEnds_bindMarks]; exact hends _) _ hb₁, weigh_bindMarks]
    refine congrArg (· + _ + _) (weigh_congr (fun x _ => ?_) f g)
    simp only [F]
    split_ifs <;> simp [wordSum, add_comm]
  have hcount : d.marks.count (L c) = 1 := by
    cases up
    · exact (count_mark hd hc).1
    · exact (count_mark hd hc).2
  have hlaw : weigh f g d (ind (L c)) + f (End.leg v (l + 1)) + f (End.leg v (l + 2)) = 0 := by
    rw [weigh_ind_nextTo hcount hn (fun s hs => hf.eq hs) g, ← hf.2 v hv]
    fin_cases l
    · rfl
    · show f (End.leg v 1) + f (End.leg v 2) + f (End.leg v 0) = _
      ring
    · show f (End.leg v 2) + f (End.leg v 0) + f (End.leg v 1) = _
      ring
  have hPL : ∀ j k, P j ≠ L k := by
    intro j k
    cases up <;> exact fun e => by cases e
  have hPi : Function.Injective P := by
    intro j k e
    cases up <;> (cases e; rfl)
  have hLi : Function.Injective L := by
    intro j k e
    cases up <;> (cases e; rfl)
  have hpair : ∀ (X : Diagram Bool) k, weigh f g X (ind (Mark.over k)) *
      weigh f g X (ind (Mark.under k)) = weigh f g X (ind (P k)) * weigh f g X (ind (L k)) := by
    intro X k
    cases up
    · exact mul_comm _ _
    · rfl
  have hlen : (slide up v l c d).chords.length = n + 1 := by simp [slide, n]
  unfold selfPairing
  rw [hlen]
  simp only [hpair]
  exact sum_split_crossing (d' := slide up v l c d) hc (fun x hx k hk => chord_lt hd hx hk)
    hPL hPi hLi (fun k => by cases up <;> rfl) (fun k => by cases up <;> rfl) f g hw hlaw

/-! ### Moves -/

theorem total_perm {φ : Mark → ZMod 2} {L L' : List (ZMod 2 × List Mark)} (h : L.Perm L') :
    total φ L = total φ L' :=
  (h.map _).sum_eq

theorem total_loopsVals_congr (φ : Mark → ZMod 2) : ∀ (g : ℕ → ZMod 2) {L L' : List (List Mark)},
    List.Forall₂ List.Perm L L' → total φ (loopsVals g L) = total φ (loopsVals g L')
  | _, _, _, List.Forall₂.nil => rfl
  | g, _, _, List.Forall₂.cons h hL => by
    have := total_loopsVals_congr φ (fun k => g (k + 1)) hL
    unfold total at this ⊢
    simp only [loopsVals, List.map_cons, List.sum_cons, wordSum, (h.map φ).sum_eq] at this ⊢
    rw [this]

/-- Diagrams written differently have the same edges and the same self-pairings. -/
theorem agree_of_relisted (V : ℕ → Prop) {d d' : Diagram σ} (h : Relisted d d') :
    Agree V d d' := by
  obtain ⟨-, -, -, h4, h5, h6⟩ := h
  have hlen : d'.loops.length = d.loops.length := by simpa using congrArg List.length h6
  refine ⟨h5.map _, hlen, fun f g _ => (selfPairing_congr (by rw [h4]) fun φ => ?_).symm⟩
  show total φ (_ ++ _) = total φ (_ ++ _)
  unfold total
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
  refine congrArg₂ (· + ·) (((h5.map _).map _).sum_eq) ?_
  exact total_loopsVals_congr φ g (List.forall₂_iff_get.2 ⟨hlen, fun k hk hk' => by
    simpa using perm_of_cycles h6 hk hk'⟩)

/-- A Reidemeister move keeps the self-pairing of every flow. -/
theorem agree_of_move {d d' : Diagram Bool} (h : Move d d') : Agree (vertexSet d) d d' := by
  obtain ⟨⟨hd, -⟩, -, h⟩ := h
  rcases h with h | ⟨a, ha, b, hb, rfl⟩ | ⟨c, hc, hadj, rfl⟩ |
    ⟨a, ha, b, hb, hs, ho, hu, rfl⟩ |
    ⟨a, ha, b, hb, c, hc, -, hab, hac, hbc, -, -, rfl⟩ |
    ⟨up, v, hv, l, c, hc, hn, rfl⟩
  · exact agree_of_relisted _ h
  · refine ⟨List.Perm.of_eq (pairs_reword (fun s => s.2.1.map _) rfl), List.length_map _,
      fun f g _ => ?_⟩
    exact (selfPairing_swapChords (List.mem_range.1 ha) (List.mem_range.1 hb) f g).symm
  · refine ⟨List.Perm.of_eq (pairs_reword (fun s => s.2.1.map _) rfl), List.length_map _,
      fun f g _ => ?_⟩
    obtain ⟨h1, h2⟩ := count_mark hd (List.mem_range.1 hc)
    exact (selfPairing_eq_of_forall (d := d) (d' := d.swapMarks (Mark.over c) (Mark.under c)) rfl
      fun m => weigh_ind_swapMarks (weigh_ind_eq_of_adjacent h1 h2 hadj f g) m).symm
  · refine ⟨List.Perm.of_eq ?_, ?_, fun f g _ => ?_⟩
    · simp [pairs, removeChords, compact, Diagram.mapMarks, List.map_map, Function.comp_def]
    · simp [removeChords, compact, Diagram.mapMarks]
    · exact (selfPairing_removeChords hd (List.mem_range.1 ha) (List.mem_range.1 hb)
        (fun e => hs (by rw [e])) ho hu f g).symm
  · refine ⟨List.Perm.of_eq ?_, ?_, fun f g _ => ?_⟩
    · simp [pairs, Diagram.swapMarks, Diagram.mapMarks, List.map_map, Function.comp_def]
    · simp [Diagram.swapMarks, Diagram.mapMarks]
    · have ca := count_mark hd (List.mem_range.1 ha)
      have cb := count_mark hd (List.mem_range.1 hb)
      have cc := count_mark hd (List.mem_range.1 hc)
      have e1 := weigh_ind_swapMarks (weigh_ind_eq_of_adjacent ca.1 cb.1 hab f g)
      have e2 := weigh_ind_swapMarks (d := d.swapMarks (Mark.over a) (Mark.over b))
        (x := Mark.under a) (y := Mark.over c) (f := f) (g := g) (by
          rw [e1, e1, weigh_ind_eq_of_adjacent ca.2 cc.1 hac])
      have e3 := weigh_ind_swapMarks
        (d := (d.swapMarks (Mark.over a) (Mark.over b)).swapMarks (Mark.under a) (Mark.over c))
        (x := Mark.under b) (y := Mark.under c) (f := f) (g := g) (by
          rw [e2, e2, e1, e1, weigh_ind_eq_of_adjacent cb.2 cc.2 hbc])
      exact (selfPairing_eq_of_forall (d := d)
        (d' := ((d.swapMarks (Mark.over a) (Mark.over b)).swapMarks (Mark.under a)
          (Mark.over c)).swapMarks (Mark.under b) (Mark.under c)) rfl
        fun m => (e3 m).trans ((e2 m).trans (e1 m))).symm
  · refine ⟨List.Perm.of_eq ?_, ?_, fun f g hf => ?_⟩
    · have hset : ∀ (X : Diagram Bool) (cs : List Bool), pairs (X.setChords cs) = pairs X :=
        fun _ _ => rfl
      simp only [slide, hset, pairs_insertAt]
      exact pairs_reword (fun s => s.2.1.flatMap _) rfl
    · have hset : ∀ (X : Diagram Bool) (cs : List Bool), (X.setChords cs).loops = X.loops :=
        fun _ _ => rfl
      have hins : ∀ (X : Diagram Bool) (ε : End) (x : Mark), (insertAt ε x X).loops = X.loops :=
        fun _ _ _ => rfl
      simp only [slide, hset, hins]
      exact List.length_map _
    · exact (selfPairing_slide hd (List.mem_range.1 hv) (List.mem_range.1 hc) hn hf g).symm

/-- Isotopic diagrams agree on all flows. -/
theorem agree_of_isotopic {d d' : Diagram Bool} (h : Isotopic d d') :
    vertexSet d' = vertexSet d ∧ Agree (vertexSet d) d d' := by
  induction h with
  | rel a b h =>
    have hv : b.vertices = a.vertices := (relisted_skeleton_of_move h).2.1
    exact ⟨funext fun v => by rw [vertexSet, vertexSet, hv], agree_of_move h⟩
  | refl a => exact ⟨rfl, Agree.refl _ a⟩
  | symm a b _ ih => exact ⟨ih.1.symm, ih.1 ▸ ih.2.symm⟩
  | trans a b c _ _ ih ih' => exact ⟨ih'.1.trans ih.1, ih.2.trans (ih.1 ▸ ih'.2)⟩

/-- **The self-pairing of a flow is an invariant of isotopy.** -/
theorem selfPairing_eq_of_isotopic {d d' : Diagram Bool} (h : Isotopic d d') {f : End → ZMod 2}
    (g : ℕ → ZMod 2) (hf : IsFlow (vertexSet d) d f) :
    selfPairing f g d = selfPairing f g d' :=
  (agree_of_isotopic h).2.2.2 f g hf

end Parity

end SKTG

end WFoamB
