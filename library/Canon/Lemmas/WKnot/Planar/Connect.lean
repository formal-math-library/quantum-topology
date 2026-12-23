/-
Planar diagrams that connect given parts of the arc.
-/
import Canon.Lemmas.WKnot.Planar.Existence

/-!
# Connecting crossings

A word is cut into blocks of consecutive letters.  Some parts of a planar diagram that are passed
along such blocks stand side by side; further slices above them hold the other crossings and connect
everything to one arc, which is read as the word.

## Main results

* `WKnot.PlanarSlice.exists_joins`: slices without real crossings that connect the blocks.
* `WKnot.PlanarSlice.exists_crossings`: slices that also hold given crossings.
-/

namespace WKnot.PlanarSlice

variable {α ι : Type*} {g : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} {w : List PlanarSlice}
  {A B S : List (ℕ × Bool)} {cs : List (ι × ℤˣ)} {k : ℕ}

/-- A strand is led to the left end. -/
theorem reads_virt_reverse {x : ℕ × Bool} (hA : A.length = k) :
    Reads g (virt (List.range k).reverse ++ w) (A ++ x :: B) S cs ↔
      Reads g w (x :: (A ++ B)) S cs := by
  induction k generalizing A B w with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hA
    rfl
  | succ k ih =>
    obtain rfl | ⟨A, y, rfl⟩ := A.eq_nil_or_concat'
    · simp at hA
    · have hA' : A.length = k := by simpa using hA
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        virt_cons, List.cons_append, List.append_assoc, List.singleton_append, reads_virtual hA',
        ih hA']
      simp

/-- A strand is led to the left end. -/
theorem colourings_virt_reverse {x : Bool} {A B : List Bool} (hA : A.length = k) :
    colourings (virt (List.range k).reverse ++ w) (A ++ x :: B) = colourings w (x :: (A ++ B)) := by
  induction k generalizing A B w with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hA
    rfl
  | succ k ih =>
    obtain rfl | ⟨A, y, rfl⟩ := A.eq_nil_or_concat'
    · simp at hA
    · have hA' : A.length = k := by simpa using hA
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        virt_cons, List.cons_append, List.append_assoc, List.singleton_append, colourings_cross hA',
        ih hA']
      simp

/-! ### Blocks of letters -/

/-- The two ends of each block: `false` where the arc enters it and `true` where it leaves it. -/
def ends (bs : List (List α)) : List (List α × Bool) := bs.flatMap fun p => [(p, false), (p, true)]

theorem mem_ends {bs : List (List α)} {x : List α × Bool} : x ∈ ends bs ↔ x.1 ∈ bs := by
  obtain ⟨p, b⟩ := x
  cases b <;> simp [ends]

/-- Strands side by side and their other halves. -/
theorem perm_ends (rs : List (List α × Bool)) :
    (rs ++ rs.map fun x => (x.1, !x.2)).Perm (ends (rs.map Prod.fst)) := by
  have h1 := List.flatMap_append_perm rs (fun x => [x]) fun x => [(x.1, !x.2)]
  rw [List.flatMap_singleton', ← List.map_eq_flatMap] at h1
  refine h1.trans ?_
  rw [ends, List.flatMap_map]
  refine List.Perm.flatMap_left _ fun x _ => ?_
  obtain ⟨p, _ | _⟩ := x
  exacts [.refl _, .swap _ _ _]

variable [DecidableEq α]

/-- The place of the first letter of the block `p` in the word `bs.flatten`. -/
def start : List (List α) → List α → ℕ
  | [], _ => 0
  | q :: bs, p => if p = q then 0 else q.length + start bs p

/-- The label of a strand at an end of a block. -/
def blockLabel (bs : List (List α)) (x : List α × Bool) : ℕ × Bool :=
  (start bs x.1 + if x.2 then x.1.length else 0, x.2)

/-- The letters of a block in the whole word. -/
theorem getElem?_flatten_start {bs : List (List α)} {p : List α} (hp : p ∈ bs) {i : ℕ}
    (hi : i < p.length) : bs.flatten[start bs p + i]? = p[i]? := by
  induction bs with
  | nil => simp at hp
  | cons q bs ih =>
    rw [start]
    split_ifs with h
    · subst h
      simp [List.getElem?_append_left, hi]
    · rw [List.flatten_cons, Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact ih ((List.mem_cons.1 hp).resolve_left h)

/-- **Connecting blocks.** Slices without real crossings connect the blocks of a word, whose ends
are given in any order. -/
theorem exists_joins (bs : List (List α)) (hbs : bs.Nodup) (Q : List (List α × Bool))
    (hQ : Q.Perm (ends bs)) : ∃ w, Fits (Q.length + 1) w 1 ∧
      (∀ g : List ((ι × ℤˣ) ⊕ (ι × ℤˣ)),
        Reads g w ((0, true) :: Q.map (blockLabel bs)) [(bs.flatten.length, true)] []) ∧
      ∀ (x : Bool) (c : List α → Bool), colourings w (x :: Q.map fun y => c y.1) =
        if ∀ p ∈ bs, c p = x then 1 else 0 := by
  induction bs generalizing Q with
  | nil =>
    obtain rfl := hQ.eq_nil
    exact ⟨[], rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => by simp [colourings]⟩
  | cons p bs ih =>
    rw [List.nodup_cons] at hbs
    have hQ' : Q.Perm ((p, false) :: (p, true) :: ends bs) := hQ
    obtain ⟨A, B, rfl⟩ := List.append_of_mem (hQ'.mem_iff.2 List.mem_cons_self)
    have h1 : (A ++ B).Perm ((p, true) :: ends bs) :=
      (List.perm_middle.symm.trans hQ').cons_inv
    obtain ⟨A', B', hAB⟩ := List.append_of_mem (h1.mem_iff.2 List.mem_cons_self)
    rw [hAB] at h1
    have h2 : (A' ++ B').Perm (ends bs) := (List.perm_middle.symm.trans h1).cons_inv
    obtain ⟨w, hw, hr, hc⟩ := ih hbs.2 _ h2
    have hl := congrArg List.length hAB
    simp only [List.length_append, List.length_cons] at hl
    refine ⟨virt (List.range A.length) ++ max A.length ::
      (virt (List.range A'.length).reverse ++ w), ?_, fun g => ?_, fun x c => ?_⟩
    · refine (fits_virt (by simp; omega)).append ⟨by simp [pos, inp], ?_⟩
      rw [show (A ++ (p, false) :: B).length + 1 - (max A.length).inp + (max A.length).out =
        (A' ++ B').length + 1 by simp [inp, out]; omega]
      exact (fits_virt (by simp; omega)).append hw
    · have e1 : (A' ++ B').map (blockLabel (p :: bs)) =
          ((A' ++ B').map (blockLabel bs)).map (Prod.map (· + p.length) id) := by
        rw [List.map_map]
        refine List.map_congr_left fun y hy => ?_
        have hy' : y.1 ≠ p := fun h => hbs.1 (h ▸ mem_ends.1 (h2.mem_iff.1 hy))
        simp [blockLabel, start, hy']
        omega
      have h3 := (hr g).map (f := id) (φ := (· + p.length)) (g' := g) (by simp) (by simp)
      rw [List.map_cons, ← e1] at h3
      have h4 := congrArg (List.map (blockLabel (p :: bs))) hAB
      simp only [List.map_append, List.map_cons, List.map_nil] at h3 h4 ⊢
      rw [reads_virt_range (by simp), reads_max (by simp), h4, reads_virt_reverse (by simp)]
      exact ⟨by simp [blockLabel, start], by simpa [blockLabel, start, Nat.add_comm] using h3⟩
    · have h4 := congrArg (List.map fun y : List α × Bool => c y.1) hAB
      have h5 := hc (c p) c
      simp only [List.map_append, List.map_cons] at h4 h5 ⊢
      rw [colourings_virt_range (by simp), colourings_max (by simp), h4,
        colourings_virt_reverse (by simp), h5]
      by_cases hx : x = c p
      · simp [hx]
      · simp [hx, Ne.symm hx]

/-- **Adding crossings.** The word `bs.flatten` consists of the two letters of each arrow in `as`
and of further blocks `ps`. There are slices that hold the crossings `as` and connect them and the
further blocks, whose ends are given in any order. -/
theorem exists_crossings [DecidableEq ι] (as : List (ι × ℤˣ))
    (ps bs : List (List ((ι × ℤˣ) ⊕ (ι × ℤˣ)))) (hbs : bs.Nodup)
    (hp : bs.Perm (ps ++ as.flatMap fun a => [[.inl a], [.inr a]]))
    (Q : List (List ((ι × ℤˣ) ⊕ (ι × ℤˣ)) × Bool)) (hQ : Q.Perm (ends ps)) :
    ∃ v, Fits (Q.length + 1) v 1 ∧
      Reads bs.flatten v ((0, true) :: Q.map (blockLabel bs)) [(bs.flatten.length, true)] as ∧
      ∀ (x : Bool) (c : List ((ι × ℤˣ) ⊕ (ι × ℤˣ)) → Bool),
        colourings v (x :: Q.map fun y => c y.1) = if ∀ p ∈ ps, c p = x then 1 else 0 := by
  induction as generalizing ps Q with
  | nil =>
    replace hp : bs.Perm ps := by simpa using hp
    obtain ⟨w, hw, hr, hc⟩ := exists_joins (ι := ι) bs hbs Q (hQ.trans (hp.symm.flatMap_right _))
    exact ⟨w, hw, hr _, fun x c => by simp only [hc, hp.mem_iff]⟩
  | cons a as ih =>
    set b : Bool := decide (a.2 = 1) with hb
    set L : List ((ι × ℤˣ) ⊕ (ι × ℤˣ)) := [if b then .inl a else .inr a] with hL
    set R : List ((ι × ℤˣ) ⊕ (ι × ℤˣ)) := [if b then .inr a else .inl a] with hR
    have hp1 : bs.Perm (R :: L :: ps ++ as.flatMap fun a => [[.inl a], [.inr a]]) := by
      refine hp.trans ((List.perm_append_comm_assoc ps [[.inl a], [.inr a]] _).trans ?_)
      rw [hL, hR]
      cases b
      exacts [.refl _, .swap _ _ _]
    have hn := (hp1.nodup_iff.1 hbs).of_append_left
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    obtain ⟨v, hv, hr, hc⟩ := ih (R :: L :: ps) hp1
      ([(R, true), (L, true), (R, false), (L, false)] ++ Q)
      ((perm_ends [(R, true), (L, true)]).append hQ)
    refine ⟨min 1 :: min 2 :: cross 1 (some b) :: v, ?_, ?_, fun x c => ?_⟩
    · refine ⟨by simp [pos, inp], by simp [pos, inp, out], by simp [pos, inp, out], ?_⟩
      simpa [inp, out] using hv
    · have h3 := getElem?_flatten_start (i := 0) (hp1.mem_iff.2 (by simp : L ∈ _)) Nat.one_pos
      have h4 := getElem?_flatten_start (i := 0) (hp1.mem_iff.2 (by simp : R ∈ _)) Nat.one_pos
      refine (reads_min_succ (A := []) (p := 0) rfl).2 ⟨(start bs L, true),
        (reads_min_succ (A := [(0, true)]) (p := 1) rfl).2 ⟨(start bs R, true),
          (reads_real_succ (A := []) (p := 0) rfl).2 ⟨_, _, a, as, rfl, rfl, rfl, h3, h4, ?_, hr⟩⟩⟩
      obtain h | h := Int.units_eq_one_or a.2 <;> simp [hb, h]
    · have h1 : ∀ y z : Bool, colourings v (x :: z :: y :: z :: y :: Q.map fun y => c y.1) =
          if z = x ∧ y = x ∧ ∀ p ∈ ps, c p = x then 1 else 0 := by
        intro y z
        have h2 := hc x (Function.update (Function.update c L y) R z)
        have h3 : ∀ p ∈ ps, Function.update (Function.update c L y) R z p = c p := fun p hp => by
          rw [Function.update_of_ne (by rintro rfl; exact hn.1.2 hp),
            Function.update_of_ne (by rintro rfl; exact hn.2.1 hp)]
        have h4 : (Q.map fun q => Function.update (Function.update c L y) R z q.1) =
            Q.map fun q => c q.1 :=
          List.map_congr_left fun q hq => h3 _ (mem_ends.1 (hQ.mem_iff.1 hq))
        simp only [List.cons_append, List.nil_append, List.map_cons, h4, List.forall_mem_cons,
          Function.update_self, Function.update_of_ne (Ne.symm hn.1.1)] at h2
        rw [h2]
        simp +contextual only [h3]
      simp only [colourings, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
        List.drop_zero, List.cons_append, List.nil_append, h1]
      by_cases h : ∀ p ∈ ps, c p = x <;> cases x <;> simp [h]

end WKnot.PlanarSlice
