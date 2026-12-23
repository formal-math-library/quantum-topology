/-
Every planar diagram of a long virtual knot has a Gauss diagram.
-/
import Canon.Lemmas.WKnot.ArrowClass
import Canon.Lemmas.WKnot.Planar.Rest
import Canon.Lemmas.WKnot.Planar.Transport

/-!
# The Gauss diagram of a planar diagram

One follows the arc of a diagram from the bottom to the top and writes down the passages through the
real crossings.
-/

namespace WKnot.PlanarSlice

variable {ι : Type*} {g g' : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} {a b c k : ℕ} {w w' : List PlanarSlice}
  {A B R S : List (ℕ × Bool)} {cs : List (ι × ℤˣ)}

/-- The number of real crossings. -/
def reals (w : List PlanarSlice) : ℕ := w.countP fun
  | cross _ (some _) => true
  | _ => false

theorem reals_virt_append (v : List ℕ) (w : List PlanarSlice) : reals (virt v ++ w) = reals w := by
  induction v with
  | nil => rfl
  | cons p v ih => exact ih

/-- Joined lists have the same number of real crossings. -/
theorem Joined.reals_eq (h : Joined a b w w') : reals w = reals w' := by
  obtain ⟨-, h⟩ := h
  induction h with
  | rel _ _ h =>
    obtain ⟨-, -, u, v, l, l', h, rfl, rfl⟩ := h
    suffices reals l = reals l' by simpa [reals] using this
    rcases h with h | h
    · cases h with
      | exchange g h d =>
        have e : ∀ p, reals [h.setPos p] = reals [h] := fun p => by
          cases h with
          | min _ => rfl
          | max _ => rfl
          | cross _ x => cases x <;> rfl
        have h1 := e (g.pos + g.out + d)
        have h2 := e (g.pos + g.inp + d)
        simp only [reals, List.countP_cons, List.countP_nil] at h1 h2 ⊢
        omega
      | straighten_left p => rfl
      | straighten_right p => rfl
      | turn_max p x => cases x <;> rfl
      | turn_min p x => cases x <;> rfl
    · cases h with
      | curl_max p => rfl
      | curl_min p => rfl
      | cancel p => rfl
      | pass p x => cases x <;> rfl
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A letter is put in front of a word. -/
theorem Reads.cons (hr : Reads g w R S cs) (x : (ι × ℤˣ) ⊕ (ι × ℤˣ)) :
    Reads (x :: g) w (R.map (Prod.map (· + 1) id)) (S.map (Prod.map (· + 1) id)) cs := by
  simpa using hr.map (f := id) (φ := (· + 1)) (g' := x :: g) (fun _ _ => rfl)
    fun a _ s l hs _ => ⟨rfl, by simpa using hs⟩

/-! ### Waiting crossings

When the arc has been followed up to some point, it has passed some crossings once.  The other
strand of such a crossing `c` has two ends `(c, false)` and `(c, true)` in the rest of the diagram,
from the left to the right. -/

/-- The sign of a crossing whose upper strand, if `b`, or lower strand runs upwards from the left,
and whose other strand leaves to the left, or enters there if `o` does not hold. -/
def crossingSign (b o : Bool) : ℤˣ := if b = o then 1 else -1

/-- The first passage through a crossing. -/
def firstLetter (c : ℕ) (b o : Bool) : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ) :=
  if b then .inl (c, crossingSign b o) else .inr (c, crossingSign b o)

/-- The second passage through a crossing. -/
def secondLetter (c : ℕ) (b o : Bool) : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ) :=
  if b then .inr (c, crossingSign b o) else .inl (c, crossingSign b o)

/-- The label of an end of a strand that waits for its second passage number `T c`, where it is
entered at the end `O c`. -/
def endLabel (T : ℕ → ℕ) (O : ℕ → Bool) (x : ℕ × Bool) : ℕ × Bool :=
  if x.2 = O x.1 then (T x.1, false) else (T x.1 + 1, true)

/-- The rest of a diagram is read, when the arc has been followed up to some point. -/
theorem exists_reads_rest (n : ℕ) (w : List PlanarSlice) (P : List (ℕ × Bool)) (I U : Finset ℕ)
    (β : ℕ → Bool) (hU : I ⊆ U) (hn : 2 * reals w + I.card ≤ n) (hw : Fits (P.length + 1) w 1)
    (hP : P.Nodup)
    (hI : ∀ x, x ∈ P ↔ x.1 ∈ I)
    (hc : restColourings w P I ≤ 1) :
    ∃ (g : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))) (T : ℕ → ℕ) (O : ℕ → Bool) (cs : List (ℕ × ℤˣ)),
      Reads g w ((0, true) :: P.map (endLabel T O)) [(g.length, true)] cs ∧
      (∀ c ∈ I, g[T c]? = some (secondLetter c (β c) (O c))) ∧
      (g : Multiset ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))) = I.val.map (fun c => secondLetter c (β c) (O c)) +
        ((cs : Multiset (ℕ × ℤˣ)).map .inl + (cs : Multiset (ℕ × ℤˣ)).map .inr) ∧
      (∀ a ∈ cs, a.1 ∉ U) ∧ cs.Nodup := by
  induction n using Nat.strong_induction_on generalizing w P I U β with
  | _ n ih =>
  obtain ⟨w', h⟩ | ⟨k, w', -, h⟩ | ⟨b, w', h⟩ := begins (k := 0) le_rfl hw (Nat.zero_le _)
  · replace h : Joined (P.length + 1) 1 w (sh 1 w') := h
    obtain ⟨rfl, rfl, rfl⟩ := eq_nil_of_restColourings_le h hI hc
    obtain ⟨cs, hcs, hr⟩ := h.symm.exists_reads (g := []) (R := [(0, true)]) (S := [(0, true)])
      (cs := []) rfl ⟨rfl, rfl⟩
    obtain rfl := hcs.eq_nil
    exact ⟨[], id, fun _ => true, [], hr, by simp, by simp, by simp, List.nodup_nil⟩
  · replace h : Joined (P.length + 1) 1 w (virt (List.range k) ++ max k :: w') := h
    obtain ⟨c, h1, hk, hw'⟩ := h.fits.of_append
    obtain rfl := eq_of_fits_virt h1
    replace hk : k + 2 ≤ P.length + 1 := hk
    obtain ⟨A, ⟨c, e⟩, B, hA, rfl⟩ := exists_row_one (p := k) (R := P) (by omega)
    have hc1 : c ∈ I := (hI (c, e)).1 (by simp)
    have hc2 : (c, !e) ∈ A ++ B := by
      have : (c, !e) ∈ A ++ (c, e) :: B := (hI _).2 hc1
      simpa using this
    obtain ⟨A', B', hAB⟩ := List.append_of_mem hc2
    have hp : (A ++ (c, e) :: B).Perm ((c, e) :: (c, !e) :: (A' ++ B')) := by
      refine List.perm_middle.trans (.cons _ ?_)
      rw [hAB]
      exact List.perm_middle
    have hl := hp.length_eq
    simp only [List.length_cons] at hl
    have hI1 := Finset.card_erase_of_mem hc1
    have hI2 := Finset.card_pos.2 ⟨c, hc1⟩
    have hw2 : reals w = reals w' := h.reals_eq.trans (reals_virt_append _ _)
    have hP' := (hp.nodup_iff.1 hP)
    rw [List.nodup_cons, List.nodup_cons] at hP'
    have hI' : ∀ x, x ∈ A' ++ B' ↔ x.1 ∈ I.erase c := by
      intro x
      have h1 := (hp.mem_iff (a := x)).symm.trans (hI x)
      obtain ⟨d, u⟩ := x
      by_cases hd : d = c
      · subst hd
        cases e <;> cases u <;> simp_all
      · simpa [hd] using h1
    obtain ⟨g, T, O, cs, hr, hT, hg, hcs, hcs'⟩ := ih (n - 1) (by omega)
      (virt (List.range A'.length) ++ w') (A' ++ B') (I.erase c) U β
      ((Finset.erase_subset c I).trans hU)
      (by rw [reals_virt_append]; omega)
      ((fits_virt (by simp; omega)).append (by
        rwa [show (A ++ (c, e) :: B).length + 1 - (max k).inp + (max k).out =
          (A' ++ B').length + 1 by rw [hl]; rfl] at hw'))
      hP'.2.2 hI' ((restColourings_turn (hA ▸ h) hAB).trans hc)
    set T' : ℕ → ℕ := fun d => if d = c then 0 else T d + 1 with hT'
    set O' : ℕ → Bool := Function.update O c e with hO'
    have eL : ∀ x ∈ A' ++ B', Prod.map (· + 1) id (endLabel T O x) = endLabel T' O' x := by
      intro x hx
      have hx' : x.1 ≠ c := Finset.ne_of_mem_erase ((hI' x).1 hx)
      simp only [endLabel, hT', hO', Function.update_of_ne hx', if_neg hx']
      split_ifs <;> rfl
    have e1 : endLabel T' O' (c, e) = (0, false) := by simp [endLabel, hT', hO']
    have e2 : endLabel T' O' (c, !e) = (1, true) := by simp [endLabel, hT', hO']
    have e3 : ((A' ++ B').map (endLabel T O)).map (Prod.map (· + 1) id) =
        (A' ++ B').map (endLabel T' O') := (List.map_map ..).trans (List.map_congr_left eL)
    have hr1 := hr.cons (secondLetter c (β c) e)
    rw [List.map_cons, e3, List.map_append, reads_virt_range (by simp)] at hr1
    have hr2 : Reads (secondLetter c (β c) e :: g) (virt (List.range k) ++ max k :: w')
        ((0, true) :: (A ++ (c, e) :: B).map (endLabel T' O')) [(g.length + 1, true)] cs := by
      rw [List.map_append, List.map_cons, reads_virt_range (by simpa using hA), e1,
        reads_max (by simpa using hA)]
      refine ⟨rfl, ?_⟩
      have h2 := congrArg (List.map (endLabel T' O')) hAB
      rw [List.map_append, List.map_append, List.map_cons, e2] at h2
      rw [h2]
      exact hr1
    obtain ⟨cs', hp', hr3⟩ := h.symm.exists_reads (by simp) hr2
    refine ⟨_, T', O', cs', hr3, fun d hd => ?_, ?_, fun a ha => hcs a (hp'.mem_iff.1 ha),
      hp'.nodup_iff.2 hcs'⟩
    · by_cases hd' : d = c
      · subst hd'
        simp [hT', hO']
      · simpa [hT', hO', hd'] using hT d (Finset.mem_erase.2 ⟨hd', hd⟩)
    · have h3 : ∀ d ∈ (I.erase c).val, secondLetter d (β d) (O d) = secondLetter d (β d) (O' d) :=
        fun d hd => by rw [hO', Function.update_of_ne (Finset.ne_of_mem_erase hd)]
      rw [← Multiset.cons_coe, hg, Multiset.coe_eq_coe.2 hp', Multiset.map_congr rfl h3,
        ← Multiset.cons_erase (show c ∈ I.val from hc1), Multiset.map_cons, ← Finset.erase_val,
        Multiset.cons_add]
      simp [hO']
  · replace h : Joined (P.length + 1) 1 w (min 1 :: cross 0 (some b) :: w') := h
    have hw' : Fits (P.length + 3) w' 1 := h.fits.2.2
    obtain ⟨c, hc'⟩ := Infinite.exists_notMem_finset U
    have hcI : c ∉ I := fun h => hc' (hU h)
    have hw2 : reals w = reals w' + 1 := h.reals_eq.trans (by simp [reals])
    have hI1 := Finset.card_insert_of_notMem hcI
    have hcP : ∀ e, (c, e) ∉ P := fun e h => hcI ((hI _).1 h)
    obtain ⟨g, T, O, cs, hr, hT, hg, hcs, hcs'⟩ := ih (n - 1) (by omega) (cross 0 none :: w')
      ((c, false) :: (c, true) :: P) (insert c I) (insert c U) (Function.update β c b)
      (Finset.insert_subset_insert c hU) (by
        rw [show reals (cross 0 none :: w') = reals w' from rfl]; omega)
      ⟨Nat.le_add_left 2 _, hw'⟩ (by simp [hP, hcP]) (by
        rintro ⟨d, u⟩
        by_cases hd : d = c
        · cases u <;> simp [hd]
        · simpa [hd] using hI (d, u))
      ((restColourings_cross h (fun x => (hI x).1) hcI).trans_le hc)
    set T' : ℕ → ℕ := fun d => T d + 1 with hT'
    have eL : Prod.map (· + 1) id ∘ endLabel T O = endLabel T' O := by
      funext x
      simp only [Function.comp, endLabel]
      split_ifs <;> rfl
    have hr1 := hr.cons (firstLetter c b (O c))
    rw [List.map_cons, List.map_map, eL, List.map_cons, List.map_cons] at hr1
    replace hr1 := (reads_virtual (A := []) rfl).1 hr1
    have hT1 := hT c (Finset.mem_insert_self c I)
    rw [Function.update_self] at hT1
    have hr2 : Reads (firstLetter c b (O c) :: g) (min 1 :: cross 0 (some b) :: w')
        ((0, true) :: P.map (endLabel T' O)) [(g.length + 1, true)]
          ((c, crossingSign b (O c)) :: cs) := by
      refine (reads_min_succ (A := []) (p := 0) rfl).2 ⟨below (T' c) (O c),
        (reads_real (A := []) rfl).2
          ⟨0, T' c, _, cs, rfl, by cases O c <;> rfl, rfl, ?_, ?_, ?_, ?_⟩⟩
      · cases b <;> rfl
      · rw [hT', List.getElem?_cons_succ, hT1]
        cases b <;> rfl
      · cases b <;> cases O c <;> rfl
      · change Reads _ _ _ [(g.length + 1, true)] _ at hr1
        convert hr1 using 2
        cases h : O c <;> simp [below, above, endLabel, h]
    obtain ⟨cs', hp', hr3⟩ := h.symm.exists_reads (by simp) hr2
    refine ⟨_, T', O, cs', hr3, fun d hd => ?_, ?_, fun a ha => ?_, hp'.nodup_iff.2
      (List.nodup_cons.2 ⟨fun h => by simpa using hcs _ h, hcs'⟩)⟩
    · have h4 := hT d (Finset.mem_insert_of_mem hd)
      rw [Function.update_of_ne (by rintro rfl; exact hcI hd)] at h4
      rw [hT', List.getElem?_cons_succ, h4]
    · have h4 : ∀ d ∈ I.val, secondLetter d (Function.update β c b d) (O d) =
          secondLetter d (β d) (O d) := fun d hd => by
        rw [Function.update_of_ne (by rintro rfl; exact hcI hd)]
      rw [← Multiset.cons_coe, hg, Multiset.coe_eq_coe.2 hp', Finset.insert_val_of_notMem hcI,
        Multiset.map_cons, Multiset.map_congr rfl h4, ← Multiset.cons_coe, Multiset.map_cons,
        Multiset.map_cons, Function.update_self]
      simp only [Multiset.cons_add, Multiset.add_cons]
      cases b
      · rfl
      · exact Multiset.cons_swap _ _ _
    · obtain rfl | ha := List.mem_cons.1 (hp'.mem_iff.1 ha)
      · exact hc'
      · exact fun h => hcs a ha (Finset.mem_insert_of_mem h)

end WKnot.PlanarSlice

namespace WKnot.PlanarDiagram

open PlanarSlice

/-- A diagram that is read as a word, all of whose arrows are real crossings, has the Gauss diagram
of the word. -/
theorem hasGaussDiagram_ofWord {ι : Type*} [DecidableEq ι] {D : PlanarDiagram}
    {g : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} {cs : List (ι × ℤˣ)} (hg : Valid g)
    (hr : Reads g D.slices [(0, true)] [(g.length, true)] cs) (hcs : cs.Perm (tails g)) :
    D.HasGaussDiagram (.ofWord g) := by
  rw [HasGaussDiagram, LongGaussDiagram.word_ofWord_eq_map hg]
  refine ⟨_, by simpa using hr.rename (f := fun a => ((tails g).idxOf a, a.2)) fun _ _ => rfl, ?_⟩
  rw [tails_map]
  exact hcs.map _

/-- **Every planar diagram has a Gauss diagram.** -/
theorem exists_hasGaussDiagram (D : PlanarDiagram) : ∃ G, D.HasGaussDiagram G := by
  obtain ⟨g, T, O, cs, hr, -, hg, -, hcs⟩ := exists_reads_rest _ D.slices [] ∅ ∅ (fun _ => true)
    subset_rfl le_rfl D.fits List.nodup_nil (by simp) (by simp [restColourings, D.colourings_eq])
  have hp : g.Perm (cs.map .inl ++ cs.map .inr) := Multiset.coe_eq_coe.1 (by simpa using hg)
  have ht : (tails g).Perm cs := by simpa [tails_map_inl, tails_map_inr] using Perm.tails hp
  have hh : (heads g).Perm cs := by simpa [heads_map_inl, heads_map_inr] using Perm.heads hp
  exact ⟨_, hasGaussDiagram_ofWord ⟨ht.nodup_iff.2 hcs, hh.trans ht.symm⟩ hr ht.symm⟩

end WKnot.PlanarDiagram
