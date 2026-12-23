/-
The rest of a planar diagram, when the arc has been followed up to some point.
-/
import Canon.Lemmas.WKnot.Planar.Colourings
import Canon.Lemmas.WKnot.Planar.DetourMoves
import Canon.Lemmas.WKnot.Planar.Follow

/-!
# The rest of a planar diagram

One follows the arc of a diagram from the bottom to the top.  The strands of the crossings that have
been passed once wait for their second passage.  They have two ends each at the bottom of the rest
of the diagram.

## Main definitions

* `WKnot.PlanarSlice.restColourings`: colourings of the rest in which the two ends of a strand that
  waits have the same colour.  If there is only one, then there are no closed curves.
-/

namespace WKnot.PlanarSlice

variable {ι : Type*} {g : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} {a b c k : ℕ} {w w' : List PlanarSlice}
  {A B A' B' P R S : List (ℕ × Bool)} {cs : List (ι × ℤˣ)} {I : Finset ℕ} {e x : Bool}

/-- Joined lists are read as the same passages. -/
theorem Joined.exists_reads (h : Joined a b w w') (hR : R.length = a) (hr : Reads g w R S cs) :
    ∃ cs', cs'.Perm cs ∧ Reads g w' R S cs' := by
  subst hR
  obtain ⟨-, h⟩ := h
  have : (∀ cs, Reads g w R S cs → ∃ cs', cs'.Perm cs ∧ Reads g w' R S cs') ∧
      ∀ cs, Reads g w' R S cs → ∃ cs', cs'.Perm cs ∧ Reads g w R S cs' := by
    clear hr
    induction h with
    | rel _ _ h =>
      obtain ⟨h1, h2, u, v, l, l', h, rfl, rfl⟩ := h
      exact ⟨fun cs => exists_reads_congr (.inl h) h2, fun cs => exists_reads_congr (.inr h) h1⟩
    | refl _ => exact ⟨fun cs h => ⟨cs, .refl _, h⟩, fun cs h => ⟨cs, .refl _, h⟩⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' =>
      refine ⟨fun cs h => ?_, fun cs h => ?_⟩
      · obtain ⟨c1, h1, h⟩ := ih.1 cs h
        obtain ⟨c2, h2, h⟩ := ih'.1 c1 h
        exact ⟨c2, h2.trans h1, h⟩
      · obtain ⟨c1, h1, h⟩ := ih'.2 cs h
        obtain ⟨c2, h2, h⟩ := ih.2 c1 h
        exact ⟨c2, h2.trans h1, h⟩
  exact this.1 cs hr

/-- The first strand is led to the right. -/
theorem reads_virt_range {x : ℕ × Bool} (hA : A.length = k) :
    Reads g (virt (List.range k) ++ w) (x :: (A ++ B)) S cs ↔ Reads g w (A ++ x :: B) S cs := by
  induction k generalizing A B w with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hA
    rfl
  | succ k ih =>
    obtain rfl | ⟨A, y, rfl⟩ := A.eq_nil_or_concat'
    · simp at hA
    · have hA' : A.length = k := by simpa using hA
      have h := ih (B := y :: B) (w := cross k none :: w) hA'
      rw [reads_virtual hA'] at h
      simpa [List.range_succ] using h

/-- The first strand is led to the right. -/
theorem colourings_virt_range {x : Bool} {A B : List Bool} (hA : A.length = k) :
    colourings (virt (List.range k) ++ w) (x :: (A ++ B)) = colourings w (A ++ x :: B) := by
  induction k generalizing A B w with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hA
    rfl
  | succ k ih =>
    obtain rfl | ⟨A, y, rfl⟩ := A.eq_nil_or_concat'
    · simp at hA
    · have hA' : A.length = k := by simpa using hA
      have h := ih (B := y :: B) (w := cross k none :: w) hA'
      rw [colourings_cross hA'] at h
      simpa [List.range_succ] using h

/-- A strand on the left that runs to the top has no influence on the colourings. -/
theorem colourings_sh (w : List PlanarSlice) (x : Bool) (R : List Bool) :
    colourings (sh 1 w) (x :: R) = colourings w R := by
  induction w generalizing R with
  | nil => rfl
  | cons g w ih => cases g <;> simp [colourings, Nat.add_comm 1, ih]

/-- There is a colouring with a single colour. -/
theorem colourings_pos (x : Bool) (hw : Fits a w b) :
    0 < colourings w (List.replicate a x) := by
  induction w generalizing a with
  | nil => exact one_pos
  | cons g w ih =>
    have h1 := hw.1
    have h2 := ih hw.2
    have hx : List.replicate g.out x ∈ g.outs (List.replicate g.inp x) := by
      cases g <;> cases x <;> simp [outs, inp, out, List.replicate]
    rw [show a - g.inp + g.out = g.pos + (g.out + (a - g.pos - g.inp)) by omega, List.replicate_add,
      List.replicate_add] at h2
    rw [show a = g.pos + (g.inp + (a - g.pos - g.inp)) by omega, List.replicate_add,
      List.replicate_add, colourings_cons (by simp) (by simp)]
    exact h2.trans_le (Finset.single_le_sum (f := fun O => colourings w (List.replicate g.pos x ++
      (O ++ List.replicate (a - g.pos - g.inp) x))) (fun _ _ => Nat.zero_le _) hx)

/-- A diagram without strands at the bottom and at the top and with a single colouring is empty. -/
theorem eq_nil_of_colourings_le (hw : Fits 0 w 0) (h : colourings w [] ≤ 1) : w = [] := by
  cases w with
  | nil => rfl
  | cons g w =>
    exfalso
    obtain ⟨hg, hw⟩ := hw
    cases g with
    | min p =>
      obtain rfl : p = 0 := Nat.le_zero.1 hg
      have h1 := colourings_pos false (a := 2) hw
      have h2 := colourings_pos true (a := 2) hw
      simp [colourings, List.replicate] at h h1 h2
      omega
    | max p => simp [inp] at hg
    | cross p x => simp [inp] at hg

/-- The number of colourings of the rest `w` of a diagram in which the strand that is followed has
the first colour.  The two ends in `P` of a strand that has been passed have the same colour. -/
def restColourings (w : List PlanarSlice) (P : List (ℕ × Bool)) (I : Finset ℕ) : ℕ :=
  ∑ s ∈ I.powerset, colourings w (false :: P.map fun x => decide (x.1 ∈ s))

/-- If the strand that is followed runs to the top, then there is nothing else. -/
theorem eq_nil_of_restColourings_le (h : Joined (P.length + 1) 1 w (sh 1 w'))
    (hI : ∀ x, x ∈ P ↔ x.1 ∈ I) (hc : restColourings w P I ≤ 1) : P = [] ∧ I = ∅ ∧ w' = [] := by
  have hw' : Fits P.length w' 0 := Fits.of_left (p := 1) (by simpa [Nat.add_comm 1] using h.fits)
  have hc' : ∑ s ∈ I.powerset, colourings w' (P.map fun x => decide (x.1 ∈ s)) ≤ 1 := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun s _ => ?_) hc
    rw [h.colourings_eq (by simp), colourings_sh]
  obtain rfl | hI' := I.eq_empty_or_nonempty
  · obtain rfl : P = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using (hI x).1 hx
    exact ⟨rfl, rfl, eq_nil_of_colourings_le hw' (by simpa using hc')⟩
  · exfalso
    have h1 := colourings_pos false hw'
    have h2 := colourings_pos true hw'
    have h3 := Finset.sum_le_sum_of_subset (f := fun s => colourings w' (P.map fun x =>
      decide (x.1 ∈ s))) (show {∅, I} ⊆ I.powerset by simp [Finset.insert_subset_iff])
    rw [Finset.sum_pair hI'.ne_empty.symm] at h3
    have e1 : (P.map fun x => decide (x.1 ∈ (∅ : Finset ℕ))) = List.replicate P.length false := by
      simp
    have e2 : (P.map fun x => decide (x.1 ∈ I)) = List.replicate P.length true :=
      List.eq_replicate_iff.2 ⟨by simp, List.forall_mem_map.2 fun x hx => by
        simpa using (hI x).1 hx⟩
    simp only [e1, e2] at h3
    omega

/-- The strand that is followed turns back, and one comes to the other end of its neighbour. -/
theorem restColourings_turn
    (h : Joined ((A ++ (c, e) :: B).length + 1) 1 w
      (virt (List.range A.length) ++ max A.length :: w'))
    (hAB : A ++ B = A' ++ (c, !e) :: B') :
    restColourings (virt (List.range A'.length) ++ w') (A' ++ B') (I.erase c) ≤
      restColourings w (A ++ (c, e) :: B) I := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun s hs => ?_))
    (Finset.sum_le_sum_of_subset (Finset.powerset_mono.2 (Finset.erase_subset c I)))
  have hs' : c ∉ s := fun h => by simpa using Finset.mem_powerset.1 hs h
  rw [h.colourings_eq (by simp), List.map_append, List.map_append, List.map_cons,
    colourings_virt_range (by simp), colourings_virt_range (by simp),
    colourings_max (by simp)]
  have h2 := congrArg (List.map fun x : ℕ × Bool => decide (x.1 ∈ s)) hAB
  simp only [List.map_append, List.map_cons, hs', decide_false] at h2 ⊢
  rw [if_pos trivial, h2]

/-- The strand that is followed passes a crossing for the first time. -/
theorem restColourings_cross (h : Joined (P.length + 1) 1 w (min 1 :: cross 0 (some x) :: w'))
    (hI : ∀ x ∈ P, x.1 ∈ I) (hc : c ∉ I) :
    restColourings (cross 0 none :: w') ((c, e) :: (c, !e) :: P) (insert c I) =
      restColourings w P I := by
  rw [restColourings, Finset.sum_powerset_insert hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : c ∉ s := fun h => hc (Finset.mem_powerset.1 hs h)
  have e1 : (P.map fun x => decide (x.1 ∈ insert c s)) = P.map fun x => decide (x.1 ∈ s) :=
    List.map_congr_left fun x hx => by
      have : x.1 ≠ c := fun h => hc (h ▸ hI x hx)
      simp [this]
  have e2 := fun (o : Option Bool) (x y : Bool) R =>
    colourings_cross (A := []) (p := 0) (x := x) (y := y) (o := o) (w := w') (B := R) rfl
  have e3 := fun R => colourings_min_succ (A := []) (p := 0) (x := false)
    (w := cross 0 (some x) :: w') (B := R) rfl
  simp only [List.nil_append, Nat.zero_add] at e2 e3
  rw [h.colourings_eq (by simp), e3, e2, e2, List.map_cons, List.map_cons, e2, List.map_cons,
    List.map_cons, e2, e1]
  simp [hs']

end WKnot.PlanarSlice
