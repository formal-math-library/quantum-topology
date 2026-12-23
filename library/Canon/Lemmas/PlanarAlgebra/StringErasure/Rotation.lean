/-
Decorations of lists of slices and the full turn of a box.
-/
import Canon.Lemmas.PlanarAlgebra.StringErasure.Moves

/-!
# Decorations and the full turn of a box

A box and the box with its strings led once around it have decorations between the same rows,
and what is left after erasing the distinguished string is again a box and the box with its
strings led once around it.  The distinguished string cannot be one of the strings led around
the box, because the strings of a box are free.

## Main definitions

* `PlanarAlgebraB.Erase.turnWord`, `PlanarAlgebraB.Erase.turnWord'`: the two full turns of a box.

## Main statements

* `PlanarAlgebraB.Erase.Erasure.caps`: the rows below a staircase of caps.
* `PlanarAlgebraB.Erase.Erasure.cups`: the rows below a staircase of cups.
* `PlanarAlgebraB.Erase.Erasure.box_turnWord`, `PlanarAlgebraB.Erase.Erasure.box_turnWord'`: from
  a box to its full turn, in either direction.
* `PlanarAlgebraB.Erase.Erasure.of_turnWord`, `PlanarAlgebraB.Erase.Erasure.of_turnWord'`: from a
  full turn to the box.
-/

universe u

namespace PlanarAlgebraB.Erase

variable {L : ℕ → Type u}

/-- The two strings of a cap are both free or both marked. -/
theorem CapPair.nmarked_eq {x y : Mark} {m : Bool} (h : CapPair x y m) :
    nmarked [x] = nmarked [y] := by
  cases h <;> simp

/-- A cap of free strings is not a turn. -/
theorem CapPair.eq_false {x y : Mark} {m : Bool} (h : CapPair x y m) (h0 : nmarked [x] = 0) :
    m = false := by
  cases h <;> simp at h0 ⊢

/-- The two strings of a cup are both free or both marked. -/
theorem CupPair.nmarked_eq {p q : Mark} {m : Bool} (h : CupPair p q m) :
    nmarked [p] = nmarked [q] := by
  cases h <;> simp

/-- A cup of free strings is not a turn. -/
theorem CupPair.eq_false {p q : Mark} {m : Bool} (h : CupPair p q m) (h0 : nmarked [p] = 0) :
    m = false := by
  cases h <;> simp at h0 ⊢

/-- The strings entering and leaving a box are free, and a box is not a turn. -/
theorem Loc.box_shape {k : ℕ} {x : L k} {T T' : List Mark} {m : Bool}
    (h : Loc (Sum.inr ⟨k, x⟩ : Bool ⊕ Sigma L) T T' m) :
    T = List.replicate k Mark.free ∧ T' = List.replicate k Mark.free ∧ m = false := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- A staircase of `k + k` cups is made of two staircases of `k` cups. -/
theorem cups_split (j k : ℕ) :
    ((List.range (k + k)).reverse.map fun t => (Slice.cup (j + t) : Slice L)) =
      ((List.range k).reverse.map fun t => Slice.cup (j + k + t)) ++
        (List.range k).reverse.map fun t => Slice.cup (j + t) := by
  simp [List.range_add, Function.comp_def, Nat.add_assoc]

/-- The list of slices that leads all strings of a `k`-box at position `i` once around it: the
first of the two full turns of a box among the isotopy moves. -/
def turnWord (i k : ℕ) (x : L k) : List (Slice L) :=
  (List.range (k + k)).map (fun t => Slice.cap (i + t)) ++
    Slice.box (i + (k + k)) x :: (List.range (k + k)).reverse.map fun t => Slice.cup (i + k + t)

/-- The list of slices that leads all strings of a `k`-box at position `i` once around it the
other way: the second of the two full turns of a box among the isotopy moves. -/
def turnWord' (i k : ℕ) (x : L k) : List (Slice L) :=
  (List.range (k + k)).map (fun t => Slice.cap (i + k + t)) ++
    Slice.box (i + (k + k)) x :: (List.range (k + k)).reverse.map fun t => Slice.cup (i + t)

/-- A full turn of a box moved to another position. -/
theorem map_shift_turnWord (j i k : ℕ) (x : L k) :
    (turnWord i k x).map (Slice.shift j) = turnWord (j + i) k x := by
  simp [turnWord, Slice.shift_cap, Slice.shift_cup, Slice.shift_box, Nat.add_assoc,
    Function.comp_def]

/-- A full turn the other way of a box moved to another position. -/
theorem map_shift_turnWord' (j i k : ℕ) (x : L k) :
    (turnWord' i k x).map (Slice.shift j) = turnWord' (j + i) k x := by
  simp [turnWord', Slice.shift_cap, Slice.shift_cup, Slice.shift_box, Nat.add_assoc,
    Function.comp_def]

/-- A box with its strings led once around it fits where the box fits. -/
theorem valid_turnWord {k : ℕ} (x : L k) : Valid false k (turnWord 0 k x) k := by
  have h₁ : Valid (L := L) false k ((List.range (k + k)).map fun t => Slice.cap (0 + t))
      (k + (k + k + (k + k))) := by
    simpa using valid_caps (L := L) false k (k + k)
  have h₂ : Valid (L := L) false (k + (0 + (k + k + (k + k))) + 0)
      (((List.range (k + k)).reverse.map Slice.cup).map (Slice.shift k)) (k + 0 + 0) :=
    (valid_cups (L := L) (shade false k) 0 (k + k)).shift 0
  refine h₁.append ⟨⟨?_, ?_⟩, ?_⟩
  · show 0 + (k + k) + k ≤ k + (k + k + (k + k))
    omega
  · exact shade_add_even false 0 ⟨k, rfl⟩
  · have e : k + (k + k + (k + k)) - k + k = k + (0 + (k + k + (k + k))) + 0 := by omega
    show Valid false (k + (k + k + (k + k)) - k + k) _ k
    rw [e]
    simpa [Slice.shift_cup, Function.comp_def, Nat.add_assoc] using h₂

/-- A box with its strings led once around it the other way fits where the box fits. -/
theorem valid_turnWord' {k : ℕ} (x : L k) : Valid false k (turnWord' 0 k x) k := by
  have h₁ : Valid (L := L) false (k + 0 + 0)
      (((List.range (k + k)).map Slice.cap).map (Slice.shift k))
      (k + (0 + (k + k + (k + k))) + 0) :=
    (valid_caps (L := L) (shade false k) 0 (k + k)).shift 0
  have h₂ : Valid (L := L) false (k + (k + k + (k + k)))
      ((List.range (k + k)).reverse.map fun t => Slice.cup (0 + t)) k := by
    simpa using valid_cups (L := L) false k (k + k)
  have h₁' : Valid (L := L) false k ((List.range (k + k)).map fun t => Slice.cap (0 + k + t))
      (k + (k + k + (k + k))) := by
    simpa [Slice.shift_cap, Function.comp_def, Nat.add_assoc] using h₁
  refine h₁'.append ⟨⟨?_, ?_⟩, ?_⟩
  · show 0 + (k + k) + k ≤ k + (k + k + (k + k))
    omega
  · exact shade_add_even false 0 ⟨k, rfl⟩
  · have e : k + (k + k + (k + k)) - k + k = k + (k + k + (k + k)) := by omega
    show Valid false (k + (k + k + (k + k)) - k + k) _ k
    rw [e]
    exact h₂

namespace Erasure

/-- The rows below a staircase of `n` caps put in after the first `i` strings: the strings on the
two sides go on, and between them there are the `n` left legs of the caps and then their `n`
right legs, with as many marked strings among the left legs as among the right legs.  If the left
legs are free, no cap is a turn. -/
theorem caps {i n : ℕ} {A B ρ' : List Mark} {o : List (Slice L)} (hA : A.length = i)
    (h : Erasure (A ++ B) ((List.range n).map fun t => Slice.cap (i + t)) ρ' o) :
    ∃ A' X Y B', ρ' = A' ++ (X ++ (Y ++ B')) ∧ RowAdv A A' ∧ RowAdv B B' ∧ X.length = n ∧
      Y.length = n ∧ nmarked X = nmarked Y ∧
      (nmarked X = 0 → o = (List.range n).map fun t => Slice.cap (nfree A + t)) := by
  induction n generalizing ρ' o with
  | zero =>
    obtain ⟨h0, rfl⟩ := nil_iff.1 h
    obtain ⟨A', B', rfl, hA', hB'⟩ := h0.of_append_left
    exact ⟨A', [], [], B', rfl, hA', hB', rfl, rfl, rfl, fun _ => rfl⟩
  | succ n ih =>
    rw [List.range_succ, List.map_append] at h
    obtain ⟨ρ₁, o₁, o₂, rfl, h1, h2⟩ := h.split
    obtain ⟨A₁, X₁, Y₁, B₁, rfl, hA₁, hB₁, hX₁, hY₁, hXY, ho⟩ := ih h1
    obtain ⟨ρa, ρb, og, o', h3, hc, h4, rfl⟩ := cons_iff.1 h2
    obtain ⟨h5, rfl⟩ := nil_iff.1 h4
    obtain ⟨A₂, B₂, T, T', m, rfl, rfl, hA₂, hl, -, rfl⟩ := hc
    have hA₂ : A₂.length = i + n := hA₂
    obtain ⟨rfl, x, y, rfl, hcap⟩ := Loc.cap_shape hl
    obtain ⟨A₁a, Z, e, hAa, hZ⟩ := h3.of_append_left
    obtain ⟨X₁a, Z', rfl, hXa, hZ'⟩ := hZ.of_append_left
    obtain ⟨Y₁a, B₁a, rfl, hYa, hBa⟩ := hZ'.of_append_left
    have hlen : A₂.length = (A₁a ++ X₁a).length := by
      rw [List.length_append, ← hAa.length_eq, ← hA₁.length_eq, ← hXa.length_eq, hA, hX₁, hA₂]
    have e' : A₂ ++ B₂ = (A₁a ++ X₁a) ++ (Y₁a ++ B₁a) := by
      rw [List.append_assoc, ← e, List.nil_append]
    obtain ⟨rfl, rfl⟩ := List.append_inj e' hlen
    obtain ⟨AX', W, rfl, hAX, hW⟩ := h5.of_append_left
    obtain ⟨A', X', rfl, hA', hX'⟩ := hAX.of_append_left
    obtain ⟨x', W₁, hx, hW₁, rfl⟩ := List.forall₂_cons_left_iff.1 hW
    obtain ⟨y', W₂, hy, hW₂, rfl⟩ := List.forall₂_cons_left_iff.1 hW₁
    have hW₃ : RowAdv (Y₁a ++ B₁a) W₂ := hW₂
    obtain ⟨Y', B', rfl, hY', hB'⟩ := hW₃.of_append_left
    have hx' : nmarked [x] = nmarked [x'] := RowAdv.nmarked_eq (List.Forall₂.cons hx .nil)
    have hy' : nmarked [y] = nmarked [y'] := RowAdv.nmarked_eq (List.Forall₂.cons hy .nil)
    have hXX : nmarked X₁ = nmarked X' := hXa.nmarked_eq.trans hX'.nmarked_eq
    have hYY : nmarked Y₁ = nmarked Y' := hYa.nmarked_eq.trans hY'.nmarked_eq
    refine ⟨A', X' ++ [x'], y' :: Y', B', by simp, hA₁.trans (hAa.trans hA'),
      hB₁.trans (hBa.trans hB'), ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, ← hX'.length_eq, ← hXa.length_eq, hX₁]
      rfl
    · rw [List.length_cons, ← hY'.length_eq, ← hYa.length_eq, hY₁]
    · rw [nmarked_append, show nmarked (y' :: Y') = nmarked [y'] + nmarked Y' from
        nmarked_append [y'] Y', ← hXX, ← hYY, ← hx', ← hy', hXY, hcap.nmarked_eq]
      omega
    · intro h0
      rw [nmarked_append, ← hXX, ← hx'] at h0
      have hm : m = false := hcap.eq_false (by omega)
      have hX0 : nmarked X₁ = 0 := by omega
      have e1 : nfree (A₁a ++ X₁a) = nfree A + n := by
        rw [nfree_append, ← hAa.nfree_eq, ← hA₁.nfree_eq, ← hXa.nfree_eq, nfree_eq_length hX0,
          hX₁]
      rw [ho hX0, hm, e1]
      simp [List.range_succ, Slice.cap]

/-- The rows below a staircase of `n` cups that join `n` strings `F` to the `n` strings `Y` on
their right, the last string of `F` to the first string of `Y` first: the strings on the two sides
go on, and there are as many marked strings in `F` as in `Y`.  If the strings of `F` are free, no
cup is a turn. -/
theorem cups {p n : ℕ} {Lh F Y R ρ' : List Mark} {o : List (Slice L)} (hL : Lh.length = p)
    (hF : F.length = n) (hY : Y.length = n)
    (h : Erasure (Lh ++ (F ++ (Y ++ R))) ((List.range n).reverse.map fun t => Slice.cup (p + t))
      ρ' o) :
    ∃ L' R', ρ' = L' ++ R' ∧ RowAdv Lh L' ∧ RowAdv R R' ∧ nmarked F = nmarked Y ∧
      (nmarked F = 0 → o = (List.range n).reverse.map fun t => Slice.cup (nfree Lh + t)) := by
  induction n generalizing Lh F Y R o with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hF
    obtain rfl := List.length_eq_zero_iff.1 hY
    obtain ⟨h0, rfl⟩ := nil_iff.1 h
    obtain ⟨L', R', rfl, hL', hR'⟩ := h0.of_append_left
    exact ⟨L', R', rfl, hL', hR', rfl, fun _ => rfl⟩
  | succ n ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton, List.map_cons,
      List.singleton_append] at h
    obtain ⟨ρa, ρb, og, o', h1, hc, h2, rfl⟩ := cons_iff.1 h
    obtain ⟨A₂, B₂, T, T', m, rfl, rfl, hA₂, hl, -, rfl⟩ := hc
    have hA₂ : A₂.length = p + n := hA₂
    obtain ⟨rfl, f', y', rfl, hcup⟩ := Loc.cup_shape hl
    obtain ⟨F₀, F₁, rfl, hF₀⟩ := exists_append_of_le_length (l := F) (m := n) (by omega)
    have hF₁ : F₁.length = 1 := by
      rw [List.length_append] at hF
      omega
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.1 hF₁
    obtain ⟨y, Y₀, rfl⟩ := List.exists_cons_of_length_eq_add_one hY
    have hY₀ : Y₀.length = n := by simpa using hY
    obtain ⟨Lha, Z, e, hLa, hZ⟩ := h1.of_append_left
    obtain ⟨Fa, Z₂, rfl, hFa, hZ₂⟩ := hZ.of_append_left
    obtain ⟨F₀a, fa', rfl, hF₀a, hfa⟩ := hFa.of_append_left
    obtain ⟨fa, fn, hf, hnil, rfl⟩ := List.forall₂_cons_left_iff.1 hfa
    obtain rfl := List.forall₂_nil_left_iff.1 hnil
    obtain ⟨ya, Z₃, hy, hZ₃, rfl⟩ := List.forall₂_cons_left_iff.1 hZ₂
    have hZ₄ : RowAdv (Y₀ ++ R) Z₃ := hZ₃
    obtain ⟨Y₀a, Ra, rfl, hY₀a, hRa⟩ := hZ₄.of_append_left
    have hlen : A₂.length = (Lha ++ F₀a).length := by
      rw [List.length_append, ← hLa.length_eq, ← hF₀a.length_eq, hL, hF₀, hA₂]
    have e' : A₂ ++ ([f', y'] ++ B₂) = (Lha ++ F₀a) ++ ([fa, ya] ++ (Y₀a ++ Ra)) := by
      rw [e]
      simp
    obtain ⟨rfl, e''⟩ := List.append_inj e' hlen
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e''
    obtain ⟨rfl, rfl, rfl⟩ := e''
    have h2' : Erasure (Lha ++ (F₀a ++ (Y₀a ++ Ra)))
        ((List.range n).reverse.map fun t => (Slice.cup (p + t) : Slice L)) ρ' o' := by
      simpa only [List.append_assoc, List.nil_append] using h2
    obtain ⟨L', R', rfl, hL', hR', hFY, ho⟩ := ih (hLa.length_eq ▸ hL) (hF₀a.length_eq ▸ hF₀)
      (hY₀a.length_eq ▸ hY₀) h2'
    have hf' : nmarked [f] = nmarked [f'] := RowAdv.nmarked_eq (List.Forall₂.cons hf .nil)
    have hy' : nmarked [y] = nmarked [y'] := RowAdv.nmarked_eq (List.Forall₂.cons hy .nil)
    refine ⟨L', R', rfl, hLa.trans hL', hRa.trans hR', ?_, ?_⟩
    · rw [nmarked_append, show nmarked (y :: Y₀) = nmarked [y] + nmarked Y₀ from
        nmarked_append [y] Y₀, hF₀a.nmarked_eq, hFY, ← hY₀a.nmarked_eq, hf', hy',
        hcup.nmarked_eq]
      omega
    · intro h0
      rw [nmarked_append, hf', hF₀a.nmarked_eq] at h0
      have hm : m = false := hcup.eq_false (by omega)
      have hF0 : nmarked F₀a = 0 := by omega
      have e1 : nfree (Lha ++ F₀a) = nfree Lh + n := by
        rw [nfree_append, ← hLa.nfree_eq, nfree_eq_length hF0, ← hF₀a.length_eq, hF₀]
      rw [ho hF0, hm, e1, ← hLa.nfree_eq]
      simp [List.range_succ, Slice.cup]

/-- A box on free strings, with an even number of marked strings on its left, is left as a box
when the distinguished string is erased. -/
theorem box_free {i k : ℕ} (x : L k) {A A' B B' : List Mark} (hA : RowAdv A A')
    (hB : RowAdv B B') (hi : A.length = i) (hpar : Even (nmarked A)) :
    Erasure (A ++ (List.replicate k Mark.free ++ B)) [Slice.box i x]
      (A' ++ (List.replicate k Mark.free ++ B')) [Slice.box (nfree A) x] := by
  have hv : Valid false k [(Slice.box 0 x : Slice L)] k := by
    refine ⟨⟨?_, rfl⟩, ?_⟩
    · show 0 + k ≤ k
      omega
    · show k - k + k = k
      omega
  have h := free_window hv hA hB hpar
  rw [hi] at h
  exact h

/-- A decoration of a box: the strings of the box are free in the rows above and below it, the
strings on its two sides go on, and an even number of strings on its left are marked. -/
theorem exists_box {i k : ℕ} {x : L k} {ρ ρ' : List Mark} {o : List (Slice L)}
    (h : Erasure ρ [Slice.box i x] ρ' o) :
    ∃ A A' B B', ρ = A ++ (List.replicate k Mark.free ++ B) ∧
      ρ' = A' ++ (List.replicate k Mark.free ++ B') ∧ RowAdv A A' ∧ RowAdv B B' ∧
      A.length = i ∧ Even (nmarked A) ∧ o = [Slice.box (nfree A) x] := by
  obtain ⟨ρa, ρb, og, o₁, h1, hc, h2, rfl⟩ := cons_iff.1 h
  obtain ⟨h3, rfl⟩ := nil_iff.1 h2
  obtain ⟨A₁, B₁, T, T', m, rfl, rfl, hA₁, hl, hpar, rfl⟩ := hc
  have hA₁ : A₁.length = i := hA₁
  have hl : Loc (Sum.inr ⟨k, x⟩ : Bool ⊕ Sigma L) T T' m := hl
  have hpar : Even (nmarked A₁) := hpar rfl
  obtain ⟨rfl, rfl, rfl⟩ := hl.box_shape
  obtain ⟨A, Z, rfl, hA, hZ⟩ := h1.of_append_right
  obtain ⟨F, B, rfl, hF, hB⟩ := hZ.of_append_right
  obtain ⟨A', Z', rfl, hA', hZ'⟩ := h3.of_append_left
  obtain ⟨F', B', rfl, hF', hB'⟩ := hZ'.of_append_left
  obtain rfl := hF.eq_replicate_right
  obtain rfl := hF'.eq_replicate_left
  refine ⟨A, A', B, B', rfl, rfl, hA.trans hA', hB.trans hB', hA.length_eq.trans hA₁,
    hA.nmarked_eq ▸ hpar, ?_⟩
  rw [hA.nfree_eq]
  rfl

/-- From a box to its full turn.  A decoration of a box gives a decoration of the box with its
strings led once around it, between the same rows; what is left after erasing the distinguished
string is a box and its full turn. -/
theorem box_turnWord {i k : ℕ} {x : L k} {ρ ρ' : List Mark} {o : List (Slice L)}
    (h : Erasure ρ [Slice.box i x] ρ' o) :
    ∃ j, o = [Slice.box j x] ∧ Erasure ρ (turnWord i k x) ρ' (turnWord j k x) := by
  obtain ⟨A, A', B, B', rfl, rfl, hA, hB, hi, hpar, rfl⟩ := exists_box h
  refine ⟨nfree A, rfl, ?_⟩
  have h' := free_window (valid_turnWord x) hA hB hpar
  rw [map_shift_turnWord, map_shift_turnWord, hi] at h'
  exact h'

/-- From a box to its full turn the other way.  A decoration of a box gives a decoration of the
box with its strings led once around it, between the same rows; what is left after erasing the
distinguished string is a box and its full turn. -/
theorem box_turnWord' {i k : ℕ} {x : L k} {ρ ρ' : List Mark} {o : List (Slice L)}
    (h : Erasure ρ [Slice.box i x] ρ' o) :
    ∃ j, o = [Slice.box j x] ∧ Erasure ρ (turnWord' i k x) ρ' (turnWord' j k x) := by
  obtain ⟨A, A', B, B', rfl, rfl, hA, hB, hi, hpar, rfl⟩ := exists_box h
  refine ⟨nfree A, rfl, ?_⟩
  have h' := free_window (valid_turnWord' x) hA hB hpar
  rw [map_shift_turnWord', map_shift_turnWord', hi] at h'
  exact h'

/-- From a full turn to the box.  A decoration of a box with its strings led once around it, on
a row that has the `k` strings of the box, gives a decoration of the box between the same rows:
the strings led around the box are free, because they end on the box.  What is left after erasing
the distinguished string is a full turn and its box. -/
theorem of_turnWord {i k : ℕ} {x : L k} {ρ ρ' : List Mark} {o : List (Slice L)}
    (h : Erasure ρ (turnWord i k x) ρ' o) (hi : i + k ≤ ρ.length) :
    ∃ j, o = turnWord j k x ∧ Erasure ρ [Slice.box i x] ρ' [Slice.box j x] := by
  obtain ⟨A, B, rfl, hA⟩ := exists_append_of_le_length (l := ρ) (m := i) (by omega)
  obtain ⟨ι, C, rfl, hι⟩ := exists_append_of_le_length (l := B) (m := k)
    (by rw [List.length_append] at hi; omega)
  unfold turnWord at h
  obtain ⟨ρ₁, o₁, o₂, rfl, h1, h2⟩ := h.split
  obtain ⟨A₁, X, Y, B₁, rfl, hA₁, hB₁, hX, hY, hXY, ho₁⟩ := caps hA h1
  obtain ⟨ι₁, C₁, rfl, hι₁, hC₁⟩ := hB₁.of_append_left
  obtain ⟨ρa, ρb, og, o₃, h3, hc, h4, rfl⟩ := cons_iff.1 h2
  obtain ⟨A₂, B₂, T, T', m, rfl, rfl, hA₂, hl, hpar, rfl⟩ := hc
  have hA₂ : A₂.length = i + (k + k) := hA₂
  have hl : Loc (Sum.inr ⟨k, x⟩ : Bool ⊕ Sigma L) T T' m := hl
  have hpar : Even (nmarked A₂) := hpar rfl
  obtain ⟨rfl, rfl, rfl⟩ := hl.box_shape
  obtain ⟨A₁a, Z, e, hAa, hZ⟩ := h3.of_append_left
  obtain ⟨Xa, Z₁, rfl, hXa, hZ₁⟩ := hZ.of_append_left
  obtain ⟨Ya, Z₂, rfl, hYa, hZ₂⟩ := hZ₁.of_append_left
  obtain ⟨ιa, Ca, rfl, hιa, hCa⟩ := hZ₂.of_append_left
  have hlen : A₂.length = (A₁a ++ Xa).length := by
    rw [List.length_append, ← hAa.length_eq, ← hA₁.length_eq, ← hXa.length_eq, hA, hX, hA₂]
  obtain ⟨rfl, e₁⟩ := List.append_inj (t₂ := Ya ++ (ιa ++ Ca))
    (by rw [e, List.append_assoc]) hlen
  obtain ⟨D, hD, rfl, rfl⟩ := exists_of_append_eq_append (d := k) e₁
    (by rw [← hYa.length_eq, hY, List.length_replicate])
  rw [cups_split] at h4
  obtain ⟨ρ₂, o₄, o₅, rfl, h5, h6⟩ := h4.split
  obtain ⟨L₂, R₂, rfl, hL₂, hR₂, hFD, ho₄⟩ := cups (p := i + k + k) (by rw [hA₂]; omega)
    (List.length_replicate ..) hD h5
  obtain ⟨A₂', X₂, rfl, hA₂', hX₂⟩ := hL₂.of_append_left
  obtain ⟨ι₂, C₂, rfl, hι₂, hC₂⟩ := hR₂.of_append_left
  have hX₂len : X₂.length = k + k := by rw [← hX₂.length_eq, ← hXa.length_eq, hX]
  obtain ⟨X₂a, X₂b, rfl, hX₂a⟩ := exists_append_of_le_length (l := X₂) (m := k) (by omega)
  have hX₂b : X₂b.length = k := by
    rw [List.length_append] at hX₂len
    omega
  have h6' : Erasure ((A₂' ++ X₂a) ++ (X₂b ++ (ι₂ ++ C₂)))
      ((List.range k).reverse.map fun t => (Slice.cup (i + k + t) : Slice L)) ρ' o₅ := by
    simpa only [List.append_assoc] using h6
  obtain ⟨L', R', rfl, hL', hR', hXι, ho₅⟩ := cups (p := i + k)
    (by rw [List.length_append, ← hA₂'.length_eq, ← hAa.length_eq, ← hA₁.length_eq, hA, hX₂a])
    hX₂b (by rw [← hι₂.length_eq, ← hιa.length_eq, ← hι₁.length_eq, hι]) h6'
  obtain ⟨A', X', rfl, hA', hX'⟩ := hL'.of_append_left
  have hD0 : nmarked D = 0 := by rw [← hFD, nmarked_replicate_free]
  have hY0 : nmarked Y = 0 := by
    rw [hYa.nmarked_eq, nmarked_append, nmarked_replicate_free, hD0]
  have hX0 : nmarked X = 0 := by rw [hXY, hY0]
  have hXa0 : nmarked Xa = 0 := by rw [← hXa.nmarked_eq, hX0]
  have hX₂0 : nmarked (X₂a ++ X₂b) = 0 := by rw [← hX₂.nmarked_eq, hXa0]
  rw [nmarked_append] at hX₂0
  have hX₂a0 : nmarked X₂a = 0 := by omega
  have hX₂b0 : nmarked X₂b = 0 := by omega
  have hι₂0 : nmarked ι₂ = 0 := by rw [← hXι, hX₂b0]
  have hι0 : nmarked ι = 0 := by
    rw [hι₁.nmarked_eq, hιa.nmarked_eq, hι₂.nmarked_eq, hι₂0]
  have hX'0 : nmarked X' = 0 := by rw [← hX'.nmarked_eq, hX₂a0]
  obtain rfl := eq_replicate_of_nmarked hι0 hι
  obtain rfl := eq_replicate_of_nmarked hX'0 (by rw [← hX'.length_eq, hX₂a])
  have hAA : RowAdv A A' := hA₁.trans (hAa.trans (hA₂'.trans hA'))
  have hCC : RowAdv C R' := hC₁.trans (hCa.trans (hC₂.trans hR'))
  have hparA : Even (nmarked A) := by
    have e4 : nmarked (A₁a ++ Xa) = nmarked A := by
      rw [nmarked_append, ← hAa.nmarked_eq, ← hA₁.nmarked_eq, hXa0]
      rfl
    rw [← e4]
    exact hpar
  refine ⟨nfree A, ?_, ?_⟩
  · have e1 : nfree (A₁a ++ Xa) = nfree A + (k + k) := by
      rw [nfree_append, ← hAa.nfree_eq, ← hA₁.nfree_eq, nfree_eq_length hXa0, ← hXa.length_eq,
        hX]
    have e2 : nfree (A₂' ++ X₂a) = nfree A + k := by
      rw [nfree_append, ← hA₂'.nfree_eq, ← hAa.nfree_eq, ← hA₁.nfree_eq, nfree_eq_length hX₂a0,
        hX₂a]
    rw [ho₁ hX0, ho₄ (nmarked_replicate_free k), ho₅ hX₂b0, e1, e2]
    unfold turnWord
    rw [cups_split]
    simp [Slice.box, Nat.add_assoc]
  · have h' := box_free x hAA hCC hA hparA
    simpa only [List.append_assoc] using h'

/-- From a full turn the other way to the box.  A decoration of a box with its strings led once
around it, on a row that has the `k` strings of the box, gives a decoration of the box between
the same rows: the strings led around the box are free, because they end on the box.  What is
left after erasing the distinguished string is a full turn and its box. -/
theorem of_turnWord' {i k : ℕ} {x : L k} {ρ ρ' : List Mark} {o : List (Slice L)}
    (h : Erasure ρ (turnWord' i k x) ρ' o) (hi : i + k ≤ ρ.length) :
    ∃ j, o = turnWord' j k x ∧ Erasure ρ [Slice.box i x] ρ' [Slice.box j x] := by
  obtain ⟨A, B, rfl, hA⟩ := exists_append_of_le_length (l := ρ) (m := i) (by omega)
  obtain ⟨ι, C, rfl, hι⟩ := exists_append_of_le_length (l := B) (m := k)
    (by rw [List.length_append] at hi; omega)
  unfold turnWord' at h
  obtain ⟨ρ₁, o₁, o₂, rfl, h1, h2⟩ := h.split
  have h1' : Erasure ((A ++ ι) ++ C)
      ((List.range (k + k)).map fun t => (Slice.cap (i + k + t) : Slice L)) ρ₁ o₁ := by
    simpa only [List.append_assoc] using h1
  obtain ⟨AI₁, X, Y, C₁, rfl, hAI₁, hC₁, hX, hY, hXY, ho₁⟩ :=
    caps (by rw [List.length_append, hA, hι]) h1'
  obtain ⟨A₁, ι₁, rfl, hA₁, hι₁⟩ := hAI₁.of_append_left
  obtain ⟨ρa, ρb, og, o₃, h3, hc, h4, rfl⟩ := cons_iff.1 h2
  obtain ⟨A₂, B₂, T, T', m, rfl, rfl, hA₂, hl, hpar, rfl⟩ := hc
  have hA₂ : A₂.length = i + (k + k) := hA₂
  have hl : Loc (Sum.inr ⟨k, x⟩ : Bool ⊕ Sigma L) T T' m := hl
  have hpar : Even (nmarked A₂) := hpar rfl
  obtain ⟨rfl, rfl, rfl⟩ := hl.box_shape
  obtain ⟨AIa, Z, e, hAIa, hZ⟩ := h3.of_append_left
  obtain ⟨A₁a, ιa, rfl, hAa, hιa⟩ := hAIa.of_append_left
  obtain ⟨Xa, Z₁, rfl, hXa, hZ₁⟩ := hZ.of_append_left
  obtain ⟨Ya, Ca, rfl, hYa, hCa⟩ := hZ₁.of_append_left
  obtain ⟨D, hD, rfl, e₁⟩ := exists_of_append_eq_append (X := A₁a ++ ιa)
    (Y := Xa ++ (Ya ++ Ca)) (A := A₂) (Z := List.replicate k Mark.free ++ B₂) (d := k) e.symm
    (by
      rw [hA₂, List.length_append, ← hAa.length_eq, ← hA₁.length_eq, ← hιa.length_eq,
        ← hι₁.length_eq, hA, hι]
      omega)
  obtain ⟨rfl, rfl⟩ := List.append_inj (s₂ := D ++ List.replicate k Mark.free)
    (by rw [e₁, List.append_assoc])
    (by rw [List.length_append, List.length_replicate, ← hXa.length_eq, hX, hD])
  rw [cups_split] at h4
  obtain ⟨ρ₂, o₄, o₅, rfl, h5, h6⟩ := h4.split
  have h5' : Erasure ((A₁a ++ ιa) ++ (D ++ (List.replicate k Mark.free ++ (Ya ++ Ca))))
      ((List.range k).reverse.map fun t => (Slice.cup (i + k + t) : Slice L)) ρ₂ o₄ := by
    simpa only [List.append_assoc] using h5
  obtain ⟨L₂, R₂, rfl, hL₂, hR₂, hDF, ho₄⟩ := cups (p := i + k)
    (by rw [List.length_append, ← hAa.length_eq, ← hA₁.length_eq, ← hιa.length_eq,
      ← hι₁.length_eq, hA, hι]) hD (List.length_replicate ..) h5'
  obtain ⟨A₂', ι₂, rfl, hA₂', hι₂⟩ := hL₂.of_append_left
  obtain ⟨Y₂, C₂, rfl, hY₂, hC₂⟩ := hR₂.of_append_left
  have hY₂len : Y₂.length = k + k := by rw [← hY₂.length_eq, ← hYa.length_eq, hY]
  obtain ⟨Y₂a, Y₂b, rfl, hY₂a⟩ := exists_append_of_le_length (l := Y₂) (m := k) (by omega)
  have hY₂b : Y₂b.length = k := by
    rw [List.length_append] at hY₂len
    omega
  have h6' : Erasure (A₂' ++ (ι₂ ++ (Y₂a ++ (Y₂b ++ C₂))))
      ((List.range k).reverse.map fun t => (Slice.cup (i + t) : Slice L)) ρ' o₅ := by
    simpa only [List.append_assoc] using h6
  obtain ⟨L', R', rfl, hL', hR', hιY, ho₅⟩ := cups (p := i)
    (by rw [← hA₂'.length_eq, ← hAa.length_eq, ← hA₁.length_eq, hA])
    (by rw [← hι₂.length_eq, ← hιa.length_eq, ← hι₁.length_eq, hι]) hY₂a h6'
  obtain ⟨Y', C', rfl, hY', hC'⟩ := hR'.of_append_left
  have hD0 : nmarked D = 0 := by rw [hDF, nmarked_replicate_free]
  have hX0 : nmarked X = 0 := by
    rw [hXa.nmarked_eq, nmarked_append, hD0, nmarked_replicate_free]
  have hY0 : nmarked Y = 0 := by rw [← hXY, hX0]
  have hY₂0 : nmarked (Y₂a ++ Y₂b) = 0 := by rw [← hY₂.nmarked_eq, ← hYa.nmarked_eq, hY0]
  rw [nmarked_append] at hY₂0
  have hY₂a0 : nmarked Y₂a = 0 := by omega
  have hY₂b0 : nmarked Y₂b = 0 := by omega
  have hι₂0 : nmarked ι₂ = 0 := by rw [hιY, hY₂a0]
  have hιa0 : nmarked ιa = 0 := by rw [hι₂.nmarked_eq, hι₂0]
  have hι0 : nmarked ι = 0 := by rw [hι₁.nmarked_eq, hιa.nmarked_eq, hιa0]
  have hY'0 : nmarked Y' = 0 := by rw [← hY'.nmarked_eq, hY₂b0]
  have e0 : nfree (A₁a ++ ιa) = nfree A + k := by
    rw [nfree_append, ← hAa.nfree_eq, ← hA₁.nfree_eq, nfree_eq_length hιa0, ← hιa.length_eq,
      ← hι₁.length_eq, hι]
  obtain rfl := eq_replicate_of_nmarked hι0 hι
  obtain rfl := eq_replicate_of_nmarked hY'0 (by rw [← hY'.length_eq, hY₂b])
  have hAA : RowAdv A L' := hA₁.trans (hAa.trans (hA₂'.trans hL'))
  have hCC : RowAdv C C' := hC₁.trans (hCa.trans (hC₂.trans hC'))
  have hparA : Even (nmarked A) := by
    have e4 : nmarked (A₁a ++ ιa ++ D) = nmarked A := by
      rw [nmarked_append, nmarked_append, ← hAa.nmarked_eq, ← hA₁.nmarked_eq, hιa0, hD0]
      rfl
    rw [← e4]
    exact hpar
  refine ⟨nfree A, ?_, ?_⟩
  · have e1 : nfree (A₁a ++ ιa ++ D) = nfree A + (k + k) := by
      rw [nfree_append, e0, nfree_eq_length hD0, hD, Nat.add_assoc]
    have e2 : nfree A₂' = nfree A := by
      rw [← hA₂'.nfree_eq, ← hAa.nfree_eq, ← hA₁.nfree_eq]
    have e3 : nfree (A ++ List.replicate k Mark.free) = nfree A + k := by
      rw [nfree_append, nfree_replicate_free]
    rw [ho₁ hX0, ho₄ hD0, ho₅ hι₂0, e0, e1, e2, e3]
    unfold turnWord'
    rw [cups_split]
    simp [Slice.box, Nat.add_assoc]
  · exact box_free x hAA hCC hA hparA

end Erasure

end PlanarAlgebraB.Erase
