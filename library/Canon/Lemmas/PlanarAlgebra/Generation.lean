/-
Generation of planar tangles by products, boxes, Temperley-Lieb tangles and closures.
-/
import Canon.Lemmas.PlanarAlgebra.WordMoves
import Canon.Lemmas.PlanarAlgebra.PresentedWords

/-!
# Generation of planar tangles

Every tangle with as many end points on the top edge as on the bottom edge is obtained from
single boxes and the Temperley-Lieb tangles `E i` by products, adding a string on the right,
closing the last string around the right, closing the first string around the left behind a
new first string, and removing closed loops on the right.  So a property of such tangles that
is stable under these operations holds for all of them: this is how a planar algebra is
determined by its products, its Temperley-Lieb elements, its inclusions and its two families
of conditional expectations.

The proof pads every slice of a list of slices by cups and caps on its right to a tangle with
a fixed large number of end points, multiplies the padded slices, and closes the padding.

## Main results

* `PlanarAlgebraB.TangleB.IsClosedFamily`: the stability properties.
* `PlanarAlgebraB.TangleB.IsClosedFamily.mem`: a stable property holds for every tangle.
-/

namespace PlanarAlgebraB

universe u

variable {L : ℕ → Type u}

/-- A property `C` of tangles with as many end points on the top as on the bottom is a closed
family when it holds for identity tangles, single boxes and the Temperley-Lieb tangles, is
stable under products, under adding a string on the right, under closing the last string around
the right and under closing the first string around the left behind a new first string, and
holds for a tangle as soon as it holds for that tangle below a closed loop on the right. -/
structure TangleB.IsClosedFamily (C : ∀ k, TangleB L false k k → Prop) : Prop where
  one : ∀ k, C k 1
  mul : ∀ (k : ℕ) (T T' : TangleB L false k k), C k T → C k T' → C k (T * T')
  box : ∀ (k : ℕ) (x : L k), C k (TangleB.box x)
  jonesE : ∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k → C k (TangleB.jonesE k i)
  addStrand : ∀ (k : ℕ) (T : TangleB L false k k), C k T → C (k + 1) T.addStrand
  closeRight : ∀ (k : ℕ) (T : TangleB L false (k + 1) (k + 1)), C (k + 1) T → C k T.closeRight
  capLeft : ∀ (k : ℕ) (T : TangleB L false (k + 1) (k + 1)), C (k + 1) T → C (k + 1) T.capLeft
  loop_cancel : ∀ (k : ℕ) (T : TangleB L false k k),
    C k ((1 : TangleB L false (k + 1) (k + 1)).closeRight * T) → C k T

namespace Generation

/-- Cups side by side on the right of `a` strings, the rightmost first. -/
def cupsR (a m : ℕ) : List (Slice L) :=
  (List.range m).reverse.map fun t => Slice.cup (a + 2 * t)

/-- Caps side by side on the right of `a` strings, the leftmost first. -/
def capsR (a m : ℕ) : List (Slice L) :=
  (List.range m).map fun t => Slice.cap (a + 2 * t)

/-- One more cup is put on the right of the others and comes first. -/
theorem cupsR_succ (a m : ℕ) :
    (cupsR a (m + 1) : List (Slice L)) = Slice.cup (a + 2 * m) :: cupsR a m := by
  simp [cupsR, List.range_succ]

/-- One more cap is put on the right of the others and comes last. -/
theorem capsR_succ (a m : ℕ) :
    (capsR a (m + 1) : List (Slice L)) = capsR a m ++ [Slice.cap (a + 2 * m)] := by
  simp [capsR, List.range_succ]

/-- The caps on the right of `a` strings are the leftmost cap followed by the caps on the right
of `a + 2` strings. -/
theorem capsR_succ' (a m : ℕ) :
    (capsR a (m + 1) : List (Slice L)) = Slice.cap a :: capsR (a + 2) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [capsR_succ, ih, capsR_succ]
    have e : a + 2 * (m + 1) = a + 2 + 2 * m := by omega
    rw [e]
    rfl

/-- The cups on the right of `a` strings are the cups on the right of `a + 2` strings followed
by the leftmost cup. -/
theorem cupsR_succ' (a m : ℕ) :
    (cupsR a (m + 1) : List (Slice L)) = cupsR (a + 2) m ++ [Slice.cup a] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [cupsR_succ, ih, cupsR_succ]
    have e : a + 2 * (m + 1) = a + 2 + 2 * m := by omega
    rw [e]
    rfl

/-- The cups on the right of `a` strings are the cups on the right of no string, moved `a`
strings to the right. -/
theorem cupsR_eq_map_shift (a m : ℕ) :
    (cupsR a m : List (Slice L)) = (cupsR 0 m).map (Slice.shift a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [cupsR_succ, cupsR_succ, List.map_cons, ← ih, Nat.zero_add]
    rfl

/-- The caps on the right of `c` strings lead from `c` to `c + 2 * m` end points. -/
theorem valid_capsR (s : Bool) (c m : ℕ) : Valid (L := L) s c (capsR c m) (c + 2 * m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [capsR_succ]
    refine ih.append ⟨?_, ?_⟩
    · show c + 2 * m ≤ c + 2 * m
      exact Nat.le_refl _
    · show c + 2 * m - 0 + 2 = c + 2 * (m + 1)
      omega

/-- The cups on the right of `c` strings lead from `c + 2 * m` to `c` end points. -/
theorem valid_cupsR (s : Bool) (c m : ℕ) : Valid (L := L) s (c + 2 * m) (cupsR c m) c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [cupsR_succ]
    refine ⟨?_, ?_⟩
    · show c + 2 * m + 2 ≤ c + 2 * (m + 1)
      omega
    · have e : c + 2 * (m + 1) - (Slice.cup (c + 2 * m) : Slice L).top
          + (Slice.cup (c + 2 * m) : Slice L).bot = c + 2 * m := by
        show c + 2 * (m + 1) - 2 + 0 = c + 2 * m
        omega
      rw [e]
      exact ih

variable (C : ∀ k, TangleB L false k k → Prop)

/-- A list of slices that is valid between rows of `N` points and whose tangle has the
property `C`. -/
def Holds (N : ℕ) (w : List (Slice L)) : Prop :=
  ∃ h : Valid false N w N, C N (TangleB.ofWord w h)

variable {C}

/-- The property passes to an isotopic list of slices. -/
theorem Holds.of_isotopic {N : ℕ} {w w' : List (Slice L)} (hw : Holds C N w)
    (h : IsotopicB false N N w w') : Holds C N w' := by
  obtain ⟨hv, hc⟩ := hw
  have hv' := (IsotopicB.valid_iff h).1 hv
  refine ⟨hv', ?_⟩
  rw [← h.ofWord_eq hv hv']
  exact hc

/-- The property passes to an equal list of slices. -/
theorem Holds.of_eq {N : ℕ} {w w' : List (Slice L)} (hw : Holds C N w) (e : w = w') :
    Holds C N w' :=
  e ▸ hw

variable (hC : TangleB.IsClosedFamily C)

include hC

/-- The property holds for a concatenation: the product of the tangles. -/
theorem Holds.mul {N : ℕ} {w w' : List (Slice L)} (hw : Holds C N w) (hw' : Holds C N w') :
    Holds C N (w ++ w') := by
  obtain ⟨hv, hc⟩ := hw
  obtain ⟨hv', hc'⟩ := hw'
  exact ⟨hv.append hv', hC.mul N _ _ hc hc'⟩

/-- The property holds for the same list of slices with one more string on the right. -/
theorem Holds.addStrand {N : ℕ} {w : List (Slice L)} (hw : Holds C N w) : Holds C (N + 1) w := by
  obtain ⟨hv, hc⟩ := hw
  exact ⟨hv.add_right 1, hC.addStrand N _ hc⟩

/-- The property holds for the list of slices of the tangle with its last string closed. -/
theorem Holds.closeRight {N : ℕ} {w : List (Slice L)} (hw : Holds C (N + 1) w) :
    Holds C N (Slice.cap N :: (w ++ [Slice.cup N])) := by
  obtain ⟨hv, hc⟩ := hw
  exact ⟨_, hC.closeRight N _ hc⟩

/-- The property holds for the list of slices of the tangle with its first string closed
around the left behind a new first string. -/
theorem Holds.capLeft {N : ℕ} {w : List (Slice L)} (hw : Holds C (N + 1) w) :
    Holds C (N + 1) (Slice.cap 1 :: (w.map (Slice.shift 2) ++ [Slice.cup 1])) := by
  obtain ⟨hv, hc⟩ := hw
  exact ⟨_, hC.capLeft N _ hc⟩

/-- A closed loop on the right, above a list of slices, may be removed. -/
theorem Holds.loop_cancel {N : ℕ} {w : List (Slice L)}
    (hw : Holds C N (Slice.cap N :: Slice.cup N :: w)) : Holds C N w := by
  obtain ⟨hv, hc⟩ := hw
  have hv' : Valid false N w N := by
    obtain ⟨-, -, h3⟩ := hv
    have e : N - (Slice.cap N : Slice L).top + (Slice.cap N : Slice L).bot
        - (Slice.cup N : Slice L).top + (Slice.cup N : Slice L).bot = N := by
      show N - 0 + 2 - 2 + 0 = N
      omega
    rw [e] at h3
    exact h3
  exact ⟨hv', hC.loop_cancel N _ hc⟩

/-- A cup above a cap at the same place is a Temperley-Lieb tangle. -/
theorem holds_cup_cap_self {N i : ℕ} (h : i + 2 ≤ N) :
    Holds C N [Slice.cup i, Slice.cap i] := by
  have h' := hC.jonesE N (i + 1) (by omega) (by omega)
  unfold TangleB.jonesE at h'
  rw [dif_pos ⟨by omega, by omega⟩] at h'
  exact ⟨valid_cup_cap false h, h'⟩

/-- The cap below a cup may be moved one string to the right: multiply by the next
Temperley-Lieb tangle and remove a zigzag. -/
theorem holds_cup_cap_up {N i j : ℕ} (h : Holds C N [Slice.cup i, Slice.cap j])
    (hj : j + 3 ≤ N) : Holds C N [Slice.cup i, Slice.cap (j + 1)] := by
  have h2 := h.mul hC (holds_cup_cap_self hC (N := N) (i := j + 1) (by omega))
  exact h2.of_isotopic (IsotopicB.of_snake (u := [Slice.cup i]) (v := [Slice.cap (j + 1)])
    (l := [Slice.cap j, Slice.cup (j + 1)]) ⟨j, Or.inl rfl⟩ h2.1)

/-- The cap below a cup may be moved one string to the left. -/
theorem holds_cup_cap_down {N i j : ℕ} (h : Holds C N [Slice.cup i, Slice.cap (j + 1)]) :
    Holds C N [Slice.cup i, Slice.cap j] := by
  have hj : j + 2 ≤ N := by
    obtain ⟨h1, h2, -⟩ := h.1
    have h1' : i + 2 ≤ N := h1
    have h2' : j + 1 ≤ N - 2 + 0 := h2
    omega
  have h2 := h.mul hC (holds_cup_cap_self hC (N := N) (i := j) hj)
  exact h2.of_isotopic (IsotopicB.of_snake (u := [Slice.cup i]) (v := [Slice.cap j])
    (l := [Slice.cap (j + 1), Slice.cup j]) ⟨j, Or.inr rfl⟩ h2.1)

/-- A cup above a cap, anywhere: a product of Temperley-Lieb tangles. -/
theorem holds_cup_cap {N i j : ℕ} (hi : i + 2 ≤ N) (hj : j + 2 ≤ N) :
    Holds C N [Slice.cup i, Slice.cap j] := by
  rcases Nat.le_total i j with hij | hij
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => exact holds_cup_cap_self hC hi
    | succ d ih => exact holds_cup_cap_up hC (ih (by omega) (by omega)) (by omega)
  · have key : ∀ d, d ≤ i → Holds C N [Slice.cup i, Slice.cap (i - d)] := by
      intro d
      induction d with
      | zero => exact fun _ => holds_cup_cap_self hC hi
      | succ d ih =>
        intro hd
        have h := ih (by omega)
        have e : i - d = i - (d + 1) + 1 := by omega
        rw [e] at h
        exact holds_cup_cap_down hC h
    have h := key (i - j) (by omega)
    have e : i - (i - j) = j := by omega
    rw [e] at h
    exact h

/-- Two strings added on the left. -/
theorem Holds.shift_two {c : ℕ} {w : List (Slice L)} (h : Holds C c w) :
    Holds C (c + 2) (w.map (Slice.shift 2)) := by
  have hU := holds_cup_cap hC (N := c + 2) (i := 0) (j := c) (by omega) (by omega)
  have hU' := holds_cup_cap hC (N := c + 2) (i := c) (j := 0) (by omega) (by omega)
  have hW : Holds C (c + 2) w := (h.addStrand hC).addStrand hC
  have h0 := (hU.mul hC hW).mul hC hU'
  have e0 : [Slice.cup 0, Slice.cap c] ++ w ++ [Slice.cup c, Slice.cap 0]
      = [Slice.cup 0, Slice.cap c] ++ (w ++ [(Slice.cup 0 : Slice L)].map (Slice.shift c))
        ++ [Slice.cap 0] := by
    simp [Slice.shift, Slice.cup]
  have h1 := h0.of_eq e0
  have h2 := h1.of_isotopic (IsotopicB.block_up_list w h.1 [Slice.cup 0] _ _ h1.1)
  have e2 : [Slice.cup 0, Slice.cap c] ++ ([(Slice.cup 0 : Slice L)].map (Slice.shift c) ++ w)
        ++ [Slice.cap 0]
      = [] ++ ([Slice.cup 0] ++ [(Slice.cap 0 : Slice L), Slice.cup 0].map (Slice.shift c))
        ++ (w ++ [Slice.cap 0]) := by
    simp [Slice.shift, Slice.cup, Slice.cap]
  have h3 := h2.of_eq e2
  have ht : Valid (L := L) false (c + 2) [Slice.cup 0] c := by
    refine ⟨?_, ?_⟩
    · show 0 + 2 ≤ c + 2
      omega
    · show c + 2 - 2 + 0 = c
      omega
  have h4 := h3.of_isotopic
    (IsotopicB.block_up_list [Slice.cup 0] ht [Slice.cap 0, Slice.cup 0] [] _ h3.1)
  have e4 : [] ++ ([(Slice.cap 0 : Slice L), Slice.cup 0].map (Slice.shift (c + 2))
        ++ [Slice.cup 0]) ++ (w ++ [Slice.cap 0])
      = Slice.cap (c + 2) :: Slice.cup (c + 2) :: ([Slice.cup 0] ++ w ++ [Slice.cap 0]) := by
    simp [Slice.shift, Slice.cup, Slice.cap]
  have h5 := (h4.of_eq e4).loop_cancel hC
  have h6 := h5.capLeft hC
  have e6 : Slice.cap 1 :: (([Slice.cup 0] ++ w ++ [Slice.cap 0]).map (Slice.shift 2)
        ++ [Slice.cup 1])
      = [] ++ [Slice.cap 1, Slice.cup (1 + 1)]
        ++ (w.map (Slice.shift 2) ++ [Slice.cap (1 + 1), Slice.cup 1]) := by
    simp [Slice.shift, Slice.cup, Slice.cap]
  have h7 := h6.of_eq e6
  have h8 := h7.of_isotopic (IsotopicB.of_snake ⟨1, Or.inl rfl⟩ h7.1)
  have e8 : [] ++ (w.map (Slice.shift 2) ++ [(Slice.cap (1 + 1) : Slice L), Slice.cup 1])
      = w.map (Slice.shift 2) ++ [Slice.cap (1 + 1), Slice.cup 1] ++ [] := by
    simp
  have h9 := h8.of_eq e8
  have h10 := h9.of_isotopic (IsotopicB.of_snake ⟨1, Or.inr rfl⟩ h9.1)
  exact h10.of_eq (by simp)

/-- A single box at the far left, with any number of strings on its right. -/
theorem holds_box_zero {k : ℕ} (x : L k) (m : ℕ) : Holds C (k + m) [Slice.box 0 x] := by
  induction m with
  | zero => exact ⟨_, hC.box k x⟩
  | succ m ih => exact ih.addStrand hC

/-- A single box at any place where it fits. -/
theorem holds_box {k : ℕ} (x : L k) :
    ∀ i N : ℕ, shade false i = false → i + k ≤ N → Holds C N [Slice.box i x]
  | 0, N, _, h => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.zero_add]
    exact holds_box_zero hC x m
  | 1, _, hs, _ => by cases hs
  | i + 2, N, hs, h => by
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by omega⟩
    rw [shade_add_two] at hs
    have h' := (holds_box x i N' hs (by omega)).shift_two hC
    exact h'.of_eq (by simp [Slice.shift, Slice.box, Nat.add_comm])

/-- The padding alone: a product of Temperley-Lieb tangles. -/
theorem holds_pad_nil (a m : ℕ) : Holds C (a + 2 * m) (cupsR a m ++ capsR a m) := by
  induction m with
  | zero => exact ⟨rfl, hC.one a⟩
  | succ m ih =>
    have hP : Holds C (a + 2 * m + 2) (cupsR a m ++ capsR a m) := (ih.addStrand hC).addStrand hC
    have hE := holds_cup_cap_self hC (N := a + 2 * m + 2) (i := a + 2 * m) (by omega)
    have h0 := hP.mul hC hE
    have e0 : cupsR a m ++ capsR a m ++ [Slice.cup (a + 2 * m), Slice.cap (a + 2 * m)]
        = [] ++ (cupsR a m ++ capsR a m
            ++ [(Slice.cup 0 : Slice L)].map (Slice.shift (a + 2 * m)))
          ++ [Slice.cap (a + 2 * m)] := by
      simp [Slice.shift, Slice.cup]
    have h1 := h0.of_eq e0
    have h2 := h1.of_isotopic (IsotopicB.block_up_list _ ih.1 [Slice.cup 0] [] _ h1.1)
    refine h2.of_eq ?_
    rw [cupsR_succ, capsR_succ]
    simp [Slice.shift, Slice.cup]

/-- One slice, padded. -/
theorem holds_pad_slice {a : ℕ} (g : Slice L) (hg : g.Fits false a) {m m' N : ℕ}
    (hm : a + 2 * m = N) (hm' : a - g.top + g.bot + 2 * m' = N) :
    Holds C N (cupsR a m ++ g :: capsR (a - g.top + g.bot) m') := by
  subst hm
  rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩
  · have hg' : i + 2 ≤ a := hg
    have hm'' : a - 2 + 0 + 2 * m' = a + 2 * m := hm'
    obtain rfl : m' = m + 1 := by omega
    show Holds C (a + 2 * m) (cupsR a m ++ Slice.cup i :: capsR (a - 2 + 0) (m + 1))
    have ht : Valid (L := L) false a [Slice.cup i, Slice.cap (a - 2)] a := by
      refine ⟨hg', ?_, ?_⟩
      · show a - 2 ≤ a - 2 + 0
        omega
      · show a - 2 + 0 - 0 + 2 = a
        omega
    have h0 := (holds_cup_cap hC (N := a + 2 * m) (i := i) (j := a - 2) (by omega)
      (by omega)).mul hC (holds_pad_nil hC a m)
    have e0 : ([Slice.cup i, Slice.cap (a - 2)] : List (Slice L)) ++ (cupsR a m ++ capsR a m)
        = [] ++ ([Slice.cup i, Slice.cap (a - 2)] ++ (cupsR 0 m).map (Slice.shift a))
          ++ capsR a m := by
      rw [← cupsR_eq_map_shift]
      simp
    have h1 := h0.of_eq e0
    have h2 := h1.of_isotopic (IsotopicB.block_up_list _ ht (cupsR 0 m) [] _ h1.1)
    refine h2.of_eq ?_
    rw [← cupsR_eq_map_shift, capsR_succ']
    have e : a - 2 + 0 + 2 = a := by omega
    rw [e]
    have e' : a - 2 + 0 = a - 2 := by omega
    rw [e']
    simp
  · have hg' : i ≤ a := hg
    have hm'' : a - 0 + 2 + 2 * m' = a + 2 * m := hm'
    obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    obtain rfl : m' = m := by omega
    show Holds C (a + 2 * (m' + 1)) (cupsR a (m' + 1) ++ Slice.cap i :: capsR (a - 0 + 2) m')
    have ht : Valid (L := L) false (a + 2) [Slice.cup a, Slice.cap i] (a + 2) := by
      refine ⟨?_, ?_, ?_⟩
      · show a + 2 ≤ a + 2
        exact Nat.le_refl _
      · show i ≤ a + 2 - 2 + 0
        omega
      · show a + 2 - 2 + 0 - 0 + 2 = a + 2
        omega
    have hN : a + 2 * (m' + 1) = a + 2 + 2 * m' := by omega
    rw [hN]
    have h0 := (holds_cup_cap hC (N := a + 2 + 2 * m') (i := a) (j := i) (by omega)
      (by omega)).mul hC (holds_pad_nil hC (a + 2) m')
    have e0 : ([Slice.cup a, Slice.cap i] : List (Slice L))
          ++ (cupsR (a + 2) m' ++ capsR (a + 2) m')
        = [] ++ ([Slice.cup a, Slice.cap i] ++ (cupsR 0 m').map (Slice.shift (a + 2)))
          ++ capsR (a + 2) m' := by
      rw [← cupsR_eq_map_shift]
      simp
    have h1 := h0.of_eq e0
    have h2 := h1.of_isotopic (IsotopicB.block_up_list _ ht (cupsR 0 m') [] _ h1.1)
    refine h2.of_eq ?_
    rw [← cupsR_eq_map_shift, cupsR_succ']
    have e : a - 0 + 2 = a + 2 := by omega
    rw [e]
    simp
  · have hg' : i + k ≤ a ∧ shade false i = false := hg
    have hm'' : a - k + k + 2 * m' = a + 2 * m := hm'
    obtain rfl : m' = m := by omega
    show Holds C (a + 2 * m') (cupsR a m' ++ Slice.box i x :: capsR (a - k + k) m')
    have e : a - k + k = a := by omega
    rw [e]
    have ht : Valid (L := L) false a [Slice.box i x] a := ⟨hg', e⟩
    have h0 := (holds_box hC x i (a + 2 * m') hg'.2 (by omega)).mul hC (holds_pad_nil hC a m')
    have e0 : [Slice.box i x] ++ (cupsR a m' ++ capsR a m')
        = [] ++ ([Slice.box i x] ++ (cupsR 0 m').map (Slice.shift a)) ++ capsR a m' := by
      rw [← cupsR_eq_map_shift]
      simp
    have h1 := h0.of_eq e0
    have h2 := h1.of_isotopic (IsotopicB.block_up_list _ ht (cupsR 0 m') [] _ h1.1)
    refine h2.of_eq ?_
    rw [← cupsR_eq_map_shift]
    simp

/-- Closed loops on the right, inside a list of slices, may be removed. -/
theorem Holds.remove_loops {N c : ℕ} (m : ℕ) {u v : List (Slice L)} (hu : Valid false N u c)
    (h : Holds C N (u ++ (capsR c m ++ cupsR c m) ++ v)) : Holds C N (u ++ v) := by
  induction m with
  | zero => exact h.of_eq (by simp [capsR, cupsR])
  | succ m ih =>
    refine ih ?_
    have ht : Valid false N (u ++ capsR c m) (c + 2 * m) := hu.append (valid_capsR false c m)
    have e0 : u ++ (capsR c (m + 1) ++ cupsR c (m + 1)) ++ v
        = [] ++ (u ++ capsR c m
            ++ [(Slice.cap 0 : Slice L), Slice.cup 0].map (Slice.shift (c + 2 * m)))
          ++ (cupsR c m ++ v) := by
      rw [capsR_succ, cupsR_succ]
      simp [Slice.shift, Slice.cup, Slice.cap]
    have h1 := h.of_eq e0
    have h2 := h1.of_isotopic
      (IsotopicB.block_up_list _ ht [Slice.cap 0, Slice.cup 0] [] _ h1.1)
    have e2 : [] ++ ([(Slice.cap 0 : Slice L), Slice.cup 0].map (Slice.shift N)
          ++ (u ++ capsR c m)) ++ (cupsR c m ++ v)
        = Slice.cap N :: Slice.cup N :: (u ++ (capsR c m ++ cupsR c m) ++ v) := by
      simp [Slice.shift, Slice.cup, Slice.cap]
    exact (h2.of_eq e2).loop_cancel hC

/-- Any valid list of slices, padded. -/
theorem holds_pad : ∀ (w : List (Slice L)) {a b : ℕ}, Valid false a w b → ∀ {m m' N : ℕ},
    a + 2 * m = N → b + 2 * m' = N → w.length ≤ m → Holds C N (cupsR a m ++ w ++ capsR b m')
  | [], a, b, h, m, m', N, hm, hm', _ => by
    have hab : a = b := h
    subst hab
    obtain rfl : m' = m := by omega
    subst hm
    exact (holds_pad_nil hC a m').of_eq (by simp)
  | g :: w, a, b, h, m, m', N, hm, hm', hlen => by
    obtain ⟨hg, hw⟩ := h
    have hle := hg.pos_add_top_le
    have hlen' : w.length + 1 ≤ m := hlen
    obtain ⟨m₁, hm₁, hlen₁⟩ : ∃ m₁, a - g.top + g.bot + 2 * m₁ = N ∧ w.length ≤ m₁ := by
      rcases g.top_bot_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
      · exact ⟨m + 1, by omega, by omega⟩
      · exact ⟨m - 1, by omega, by omega⟩
      · exact ⟨m, by omega, by omega⟩
    have h1 := holds_pad_slice hC g hg hm hm₁
    have h2 := holds_pad w hw hm₁ hm' hlen₁
    have h3 := h1.mul hC h2
    have hu : Valid false N (cupsR a m ++ [g]) (a - g.top + g.bot) := by
      have := valid_cupsR (L := L) false a m
      rw [hm] at this
      exact this.append ⟨hg, rfl⟩
    have e3 : cupsR a m ++ g :: capsR (a - g.top + g.bot) m₁
          ++ (cupsR (a - g.top + g.bot) m₁ ++ w ++ capsR b m')
        = cupsR a m ++ [g] ++ (capsR (a - g.top + g.bot) m₁ ++ cupsR (a - g.top + g.bot) m₁)
          ++ (w ++ capsR b m') := by
      simp
    exact ((h3.of_eq e3).remove_loops hC m₁ hu).of_eq (by simp)

/-- The padding may be closed. -/
theorem holds_of_pad : ∀ (m : ℕ) {k : ℕ} {w : List (Slice L)}, Valid false k w k →
    Holds C (k + 2 * m) (cupsR k m ++ w ++ capsR k m) → Holds C k w
  | 0, k, w, _, h => h.of_eq (by simp [cupsR, capsR])
  | m + 1, k, w, hw, h => by
    refine holds_of_pad m hw ?_
    have hX : Valid false (k + 2 * m) (cupsR k m ++ w ++ capsR k m) (k + 2 * m) :=
      ((valid_cupsR false k m).append hw).append (valid_capsR false k m)
    have h' : Holds C (k + 2 * m + 1 + 1) (cupsR k (m + 1) ++ w ++ capsR k (m + 1)) := h
    have h1 := (h'.closeRight hC).closeRight hC
    have e1 : Slice.cap (k + 2 * m) :: (Slice.cap (k + 2 * m + 1)
          :: (cupsR k (m + 1) ++ w ++ capsR k (m + 1) ++ [Slice.cup (k + 2 * m + 1)])
          ++ [Slice.cup (k + 2 * m)])
        = [Slice.cap (k + 2 * m)] ++ [Slice.cap (k + 2 * m + 1), Slice.cup (k + 2 * m)]
          ++ (cupsR k m ++ w ++ capsR k m
            ++ [Slice.cap (k + 2 * m), Slice.cup (k + 2 * m + 1), Slice.cup (k + 2 * m)]) := by
      rw [cupsR_succ, capsR_succ]
      simp
    have h2 := h1.of_eq e1
    have h3 := h2.of_isotopic (IsotopicB.of_snake ⟨k + 2 * m, Or.inr rfl⟩ h2.1)
    have e3 : [Slice.cap (k + 2 * m)] ++ (cupsR k m ++ w ++ capsR k m
          ++ [Slice.cap (k + 2 * m), Slice.cup (k + 2 * m + 1), Slice.cup (k + 2 * m)])
        = Slice.cap (k + 2 * m) :: (cupsR k m ++ w ++ capsR k m)
          ++ [Slice.cap (k + 2 * m), Slice.cup (k + 2 * m + 1)] ++ [Slice.cup (k + 2 * m)] := by
      simp
    have h4 := h3.of_eq e3
    have h5 := h4.of_isotopic (IsotopicB.of_snake ⟨k + 2 * m, Or.inl rfl⟩ h4.1)
    have e5 : Slice.cap (k + 2 * m) :: (cupsR k m ++ w ++ capsR k m) ++ [Slice.cup (k + 2 * m)]
        = [Slice.cap (k + 2 * m)] ++ (cupsR k m ++ w ++ capsR k m
            ++ [(Slice.cup 0 : Slice L)].map (Slice.shift (k + 2 * m))) ++ [] := by
      simp [Slice.shift, Slice.cup]
    have h6 := h5.of_eq e5
    have h7 := h6.of_isotopic (IsotopicB.block_up_list _ hX [Slice.cup 0] _ _ h6.1)
    have e7 : [Slice.cap (k + 2 * m)] ++ ([(Slice.cup 0 : Slice L)].map (Slice.shift (k + 2 * m))
          ++ (cupsR k m ++ w ++ capsR k m)) ++ []
        = Slice.cap (k + 2 * m) :: Slice.cup (k + 2 * m) :: (cupsR k m ++ w ++ capsR k m) := by
      simp [Slice.shift, Slice.cup]
    exact (h7.of_eq e7).loop_cancel hC

end Generation

/-- **Generation of planar tangles.** A property of tangles that holds for identity tangles,
single boxes and the Temperley-Lieb tangles, is stable under products, adding a string on the
right, closing the last string around the right and closing the first string around the left
behind a new first string, and may be cancelled against a closed loop on the right, holds for
every tangle with as many end points on the top edge as on the bottom edge. -/
theorem TangleB.IsClosedFamily.mem {C : ∀ k, TangleB L false k k → Prop}
    (hC : TangleB.IsClosedFamily C) (k : ℕ) (T : TangleB L false k k) : C k T := by
  obtain ⟨w, h, rfl⟩ := T.exists_ofWord
  have h1 := Generation.holds_pad hC w h (m := w.length) (m' := w.length) rfl rfl (Nat.le_refl _)
  exact (Generation.holds_of_pad hC w.length h h1).2

end PlanarAlgebraB
