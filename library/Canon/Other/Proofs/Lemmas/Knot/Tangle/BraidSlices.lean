import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Braiding

/-!
# Sliced diagrams of braid words with any directions

A braid word is drawn on a line of directed ends by one crossing for each letter, the first letter
on top and a positive letter with the strand from the lower left over. Words that spell the same
braid draw isotopic diagrams.

## Main definitions

* `Canon.SlicedTangle.braidEnds`: the line above a list of letters.
* `Canon.SlicedTangle.braidSlices`: the slices of a list of letters.

## Main results

* `Canon.SlicedTangle.wordIsotopic_braidSlices`: equal braids give isotopic words.
* `Canon.SlicedTangle.braidEnds_of_pure`: a pure braid keeps the line.
-/

namespace Canon

universe u v

namespace SlicedTangle

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The line with the ends at the places `i` and `i + 1` exchanged. -/
def swapAt {α : Type*} : List α → ℕ → List α
  | a :: r, i + 1 => a :: swapAt r i
  | a :: b :: r, 0 => b :: a :: r
  | r, _ => r

/-- The crossing of the strands at the places `i` and `i + 1`, the left one over when `o` holds;
nothing if there are no such places. -/
def crossingAt : List (TangleEnd κ) → ℕ → Bool → List (Slice κ Coupon)
  | a :: b :: r, 0, o => [⟨[], .crossing a b o, r⟩]
  | a :: r, i + 1, o => (crossingAt r i o).map (Slice.whisker · [a] [])
  | _, _, _ => []

@[simp]
theorem length_swapAt {α : Type*} : ∀ (s : List α) (i : ℕ), (swapAt s i).length = s.length
  | [], i => by cases i <;> rfl
  | [_], 0 => rfl
  | _ :: _ :: _, 0 => rfl
  | a :: r, i + 1 => by simp [swapAt, length_swapAt r i]

@[simp]
theorem swapAt_swapAt {α : Type*} : ∀ (s : List α) (i : ℕ), swapAt (swapAt s i) i = s
  | [], i => by cases i <;> rfl
  | [_], 0 => rfl
  | _ :: _ :: _, 0 => rfl
  | a :: r, i + 1 => by simp [swapAt, swapAt_swapAt r i]

theorem isPath_crossingAt : ∀ (s : List (TangleEnd κ)) (i : ℕ) (o : Bool),
    IsPath s (crossingAt (Coupon := Coupon) s i o) (swapAt s i)
  | [], i, o => by cases i <;> simp [crossingAt, swapAt, IsPath]
  | [_], 0, o => by simp [crossingAt, swapAt, IsPath]
  | a :: b :: r, 0, o => by
    simp [crossingAt, swapAt, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  | a :: r, i + 1, o => by
    simpa [crossingAt, swapAt] using (isPath_crossingAt r i o).whisker [a] []

theorem swapAt_append_left {α : Type*} : ∀ (l s : List α) (i : ℕ),
    swapAt (l ++ s) (l.length + i) = l ++ swapAt s i
  | [], s, i => by simp
  | a :: l, s, i => by
    rw [List.length_cons, add_right_comm, List.cons_append, swapAt, swapAt_append_left l s i,
      List.cons_append]

theorem crossingAt_append_left : ∀ (l s : List (TangleEnd κ)) (i : ℕ) (o : Bool),
    crossingAt (Coupon := Coupon) (l ++ s) (l.length + i) o =
      (crossingAt s i o).map (Slice.whisker · l [])
  | [], s, i, o => by simp
  | a :: l, s, i, o => by
    rw [List.length_cons, add_right_comm, List.cons_append, crossingAt,
      crossingAt_append_left l s i o, map_whisker_map_whisker]
    rfl

theorem swapAt_append_right {α : Type*} : ∀ (s r : List α) {i : ℕ}, i + 1 < s.length →
    swapAt (s ++ r) i = swapAt s i ++ r
  | [], r, i, h => by simp at h
  | [_], r, i, h => by simp at h
  | a :: b :: s, r, 0, h => rfl
  | a :: b :: s, r, i + 1, h => by
    simpa [swapAt] using swapAt_append_right (b :: s) r (i := i) (by simpa using h)

theorem crossingAt_append_right : ∀ (s r : List (TangleEnd κ)) {i : ℕ} (o : Bool),
    i + 1 < s.length →
      crossingAt (Coupon := Coupon) (s ++ r) i o = (crossingAt s i o).map (Slice.whisker · [] r)
  | [], r, i, o, h => by simp at h
  | [_], r, i, o, h => by simp at h
  | a :: b :: s, r, 0, o, h => by simp [crossingAt, Slice.whisker]
  | a :: b :: s, r, i + 1, o, h => by
    have := crossingAt_append_right (b :: s) r (i := i) o (by simpa using h)
    simp only [List.cons_append] at this ⊢
    simp [crossingAt, this, Slice.whisker_whisker, Function.comp_def]

/-- Crossing and crossing back does nothing. -/
theorem wordIsotopic_crossingAt_back : ∀ (s : List (TangleEnd κ)) (i : ℕ) (o : Bool),
    WordIsotopic (Coupon := Coupon) s s (crossingAt s i o ++ crossingAt (swapAt s i) i !o) []
  | [], i, o => by cases i <;> exact .refl rfl
  | [_], 0, o => .refl rfl
  | a :: b :: r, 0, o => by
    have h := (WordIsotopic.of_move (s := [a, b]) (t := [a, b])
      (Or.inl (Move.crossingPair (Coupon := Coupon) a b o))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).whisker [] r
    simpa [crossingAt, swapAt, Slice.whisker] using h
  | a :: r, i + 1, o => by
    have h := (wordIsotopic_crossingAt_back r i o).whisker [a] []
    simpa [crossingAt, swapAt, Function.comp_def, Slice.whisker_whisker] using h

/-- Distant crossings commute. -/
theorem wordIsotopic_crossingAt_comm : ∀ (s : List (TangleEnd κ)) {i j : ℕ} (o o' : Bool),
    i + 2 ≤ j →
      WordIsotopic (Coupon := Coupon) s (swapAt (swapAt s i) j)
        (crossingAt s i o ++ crossingAt (swapAt s i) j o')
        (crossingAt s j o' ++ crossingAt (swapAt s j) i o) ∧
      swapAt (swapAt s i) j = swapAt (swapAt s j) i
  | [], i, j, o, o', h => by
    cases i <;> cases j <;> exact ⟨.refl rfl, rfl⟩
  | [x], 0, j + 1, o, o', h => by
    cases j <;> exact ⟨.refl rfl, rfl⟩
  | a :: b :: r, 0, j + 2, o, o', h => by
    refine ⟨?_, by simp [swapAt]⟩
    have := wordIsotopic_comm (Coupon := Coupon)
      (isPath_crossingAt (Coupon := Coupon) [a, b] 0 o) (isPath_crossingAt r j o') []
    simpa [crossingAt, swapAt, Slice.whisker, Function.comp_def] using this
  | a :: r, i + 1, j + 1, o, o', h => by
    obtain ⟨h₁, h₂⟩ := wordIsotopic_crossingAt_comm r (i := i) (j := j) o o' (by omega)
    refine ⟨?_, by simp [swapAt, h₂]⟩
    simpa [crossingAt, swapAt, Function.comp_def, Slice.whisker_whisker] using h₁.whisker [a] []

/-- The braid relation on crossings with the left strand over. -/
theorem wordIsotopic_crossingAt_braid : ∀ (s : List (TangleEnd κ)) {i : ℕ},
    i + 3 ≤ s.length →
      WordIsotopic (Coupon := Coupon) s (swapAt (swapAt (swapAt s i) (i + 1)) i)
        (crossingAt s i true ++ crossingAt (swapAt s i) (i + 1) true ++
          crossingAt (swapAt (swapAt s i) (i + 1)) i true)
        (crossingAt s (i + 1) true ++ crossingAt (swapAt s (i + 1)) i true ++
          crossingAt (swapAt (swapAt s (i + 1)) i) (i + 1) true) ∧
      swapAt (swapAt (swapAt s i) (i + 1)) i = swapAt (swapAt (swapAt s (i + 1)) i) (i + 1)
  | a :: b :: c :: r, 0, h => by
    refine ⟨?_, rfl⟩
    have := (WordIsotopic.of_move (s := [a, b, c]) (t := [c, b, a])
      (Or.inl (Move.triangle (Coupon := Coupon) a b c))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])).whisker [] r
    simpa [crossingAt, swapAt, Slice.whisker] using this
  | a :: r, i + 1, h => by
    obtain ⟨h₁, h₂⟩ := wordIsotopic_crossingAt_braid r (i := i) (by simpa using h)
    refine ⟨?_, by simp [swapAt, h₂]⟩
    simpa [crossingAt, swapAt, Function.comp_def, Slice.whisker_whisker] using h₁.whisker [a] []

variable {n : ℕ}

/-- The line above a braid word on the line `s`. -/
def braidEnds (s : List (TangleEnd κ)) : BraidWord n → List (TangleEnd κ)
  | [] => s
  | l :: w => swapAt (braidEnds s w) l.1

/-- The slices of a braid word on the line `s`, the first letter on top. -/
def braidSlices (s : List (TangleEnd κ)) : BraidWord n → List (Slice κ Coupon)
  | [] => []
  | l :: w => braidSlices s w ++ crossingAt (braidEnds s w) l.1 l.2

@[simp]
theorem length_braidEnds (s : List (TangleEnd κ)) :
    ∀ w : BraidWord n, (braidEnds s w).length = s.length
  | [] => rfl
  | l :: w => by simp [braidEnds, length_braidEnds s w]

theorem isPath_braidSlices (s : List (TangleEnd κ)) :
    ∀ w : BraidWord n, IsPath s (braidSlices (Coupon := Coupon) s w) (braidEnds s w)
  | [] => rfl
  | _ :: w => (isPath_braidSlices s w).append (isPath_crossingAt _ _ _)

@[simp]
theorem braidEnds_append (s : List (TangleEnd κ)) (v w : BraidWord n) :
    braidEnds s (v ++ w) = braidEnds (braidEnds s w) v := by
  induction v with
  | nil => rfl
  | cons l v ih => simp [braidEnds, ih]

@[simp]
theorem braidSlices_append (s : List (TangleEnd κ)) (v w : BraidWord n) :
    braidSlices (Coupon := Coupon) s (v ++ w) =
      braidSlices s w ++ braidSlices (braidEnds s w) v := by
  induction v with
  | nil => simp [braidSlices]
  | cons l v ih => simp [braidSlices, ih, List.append_assoc]

/-! ### The action of the braid group on drawn braids -/

variable (Coupon) in
/-- A diagram from `s` to a line of `n` ends. -/
abbrev DrawnOver (n : ℕ) (s : List (TangleEnd κ)) : Type _ :=
  {p : List (TangleEnd κ) × List (Slice κ Coupon) // p.1.length = n ∧ IsPath s p.2 p.1}

variable (Coupon) in
/-- Two diagrams over `s` are isotopic, with the same line on top. -/
def drawnSetoid (n : ℕ) (s : List (TangleEnd κ)) : Setoid (DrawnOver Coupon n s) where
  r p q := p.1.1 = q.1.1 ∧ WordIsotopic s p.1.1 p.1.2 q.1.2
  iseqv := ⟨fun p => ⟨rfl, .refl p.2.2⟩, fun ⟨e, h⟩ => ⟨e.symm, (h.cast rfl e).symm⟩,
    fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e.trans e', h.trans (h'.cast rfl e.symm)⟩⟩

variable (Coupon) in
/-- Diagrams from `s` to a line of `n` ends, up to isotopy. -/
abbrev DrawnClass (n : ℕ) (s : List (TangleEnd κ)) : Type _ :=
  Quotient (drawnSetoid Coupon n s)

variable {s : List (TangleEnd κ)}

/-- A letter put on top of a diagram. -/
def pushLetter (l : Fin (n - 1) × Bool) : DrawnClass Coupon n s → DrawnClass Coupon n s :=
  Quotient.map (fun p => ⟨(swapAt p.1.1 l.1, p.1.2 ++ crossingAt p.1.1 l.1 l.2),
    by simp [p.2.1], p.2.2.append (isPath_crossingAt _ _ _)⟩) fun p q h => by
      refine ⟨by simp [h.1], ?_⟩
      have := h.2.appendRight (isPath_crossingAt (Coupon := Coupon) p.1.1 l.1 l.2)
      simpa [h.1] using this

theorem pushLetter_pushLetter (i : Fin (n - 1)) (o : Bool) (x : DrawnClass Coupon n s) :
    pushLetter (i, !o) (pushLetter (i, o) x) = x := by
  refine Quotient.inductionOn x fun p => ?_
  refine Quotient.sound ⟨by simp, ?_⟩
  have := (wordIsotopic_crossingAt_back (Coupon := Coupon) p.1.1 i o).appendLeft p.2.2
  simpa using this

/-- A generator acting on drawn diagrams. -/
def pushGenerator (i : Fin (n - 1)) : Equiv.Perm (DrawnClass Coupon n s) where
  toFun := pushLetter (i, true)
  invFun := pushLetter (i, false)
  left_inv := pushLetter_pushLetter i true
  right_inv := pushLetter_pushLetter i false

variable (Coupon s) in
/-- Braids act on the diagrams under them. -/
def drawHom : BraidGroup n →* Equiv.Perm (DrawnClass Coupon n s) :=
  BraidGroup.lift pushGenerator
    (fun i j h => Equiv.ext fun x => by
      refine Quotient.inductionOn x fun p => ?_
      obtain ⟨h₁, h₂⟩ := wordIsotopic_crossingAt_comm (Coupon := Coupon) p.1.1 true true h
      refine Quotient.sound ⟨h₂.symm, ?_⟩
      have := (h₁.cast rfl h₂).symm.appendLeft p.2.2
      simpa [List.append_assoc] using this)
    (fun i j h => Equiv.ext fun x => by
      refine Quotient.inductionOn x fun p => ?_
      obtain ⟨h₁, h₂⟩ := wordIsotopic_crossingAt_braid (Coupon := Coupon) p.1.1 (i := (i : ℕ))
        (by have := p.2.1; omega)
      refine Quotient.sound ?_
      simp only [← h]
      refine ⟨h₂, ?_⟩
      have := h₁.appendLeft p.2.2
      simpa [List.append_assoc] using this)

theorem drawHom_ofWord (w : BraidWord n) (hs : s.length = n) :
    drawHom Coupon s (BraidGroup.ofWord w) (Quotient.mk _ ⟨(s, []), hs, rfl⟩) =
      Quotient.mk _ ⟨(braidEnds s w, braidSlices s w), by simp [hs], isPath_braidSlices s w⟩ := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i, o⟩ := l
    rw [BraidGroup.ofWord_cons, map_mul, Equiv.Perm.mul_apply, ih]
    cases o
    · simp only [cond_false, map_inv, drawHom, BraidGroup.lift_σ]
      rfl
    · simp only [cond_true, drawHom, BraidGroup.lift_σ]
      rfl

theorem braidEnds_congr {v w : BraidWord n} (hs : s.length = n)
    (h : BraidGroup.ofWord v = BraidGroup.ofWord w) : braidEnds s v = braidEnds s w := by
  have := congrArg (fun β => drawHom (fun _ _ => PEmpty.{1}) s β (Quotient.mk _ ⟨(s, []), hs, rfl⟩)) h
  beta_reduce at this
  rw [drawHom_ofWord v hs, drawHom_ofWord w hs] at this
  exact (Quotient.exact this).1

/-- Words for the same braid draw isotopic diagrams. -/
theorem wordIsotopic_braidSlices {v w : BraidWord n} (hs : s.length = n)
    (h : BraidGroup.ofWord v = BraidGroup.ofWord w) :
    WordIsotopic (Coupon := Coupon) s (braidEnds s v) (braidSlices s v) (braidSlices s w) := by
  have := congrArg (fun β => drawHom Coupon s β (Quotient.mk _ ⟨(s, []), hs, rfl⟩)) h
  beta_reduce at this
  rw [drawHom_ofWord v hs, drawHom_ofWord w hs] at this
  exact (Quotient.exact this).2

/-! ### The line above a braid -/

theorem getElem?_swapAt {α : Type*} : ∀ (r : List α) (i k : ℕ), i + 1 < r.length →
    (swapAt r i)[k]? = r[Equiv.swap i (i + 1) k]?
  | [], i, k, h => by simp at h
  | [_], i, k, h => by simp at h
  | a :: b :: r, 0, k, h => by
    rcases k with _ | _ | k <;> simp [swapAt, Equiv.swap_apply_def]
  | a :: b :: r, i + 1, 0, h => by simp [swapAt, Equiv.swap_apply_def]
  | a :: b :: r, i + 1, k + 1, h => by
    have := getElem?_swapAt (b :: r) i k (by simpa using h)
    simp only [swapAt, List.getElem?_cons_succ, this]
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp_all

open BraidGroup in
theorem getElem?_braidEnds (s : List (TangleEnd κ)) (hs : s.length = n) (w : BraidWord n)
    (p : Fin n) : (braidEnds s w)[((toPerm (ofWord w)) p : ℕ)]? = s[(p : ℕ)]? := by
  induction w with
  | nil => simp [braidEnds]
  | cons l w ih =>
    have hl : (l.1 : ℕ) + 1 < n := by omega
    have hc : toPerm (cond l.2 (σ l.1) (σ l.1)⁻¹) = Equiv.swap (left l.1) (right l.1) := by
      cases l.2 <;> simp
    rw [ofWord_cons, map_mul, Equiv.Perm.mul_apply, hc, braidEnds,
      getElem?_swapAt _ _ _ (by simp [hs, hl]), ← ih]
    congr 1
    simp only [Equiv.swap_apply_def, left, right, Fin.ext_iff]
    split_ifs <;> simp_all

/-- A pure braid keeps the line. -/
theorem braidEnds_of_pure {s : List (TangleEnd κ)} (hs : s.length = n) {w : BraidWord n}
    (hw : BraidGroup.ofWord w ∈ BraidGroup.pureBraidGroup n) : braidEnds s w = s := by
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < n
  · have := getElem?_braidEnds s hs w ⟨k, hk⟩
    rwa [MonoidHom.mem_ker.1 hw] at this
  · rw [List.getElem?_eq_none (by simp [hs]; omega), List.getElem?_eq_none (by omega)]

/-! ### Words on some of the places -/

/-- A word moved to the places from `k` on. -/
def shiftWord (k : ℕ) {m : ℕ} (h : k + m ≤ n) (w : BraidWord m) : BraidWord n :=
  w.map fun l => (⟨k + l.1, by omega⟩, l.2)

theorem ofWord_shiftWord (k : ℕ) {m : ℕ} (h : k + m ≤ n) (w : BraidWord m) :
    BraidGroup.ofWord (shiftWord k h w) = BraidGroup.shift k h (BraidGroup.ofWord w) := by
  induction w with
  | nil => simp [shiftWord]
  | cons l w ih =>
    rw [BraidGroup.ofWord_cons, map_mul, ← ih]
    obtain ⟨i, o⟩ := l
    cases o <;> simp [shiftWord]

theorem braidEnds_shiftWord {m : ℕ} {l t r : List (TangleEnd κ)} (ht : t.length = m)
    (h : l.length + m ≤ n) (w : BraidWord m) :
    braidEnds (l ++ (t ++ r)) (shiftWord l.length h w) = l ++ (braidEnds t w ++ r) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha : (a.1 : ℕ) + 1 < (braidEnds t w).length := by simp [ht]; omega
    change swapAt (braidEnds _ (shiftWord l.length h w)) (l.length + a.1) = _
    rw [ih, swapAt_append_left, swapAt_append_right _ _ ha]
    rfl

theorem braidSlices_shiftWord {m : ℕ} {l t r : List (TangleEnd κ)} (ht : t.length = m)
    (h : l.length + m ≤ n) (w : BraidWord m) :
    braidSlices (Coupon := Coupon) (l ++ (t ++ r)) (shiftWord l.length h w) =
      (braidSlices t w).map (Slice.whisker · l r) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha : (a.1 : ℕ) + 1 < (braidEnds t w).length := by simp [ht]; omega
    change braidSlices _ (shiftWord l.length h w) ++
      crossingAt (braidEnds _ (shiftWord l.length h w)) (l.length + a.1) a.2 = _
    rw [ih, braidEnds_shiftWord ht h w, crossingAt_append_left,
      crossingAt_append_right _ _ _ ha, map_whisker_map_whisker, braidSlices, List.map_append]
    simp

end SlicedTangle

end Canon
