/-
The two Temperley–Lieb diagrams inside a Fuss–Catalan diagram of two colours.
-/
import Canon.Lemmas.TemperleyLieb.FussCatalan.BoundaryWord
import Canon.Lemmas.TemperleyLieb.ColouredStack
import Canon.Lemmas.TemperleyLieb.StackMatrix

/-!
# The colour parts of a two-coloured Fuss–Catalan diagram

Each pair of places `2 t`, `2 t + 1` of an edge holds one point of each colour, so the strings of
one colour form a Temperley–Lieb diagram with half as many points.  A two-colouring of half as
many points spreads to the places of one colour, and is compatible with the part of that colour
exactly when its spread is with the diagram.

## Main results

* `TemperleyLiebB.FussCatalan.part`: the part of one colour.
* `TemperleyLiebB.FussCatalan.markedMatrix_spread`: its colouring matrix.
-/

namespace TemperleyLiebB

open Sum

namespace FussCatalan

variable {l n : ℕ} {i : Fin 2}

/-- The place of colour `i` in the `t`-th pair of places of an edge. -/
def colourPlace (i : Fin 2) (t : Fin n) : Fin (n * 2) :=
  ⟨2 * (t : ℕ) + ((t : ℕ) + (i : ℕ)) % 2, by have := t.isLt; omega⟩

/-- The pair that contains a place of an edge. -/
def placePair (x : Fin (n * 2)) : Fin n :=
  ⟨(x : ℕ) / 2, by have := x.isLt; omega⟩

/-- The colour of a place by residues. -/
theorem colour_two_eq_zero_iff (t : ℕ) : colour 2 t = 0 ↔ t % 4 = 0 ∨ t % 4 = 3 := by
  rw [colour_two]
  unfold NoncrossingMatching.abbaColour
  split_ifs with h <;> simp only [decide_eq_true_eq] at h
  · simp only [Fin.reduceEq, false_iff]
    omega
  · simp only [true_iff]
    omega

/-- The place of colour `i` in a pair has the colour `i`. -/
theorem colour_colourPlace (i : Fin 2) (t : Fin n) :
    colour 2 (colourPlace i t : ℕ) = i := by
  have key : colour 2 (colourPlace i t : ℕ) = 0 ↔ (i : ℕ) = 0 := by
    rw [colour_two_eq_zero_iff]
    simp only [colourPlace]
    have hi := i.isLt
    rcases Nat.even_or_odd (t : ℕ) with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
      obtain hi' | hi' : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
    all_goals rw [hr, hi']; omega
  apply Fin.ext
  have h2 := (colour 2 (colourPlace i t : ℕ)).isLt
  have hi := i.isLt
  rw [Fin.ext_iff, Fin.val_zero] at key
  omega

/-- A pair holds its place of either colour. -/
theorem placePair_colourPlace (i : Fin 2) (t : Fin n) : placePair (colourPlace i t) = t :=
  Fin.ext (by simp only [colourPlace, placePair]; omega)

/-- A place is the place of its colour in its pair. -/
theorem colourPlace_placePair {x : Fin (n * 2)} (h : colour 2 (x : ℕ) = i) :
    colourPlace i (placePair x) = x := by
  subst h
  apply Fin.ext
  simp only [colourPlace, placePair]
  by_cases h : colour 2 (x : ℕ) = 0
  · rw [h]
    rw [colour_two_eq_zero_iff] at h
    simp only [Fin.val_zero]
    omega
  · have h1 : (colour 2 (x : ℕ) : ℕ) ≠ 0 := fun e => h (Fin.ext e)
    have h2 := (colour 2 (x : ℕ)).isLt
    rw [colour_two_eq_zero_iff] at h
    omega

/-- The boundary point of colour `i` over a boundary point of a strip with half as many
points. -/
def colourPoint (i : Fin 2) : Fin l ⊕ Fin n → Fin (l * 2) ⊕ Fin (n * 2) :=
  Sum.map (colourPlace i) (colourPlace i)

/-- The boundary point of a strip with half as many points under a boundary point. -/
def pairPoint : Fin (l * 2) ⊕ Fin (n * 2) → Fin l ⊕ Fin n :=
  Sum.map placePair placePair

/-- The colour of the point of colour `i`. -/
theorem boundaryColour_colourPoint (i : Fin 2) (x : Fin l ⊕ Fin n) :
    boundaryColour (colour 2) (colourPoint i x) = i := by
  rcases x with x | x <;> exact colour_colourPlace i x

/-- The pair of the point of colour `i`. -/
theorem pairPoint_colourPoint (i : Fin 2) (x : Fin l ⊕ Fin n) :
    pairPoint (colourPoint i x) = x := by
  rcases x with x | x <;> simp [pairPoint, colourPoint, placePair_colourPlace]

/-- A point of colour `i` is the point of colour `i` over its pair. -/
theorem colourPoint_pairPoint {x : Fin (l * 2) ⊕ Fin (n * 2)}
    (h : boundaryColour (colour 2) x = i) : colourPoint i (pairPoint x) = x := by
  rcases x with x | x <;>
    exact congrArg _ (colourPlace_placePair h)

/-- The points of one colour are numbered in the order of their pairs. -/
theorem boundaryPos_colourPoint_lt {x y : Fin l ⊕ Fin n} (h : boundaryPos x < boundaryPos y) :
    boundaryPos (colourPoint i x) < boundaryPos (colourPoint i y) := by
  rcases x with x | x <;> rcases y with y | y <;>
    simp only [colourPoint, Sum.map_inl, Sum.map_inr, boundaryPos, colourPlace] at h ⊢ <;>
    omega

/-- The strings of colour `i` of a coloured diagram, as a diagram with half as many points. -/
def part (i : Fin 2) (D : ColouredDiagram (colour 2) (l * 2) (n * 2)) : Diagram l n :=
  ⟨fun x => pairPoint (D.1.1 (colourPoint i x)), by
    have hc : ∀ x, colourPoint i (pairPoint (D.1.1 (colourPoint i x))) =
        D.1.1 (colourPoint i x) := fun x =>
      colourPoint_pairPoint ((D.2 _).trans (boundaryColour_colourPoint i x))
    refine ⟨fun x => ?_, fun x h => ?_, fun x y h1 h2 h3 => ?_⟩
    · show pairPoint (D.1.1 (colourPoint i (pairPoint (D.1.1 (colourPoint i x))))) = x
      rw [hc, D.1.2.1, pairPoint_colourPoint]
    · change pairPoint (D.1.1 (colourPoint i x)) = x at h
      have := hc x
      rw [h] at this
      exact D.1.2.2.1 _ this.symm
    · refine D.1.2.2.2 (colourPoint i x) (colourPoint i y) (boundaryPos_colourPoint_lt h1) ?_ ?_
      · rw [← hc]
        exact boundaryPos_colourPoint_lt h2
      · rw [← hc x, ← hc y]
        exact boundaryPos_colourPoint_lt h3⟩

/-- The part of a diagram at a point of its colour. -/
theorem colourPoint_part (D : ColouredDiagram (colour 2) (l * 2) (n * 2)) (x : Fin l ⊕ Fin n) :
    colourPoint i ((part i D).1 x) = D.1.1 (colourPoint i x) :=
  colourPoint_pairPoint ((D.2 _).trans (boundaryColour_colourPoint i x))

/-- A two-colouring of half as many points, on the places of colour `i`. -/
def spread (i : Fin 2) (X : Fin n → Bool) : Fin (n * 2) → Bool :=
  fun y => if colour 2 (y : ℕ) = i then X (placePair y) else false

open Classical in
/-- The marked matrix of a diagram at spread colourings is the colouring matrix of its part. -/
theorem markedMatrix_spread (D : ColouredDiagram (colour 2) (l * 2) (n * 2)) (X : Fin l → Bool)
    (Z : Fin n → Bool) :
    markedMatrix (fun x : Fin (l * 2) => decide (colour 2 (x : ℕ) = i))
        (fun z : Fin (n * 2) => decide (colour 2 (z : ℕ) = i)) D.1.1 (spread i X) (spread i Z) =
      colMatrix Bool (part i D).1 X Z := by
  have hval : ∀ w : Fin (l * 2) ⊕ Fin (n * 2), boundaryColour (colour 2) w = i →
      Sum.elim (spread i X) (spread i Z) w = Sum.elim X Z (pairPoint w) := by
    rintro (w | w) hw <;> exact if_pos hw
  have hoff : ∀ w : Fin (l * 2) ⊕ Fin (n * 2), boundaryColour (colour 2) w ≠ i →
      Sum.elim (spread i X) (spread i Z) w = false := by
    rintro (w | w) hw <;> exact if_neg hw
  have hiff : Compat D.1.1 (Sum.elim (spread i X) (spread i Z)) ↔
      Compat (part i D).1 (Sum.elim X Z) := by
    unfold Compat
    constructor
    · intro H x
      have := H (colourPoint i x)
      rw [← colourPoint_part, hval _ (boundaryColour_colourPoint i _),
        hval _ (boundaryColour_colourPoint i _), pairPoint_colourPoint, pairPoint_colourPoint]
        at this
      exact this
    · intro H w
      by_cases hw : boundaryColour (colour 2) w = i
      · obtain ⟨x, rfl⟩ : ∃ x, colourPoint i x = w := ⟨_, colourPoint_pairPoint hw⟩
        rw [← colourPoint_part, hval _ (boundaryColour_colourPoint i _),
          hval _ (boundaryColour_colourPoint i _), pairPoint_colourPoint, pairPoint_colourPoint]
        exact H x
      · rw [hoff _ hw, hoff _ fun h => hw ((D.2 w).symm.trans h)]
  unfold markedMatrix colMatrix wt
  refine if_congr ?_ rfl rfl
  rw [hiff]
  refine and_iff_left ⟨fun x hx => if_neg ?_, fun z hz => if_neg ?_⟩
  · simpa using hx
  · simpa using hz

end FussCatalan

end TemperleyLiebB
