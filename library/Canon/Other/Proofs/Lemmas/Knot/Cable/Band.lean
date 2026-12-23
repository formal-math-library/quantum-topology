import Canon.Other.Proofs.Lemmas.Knot.Cable.Potentials

/-!
# A pair of neighbouring parallels in a cable

The two leftmost parallels of a component bound a band. Deleting it sends the points of the grids
to those of the smaller cable, and each point of the smaller cable lifts to one off the middle of
the band. Off the middle a shading agrees with the lifted one, and the middle consists of squares
and of one segment from each visit to the next.
-/

noncomputable section

open Finset

namespace Canon.LinkDiagram

variable {D : LinkDiagram}

variable (j : D.Component → ℕ) (i : D.Component)

/-- The numbers of parallels without the band of the component `i`. -/
abbrev bandLess : D.Component → ℕ := Function.update j i (j i - 2)

/-- The second coordinate at the given gap, counted from the left, among the upper parallels. -/
def upperLevel (c : Fin D.numCrossings) (g : ℕ) : ℕ :=
  if D.isPositive c then D.strandCopies j (c, true) - g else g

/-- The point of the smaller cable to which a point goes when the band is deleted. -/
def collapsePoint (P : Fin D.numCrossings × ℕ × ℕ) : Fin D.numCrossings × ℕ × ℕ :=
  (P.1, if D.componentAt (P.1, false) = i then P.2.1 - 2 else P.2.1,
    if D.componentAt (P.1, true) = i then
      (if D.isPositive P.1 then min P.2.2 (D.strandCopies j (P.1, true) - 2) else P.2.2 - 2)
    else P.2.2)

/-- The point off the middle of the band over a point of the smaller cable. -/
def liftPoint (P : Fin D.numCrossings × ℕ × ℕ) : Fin D.numCrossings × ℕ × ℕ :=
  (P.1, if D.componentAt (P.1, false) = i then P.2.1 + 2 else P.2.1,
    if D.componentAt (P.1, true) = i ∧ D.isPositive P.1 = false then P.2.2 + 2 else P.2.2)

/-- A point in the middle of the band. -/
def IsMiddle (P : Fin D.numCrossings × ℕ × ℕ) : Prop :=
  (D.componentAt (P.1, false) = i ∧ P.2.1 = 1) ∨
    (D.componentAt (P.1, true) = i ∧ P.2.2 = upperLevel j P.1 1)

variable {j i}

theorem bandLess_pos (hj : ∀ x, 0 < j x) (hi : 3 ≤ j i) (x : D.Component) :
    0 < bandLess j i x := by
  by_cases h : x = i
  · subst h; simp only [bandLess, Function.update_self]; omega
  · simp only [bandLess, Function.update_of_ne h]; exact hj x

theorem strandCopies_bandLess (v : Fin D.numCrossings × Bool) :
    D.strandCopies (bandLess j i) v =
      if D.componentAt v = i then D.strandCopies j v - 2 else D.strandCopies j v := by
  unfold strandCopies
  by_cases h : D.componentAt v = i
  · rw [if_pos h, h]; simp [bandLess]
  · rw [if_neg h]; simp [bandLess, Function.update_of_ne h]

theorem crossedCopies_bandLess (v : Fin D.numCrossings × Bool) :
    D.crossedCopies (bandLess j i) v =
      if D.componentAt (v.1, !v.2) = i then D.crossedCopies j v - 2 else D.crossedCopies j v :=
  strandCopies_bandLess (v.1, !v.2)

theorem strandCopies_eq_apply {v : Fin D.numCrossings × Bool} (h : D.componentAt v = i) :
    D.strandCopies j v = j i := congrArg j h

theorem liftPoint_le (hi : 3 ≤ j i) (c : Fin D.numCrossings) {X Y : ℕ}
    (hX : X ≤ D.strandCopies (bandLess j i) (c, false))
    (hY : Y ≤ D.strandCopies (bandLess j i) (c, true)) :
    (liftPoint i (c, X, Y)).2.1 ≤ D.strandCopies j (c, false) ∧
      (liftPoint i (c, X, Y)).2.2 ≤ D.strandCopies j (c, true) := by
  have h1 := fun h : D.componentAt (c, false) = i => strandCopies_eq_apply (j := j) h
  have h2 := fun h : D.componentAt (c, true) = i => strandCopies_eq_apply (j := j) h
  rw [strandCopies_bandLess] at hX hY
  constructor <;> simp only [liftPoint] <;> split_ifs at hX hY ⊢ <;> simp_all <;> omega

theorem collapsePoint_le (c : Fin D.numCrossings) {X Y : ℕ}
    (hX : X ≤ D.strandCopies j (c, false)) (hY : Y ≤ D.strandCopies j (c, true)) :
    (collapsePoint j i (c, X, Y)).2.1 ≤ D.strandCopies (bandLess j i) (c, false) ∧
      (collapsePoint j i (c, X, Y)).2.2 ≤ D.strandCopies (bandLess j i) (c, true) := by
  rw [strandCopies_bandLess, strandCopies_bandLess]
  constructor <;> simp only [collapsePoint] <;> split_ifs <;> omega

theorem collapsePoint_liftPoint (c : Fin D.numCrossings) {X Y : ℕ}
    (hY : Y ≤ D.strandCopies (bandLess j i) (c, true)) :
    collapsePoint j i (liftPoint i (c, X, Y)) = (c, X, Y) := by
  rw [strandCopies_bandLess] at hY
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [collapsePoint, liftPoint]
  · split_ifs <;> omega
  · by_cases h : D.componentAt (c, true) = i
    · cases hp : D.isPositive c <;> simp [h] at hY ⊢
      omega
    · simp [h]

theorem not_isMiddle_liftPoint (hi : 3 ≤ j i) (c : Fin D.numCrossings) {X Y : ℕ}
    (hY : Y ≤ D.strandCopies (bandLess j i) (c, true)) :
    ¬ IsMiddle j i (liftPoint i (c, X, Y)) := by
  rw [strandCopies_bandLess] at hY
  rintro (⟨h, h'⟩ | ⟨h, h'⟩)
  · simp only [liftPoint] at h h'
    rw [if_pos h] at h'
    omega
  · simp only [liftPoint] at h h'
    have := strandCopies_eq_apply (j := j) h
    cases hp : D.isPositive c <;> simp [upperLevel, h, hp] at hY h'
    all_goals omega

/-- A cell of the smaller cable lifts to a cell. -/
theorem cellDiff_comp_liftPoint {F : Type*} [Add F] [Sub F]
    (G : Fin D.numCrossings × ℕ × ℕ → F) (P : Fin D.numCrossings × ℕ × ℕ) :
    cellDiff (fun Q => G (liftPoint i Q)) P = cellDiff G (liftPoint i P) := by
  simp only [cellDiff, liftPoint]
  split_ifs <;> simp [add_right_comm]

/-- Off the middle, deleting the band and lifting keeps the parity of the coordinate sum. -/
theorem odd_liftPoint_collapsePoint (hi : 3 ≤ j i) (c : Fin D.numCrossings) {X Y : ℕ}
    (hY : Y ≤ D.strandCopies j (c, true)) (hP : ¬ IsMiddle j i (c, X, Y)) :
    Odd ((liftPoint i (collapsePoint j i (c, X, Y))).2.1 +
      (liftPoint i (collapsePoint j i (c, X, Y))).2.2) ↔ Odd (X + Y) := by
  simp only [IsMiddle, upperLevel, not_or, not_and] at hP
  obtain ⟨h1, h2⟩ := hP
  simp only [liftPoint, collapsePoint, Nat.odd_iff]
  have h3 := fun h : D.componentAt (c, true) = i => strandCopies_eq_apply (j := j) h
  cases hp : D.isPositive c <;> by_cases hl : D.componentAt (c, false) = i <;>
    by_cases hu : D.componentAt (c, true) = i <;> simp_all <;> omega

/-- Deleting the band at the ends of a visit. -/
theorem collapsePoint_framePoint (hi : 3 ≤ j i) (v : Fin D.numCrossings × Bool) {g : ℕ}
    (hg : g ≤ D.strandCopies j v) :
    collapsePoint j i (D.framePoint j v g 0) =
      D.framePoint (bandLess j i) v (if D.componentAt v = i then g - 2 else g) 0 ∧
    collapsePoint j i (D.framePoint j v g (D.crossedCopies j v)) =
      D.framePoint (bandLess j i) v (if D.componentAt v = i then g - 2 else g)
        (D.crossedCopies (bandLess j i) v) := by
  obtain ⟨c, b⟩ := v
  rw [crossedCopies_bandLess]
  have hs := strandCopies_bandLess (j := j) (i := i)
  have h1 := fun h : D.componentAt (c, false) = i => strandCopies_eq_apply (j := j) h
  have h2 := fun h : D.componentAt (c, true) = i => strandCopies_eq_apply (j := j) h
  cases b <;> cases hp : D.isPositive c <;> by_cases hl : D.componentAt (c, false) = i <;>
    by_cases hu : D.componentAt (c, true) = i <;>
    simp [framePoint, collapsePoint, hs, hp, hl, hu, crossedCopies]
      at hg ⊢ <;>
    simp_all <;> omega

theorem isMiddle_framePoint (hi : 3 ≤ j i) (v : Fin D.numCrossings × Bool) {g q : ℕ}
    (hg : g ≤ D.strandCopies j v) (hq : q = 0 ∨ q = D.crossedCopies j v) :
    IsMiddle j i (D.framePoint j v g q) ↔ D.componentAt v = i ∧ g = 1 := by
  obtain ⟨c, b⟩ := v
  have h1 := fun h : D.componentAt (c, false) = i => strandCopies_eq_apply (j := j) h
  have h2 := fun h : D.componentAt (c, true) = i => strandCopies_eq_apply (j := j) h
  cases b <;> cases hp : D.isPositive c <;> by_cases hl : D.componentAt (c, false) = i <;>
    by_cases hu : D.componentAt (c, true) = i <;> rcases hq with rfl | rfl <;>
    simp [framePoint, IsMiddle, upperLevel, hp, hl, hu, crossedCopies] at hg ⊢ <;>
    simp_all <;> omega

/-- A glued function that ignores the band gives one of the smaller cable. -/
theorem isGlued_comp_liftPoint {α : Type*} {G : Fin D.numCrossings × ℕ × ℕ → α}
    (hG : D.IsGlued j G) (hi : 3 ≤ j i)
    (hc : ∀ c X Y, X ≤ D.strandCopies j (c, false) → Y ≤ D.strandCopies j (c, true) →
      ¬ IsMiddle j i (c, X, Y) → G (liftPoint i (collapsePoint j i (c, X, Y))) = G (c, X, Y)) :
    D.IsGlued (bandLess j i) fun P => G (liftPoint i P) := by
  intro v g hg
  set g₂ := if D.componentAt v = i then g + 2 else g with hg₂
  have hgS : g₂ ≤ D.strandCopies j v := by
    have := fun h : D.componentAt v = i => strandCopies_eq_apply (j := j) h
    rw [strandCopies_bandLess] at hg
    simp only [g₂]; split_ifs at hg ⊢ with h
    · rw [this h] at hg ⊢; omega
    · exact hg
  have hne : ¬ (D.componentAt v = i ∧ g₂ = 1) := fun ⟨h, h'⟩ => by
    rw [hg₂, if_pos h] at h'; omega
  have hgS' := hgS.trans_eq (strandCopies_nextVisit v).symm
  have e1 := (collapsePoint_framePoint hi v hgS).2
  have e2 := (collapsePoint_framePoint hi (D.nextVisit v) hgS').1
  rw [componentAt_nextVisit] at e2
  have hgg : (if D.componentAt v = i then g₂ - 2 else g₂) = g := by
    simp only [g₂]; split_ifs <;> omega
  rw [hgg] at e1 e2
  change G (liftPoint i _) = G (liftPoint i _)
  rw [← e1, ← e2]
  have key : ∀ w q, q ≤ D.crossedCopies j w → g₂ ≤ D.strandCopies j w →
      ¬ IsMiddle j i (D.framePoint j w g₂ q) →
        G (liftPoint i (collapsePoint j i (D.framePoint j w g₂ q))) =
          G (D.framePoint j w g₂ q) := fun w q hq hgw hm =>
    hc _ _ _ (framePoint_le w hgw hq).1 (framePoint_le w hgw hq).2 hm
  rw [key v _ le_rfl hgS (fun h => hne ((isMiddle_framePoint hi v hgS (Or.inr rfl)).1 h)),
    key _ 0 (Nat.zero_le _) hgS' fun h => hne (by
      have := (isMiddle_framePoint hi _ hgS' (Or.inl rfl)).1 h
      rwa [componentAt_nextVisit] at this)]
  exact hG v g₂ hgS

open Classical in
/-- A function of the points of the smaller cable, extended by zero on the middle. -/
def extendBand {F : Type*} [Zero F] (j : D.Component → ℕ) (i : D.Component)
    (G : Fin D.numCrossings × ℕ × ℕ → F) (P : Fin D.numCrossings × ℕ × ℕ) : F :=
  if IsMiddle j i P then 0 else G (collapsePoint j i P)

theorem isGlued_extendBand {F : Type*} [Zero F] {G : Fin D.numCrossings × ℕ × ℕ → F}
    (hG : D.IsGlued (bandLess j i) G) (hi : 3 ≤ j i) : D.IsGlued j (extendBand j i G) := by
  intro v g hg
  have hg' := hg.trans_eq (strandCopies_nextVisit v).symm
  have hgb : (if D.componentAt v = i then g - 2 else g) ≤ D.strandCopies (bandLess j i) v := by
    rw [strandCopies_bandLess]; split_ifs <;> omega
  classical
  unfold extendBand
  rw [(collapsePoint_framePoint hi v hg).2, (collapsePoint_framePoint hi _ hg').1,
    componentAt_nextVisit, hG v _ hgb]
  have e : IsMiddle j i (D.framePoint j v g (D.crossedCopies j v)) ↔
      IsMiddle j i (D.framePoint j (D.nextVisit v) g 0) := by
    rw [isMiddle_framePoint hi v hg (Or.inr rfl), isMiddle_framePoint hi _ hg' (Or.inl rfl),
      componentAt_nextVisit]
  simp only [e]

section Shading

variable (hj : ∀ x, 0 < j x)

theorem pointShaded_liftPoint_collapsePoint {s : (D.cable j).Shading} (hD : D.IsPlanar)
    (hi : 3 ≤ j i) (c : Fin D.numCrossings) {X Y : ℕ} (hX : X ≤ D.strandCopies j (c, false))
    (hY : Y ≤ D.strandCopies j (c, true)) (hP : ¬ IsMiddle j i (c, X, Y)) :
    pointShaded hj s (liftPoint i (collapsePoint j i (c, X, Y))) = pointShaded hj s (c, X, Y) := by
  obtain ⟨h1, h2⟩ := collapsePoint_le (i := i) c hX hY
  obtain ⟨h3, h4⟩ := liftPoint_le hi c h1 h2
  rw [pointShaded_eq_xor hD c hX hY]
  refine (pointShaded_eq_xor hD c h3 h4).trans ?_
  congr 1
  exact decide_eq_decide.2 (odd_liftPoint_collapsePoint hi c hY hP)

/-- The shading of the smaller cable under a shading of the cable. -/
def bandLessShading (hD : D.IsPlanar) (hi : 3 ≤ j i) (s : (D.cable j).Shading) :
    (D.cable (bandLess j i)).Shading :=
  have hturn : ∀ x, pointShaded hj s (liftPoint i (D.cornerPoint (bandLess j i)
      ((D.cable (bandLess j i)).turn x))) =
      !pointShaded hj s (liftPoint i (D.cornerPoint (bandLess j i) x)) := by
    intro x
    obtain ⟨⟨c, k, b⟩, hx⟩ := (D.cableNumbering (bandLess j i)).surjective x.1
    obtain ⟨y, t⟩ := x
    obtain rfl : _ = y := hx
    rw [UnorientedDiagram.turn]
    erw [cornerPoint_numbering, cornerPoint_numbering]
    have hk := k.isLt
    have hb := (D.crossingOrder c false b).isLt
    have hle : ∀ t : Fin 4, (k : ℕ) + ![0, 1, 1, 0] t ≤ D.strandCopies (bandLess j i) (c, false) ∧
        (D.crossingOrder c false b : ℕ) + ![0, 0, 1, 1] t ≤
          D.strandCopies (bandLess j i) (c, true) := fun t => by fin_cases t <;> simp
    obtain ⟨h1, h2⟩ := liftPoint_le hi c (hle t).1 (hle t).2
    obtain ⟨h3, h4⟩ := liftPoint_le hi c (hle (t + 1)).1 (hle (t + 1)).2
    refine (pointShaded_eq_xor hD c h3 h4).trans (Eq.trans ?_
      (congrArg (!·) (pointShaded_eq_xor hD c h1 h2)).symm)
    rw [← Bool.xor_not, ← decide_not]
    congr 1
    refine decide_eq_decide.2 ?_
    simp only [liftPoint]
    fin_cases t <;> simp [Nat.odd_iff] <;> split_ifs <;> omega
  { shaded := fun x => pointShaded hj s (liftPoint i (D.cornerPoint (bandLess j i) x))
    shaded_edge := fun x => by
      have hF := isGlued_comp_liftPoint (isGlued_pointShaded (hj := hj) (s := s) hD) hi
        fun c X Y hX hY hP => pointShaded_liftPoint_collapsePoint hj hD hi c hX hY hP
      have h := hF.cornerPoint_turn_edge (bandLess_pos hj hi) x
      rw [hturn] at h
      rw [← h, Bool.not_not]
    shaded_turn := hturn }

theorem pointShaded_bandLessShading (hD : D.IsPlanar) (hi : 3 ≤ j i) (s : (D.cable j).Shading)
    (c : Fin D.numCrossings) {X Y : ℕ} (hX : X ≤ D.strandCopies (bandLess j i) (c, false))
    (hY : Y ≤ D.strandCopies (bandLess j i) (c, true)) :
    pointShaded (bandLess_pos hj hi) (bandLessShading hj hD hi s) (c, X, Y) =
      pointShaded hj s (liftPoint i (c, X, Y)) :=
  congrArg (fun P => pointShaded hj s (liftPoint i P))
    (cornerPoint_cornerSlot (bandLess_pos hj hi) c hX hY)

theorem bandLessShading_swap (hD : D.IsPlanar) (hi : 3 ≤ j i) (s : (D.cable j).Shading) :
    bandLessShading hj hD hi s.swap = (bandLessShading hj hD hi s).swap := rfl

end Shading

section Split

variable (j i)

/-- The sum over the cells of a grid that are not lifted from the smaller cable, by pairs across
the band. -/
def sumBandCells {M : Type*} [AddCommMonoid M] (f : Fin D.numCrossings × ℕ × ℕ → M)
    (c : Fin D.numCrossings) : M :=
  (if D.componentAt (c, false) = i then ∑ Y ∈ range (D.strandCopies (bandLess j i) (c, true)),
      (f (c, 0, (liftPoint i (c, 0, Y)).2.2) + f (c, 1, (liftPoint i (c, 0, Y)).2.2)) else 0) +
    (if D.componentAt (c, true) = i then ∑ X ∈ range (D.strandCopies j (c, false)),
      (f (c, X, min (upperLevel j c 0) (upperLevel j c 2)) +
        f (c, X, min (upperLevel j c 0) (upperLevel j c 2) + 1)) else 0)

variable {j i}

/-- A sum over the cells is one over those of the smaller cable plus the band. -/
theorem sum_cells_eq_add {M : Type*} [AddCommMonoid M] (hi : 3 ≤ j i)
    (f : Fin D.numCrossings × ℕ × ℕ → M) (c : Fin D.numCrossings) :
    ∑ X ∈ range (D.strandCopies j (c, false)), ∑ Y ∈ range (D.strandCopies j (c, true)),
        f (c, X, Y) =
      (∑ X ∈ range (D.strandCopies (bandLess j i) (c, false)),
        ∑ Y ∈ range (D.strandCopies (bandLess j i) (c, true)), f (liftPoint i (c, X, Y))) +
        sumBandCells j i f c := by
  have hlow : ∀ (n : ℕ) (g : ℕ → M), 2 ≤ n →
      ∑ X ∈ range n, g X = (∑ X ∈ range (n - 2), g (X + 2)) + (g 0 + g 1) := fun n g hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [sum_range_succ', sum_range_succ']
    simp [add_assoc, add_comm (g 1)]
  have hhigh : ∀ (n : ℕ) (g : ℕ → M), 2 ≤ n →
      ∑ X ∈ range n, g X = (∑ X ∈ range (n - 2), g X) + (g (n - 2) + g (n - 2 + 1)) :=
    fun n g hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [sum_range_succ, sum_range_succ]
    simp [add_assoc]
  have hrow : ∀ g : ℕ → M, ∑ Y ∈ range (D.strandCopies j (c, true)), g Y =
      (∑ Y ∈ range (D.strandCopies (bandLess j i) (c, true)), g (liftPoint i (c, 0, Y)).2.2) +
      (if D.componentAt (c, true) = i then g (min (upperLevel j c 0) (upperLevel j c 2)) +
        g (min (upperLevel j c 0) (upperLevel j c 2) + 1) else 0) := fun g => by
    by_cases hu : D.componentAt (c, true) = i
    · have hS := strandCopies_eq_apply (j := j) hu
      rw [strandCopies_bandLess, if_pos hu, if_pos hu]
      cases hp : D.isPositive c
      · simpa [liftPoint, upperLevel, hu, hp] using hlow _ g (by omega)
      · simpa [liftPoint, upperLevel, hu, hp] using hhigh _ g (by omega)
    · simp [strandCopies_bandLess, liftPoint, hu]
  simp only [fun X => hrow fun Y => f (c, X, Y), sum_add_distrib]
  unfold sumBandCells
  by_cases hl : D.componentAt (c, false) = i
  · have hS := strandCopies_eq_apply (j := j) hl
    rw [if_pos hl, strandCopies_bandLess (c, false), if_pos hl,
      hlow _ (fun X => ∑ Y ∈ range (D.strandCopies (bandLess j i) (c, true)),
        f (c, X, (liftPoint i (c, 0, Y)).2.2)) (by omega), sum_add_distrib, add_assoc]
    refine congr_arg₂ (· + ·) ?_ ?_
    · exact sum_congr rfl fun X _ => sum_congr rfl fun Y _ => by simp [liftPoint, hl]
    · refine congr_arg₂ (· + ·) rfl ?_
      by_cases hu : D.componentAt (c, true) = i <;> simp [hu, sum_add_distrib]
  · rw [if_neg hl, zero_add, strandCopies_bandLess (c, false), if_neg hl]
    refine congr_arg₂ (· + ·) ?_ ?_
    · exact sum_congr rfl fun X _ => sum_congr rfl fun Y _ => by simp [liftPoint, hl]
    · by_cases hu : D.componentAt (c, true) = i <;> simp [hu, sum_add_distrib]

end Split

end Canon.LinkDiagram

end
