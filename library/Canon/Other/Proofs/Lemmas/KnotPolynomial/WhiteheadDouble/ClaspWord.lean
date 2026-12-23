import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.BoxWord
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.ClaspTangle
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.SplicedPicture

/-!
# The crossings of a cabled clasp as a word

The two grids of the clasp are fed from the lines below them in the order of the letters of
`gridLines`. After all of them each line is fed from its last slot.

## Main results

* `Canon.CutDiagram.isFedWord_claspCells`, `Canon.CutDiagram.exitsAfter_claspCells`
* `Canon.WhiteheadDouble.wordTerm_claspCells`
-/

noncomputable section

namespace Canon.WhiteheadDouble

open CategoryTheory

variable {j : ℕ} [NeZero j]

/-- The line in place `i` among those of the crossing `g` of the clasp. -/
def lineAt (g : Fin 2) (i : ℕ) : Fin (j + (j + j) + j) :=
  ⟨clusterOffset j g 0 + min i (j + j - 1), by
    have := NeZero.pos j
    fin_cases g <;> simp [clusterOffset] <;> omega⟩

/-- A line of the left cluster of a crossing. -/
theorem lineAt_left (g : Fin 2) (p : Fin j) : lineAt g p = clusterLine ((g, 0), p) :=
  Fin.ext (by simp only [lineAt, clusterLine_val]; omega)

/-- A line of the right cluster of a crossing. -/
theorem lineAt_right (g : Fin 2) (p : Fin j) : lineAt g (j + p) = clusterLine ((g, 1), p) :=
  Fin.ext (by
    simp only [lineAt, clusterLine_val]
    fin_cases g <;> simp [clusterOffset] <;> omega)

/-- Lines of different crossings or in different places differ. -/
theorem lineAt_ne {g g' : Fin 2} {i i' : ℕ} (hi : i < j + j) (hi' : i' < j + j)
    (h : g ≠ g' ∨ i ≠ i') : lineAt (j := j) g i ≠ lineAt g' i' := by
  intro e
  have e' := congrArg Fin.val e
  fin_cases g <;> fin_cases g' <;> simp [lineAt, clusterOffset] at e' h <;> omega

/-- The lines of the crossings of a row of a grid, as numbers. -/
theorem gridLetters_eq_flatMap (b : ℕ) : ∀ a : ℕ, CableFormula.gridLetters a b =
    (List.range a).flatMap fun k => (List.range b).map fun t => a - 1 - k + t
  | 0 => rfl
  | a + 1 => by
    rw [CableFormula.gridLetters, gridLetters_eq_flatMap b a, List.range_succ, List.flatMap_append,
      List.map_flatMap, List.flatMap_singleton]
    refine congrArg₂ (· ++ ·) (List.flatMap_congr fun k hk => ?_) ?_
    · rw [List.map_map]
      refine List.map_congr_left fun t _ => ?_
      have := List.mem_range.1 hk
      simp only [Function.comp_apply]
      omega
    · simp [CableFormula.rowLetters]

end Canon.WhiteheadDouble

namespace Canon.CutDiagram

open WhiteheadDouble BoxSum

variable (K : CutDiagram) (r : Fin 4) {j : ℕ} [NeZero j]

/-- The crossing number `t` of the row `q` of a grid of the clasp, with its left line. -/
def claspCell (g : Fin 2) (q t : Fin j) :
    K.DoubleCrossing j × Fin (j + (j + j) + j - 1) :=
  (.inr (g, gridPos r (t.rev, q)), ⟨clusterOffset j g 0 + (t.rev + q), by
    fin_cases g <;> simp [clusterOffset] <;> omega⟩)

/-- A grid of the clasp, row by row. -/
def claspGrid (g : Fin 2) : List (K.DoubleCrossing j × Fin (j + (j + j) + j - 1)) :=
  (List.finRange j).flatMap fun q => (List.finRange j).map (K.claspCell r g q)

/-- The crossings of the clasp in the order of their letters. -/
def claspCells : List (K.DoubleCrossing j × Fin (j + (j + j) + j - 1)) :=
  K.claspGrid r 0 ++ K.claspGrid r 1

/-- From where a line is fed that has passed `e` crossings of its grid. -/
def strandPoint (g h : Fin 2) (p : Fin j) (e : ℕ) : K.DoublePoint j :=
  if e = 0 then .inr (.inr (clusterLine ((g, h), p)))
  else .inl (.inl (.inr (g, gridPos (entrySide r h) (p, ⟨min (e - 1) (j - 1), by
    have := p.pos; omega⟩)), entrySide r h + 2))

omit [NeZero j] in
/-- What follows a line that has passed some crossings. -/
theorem splicedStep_strandPoint (g h : Fin 2) (p e : Fin j) :
    K.splicedStep r (K.strandPoint r g h p e) =
      .inl (.inl (.inr (g, gridPos (entrySide r h) (p, e)), entrySide r h)) := by
  rw [strandPoint]
  split_ifs with h0
  · rw [splicedStep_line, entrySlot, show e = ⟨0, p.pos⟩ from Fin.ext h0]
  · exact K.splicedStep_inner' r g _ p _ e (by simp only; omega)

/-- The exits `ex` at a crossing `g` after `nL p` crossings on the left lines and `nR q` on the
right ones. -/
def IsGridState (g : Fin 2) (nL nR : Fin j → ℕ) (ex : Fin (j + (j + j) + j) → K.DoublePoint j) :
    Prop :=
  (∀ p : Fin j, ex (lineAt g (p + nL p)) = K.strandPoint r g 0 p (nL p)) ∧
    ∀ q : Fin j, ex (lineAt g (j + q - nR q)) = K.strandPoint r g 1 q (nR q)

/-- How many crossings a left line has passed in the row `q` after `t` steps. -/
def leftCount (q t : ℕ) (p : Fin j) : ℕ := if j - 1 - (p : ℕ) < t then q + 1 else q

/-- How many crossings a right line has passed in the row `q` after `t` steps. -/
def rightCount (q t : ℕ) (q' : Fin j) : ℕ :=
  if (q' : ℕ) < q then j else if (q' : ℕ) = q then t else 0

/-- One crossing of a row. -/
theorem isGridState_step (g : Fin 2) (q t : Fin j)
    {ex : Fin (j + (j + j) + j) → K.DoublePoint j}
    (hex : K.IsGridState r g (leftCount (q : ℕ) t) (rightCount (q : ℕ) t) ex) :
    IsFedWord (K.splicedStep r) r ex [K.claspCell r g q t] ∧
      K.IsGridState r g (leftCount (q : ℕ) (t + 1)) (rightCount (q : ℕ) (t + 1))
        (exitsStep r ex (K.claspCell r g q t)) ∧
      ∀ g', g' ≠ g → ∀ i, i < j + j →
        exitsStep r ex (K.claspCell r g q t) (lineAt g' i) = ex (lineAt g' i) := by
  obtain ⟨hL, hR⟩ := hex
  have ht := t.rev.isLt
  have hl : leftLine (K.claspCell r g q t).2 = lineAt g (t.rev + q) := Fin.ext (by
    simp only [leftLine, claspCell, lineAt]; omega)
  have hr : rightLine (K.claspCell r g q t).2 = lineAt g (t.rev + q + 1) := Fin.ext (by
    simp only [rightLine, claspCell, lineAt, Fin.val_rev]; omega)
  have e0 := hL t.rev
  have e1 := hR q
  rw [show leftCount (q : ℕ) t t.rev = q by simp [leftCount, Fin.val_rev]; omega] at e0
  rw [show rightCount (q : ℕ) t q = t by simp [rightCount],
    show j + (q : ℕ) - t = t.rev + q + 1 by simp only [Fin.val_rev]; omega] at e1
  have hkeep : ∀ g' i, i < j + j → (g' ≠ g ∨ i ≠ (t.rev + q : ℕ) ∧ i ≠ (t.rev + q + 1 : ℕ)) →
      exitsStep r ex (K.claspCell r g q t) (lineAt g' i) = ex (lineAt g' i) := by
    intro g' i hi hne
    have hq := q.isLt
    rw [exitsStep, hl, hr, Function.update_of_ne, Function.update_of_ne]
    · exact lineAt_ne hi (by omega) (hne.imp id And.left)
    · exact lineAt_ne hi (by simp only [Fin.val_rev]; omega) (hne.imp id And.right)
  refine ⟨⟨?_, ?_, trivial⟩, ⟨fun p => ?_, fun q' => ?_⟩,
    fun g' hg' i hi => hkeep g' i hi (.inl hg')⟩
  · rw [hl, e0, splicedStep_strandPoint]
    rfl
  · rw [hr, e1, splicedStep_strandPoint]
    simp only [entrySide, Matrix.cons_val_one, Matrix.cons_val_zero, claspCell, gridPos_add_one]
  · by_cases hp : p = t.rev
    · subst hp
      rw [show leftCount (q : ℕ) (t + 1) t.rev = q + 1 by simp [leftCount, Fin.val_rev]; omega,
        exitsStep, hr, show (t.rev : ℕ) + (q + 1) = t.rev + q + 1 by omega, Function.update_self]
      rw [strandPoint, if_neg (by omega)]
      simp only [claspCell, entrySide, Matrix.cons_val_zero, add_tsub_cancel_right]
      rw [show (⟨min (q : ℕ) (j - 1), by omega⟩ : Fin j) = q from Fin.ext (by simp only; omega)]
    · have hne : (p : ℕ) ≠ t.rev := fun h => hp (Fin.ext h)
      have hcount : leftCount (q : ℕ) (t + 1) p = leftCount (q : ℕ) t p := by
        simp only [leftCount, Fin.val_rev] at hne ⊢
        split_ifs <;> omega
      rw [hcount, ← hL p]
      refine hkeep g _ ?_ (.inr ?_)
      · simp only [leftCount]
        split_ifs <;> omega
      · simp only [leftCount, Fin.val_rev] at hne ⊢
        split_ifs <;> constructor <;> omega
  · by_cases hq : q' = q
    · subst hq
      rw [show rightCount (q' : ℕ) (t + 1) q' = t + 1 by simp [rightCount],
        show j + (q' : ℕ) - (t + 1) = t.rev + q' by simp only [Fin.val_rev]; omega, exitsStep, hl,
        hr, Function.update_of_ne (lineAt_ne (by omega) (by
          simp only [Fin.val_rev]; omega) (.inr (by omega))), Function.update_self]
      rw [strandPoint, if_neg (by omega)]
      simp only [claspCell, entrySide, Matrix.cons_val_one, Matrix.cons_val_zero,
        add_tsub_cancel_right, gridPos_add_one]
      rw [show (⟨min (t : ℕ) (j - 1), by omega⟩ : Fin j).rev = t.rev from
        congrArg Fin.rev (Fin.ext (by simp only; omega)),
        show r + 3 = r + 1 + 2 by clear * -; revert r; decide]
    · have hne : (q' : ℕ) ≠ q := fun h => hq (Fin.ext h)
      have hcount : rightCount (q : ℕ) (t + 1) q' = rightCount (q : ℕ) t q' := by
        simp [rightCount, hne]
      rw [hcount, ← hR q']
      refine hkeep g _ ?_ (.inr ?_)
      · simp only [rightCount]
        split_ifs <;> omega
      · simp only [rightCount, Fin.val_rev]
        split_ifs <;> constructor <;> omega

/-- A grid of the clasp is fed, and afterwards its lines have passed all crossings. -/
theorem isGridState_claspGrid (g : Fin 2) {ex : Fin (j + (j + j) + j) → K.DoublePoint j}
    (hex : K.IsGridState r g (fun _ => 0) (fun _ => 0) ex) :
    IsFedWord (K.splicedStep r) r ex (K.claspGrid r g) ∧
      K.IsGridState r g (fun _ => j) (fun _ => j) (exitsAfter r ex (K.claspGrid r g)) ∧
      ∀ g', g' ≠ g → ∀ i, i < j + j →
        exitsAfter r ex (K.claspGrid r g) (lineAt g' i) = ex (lineAt g' i) := by
  have hrow : ∀ (q : Fin j) (ex : Fin (j + (j + j) + j) → K.DoublePoint j),
      K.IsGridState r g (leftCount (q : ℕ) 0) (rightCount (q : ℕ) 0) ex → ∀ t, t ≤ j →
      let L := ((List.finRange j).take t).map (K.claspCell r g q)
      IsFedWord (K.splicedStep r) r ex L ∧
        K.IsGridState r g (leftCount (q : ℕ) t) (rightCount (q : ℕ) t) (exitsAfter r ex L) ∧
        ∀ g', g' ≠ g → ∀ i, i < j + j → exitsAfter r ex L (lineAt g' i) = ex (lineAt g' i) := by
    intro q ex hq t
    induction t with
    | zero => exact fun _ => ⟨trivial, hq, fun _ _ _ _ => rfl⟩
    | succ t ih =>
      intro ht L
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      obtain ⟨h4, h5, h6⟩ := K.isGridState_step r g q ⟨t, by omega⟩ h2
      have hL : L = ((List.finRange j).take t).map (K.claspCell r g q) ++
          [K.claspCell r g q ⟨t, by omega⟩] := by
        simp only [L, List.take_add_one, List.getElem?_eq_getElem (show t < (List.finRange j).length
          by simp; omega), List.getElem_finRange, List.map_append]
        rfl
      rw [hL]
      refine ⟨isFedWord_append.2 ⟨h1, h4⟩, ?_, fun g' hg' i hi => ?_⟩
      · simpa only [exitsAfter, List.foldl_append, List.foldl_cons, List.foldl_nil] using h5
      · simp only [exitsAfter, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact (h6 g' hg' i hi).trans (h3 g' hg' i hi)
  have hblock : ∀ q, q ≤ j →
      let L := ((List.finRange j).take q).flatMap fun q => (List.finRange j).map (K.claspCell r g q)
      IsFedWord (K.splicedStep r) r ex L ∧
        K.IsGridState r g (leftCount q 0) (rightCount q 0) (exitsAfter r ex L) ∧
        ∀ g', g' ≠ g → ∀ i, i < j + j → exitsAfter r ex L (lineAt g' i) = ex (lineAt g' i) := by
    intro q
    induction q with
    | zero =>
      refine fun _ => ⟨trivial, ?_, fun _ _ _ _ => rfl⟩
      convert hex using 1
      · funext p; simp [leftCount]
      · funext p; simp [rightCount]
      · rfl
    | succ q ih =>
      intro hq L
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      obtain ⟨h4, h5, h6⟩ := hrow ⟨q, by omega⟩ _ h2 j le_rfl
      rw [List.take_of_length_le (show (List.finRange j).length ≤ j by simp)] at h4 h5 h6
      have hL : L = ((List.finRange j).take q).flatMap
          (fun q => (List.finRange j).map (K.claspCell r g q)) ++
          (List.finRange j).map (K.claspCell r g ⟨q, by omega⟩) := by
        simp only [L, List.take_add_one, List.getElem?_eq_getElem (show q < (List.finRange j).length
          by simp; omega), List.getElem_finRange, List.flatMap_append]
        simp
      rw [hL]
      refine ⟨isFedWord_append.2 ⟨h1, h4⟩, ?_, fun g' hg' i hi => ?_⟩
      · simp only [exitsAfter, List.foldl_append] at h5 ⊢
        convert h5 using 1
        · funext p
          simp only [leftCount]
          split_ifs <;> omega
        · funext p
          simp only [rightCount]
          split_ifs <;> omega
      · simp only [exitsAfter, List.foldl_append] at h6 h3 ⊢
        exact (h6 g' hg' i hi).trans (h3 g' hg' i hi)
  obtain ⟨h1, h2, h3⟩ := hblock j le_rfl
  rw [List.take_of_length_le (show (List.finRange j).length ≤ j by simp)] at h1 h2 h3
  refine ⟨h1, ?_, h3⟩
  convert h2 using 1
  · funext p; simp [leftCount]
  · funext p; simp [rightCount]
  · rfl

/-- The two grids of the clasp are fed from the top ends of the box. -/
theorem isFedWord_claspCells :
    IsFedWord (K.splicedStep r) r (fun i => .inr (.inr i)) (K.claspCells r (j := j)) := by
  have hinit : ∀ g, K.IsGridState r g (fun _ => 0) (fun _ => 0)
      (fun i => (.inr (.inr i) : K.DoublePoint j)) := fun g =>
    ⟨fun p => by simp [strandPoint, lineAt_left],
      fun q => by simp [strandPoint, lineAt_right]⟩
  obtain ⟨h1, -, h3⟩ := K.isGridState_claspGrid r 0 (hinit 0)
  refine isFedWord_append.2 ⟨h1, (K.isGridState_claspGrid r 1 ⟨fun p => ?_, fun q => ?_⟩).1⟩
  · rw [h3 1 (by decide) _ (by simp only; omega)]
    exact (hinit 1).1 p
  · rw [h3 1 (by decide) _ (by simp only; omega)]
    exact (hinit 1).2 q

/-- After the clasp each line is fed from its last slot. -/
theorem exitsAfter_claspCells (g h : Fin 2) (p : Fin j) :
    exitsAfter r (fun i => .inr (.inr i)) (K.claspCells r) (clusterLine ((g, h), p)) =
      K.exitSlot r g h p := by
  have hinit : ∀ g, K.IsGridState r g (fun _ => 0) (fun _ => 0)
      (fun i => (.inr (.inr i) : K.DoublePoint j)) := fun g =>
    ⟨fun p => by simp [strandPoint, lineAt_left],
      fun q => by simp [strandPoint, lineAt_right]⟩
  obtain ⟨-, h2, h3⟩ := K.isGridState_claspGrid r 0 (hinit 0)
  have hs : K.IsGridState r 1 (fun _ => 0) (fun _ => 0)
      (exitsAfter r (fun i => .inr (.inr i)) (K.claspGrid r 0)) :=
    ⟨fun p => by rw [h3 1 (by decide) _ (by simp only; omega)]; exact (hinit 1).1 p,
      fun q => by rw [h3 1 (by decide) _ (by simp only; omega)]; exact (hinit 1).2 q⟩
  obtain ⟨-, h5, h6⟩ := K.isGridState_claspGrid r 1 hs
  rw [claspCells, exitsAfter, List.foldl_append]
  change exitsAfter r (exitsAfter r _ (K.claspGrid r 0)) (K.claspGrid r 1) _ = _
  have hfinal : K.IsGridState (j := j) r g (fun _ => j) (fun _ => j)
      (exitsAfter r (exitsAfter r (fun i => .inr (.inr i)) (K.claspGrid r 0))
        (K.claspGrid r 1)) := by
    fin_cases g
    · exact ⟨fun p => (h6 0 (by decide) _ (by simp only; omega)).trans (h2.1 p),
        fun q => (h6 0 (by decide) _ (by simp only; omega)).trans (h2.2 q)⟩
    · exact h5
  have hj : j ≠ 0 := NeZero.ne j
  have hlast : (⟨min (j - 1) (j - 1), by omega⟩ : Fin j) = Fin.rev ⟨0, p.pos⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  have hend : ∀ h : Fin 2, K.strandPoint r g h p j = K.exitSlot r g h.rev p := fun h => by
    rw [strandPoint, if_neg hj, exitSlot, hlast]
    have h12 : ∀ r : Fin 4, r + 1 + 2 = r + 3 := by decide
    fin_cases h <;>
      simp [entrySide, exitSide, h12, gridPos_add_two, gridPos_add_three, gridPos_add_one]
  fin_cases h
  · have := hfinal.2 p
    rw [hend, show j + (p : ℕ) - j = p by omega, lineAt_left] at this
    exact this
  · have := hfinal.1 p
    rw [hend, show (p : ℕ) + j = j + p by omega, lineAt_right] at this
    exact this

omit [NeZero j] in
/-- The crossings of the word are those of the clasp, each once. -/
theorem claspCells_fst : ((K.claspCells r (j := j)).map Prod.fst).Nodup ∧
    ∀ c : K.DoubleCrossing j,
      c ∈ (K.claspCells r).map Prod.fst ↔ c ∈ Finset.univ.image Sum.inr := by
  have hfst : (K.claspCells r (j := j)).map Prod.fst =
      ([0, 1] : List (Fin 2)).flatMap fun g => (List.finRange j).flatMap fun q =>
        (List.finRange j).map fun t => (.inr (g, gridPos r (t.rev, q)) : K.DoubleCrossing j) := by
    simp [claspCells, claspGrid, List.map_flatMap, claspCell, Function.comp_def]
  rw [hfst]
  constructor
  · refine List.nodup_flatMap.2 ⟨fun g _ => List.nodup_flatMap.2 ⟨fun q _ => ?_, ?_⟩, ?_⟩
    · refine (List.nodup_finRange j).map fun t t' e => ?_
      simpa using e
    · refine (List.nodup_finRange j).imp fun {q q'} hqq => ?_
      simp only [Function.onFun, List.disjoint_left, List.mem_map]
      rintro _ ⟨t, -, rfl⟩ ⟨t', -, e⟩
      exact hqq (by simpa using (congrArg Prod.snd ((gridPos r).injective
        (congrArg Prod.snd (Sum.inr_injective e)))).symm)
    · simp [Function.onFun, List.disjoint_left]
  · intro c
    constructor
    · intro hc
      simp only [List.mem_flatMap, List.mem_map] at hc
      obtain ⟨g, -, q, -, t, -, rfl⟩ := hc
      simp
    · intro hc
      obtain ⟨⟨g, ab⟩, -, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨⟨p, q⟩, rfl⟩ := (gridPos r).surjective ab
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨g, by fin_cases g <;> simp, q, by simp, p.rev, by simp, by simp⟩

end Canon.CutDiagram

namespace Canon.WhiteheadDouble

open CategoryTheory BoxSum

variable (K : CutDiagram) {j : ℕ} [NeZero j] {R : Type*} [CommRing R] (a b d : R)

omit [NeZero j] in
/-- The crossings of the clasp as a word are those of the clasp tangle. -/
theorem wordTerm_claspCells (σ : Bool) :
    wordTerm a b d (if σ then 0 else 1) (K.claspCells (if σ then 0 else 1) (j := j)) =
      crossingWord a b d σ (j + (j + j) + j)
        (gridLines j ++ (gridLines j).map (j + j + ·)) := by
  set r : Fin 4 := if σ then 0 else 1
  have hterm : ∀ l : Fin (j + (j + j) + j - 1),
      crossingTerm a b d r l = crossingAt a b d σ (j + (j + j) + j) l := fun l => by
    rw [crossingAt, dif_pos l.isLt]
    cases σ <;> simp [crossingTerm, r]
  have hfold : ∀ L : List (K.DoubleCrossing j × Fin (j + (j + j) + j - 1)),
      wordTerm a b d r L =
        crossingWord a b d σ (j + (j + j) + j) (L.map fun cl => (cl.2 : ℕ)) := fun L => by
    induction L with
    | nil => rfl
    | cons cl L ih =>
      simp only [wordTerm, crossingWord, List.map_cons, List.foldr_cons, hterm] at ih ⊢
      rw [ih]
  rw [hfold]
  congr 1
  have hblock : ∀ g : Fin 2, (K.claspGrid r g).map (fun cl => (cl.2 : ℕ)) =
      (gridLines j).map (clusterOffset j g 0 + ·) := fun g => by
    rw [gridLines, gridLetters_eq_flatMap, List.map_flatMap, List.map_flatMap, CutDiagram.claspGrid,
      List.map_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map]
    refine List.flatMap_congr fun q _ => ?_
    simp only [List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, CutDiagram.claspCell, Fin.val_rev]
    omega
  rw [CutDiagram.claspCells, List.map_append, hblock, hblock]
  simp [clusterOffset]

end Canon.WhiteheadDouble

end
