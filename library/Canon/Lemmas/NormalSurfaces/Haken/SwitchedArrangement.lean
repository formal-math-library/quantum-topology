/-
The walls and regions of a switched arrangement in a simply connected space.
-/
import Canon.Lemmas.NormalSurfaces.Haken.EdgeForest
import Mathlib.Logic.Relation

/-!
# Switched arrangements

Two surfaces in a simply connected space cross along lines, at each of which a switch joins the
four patches in pairs: the two traces of the line.  The classes of patches under these joins are
the walls.  The middle region at a line is crossed by the strip of the switch, between its two
middle cells.  Every trace disconnects its wall, so the patches of a wall form a tree, and so do
the cells of a region with one edge for each strip.

The proofs work with colourings only.

## Main definitions and results

* `NormalSurfaces.Haken.SwitchedArrangement`: the data.
* `NormalSurfaces.Haken.SwitchedArrangement.wallForest`,
  `NormalSurfaces.Haken.SwitchedArrangement.stripForest`: the two forests.
* `NormalSurfaces.Haken.SwitchedArrangement.isEdgeWalk_stripWalk`: a walk inside a wall passes
  strips along a walk of cells.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces.Haken

/-- The data of a switched arrangement in a simply connected space: at a line `ℓ` the patches
`pend ℓ k j`, for `j` a Boolean, form the trace `k`; their middle sides lie in the middle cells of
the line, opposite ones for the two patches of a trace. -/
structure SwitchedArrangement (Patch Line Cell Wall : Type*) where
  /-- The four patches at a line: `j` numbers the two patches of the trace `k`. -/
  pend : Line → Bool → Bool → Patch
  /-- The two cells beside a patch. -/
  cell : Patch → Bool → Cell
  /-- The two cells at the ends of the strip of a line. -/
  middle : Line → Bool → Cell
  /-- The side of a patch at a line that faces the middle region. -/
  middleSide : Line → Bool → Bool → Bool
  /-- The middle side of a patch at a line is a middle cell. -/
  cell_middleSide : ∀ ℓ k j, cell (pend ℓ k j) (middleSide ℓ k j) = middle ℓ (j ^^ k)
  /-- The two patches of a trace share their cell away from the middle region. -/
  cell_outerSide : ∀ ℓ k, cell (pend ℓ k false) (!middleSide ℓ k false) =
    cell (pend ℓ k true) (!middleSide ℓ k true)
  /-- The wall of a patch. -/
  wall : Patch → Wall
  /-- A trace lies in one wall. -/
  wall_pend : ∀ ℓ k j, wall (pend ℓ k j) = wall (pend ℓ k false)
  /-- The two traces of a line lie in different walls. -/
  wall_ne : ∀ ℓ, wall (pend ℓ true false) ≠ wall (pend ℓ false false)
  /-- A wall is connected through its traces. -/
  connected : ∀ p q, wall p = wall q →
    ∃ l, IsEdgeWalk (fun t : Line × Bool => pend t.1 t.2) p l q
  /-- Every trace disconnects its wall. -/
  separates : ∀ ℓ k, ∃ χ : Patch → Bool, (∀ j, χ (pend ℓ k j) = j) ∧
    ∀ ℓ' k', (ℓ', k') ≠ (ℓ, k) → χ (pend ℓ' k' false) = χ (pend ℓ' k' true)
  /-- The space is simply connected: a set of patches that is even at every line bounds. -/
  exists_colour : ∀ U : Patch → Bool,
    (∀ ℓ, ((U (pend ℓ false false) ^^ U (pend ℓ false true)) ^^
      (U (pend ℓ true false) ^^ U (pend ℓ true true))) = false) →
    ∃ φ : Cell → Bool, ∀ p, (φ (cell p true) ^^ φ (cell p false)) = U p

namespace SwitchedArrangement

variable {Patch Line Cell Wall : Type*} (D : SwitchedArrangement Patch Line Cell Wall)

/-- The forest of patches inside the walls, with one edge for each trace. -/
noncomputable def wallForest : EdgeForest (Line × Bool) Patch where
  ends t := D.pend t.1 t.2
  colour t := (D.separates t.1 t.2).choose
  colour_self t := (D.separates t.1 t.2).choose_spec.1
  colour_other := by
    rintro ⟨ℓ, k⟩ ⟨ℓ', k'⟩ h b
    have := (D.separates ℓ k).choose_spec.2 ℓ' k' h
    cases b
    · exact this
    · exact this.symm

/-- The ends of a trace are its two patches. -/
@[simp] theorem wallForest_ends (t : Line × Bool) (j : Bool) :
    D.wallForest.ends t j = D.pend t.1 t.2 j := rfl

/-- The wall is constant along a walk inside the walls. -/
theorem wall_eq_of_walk {p q : Patch} {l : List ((Line × Bool) × Bool)}
    (h : IsEdgeWalk D.wallForest.ends p l q) : D.wall p = D.wall q := by
  induction l generalizing p with
  | nil => exact congrArg D.wall h
  | cons s l ih =>
    rw [← h.1, ← ih h.2, wallForest_ends, wallForest_ends, D.wall_pend,
      D.wall_pend s.1.1 s.1.2 s.2]

/-- Every trace used by a walk lies in the wall of the walk. -/
theorem wall_eq_of_mem {p q : Patch} {l : List ((Line × Bool) × Bool)}
    (h : IsEdgeWalk D.wallForest.ends p l q) {s : (Line × Bool) × Bool} (hs : s ∈ l) (j : Bool) :
    D.wall (D.pend s.1.1 s.1.2 j) = D.wall p := by
  induction l generalizing p with
  | nil => simp at hs
  | cons t l ih =>
    rcases List.mem_cons.1 hs with rfl | hs'
    · rw [← h.1, wallForest_ends, D.wall_pend, D.wall_pend s.1.1 s.1.2 (!s.2)]
    · rw [ih h.2 hs', ← h.1, wallForest_ends, wallForest_ends, D.wall_pend,
        D.wall_pend t.1.1 t.1.2 (!t.2)]

/-- Two traces of one line in one wall are one trace. -/
theorem eq_of_wall_eq {ℓ : Line} {k k' j j' : Bool}
    (h : D.wall (D.pend ℓ k j) = D.wall (D.pend ℓ k' j')) : k = k' := by
  rw [D.wall_pend, D.wall_pend ℓ k' j'] at h
  cases k <;> cases k' <;> first | rfl | exact absurd h (D.wall_ne ℓ) |
    exact absurd h.symm (D.wall_ne ℓ)

/-! ### Regions -/

open Classical in
/-- Some colouring of the cells changes across the patches of a wall and across no other. -/
theorem exists_wallColour (W : Wall) : ∃ φ : Cell → Bool,
    ∀ p, (φ (D.cell p true) ^^ φ (D.cell p false)) = decide (D.wall p = W) :=
  D.exists_colour _ fun ℓ => by
    simp [D.wall_pend ℓ false true, D.wall_pend ℓ true true]

/-- The colouring of the cells whose change marks the patches of a wall. -/
noncomputable def wallColour (W : Wall) : Cell → Bool :=
  (D.exists_wallColour W).choose

open Classical in
/-- The colouring of a wall changes across its patches and across no other. -/
theorem wallColour_spec (W : Wall) (p : Patch) :
    (D.wallColour W (D.cell p true) ^^ D.wallColour W (D.cell p false)) =
      decide (D.wall p = W) :=
  (D.exists_wallColour W).choose_spec p

open Classical in
/-- Crossing a patch from either side. -/
theorem wallColour_cell_not (W : Wall) (p : Patch) (s : Bool) :
    D.wallColour W (D.cell p (!s)) =
      (D.wallColour W (D.cell p s) ^^ decide (D.wall p = W)) := by
  have h := D.wallColour_spec W p
  rw [← h]
  cases s <;> simp only [Bool.not_false, Bool.not_true] <;>
    cases D.wallColour W (D.cell p true) <;> cases D.wallColour W (D.cell p false) <;> rfl

/-- The two middle cells of a line have the same colour for every wall. -/
theorem wallColour_middle (W : Wall) (ℓ : Line) (b : Bool) :
    D.wallColour W (D.middle ℓ b) = D.wallColour W (D.middle ℓ false) := by
  classical
  cases b
  · rfl
  have h₁ := D.cell_middleSide ℓ false false
  have h₂ := D.cell_middleSide ℓ false true
  simp only [Bool.bne_false] at h₁ h₂
  rw [← h₁, ← h₂]
  have := congrArg (D.wallColour W) (D.cell_outerSide ℓ false)
  simp only [wallColour_cell_not, D.wall_pend ℓ false true] at this
  revert this
  cases decide (D.wall (D.pend ℓ false false) = W) <;>
    cases D.wallColour W (D.cell (D.pend ℓ false true) (D.middleSide ℓ false true)) <;>
    cases D.wallColour W (D.cell (D.pend ℓ false false) (D.middleSide ℓ false false)) <;> simp

/-- The region of a cell: its colours for all walls. -/
noncomputable def regionOf (z : Cell) : Wall → Bool := fun W => D.wallColour W z

/-- The two middle cells of a line lie in one region. -/
theorem regionOf_middle (ℓ : Line) (b : Bool) :
    D.regionOf (D.middle ℓ b) = D.regionOf (D.middle ℓ false) :=
  funext fun W => D.wallColour_middle W ℓ b

/-- The cell beside a patch on the side of colour `c` of its wall. -/
noncomputable def sideCell (p : Patch) (c : Bool) : Cell :=
  D.cell p (c ^^ D.wallColour (D.wall p) (D.cell p false))

/-- A cell beside a patch is its side cell of its own colour. -/
theorem cell_eq_sideCell (p : Patch) (s : Bool) :
    D.cell p s = D.sideCell p (D.wallColour (D.wall p) (D.cell p s)) := by
  have h := D.wallColour_spec (D.wall p) p
  classical
  rw [decide_eq_true rfl] at h
  revert h
  unfold sideCell
  cases s <;> cases D.wallColour (D.wall p) (D.cell p false) <;>
    cases ht : D.wallColour (D.wall p) (D.cell p true) <;> simp

/-- The middle cell beside a patch at a line. -/
theorem middle_eq_sideCell (ℓ : Line) (k j : Bool) :
    D.middle ℓ (j ^^ k) =
      D.sideCell (D.pend ℓ k j) (D.regionOf (D.middle ℓ false) (D.wall (D.pend ℓ k j))) := by
  have h := D.cell_eq_sideCell (D.pend ℓ k j) (D.middleSide ℓ k j)
  rw [D.cell_middleSide] at h
  rwa [D.wallColour_middle _ ℓ] at h

/-! ### Strips -/

/-- For each line a colouring of the cells that changes across its strip and across no other
strip. -/
theorem exists_stripColour (ℓ₀ : Line) : ∃ φ : Cell → Bool, (∀ b, φ (D.middle ℓ₀ b) = b) ∧
    ∀ ℓ, ℓ ≠ ℓ₀ → φ (D.middle ℓ false) = φ (D.middle ℓ true) := by
  classical
  obtain ⟨χ₀, h₀, h₀'⟩ := D.separates ℓ₀ false
  obtain ⟨χ₁, h₁, h₁'⟩ := D.separates ℓ₀ true
  let U : Patch → Bool := fun p =>
    (decide (D.wall p = D.wall (D.pend ℓ₀ false false)) && χ₀ p) ^^
      (decide (D.wall p = D.wall (D.pend ℓ₀ true false)) && χ₁ p)
  have htrace : ∀ ℓ k, ℓ ≠ ℓ₀ → U (D.pend ℓ k false) = U (D.pend ℓ k true) := fun ℓ k hℓ => by
    simp only [U]
    rw [D.wall_pend ℓ k true, h₀' ℓ k (by simp [hℓ]), h₁' ℓ k (by simp [hℓ])]
  have hown : ∀ k j, U (D.pend ℓ₀ k j) = j := fun k j => by
    cases k <;> simp [U, h₀, h₁, D.wall_pend ℓ₀ _ j, D.wall_ne ℓ₀, (D.wall_ne ℓ₀).symm]
  obtain ⟨φ, hφ⟩ := D.exists_colour U fun ℓ => by
    by_cases hℓ : ℓ = ℓ₀
    · subst hℓ
      simp [hown]
    · simp [htrace ℓ _ hℓ]
  have hcross : ∀ p s, φ (D.cell p (!s)) = (φ (D.cell p s) ^^ U p) := fun p s => by
    rw [← hφ p]
    cases s <;> simp only [Bool.not_false, Bool.not_true] <;>
      cases φ (D.cell p true) <;> cases φ (D.cell p false) <;> rfl
  have hdiff : ∀ ℓ, (φ (D.middle ℓ false) ^^ φ (D.middle ℓ true)) =
      (U (D.pend ℓ false false) ^^ U (D.pend ℓ false true)) := fun ℓ => by
    have := congrArg φ (D.cell_outerSide ℓ false)
    simp only [hcross, D.cell_middleSide, Bool.bne_false] at this
    revert this
    cases φ (D.middle ℓ false) <;> cases φ (D.middle ℓ true) <;>
      cases U (D.pend ℓ false false) <;> cases U (D.pend ℓ false true) <;> simp
  refine ⟨fun z => φ z ^^ φ (D.middle ℓ₀ false), fun b => ?_, fun ℓ hℓ => ?_⟩
  · beta_reduce
    have := hdiff ℓ₀
    rw [hown, hown] at this
    revert this
    cases b <;> cases φ (D.middle ℓ₀ false) <;> cases φ (D.middle ℓ₀ true) <;> simp
  · beta_reduce
    have := hdiff ℓ
    rw [htrace ℓ false hℓ] at this
    revert this
    cases φ (D.middle ℓ false) <;> cases φ (D.middle ℓ true) <;> simp

/-- The forest of cells, with one edge for each strip. -/
noncomputable def stripForest : EdgeForest Line Cell where
  ends := D.middle
  colour ℓ := (D.exists_stripColour ℓ).choose
  colour_self ℓ := (D.exists_stripColour ℓ).choose_spec.1
  colour_other := by
    intro e f h b
    have := (D.exists_stripColour e).choose_spec.2 f h
    cases b
    · exact this
    · exact this.symm

open Classical in
/-- The strips passed on the side of colour `c` by a walk inside the wall `W`. -/
noncomputable def stripWalk (W : Wall) (c : Bool) (l : List ((Line × Bool) × Bool)) :
    List (Line × Bool) :=
  l.filterMap fun s =>
    if D.wallColour W (D.middle s.1.1 false) = c then some (s.1.1, s.2 ^^ s.1.2) else none

/-- A strip of the shadow of a walk comes from one of its traces. -/
theorem exists_mem_of_mem_stripWalk {W : Wall} {c : Bool} {l : List ((Line × Bool) × Bool)}
    {ℓ : Line} (h : ℓ ∈ (D.stripWalk W c l).map Prod.fst) :
    ∃ k, (ℓ, k) ∈ l.map Prod.fst := by
  simp only [stripWalk, List.mem_map, List.mem_filterMap] at h
  obtain ⟨⟨e, b⟩, ⟨s, hs, hs'⟩, rfl⟩ := h
  split_ifs at hs'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hs')
  exact ⟨s.1.2, List.mem_map.2 ⟨s, hs, rfl⟩⟩

/-- The shadow of a walk inside a wall is a walk of cells. -/
theorem isEdgeWalk_stripWalk {p q : Patch} {l : List ((Line × Bool) × Bool)}
    (h : IsEdgeWalk D.wallForest.ends p l q) (c : Bool) :
    IsEdgeWalk D.stripForest.ends (D.sideCell p c) (D.stripWalk (D.wall p) c l)
      (D.sideCell q c) := by
  induction l generalizing p with
  | nil => exact congrArg (fun r => D.sideCell r c) h
  | cons s l ih =>
    obtain ⟨⟨ℓ, k⟩, b⟩ := s
    obtain ⟨h₁, h₂⟩ := h
    simp only [wallForest_ends] at h₁ h₂
    have hW : D.wall (D.pend ℓ k b) = D.wall p := by
      rw [← h₁, D.wall_pend, D.wall_pend ℓ k (!b)]
    have hW' : D.wall (D.pend ℓ k (!b)) = D.wall p := by rw [h₁]
    have ih' := ih h₂
    rw [hW] at ih'
    have hmid := fun j => D.middle_eq_sideCell ℓ k j
    by_cases hc : D.wallColour (D.wall p) (D.middle ℓ false) = c
    · rw [stripWalk, List.filterMap_cons_some (b := (ℓ, b ^^ k)) (by simp [hc])]
      refine ⟨?_, ?_⟩
      · show D.middle ℓ (!(b ^^ k)) = _
        rw [show (!(b ^^ k)) = (!b ^^ k) by cases b <;> cases k <;> rfl, hmid, regionOf, hW',
          hc, h₁]
      · show IsEdgeWalk D.stripForest.ends (D.middle ℓ (b ^^ k)) _ _
        rw [hmid, regionOf, hW, hc]
        exact ih'
    · rw [stripWalk, List.filterMap_cons_none (by simp [hc])]
      have houter : D.sideCell (D.pend ℓ k (!b)) c = D.sideCell (D.pend ℓ k b) c := by
        have hout : ∀ j, D.sideCell (D.pend ℓ k j) c =
            D.cell (D.pend ℓ k j) (!D.middleSide ℓ k j) := fun j => by
          classical
          rw [D.cell_eq_sideCell (D.pend ℓ k j) (!D.middleSide ℓ k j), D.wallColour_cell_not,
            D.cell_middleSide, D.wallColour_middle]
          congr 1
          have hj : D.wall (D.pend ℓ k j) = D.wall p := by
            rw [D.wall_pend, ← D.wall_pend ℓ k b, hW]
          rw [decide_eq_true rfl, hj]
          revert hc
          cases c <;> cases D.wallColour (D.wall p) (D.middle ℓ false) <;> simp
        rw [hout, hout]
        cases b
        · exact (D.cell_outerSide ℓ k).symm
        · exact D.cell_outerSide ℓ k
      rw [← h₁, houter]
      rw [← h₁] at ih'
      exact ih'

/-- The shadow of a walk without repeated traces repeats no strip. -/
theorem nodup_stripWalk {p q : Patch} {l : List ((Line × Bool) × Bool)}
    (h : IsEdgeWalk D.wallForest.ends p l q) (hn : (l.map Prod.fst).Nodup) (c : Bool) :
    ((D.stripWalk (D.wall p) c l).map Prod.fst).Nodup := by
  induction l generalizing p with
  | nil => simp [stripWalk]
  | cons s l ih =>
    obtain ⟨⟨ℓ, k⟩, b⟩ := s
    rw [List.map_cons, List.nodup_cons] at hn
    have hW : D.wall (D.wallForest.ends (ℓ, k) b) = D.wall p := by
      rw [← h.1, wallForest_ends, wallForest_ends, D.wall_pend, D.wall_pend ℓ k (!b)]
    have ih' := ih h.2 hn.2
    rw [hW] at ih'
    by_cases hc : D.wallColour (D.wall p) (D.middle ℓ false) = c
    · rw [stripWalk, List.filterMap_cons_some (b := (ℓ, b ^^ k)) (by simp [hc]), List.map_cons,
        List.nodup_cons]
      refine ⟨fun hm => ?_, ih'⟩
      obtain ⟨k', hk⟩ := D.exists_mem_of_mem_stripWalk hm
      obtain ⟨s, hs, hs'⟩ := List.mem_map.1 hk
      have h₁ := D.wall_eq_of_mem h.2 hs false
      rw [hs', wallForest_ends] at h₁
      have hkk : k' = k := D.eq_of_wall_eq h₁
      exact hn.1 (hkk ▸ hk)
    · rw [stripWalk, List.filterMap_cons_none (by simp [hc])]
      exact ih'

end SwitchedArrangement

end NormalSurfaces.Haken
