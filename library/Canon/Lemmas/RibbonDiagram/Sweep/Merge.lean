import Canon.Lemmas.RibbonDiagram.Sweep.Basic

/-!
# Names only merge

Along a sweep the numbers of arcs and of regions only grow, crossings and corners are only added,
and arcs or regions that are known under one number stay so.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

/-- An event does not lower the number of arcs. -/
theorem SweepEvent.fresh_le_draw (e : SweepEvent C) (x : List (LinkStrand C) × LinkState C) :
    x.2.fresh ≤ (e.draw x).2.fresh := by
  cases e with
  | cross p o =>
    simp only [SweepEvent.draw]
    split
    · exact Nat.le_add_right _ 2
    · exact le_rfl
  | curl p o =>
    simp only [SweepEvent.draw]
    split
    · exact Nat.le_add_right _ 2
    · exact le_rfl
  | cup p V => exact Nat.le_succ _
  | cap p =>
    simp only [SweepEvent.draw]
    split
    · split <;> exact le_rfl
    · exact le_rfl

/-- An event keeps arcs that are known under one number so. -/
theorem SweepEvent.name_draw_eq (e : SweepEvent C) (x : List (LinkStrand C) × LinkState C)
    {a b : ℕ} (h : x.2.name a = x.2.name b) : (e.draw x).2.name a = (e.draw x).2.name b := by
  cases e with
  | cross p o =>
    simp only [SweepEvent.draw]
    split
    · exact h
    · exact h
  | curl p o =>
    simp only [SweepEvent.draw]
    split
    · exact h
    · exact h
  | cup p V => exact h
  | cap p =>
    simp only [SweepEvent.draw]
    split
    · split
      · exact h
      · show (if x.2.name a = _ then _ else x.2.name a) = if x.2.name b = _ then _ else x.2.name b
        rw [h]
    · exact h

/-- An event only adds crossings, at the end of the list. -/
theorem SweepEvent.crossings_draw_prefix (e : SweepEvent C)
    (x : List (LinkStrand C) × LinkState C) : x.2.crossings <+: (e.draw x).2.crossings := by
  cases e with
  | cross p o =>
    simp only [SweepEvent.draw]
    split
    · exact List.prefix_append _ _
    · exact List.prefix_refl _
  | curl p o =>
    simp only [SweepEvent.draw]
    split
    · exact List.prefix_append _ _
    · exact List.prefix_refl _
  | cup p V => exact List.prefix_refl _
  | cap p =>
    simp only [SweepEvent.draw]
    split
    · split <;> exact List.prefix_refl _
    · exact List.prefix_refl _

/-- An event does not lower the number of regions. -/
theorem SweepEvent.fresh_le_regionStep (e : SweepEvent C)
    (x : List (LinkStrand C) × LinkState C) (r : RegionState) :
    r.fresh ≤ (e.regionStep x r).fresh := by
  cases e with
  | cross p o =>
    simp only [SweepEvent.regionStep]
    split
    · exact Nat.le_succ _
    · exact le_rfl
  | curl p o =>
    simp only [SweepEvent.regionStep]
    split
    · exact Nat.le_succ _
    · exact le_rfl
  | cup p V =>
    simp only [SweepEvent.regionStep]
    split
    · exact Nat.le_succ _
    · exact le_rfl
  | cap p =>
    simp only [SweepEvent.regionStep]
    split
    · split <;> exact le_rfl
    · exact le_rfl

/-- An event keeps regions that are known under one number so. -/
theorem SweepEvent.name_regionStep_eq (e : SweepEvent C)
    (x : List (LinkStrand C) × LinkState C) (r : RegionState) {a b : ℕ}
    (h : r.name a = r.name b) : (e.regionStep x r).name a = (e.regionStep x r).name b := by
  cases e with
  | cross p o =>
    simp only [SweepEvent.regionStep]
    split
    · exact h
    · exact h
  | curl p o =>
    simp only [SweepEvent.regionStep]
    split
    · exact h
    · exact h
  | cup p V =>
    simp only [SweepEvent.regionStep]
    split
    · exact h
    · exact h
  | cap p =>
    simp only [SweepEvent.regionStep]
    split
    · split
      · exact h
      · show (if r.name a = _ then _ else r.name a) = if r.name b = _ then _ else r.name b
        rw [h]
    · exact h

/-- An event does not lower the number of caps that joined a region to itself. -/
theorem SweepEvent.selfMerges_le_regionStep (e : SweepEvent C)
    (x : List (LinkStrand C) × LinkState C) (r : RegionState) :
    r.selfMerges ≤ (e.regionStep x r).selfMerges := by
  cases e with
  | cross p o =>
    simp only [SweepEvent.regionStep]
    split <;> exact le_rfl
  | curl p o =>
    simp only [SweepEvent.regionStep]
    split <;> exact le_rfl
  | cup p V =>
    simp only [SweepEvent.regionStep]
    split <;> exact le_rfl
  | cap p =>
    simp only [SweepEvent.regionStep]
    split
    · split
      · exact Nat.le_succ _
      · exact le_rfl
    · exact le_rfl

/-- The number of arcs only grows. -/
theorem fresh_le_drawAll (es : List (SweepEvent C)) (x : List (LinkStrand C) × LinkState C) :
    x.2.fresh ≤ (drawAll es x).2.fresh := by
  induction es generalizing x with
  | nil => exact le_rfl
  | cons e es ih => exact (e.fresh_le_draw x).trans (ih (e.draw x))

/-- Arcs known under one number stay so. -/
theorem name_drawAll_eq (es : List (SweepEvent C)) (x : List (LinkStrand C) × LinkState C)
    {a b : ℕ} (h : x.2.name a = x.2.name b) :
    (drawAll es x).2.name a = (drawAll es x).2.name b := by
  induction es generalizing x with
  | nil => exact h
  | cons e es ih => exact ih (e.draw x) (e.name_draw_eq x h)

/-- Crossings are only added, at the end of the list. -/
theorem crossings_drawAll_prefix (es : List (SweepEvent C))
    (x : List (LinkStrand C) × LinkState C) :
    x.2.crossings <+: (drawAll es x).2.crossings := by
  induction es generalizing x with
  | nil => exact List.prefix_refl _
  | cons e es ih => exact (e.crossings_draw_prefix x).trans (ih (e.draw x))

/-- The number of regions only grows. -/
theorem fresh_le_regionRun (es : List (SweepEvent C)) (x : List (LinkStrand C) × LinkState C)
    (r : RegionState) : r.fresh ≤ (regionRun es x r).fresh := by
  induction es generalizing x r with
  | nil => exact le_rfl
  | cons e es ih => exact (e.fresh_le_regionStep x r).trans (ih (e.draw x) (e.regionStep x r))

/-- Regions known under one number stay so. -/
theorem name_regionRun_eq (es : List (SweepEvent C)) (x : List (LinkStrand C) × LinkState C)
    (r : RegionState) {a b : ℕ} (h : r.name a = r.name b) :
    (regionRun es x r).name a = (regionRun es x r).name b := by
  induction es generalizing x r with
  | nil => exact h
  | cons e es ih => exact ih (e.draw x) (e.regionStep x r) (e.name_regionStep_eq x r h)

/-- The number of caps that joined a region to itself only grows. -/
theorem selfMerges_le_regionRun (es : List (SweepEvent C))
    (x : List (LinkStrand C) × LinkState C) (r : RegionState) :
    r.selfMerges ≤ (regionRun es x r).selfMerges := by
  induction es generalizing x r with
  | nil => exact le_rfl
  | cons e es ih =>
    exact (e.selfMerges_le_regionStep x r).trans (ih (e.draw x) (e.regionStep x r))

end RibbonDiagramB
