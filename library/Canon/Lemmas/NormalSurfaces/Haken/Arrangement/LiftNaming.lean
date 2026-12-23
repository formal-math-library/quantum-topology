/-
The lifted naming of the lifted gluing.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.CurveTraces
import Canon.Lemmas.NormalSurfaces.Haken.LiftGluing

/-!
# Lifted namings

A naming of coordinates names the cells of the lifted coordinates, each as the cell below it.  So
the heights, the traces, their steps and their twins lie over those below.

## Main definitions

* `NormalSurfaces.Haken.Naming.lift`: the lifted naming.
* `NormalSurfaces.Haken.flagBelow`: the flag below a flag of the lift.

## Main results

* `NormalSurfaces.Haken.Naming.isTrace_lift`, `Naming.isRegion_lift`: traces and regions.
* `NormalSurfaces.Haken.Naming.traceStep_below`, `Naming.patchSetoid_below`: steps.
* `NormalSurfaces.Haken.Naming.twin_below`: twins.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ}

/-- The flag below a flag of the lift. -/
def flagBelow (ψ : CellFlag (liftCoordinates G x)) : CellFlag x :=
  ⟨ψ.tetrahedron.1, ψ.face, ψ.corner, ψ.far, ψ.index, ψ.face_ne_corner, ψ.face_ne_far,
    ψ.corner_ne_far, ψ.index_lt⟩

omit [Group G] in
/-- Reading the flag at a point below. -/
theorem flagBelow_flagAt (o : OrientedEdge (τ × G)) (c : Fin 4) (hca : c ≠ o.1.2.1)
    (hcb : c ≠ o.1.2.2) (i : ℕ) (hi : i < edgeCount (liftCoordinates G x) o) :
    flagBelow (flagAt (liftCoordinates G x) o c hca hcb i hi) =
      flagAt x ⟨(o.1.1.1, o.1.2), o.2⟩ c hca hcb i hi := by
  by_cases hp : i < arcSum x (o.1.1.1, c) o.1.2.1
  · rw [flagAt_of_lt (x := x) ⟨(o.1.1.1, o.1.2), o.2⟩ c hca hcb i hi hp,
      flagAt_of_lt (x := liftCoordinates G x) o c hca hcb i hi hp]
    rfl
  · obtain ⟨_, e⟩ := flagAt_of_not_lt (x := x) ⟨(o.1.1.1, o.1.2), o.2⟩ c hca hcb i hi hp
    obtain ⟨_, e'⟩ := flagAt_of_not_lt (x := liftCoordinates G x) o c hca hcb i hi hp
    rw [e, e']
    rfl

omit [Group G] in
/-- The change of the face goes below. -/
theorem flagBelow_sideFlip (ψ : CellFlag (liftCoordinates G x)) :
    flagBelow ψ.sideFlip = (flagBelow ψ).sideFlip :=
  flagBelow_flagAt ψ.edge _ _ _ ψ.index ψ.index_lt_edgeCount

omit [Group G] in
/-- The names along an edge of a copy. -/
theorem edgeStack_comp_flagBelow (m : CellFlag x → Bool) (o : OrientedEdge (τ × G)) (c : Fin 4)
    (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2) (i : ℕ) :
    edgeStack (m ∘ flagBelow) o c hca hcb i = edgeStack m ⟨(o.1.1.1, o.1.2), o.2⟩ c hca hcb i := by
  unfold edgeStack
  by_cases h : i < edgeCount (liftCoordinates G x) o
  · rw [dif_pos h, dif_pos (show i < edgeCount x ⟨(o.1.1.1, o.1.2), o.2⟩ from h)]
    exact congrArg m (flagBelow_flagAt o c hca hcb i h)
  · rw [dif_neg h, dif_neg (show ¬ i < edgeCount x ⟨(o.1.1.1, o.1.2), o.2⟩ from h)]

omit [Group G] in
/-- A height is that below. -/
theorem flagHeight_comp_flagBelow (m : CellFlag x → Bool) (ψ : CellFlag (liftCoordinates G x)) :
    flagHeight (m ∘ flagBelow) ψ = flagHeight m (flagBelow ψ) :=
  stackHeight_congr fun i _ =>
    edgeStack_comp_flagBelow m ψ.edge ψ.face ψ.face_ne_corner ψ.face_ne_far i

namespace Naming

variable {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
  (hκ : ∀ f, κ f * κ (g.partner f) = 1) (N : Naming g hx)

/-- The lifted naming: every cell as the one below it. -/
def lift : Naming (liftGluing g κ hκ) (lift_matching hκ hx) where
  piece := N.piece ∘ flagBelow
  arc := N.arc ∘ flagBelow
  point := N.point ∘ flagBelow
  piece_endFlip ψ := N.piece_endFlip (flagBelow ψ)
  piece_sideFlip ψ :=
    (congrArg N.piece (flagBelow_sideFlip ψ)).trans (N.piece_sideFlip (flagBelow ψ))
  arc_endFlip ψ := N.arc_endFlip (flagBelow ψ)
  arc_sheetFlip ψ := N.arc_sheetFlip (flagBelow ψ)
  point_sideFlip ψ :=
    (congrArg N.point (flagBelow_sideFlip ψ)).trans (N.point_sideFlip (flagBelow ψ))
  point_sheetFlip ψ := N.point_sheetFlip (flagBelow ψ)
  balance_corner t a b e hab hae hbe := N.balance_corner t.1 a b e hab hae hbe
  balance_edge o c hca hcb := by
    have h := N.balance_edge ⟨(o.1.1.1, o.1.2), o.2⟩ c hca hcb
    rw [count_congr fun i _ => edgeStack_comp_flagBelow N.arc o c hca hcb i,
      count_congr fun i _ => edgeStack_comp_flagBelow N.point o c hca hcb i]
    exact h

/-- The names of the lift. -/
theorem flagHeight_names_lift (s : Fin 3) (ψ : CellFlag (liftCoordinates G x)) :
    flagHeight ((N.lift hκ).names s) ψ = flagHeight (N.names s) (flagBelow ψ) := by
  fin_cases s <;> exact flagHeight_comp_flagBelow _ ψ

/-- The total of the lift. -/
theorem total_lift (ψ : CellFlag (liftCoordinates G x)) :
    (N.lift hκ).total ψ = N.total (flagBelow ψ) :=
  count_congr fun i _ =>
    edgeStack_comp_flagBelow N.point ψ.edge ψ.face ψ.face_ne_corner ψ.face_ne_far i

/-- **Regions lie over regions.** -/
theorem isRegion_lift (ψ : CellFlag (liftCoordinates G x)) (h : ℕ) :
    (N.lift hκ).IsRegion ψ h ↔ N.IsRegion (flagBelow ψ) h := by
  simp only [IsRegion, N.flagHeight_names_lift hκ]

/-- **Traces lie over traces.** -/
theorem isTrace_lift (ψ : CellFlag (liftCoordinates G x)) (h : ℕ) :
    (N.lift hκ).IsTrace ψ h ↔ N.IsTrace (flagBelow ψ) h := by
  simp only [IsTrace, N.flagHeight_names_lift hκ]

/-- Sides are surrounded as below. -/
theorem surrounds_lift (a b : Fin 3) (ψ : CellFlag (liftCoordinates G x)) (h : ℕ) :
    Surrounds ψ ((N.lift hκ).names a) ((N.lift hκ).names b) h ↔
      Surrounds (flagBelow ψ) (N.names a) (N.names b) h := by
  simp only [Surrounds, N.flagHeight_names_lift hκ]

/-- Sides are crossed as below. -/
theorem crossesSide_lift (a b : Fin 3) (ψ : CellFlag (liftCoordinates G x)) (h : ℕ) :
    CrossesSide ψ ((N.lift hκ).names a) ((N.lift hκ).names b) h ↔
      CrossesSide (flagBelow ψ) (N.names a) (N.names b) h := by
  simp only [CrossesSide, N.flagHeight_names_lift hκ]

omit [Group G] hκ N in
/-- Heights read across the change of the face, below. -/
theorem sideHeight_flagBelow (ψ : CellFlag (liftCoordinates G x)) (Y h : ℕ) :
    sideHeight ψ Y h = sideHeight (flagBelow ψ) Y h ∧
      traceHeight ψ Y h = traceHeight (flagBelow ψ) Y h := by
  simp only [sideHeight, traceHeight,
    show ψ.sideFlip.corner = (flagBelow ψ).sideFlip.corner from
      congrArg CellFlag.corner (flagBelow_sideFlip ψ),
    show ψ.corner = (flagBelow ψ).corner from rfl, and_self]

/-- **Steps of regions lie over steps.** -/
theorem patchSetoid_below {p q : CellFlag (liftCoordinates G x) × ℕ}
    (h : (N.lift hκ).patchSetoid p q) :
    N.patchSetoid (flagBelow p.1, p.2) (flagBelow q.1, q.2) := by
  induction h with
  | rel p q h =>
    refine Relation.EqvGen.rel _ _ ?_
    rcases h with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩
    · exact Or.inl ⟨(N.surrounds_lift hκ 0 1 p.1 p.2).1 hs, rfl⟩
    · refine Or.inr (Or.inl ⟨(N.surrounds_lift hκ 0 2 p.1 p.2).1 hs, ?_⟩)
      rw [← flagBelow_sideFlip, ← N.total_lift hκ, ← (sideHeight_flagBelow p.1 _ p.2).1]
    · exact Or.inr (Or.inr ⟨(N.surrounds_lift hκ 1 2 p.1 p.2).1 hs, rfl⟩)
  | refl p => exact Setoid.refl' _ _
  | symm p q _ ih => exact Setoid.symm' _ ih
  | trans p q r _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- **Steps of traces lie over steps.** -/
theorem traceStep_below {p q : CellFlag (liftCoordinates G x) × ℕ}
    (h : (N.lift hκ).TraceStep p q) :
    N.TraceStep (flagBelow p.1, p.2) (flagBelow q.1, q.2) := by
  rcases h with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩
  · exact Or.inl ⟨(N.crossesSide_lift hκ 0 1 p.1 p.2).1 hs, rfl⟩
  · refine Or.inr (Or.inl ⟨(N.crossesSide_lift hκ 0 2 p.1 p.2).1 hs, ?_⟩)
    rw [← flagBelow_sideFlip, ← N.total_lift hκ, ← (sideHeight_flagBelow p.1 _ p.2).2]
  · exact Or.inr (Or.inr ⟨(N.crossesSide_lift hκ 1 2 p.1 p.2).1 hs, rfl⟩)

/-- **Twins lie over twins.** -/
theorem twin_below (p : CellFlag (liftCoordinates G x) × ℕ) :
    (flagBelow ((N.lift hκ).twin p).1, ((N.lift hκ).twin p).2) =
      N.twin (flagBelow p.1, p.2) := by
  obtain ⟨ψ, j⟩ := p
  unfold twin
  by_cases hj : j % 2 = 0
  · simp only [if_pos hj]
    by_cases hi : ψ.index + 1 < edgeCount (liftCoordinates G x) ψ.edge
    · rw [dif_pos hi,
        dif_pos (show (flagBelow ψ).index + 1 < edgeCount x (flagBelow ψ).edge from hi)]
      refine Prod.ext ?_ ?_
      · exact flagBelow_flagAt ψ.edge ψ.face ψ.face_ne_corner ψ.face_ne_far (ψ.index + 1) hi
      · simp only [upperTwin, N.total_lift hκ]
        rfl
    · rw [dif_neg hi, dif_neg (show ¬ (flagBelow ψ).index + 1 < edgeCount x (flagBelow ψ).edge
        from hi)]
  · simp only [if_neg hj]
    rfl

end Naming

end NormalSurfaces.Haken
