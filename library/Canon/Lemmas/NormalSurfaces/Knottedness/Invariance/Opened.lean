/-
The invariants of a stage opened along glued regions, before its bridges are truncated.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Marks
import Canon.Lemmas.NormalSurfaces.Knottedness.Purge
import Canon.Lemmas.NormalSurfaces.Knottedness.SteadyLinks
import Canon.Lemmas.NormalSurfaces.Knottedness.TruncateCells

/-!
# Opened stages

When glued regions of a stage become lakes, some bridges come into the boundary and are steady no
longer. What survives is stated corner by corner: the marks at a corner without glued region go
on there, and at a corner with one glued region they go on at the corner glued to it. Truncating
the opened bridges with marked seams gives back the invariants of a stage.

## Main definitions

* `PatternedComplex.seamValue`: whether the marks go on along the edge opposite a glued dart.
* `PatternedComplex.IsOpenedStage`: what holds between ungluing and truncation.

## Main results

* `PatternedComplex.IsOpenedStage.invariants_truncateSeamed`: truncation restores the invariants.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable (C : PatternedComplex)

/-- At a glued dart: whether another region at its tail is glued or the edge between the other two
regions is marked. -/
def seamValue (d : Fin C.size) : Bool :=
  decide (C.kind (C.rot d) = .glued) || decide (C.kind (C.rot (C.rot d)) = .glued) ||
    C.mark (C.rot d)

/-- A stage opened along glued regions: its bridges in the boundary are still to be truncated. -/
structure IsOpenedStage : Prop where
  /-- The cells are balls. -/
  spherical : C.IsSpherical
  /-- Every corner of a cell is on a lake or a cap. -/
  capped : C.IsVertexCapped
  /-- No edge has one region on both sides. -/
  bridgeless : C.IsBridgeless
  /-- The pattern runs along seams only. -/
  marksOnSeams : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake
  /-- No lake meets a cap inside a cell. -/
  separateSeams : ∀ d, C.kind d = .lake → C.kind (C.flip d) ≠ .cap
  /-- The truncation of the opened bridges makes the bridges steady. -/
  kind_flip_glue : ∀ d, C.kind d = .glued →
    (if C.openBridge (C.glue d) = true then RegionKind.lake else C.kind (C.flip (C.glue d))) =
      if C.openBridge d = true then RegionKind.lake else C.kind (C.flip d)
  /-- An opened bridge ends at lakes. -/
  kind_third : ∀ d, C.openBridge d = true → C.kind (C.rot (C.rot d)) = .lake
  /-- The marks go on at a corner without glued region. -/
  mark_corner : ∀ d, C.mark d = true → C.kind (C.rot (C.rot d)) ≠ .glued →
    C.mark (C.rot d) = true ∨ C.mark (C.rot (C.rot d)) = true
  /-- The marks go on across the glued regions. -/
  mark_across : ∀ d, C.kind d = .glued → C.seamValue (C.next (C.glue d)) = C.seamValue d

variable {C}

/-- Some other region at the tail is glued exactly when it is so across a glued region. -/
theorem HasSteadyBridges.kind_rot_rot_next_glue (hs : C.HasSteadyBridges) {d : Fin C.size}
    (hd : C.kind d = .glued) :
    C.kind (C.rot (C.rot (C.next (C.glue d)))) = C.kind (C.rot d) := by
  rw [next_apply, C.rot_rot_rot, hs d hd, kind_rot]

/-- The third region at a tail lies beyond the rotated one across a glued region. -/
theorem HasSteadyBridges.kind_rot_next_glue (hs : C.HasSteadyBridges) {d : Fin C.size}
    (hd : C.kind d = .glued) :
    C.kind (C.rot (C.next (C.glue d))) = C.kind (C.rot (C.rot d)) := by
  have h := hs.kind_rot_rot_next_glue (kind_next_glue hd)
  rw [next_glue_next_glue hd] at h
  exact h.symm

section Truncate

variable {E : Fin C.size → Bool} (hE : C.IsTruncatable E)

/-- The next dart at a tail of the seamed truncation, in names. -/
theorem truncateSeamed_rot (u : C.TruncDart E) :
    (C.truncateSeamed hE).rot (truncEquiv E u) = truncEquiv E (truncNext hE (truncFlip u)) :=
  truncate_rot hE u

/-- The flip of the seamed truncation, in names. -/
theorem truncateSeamed_flip (u : C.TruncDart E) :
    (C.truncateSeamed hE).flip (truncEquiv E u) = truncEquiv E (truncFlip u) :=
  truncate_flip hE u

/-- The kinds of the seamed truncation, in names. -/
theorem truncateSeamed_kind (u : C.TruncDart E) :
    (C.truncateSeamed hE).kind (truncEquiv E u) = truncKind u :=
  truncate_kind hE u

/-- The gluing of the seamed truncation, in names. -/
theorem truncateSeamed_glue (u : C.TruncDart E) :
    (C.truncateSeamed hE).glue (truncEquiv E u) = truncEquiv E (truncGlue u) :=
  truncate_glue hE u

/-- The next dart along a rim of the seamed truncation, in names. -/
theorem truncateSeamed_next (u : C.TruncDart E) :
    (C.truncateSeamed hE).next (truncEquiv E u) = truncEquiv E (truncNext hE u) :=
  truncate_next hE u

end Truncate

namespace IsOpenedStage

variable (hC : C.IsOpenedStage) (hE : C.IsTruncatable C.openBridge)
include hC hE

/-- **Truncation makes the bridges steady.** -/
theorem hasSteadyBridges_truncateSeamed : (C.truncateSeamed hE).HasSteadyBridges :=
  fun _ hd => truncate_kind_flip_glue hE hC.kind_flip_glue hd

/-- After truncation no lake meets a cap inside a cell. -/
theorem kind_flip_truncateSeamed {d : Fin (C.truncateSeamed hE).size}
    (hd : (C.truncateSeamed hE).kind d = .lake) :
    (C.truncateSeamed hE).kind ((C.truncateSeamed hE).flip d) ≠ .cap := by
  obtain ⟨u, rfl⟩ := (truncEquiv C.openBridge).surjective d
  rw [truncateSeamed_kind] at hd
  rw [truncateSeamed_flip, truncateSeamed_kind]
  rcases u with x | e | e | e
  · simp only [truncKind] at hd
    by_cases h : C.openBridge x = true
    · simp [hE.kind x h] at hd
    · simpa [truncFlip, h, truncKind] using hC.separateSeams x hd
  · simp [truncFlip, truncKind, hE.kind e.1 e.2]
  · simp [truncFlip, truncKind, hC.kind_third e.1 e.2]
  · simp [truncFlip, truncKind]

/-- After truncation the pattern runs along seams only. -/
theorem marksOnSeams_truncateSeamed {d : Fin (C.truncateSeamed hE).size}
    (hd : (C.truncateSeamed hE).mark d = true) :
    (C.truncateSeamed hE).kind d = .lake ∧
      (C.truncateSeamed hE).kind ((C.truncateSeamed hE).flip d) = .lake := by
  obtain ⟨u, rfl⟩ := (truncEquiv C.openBridge).surjective d
  rw [truncateSeamed_mark] at hd
  rw [truncateSeamed_flip, truncateSeamed_kind, truncateSeamed_kind]
  rcases u with x | e | e | e <;> simp only [truncSeamMark] at hd
  · by_cases h : C.openBridge x = true
    · simp [hE.mark x h] at hd
    · simpa [truncFlip, h, truncKind] using hC.marksOnSeams x hd
  · simp at hd
  · simpa [truncFlip, truncKind] using hd
  · simpa [truncFlip, truncKind] using hd

/-- After truncation the marks go on at the corners without glued region. -/
theorem mark_corner_truncateSeamed {d : Fin (C.truncateSeamed hE).size}
    (hd : (C.truncateSeamed hE).mark d = true)
    (hk : (C.truncateSeamed hE).kind
      ((C.truncateSeamed hE).rot ((C.truncateSeamed hE).rot d)) ≠ .glued) :
    (C.truncateSeamed hE).mark ((C.truncateSeamed hE).rot d) = true ∨
      (C.truncateSeamed hE).mark ((C.truncateSeamed hE).rot ((C.truncateSeamed hE).rot d)) =
        true := by
  obtain ⟨u, rfl⟩ := (truncEquiv C.openBridge).surjective d
  rw [truncateSeamed_mark] at hd
  simp only [truncateSeamed_rot, truncateSeamed_kind, truncateSeamed_mark] at hk ⊢
  rcases u with x | e | e | e <;> simp only [truncSeamMark] at hd
  · obtain ⟨h1, h2⟩ := hC.marksOnSeams x hd
    rw [← kind_rot] at h2
    have hx : ¬ C.openBridge x = true := fun h => by simp [hE.kind x h] at h1
    have hx1 : ¬ C.openBridge (C.rot x) = true := fun h => by simp [hE.kind _ h] at h2
    rw [truncNext_truncFlip_old hE hx] at hk ⊢
    by_cases hx2 : C.openBridge (C.rot (C.rot x)) = true
    · rw [dif_pos hx2]
      exact Or.inl (by simp [truncSeamMark, C.rot_rot_rot, h2])
    · rw [dif_neg hx2] at hk ⊢
      rw [truncNext_truncFlip_old hE hx1,
        dif_neg (show ¬ C.openBridge (C.rot (C.rot (C.rot x))) = true by rwa [C.rot_rot_rot])]
        at hk ⊢
      exact hC.mark_corner x hd hk
  · simp at hd
  · rw [show truncNext hE (truncFlip (.across e)) = .old (C.rot (C.rot e.1)) from rfl,
      truncNext_truncFlip_old hE (hE.rot_rot_false e.2)] at hk
    rw [dif_neg (show ¬ C.openBridge (C.rot (C.rot (C.rot (C.rot e.1)))) = true by
      rw [C.rot_rot_rot]; exact hE.rot_false e.2)] at hk
    simp [truncKind, C.rot_rot_rot, hE.kind e.1 e.2] at hk
  · rw [show truncNext hE (truncFlip (.back e)) = .side ⟨C.flip e.1, (hE.flip _).trans e.2⟩
      from rfl] at hk
    simp only [truncFlip, truncNext, next_flip] at hk
    rw [dif_neg (hE.rot_rot_false e.2)] at hk
    refine absurd ?_ hk
    show C.kind (C.rot e.1) = .glued
    rw [kind_rot, hE.kind _ ((hE.flip _).trans e.2)]

/-- At an old glued dart truncation keeps the seam value. -/
theorem seamValue_truncateSeamed {d : Fin C.size} (hd : C.kind d = .glued) :
    (C.truncateSeamed hE).seamValue (truncEquiv C.openBridge (.old d)) = C.seamValue d := by
  simp only [seamValue, truncateSeamed_rot, truncateSeamed_kind, truncateSeamed_mark]
  by_cases h : C.openBridge d = true
  · have hr : C.kind (C.rot d) = .glued := by
      rw [kind_rot, hE.kind _ ((hE.flip _).trans h)]
    simp [truncFlip, h, truncNext, truncKind, truncSeamMark, hr, hC.kind_third d h]
  rw [truncNext_truncFlip_old hE h]
  by_cases h₂ : C.openBridge (C.rot (C.rot d)) = true
  · have h3 := hC.kind_third _ h₂
    rw [C.rot_rot_rot] at h3
    simp [truncFlip, h₂, truncSeamMark, truncKind, hE.kind _ h₂, C.rot_rot_rot, h3]
  rw [dif_neg h₂]
  have h₁ : ¬ C.openBridge (C.rot d) = true := fun h₁ =>
    hE.third _ h₁ (by rw [C.rot_rot_rot]; exact hd)
  rw [truncNext_truncFlip_old hE h₁,
    dif_neg (show ¬ C.openBridge (C.rot (C.rot (C.rot d))) = true by rwa [C.rot_rot_rot])]
  rfl

/-- **The marks of the truncated stage have no loose ends.** -/
theorem hasClosedMarks_truncateSeamed : (C.truncateSeamed hE).HasClosedMarks := by
  have hs := hC.hasSteadyBridges_truncateSeamed hE
  refine (hs.hasClosedMarks_iff (fun d => hC.marksOnSeams_truncateSeamed hE)
    fun d => hC.kind_flip_truncateSeamed hE).2
    ⟨fun d hd hk => hC.mark_corner_truncateSeamed hE hd (by simp [hk]), fun d hd h₁ h₂ hm => ?_⟩
  have hv : ∀ z, (C.truncateSeamed hE).kind ((C.truncateSeamed hE).flip z) = .lake →
      (C.truncateSeamed hE).kind ((C.truncateSeamed hE).rot ((C.truncateSeamed hE).rot z)) =
        .lake →
      (C.truncateSeamed hE).seamValue z =
        (C.truncateSeamed hE).mark ((C.truncateSeamed hE).rot z) := fun z g₁ g₂ => by
    simp [seamValue, kind_rot, g₁, g₂]
  obtain ⟨g₁, g₂⟩ := hs.kinds_next_glue hd h₁ h₂
  rw [← hv _ g₁ g₂]
  rw [← hv _ h₁ h₂] at hm
  refine Eq.trans ?_ hm
  obtain ⟨u, rfl⟩ := (truncEquiv C.openBridge).surjective d
  rw [truncateSeamed_kind] at hd
  rw [truncateSeamed_glue, truncateSeamed_next]
  rcases u with x | e | e | e
  · simp only [truncKind] at hd
    simp only [truncGlue]
    rw [truncNext_old_of_glued hE (by rw [C.kind_glue, hd]),
      hC.seamValue_truncateSeamed hE hd,
      hC.seamValue_truncateSeamed hE (kind_next_glue hd)]
    exact hC.mark_across x hd
  · simp [truncKind] at hd
  · simp [truncKind] at hd
  · exact absurd hd (hE.third e.1 e.2)

/-- **Truncation of an opened stage restores the invariants of the stages.** -/
theorem invariants_truncateSeamed :
    (C.truncateSeamed hE).IsSpherical ∧ (C.truncateSeamed hE).IsVertexCapped ∧
      (C.truncateSeamed hE).IsBridgeless ∧ (C.truncateSeamed hE).HasSteadyBridges ∧
      (C.truncateSeamed hE).HasSeparateCaps ∧ (C.truncateSeamed hE).HasRegularVertices ∧
      (C.truncateSeamed hE).HasDiscLinks ∧
      (∀ d, (C.truncateSeamed hE).mark d = true → (C.truncateSeamed hE).kind d = .lake ∧
        (C.truncateSeamed hE).kind ((C.truncateSeamed hE).flip d) = .lake) ∧
      (C.truncateSeamed hE).HasClosedMarks := by
  have hs := hC.hasSteadyBridges_truncateSeamed hE
  have hc : (C.truncateSeamed hE).IsVertexCapped := hC.capped.truncate hE
  exact ⟨hC.spherical.truncate hE, hc, hC.bridgeless.truncate hE, hs,
    hs.hasSeparateCaps fun d => hC.kind_flip_truncateSeamed hE, hs.hasRegularVertices hc,
    hs.hasDiscLinks hc, fun d => hC.marksOnSeams_truncateSeamed hE,
    hC.hasClosedMarks_truncateSeamed hE⟩

end IsOpenedStage

end NormalSurfaces.Knottedness.PatternedComplex
