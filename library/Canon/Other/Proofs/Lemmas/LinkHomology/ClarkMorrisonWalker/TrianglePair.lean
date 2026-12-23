import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleCount
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleEnds
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StrandPoints
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.MoveMaps

/-!
# Seams between states of two triangles

Two diagrams agree off a triangle in each, along a bijection of their slots. Seams given at the
corners by a pairing of the marks of a pair of local states, and vertical elsewhere, pair the
marks of two states that agree off the triangles.

## Main definitions

* `ClarkMorrisonWalker.IsFramedPair`: two such states;
* `IsFramedPair.liftMate`: the seams.
-/

noncomputable section

open scoped Classical

namespace Canon.UnorientedVirtualTangleDiagram.Triangle

/-- The pairing takes marks to marks, entries to exits, and back. -/
def Frame.IsMarkPairing (F : Frame) (π : Pair) (μ : Mark → Mark) : Prop :=
  ∀ m, F.IsMark π m →
    F.IsMark π (μ m) ∧ Frame.isEntry (μ m) = !Frame.isEntry m ∧ μ (μ m) = m

theorem Frame.isMarkPairing_mate (F : Frame) (i : Fin 7) :
    F.IsMarkPairing (Pair.ofMove i) (F.mate (Pair.ofMove i)) := fun m hm =>
  have h := F.mate_spec i m hm
  ⟨h.1.1, h.1.2.1, h.2⟩

theorem Frame.isMarkPairing_vertical (F : Frame) (π : Pair) :
    F.IsMarkPairing π.still vertical := fun m hm => by
  obtain ⟨h, k, t⟩ := m
  refine ⟨?_, by cases h <;> cases t <;> rfl, by simp [vertical]⟩
  revert hm
  simp only [Frame.IsMark, Frame.IsDisoriented, vertical, Pair.still]
  cases h <;> simp [Pair.state]

/-- The mark at a side read back. -/
theorem Frame.sideMark_markSide (F : Frame) (π : Pair) (m : Mark) (b : Bool) :
    F.sideMark π (F.markSide π m b) = some (m, b) :=
  (by decide +kernel : ∀ (F : Frame) (s : Bool) (m : Mark) (b : Bool),
    F.sideMark ⟨s, fun _ => false, fun _ => false⟩
      (F.markSide ⟨s, fun _ => false, fun _ => false⟩ m b) = some (m, b)) F π.slid m b

end Canon.UnorientedVirtualTangleDiagram.Triangle

namespace Canon.ClarkMorrisonWalker

open LinkHomology UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle
open Function Sum

variable (D D' : LinkDiagram) (B : Finset (Fin D.numCrossings))
  (B' : Finset (Fin D'.numCrossings)) (F : Frame) (π : Pair)
  (v : Fin 3 ↪ Fin D.numCrossings) (base : Fin 3 → Fin 4)
  (v' : Fin 3 ↪ Fin D'.numCrossings) (base' : Fin 3 → Fin 4)
  (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
  (G : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4)

/-- Two triangles read by one frame, with states that agree off them along a bijection of the
slots. -/
structure IsFramedPair : Prop where
  /-- The first triangle. -/
  lower : IsFramedEnd D B F π false v base
  /-- The second triangle. -/
  upper : IsFramedEnd D' B' F π true v' base'
  /-- The bijection of crossings carries corners to corners. -/
  corner_iff : ∀ c, (∃ k, v' k = e c) ↔ ∃ k, v k = c
  /-- Edges are kept. -/
  map_edge : ∀ x, G (D.edge x) = D'.edge (G x)
  /-- The slots at the corners go across. -/
  map_corner : ∀ x, G (cornerSlot F.clockwise v base x) =
    cornerSlot F.clockwise v' base' (π.across x)
  /-- The other slots follow their crossings. -/
  map_outer : ∀ c r, (∀ k, v k ≠ c) → G (c, r) = (e c, r)
  /-- Signs are kept off the corners. -/
  isPositive_eq : ∀ c, (∀ k, v k ≠ c) → D'.isPositive (e c) = D.isPositive c
  /-- The states agree off the corners. -/
  isDisorientedAt_iff : ∀ c, (∀ k, v k ≠ c) →
    (IsDisorientedAt D' B' (e c) ↔ IsDisorientedAt D B c)

variable {D D' B B' F π v base v' base' e G}

namespace IsFramedPair

variable (hP : IsFramedPair D D' B B' F π v base v' base' e G)
include hP

/-- The mark of a diagram at a mark of a corner. -/
def liftedMark : {m : Mark // F.IsMark π m} → StateMark D B ⊕ StateMark D' B'
  | ⟨(false, k, t), hm⟩ => inl (⟨v k, (hP.lower.isDisorientedAt_iff k).2 hm⟩, t)
  | ⟨(true, k, t), hm⟩ => inr (⟨v' k, (hP.upper.isDisorientedAt_iff k).2 hm⟩, t)

theorem liftedMark_injective : Injective hP.liftedMark := by
  rintro ⟨⟨_ | _, k, t⟩, hm⟩ ⟨⟨_ | _, k', t'⟩, hm'⟩ h <;> simp [liftedMark] at h ⊢
  · exact h
  · exact h

theorem corner_false {m : StateMark D B} {k : Fin 3} (hk : v k = m.1.1) :
    ∃ hm : F.IsMark π (false, k, m.2), hP.liftedMark ⟨_, hm⟩ = inl m := by
  refine ⟨(hP.lower.isDisorientedAt_iff k).1 (hk ▸ m.1.2), ?_⟩
  simp [liftedMark, hk]

theorem corner_true {m : StateMark D' B'} {k : Fin 3} (hk : v' k = m.1.1) :
    ∃ hm : F.IsMark π (true, k, m.2), hP.liftedMark ⟨_, hm⟩ = inr m := by
  refine ⟨(hP.upper.isDisorientedAt_iff k).1 (hk ▸ m.1.2), ?_⟩
  simp [liftedMark, hk]

/-- A crossing off the corners goes to one off the corners. -/
theorem forall_ne_map {c : Fin D.numCrossings} (hc : ∀ k, v k ≠ c) (k : Fin 3) : v' k ≠ e c :=
  fun h => ((hP.corner_iff c).1 ⟨k, h⟩).elim hc

theorem forall_ne_symm {c : Fin D'.numCrossings} (hc : ∀ k, v' k ≠ c) (k : Fin 3) :
    v k ≠ e.symm c := fun h => by
  obtain ⟨k', hk'⟩ := (hP.corner_iff (e.symm c)).2 ⟨k, h⟩
  exact hc k' (hk'.trans (e.apply_symm_apply c))

/-- Every mark is one at a corner or lies off the corners. -/
theorem mark_cases (z : StateMark D B ⊕ StateMark D' B') :
    (∃ m, hP.liftedMark m = z) ∨ (∃ m : StateMark D B, z = inl m ∧ ∀ k, v k ≠ m.1.1) ∨
      ∃ m : StateMark D' B', z = inr m ∧ ∀ k, v' k ≠ m.1.1 := by
  rcases z with m | m
  · by_cases hm : ∃ k, v k = m.1.1
    · exact .inl ⟨_, (hP.corner_false hm.choose_spec).choose_spec⟩
    · exact .inr (.inl ⟨m, rfl, not_exists.1 hm⟩)
  · by_cases hm : ∃ k, v' k = m.1.1
    · exact .inl ⟨_, (hP.corner_true hm.choose_spec).choose_spec⟩
    · exact .inr (.inr ⟨m, rfl, not_exists.1 hm⟩)

/-- A sink at the lower end is an entry, as is a source at the upper end. -/
theorem isEntry_liftedMark (m : {m : Mark // F.IsMark π m}) :
    ClarkMorrisonWalker.isEntry (disorientedSmoothing D B) (disorientedSmoothing D' B')
      (hP.liftedMark m) = Frame.isEntry m.1 := by
  obtain ⟨⟨_ | _, k, t⟩, hm⟩ := m <;>
    simp [liftedMark, ClarkMorrisonWalker.isEntry, Frame.isEntry, disorientedSmoothing]

variable {μ : Mark → Mark} (hμ : F.IsMarkPairing π μ)

/-- The seams: as `μ` says at the corners and vertical elsewhere. -/
def liftMate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B' :=
  Function.extend hP.liftedMark (fun m => hP.liftedMark ⟨μ m.1, (hμ m.1 m.2).1⟩)
    (crossingMate e B B')

theorem liftMate_liftedMark (m : {m : Mark // F.IsMark π m}) :
    hP.liftMate hμ (hP.liftedMark m) = hP.liftedMark ⟨μ m.1, (hμ m.1 m.2).1⟩ :=
  hP.liftedMark_injective.extend_apply _ _ m

theorem liftMate_inl {m : StateMark D B} (hm : ∀ k, v k ≠ m.1.1) :
    hP.liftMate hμ (inl m) = inr (⟨e m.1.1, (hP.isDisorientedAt_iff _ hm).2 m.1.2⟩, m.2) := by
  rw [liftMate, Function.extend_apply']
  · exact dif_pos ((hP.isDisorientedAt_iff _ hm).2 m.1.2)
  · rintro ⟨⟨⟨_ | _, k, t⟩, hk⟩, h⟩ <;> simp [liftedMark] at h
    exact hm k (congrArg (fun x => x.1.1) h)

theorem liftMate_inr {m : StateMark D' B'} (hm : ∀ k, v' k ≠ m.1.1) :
    hP.liftMate hμ (inr m) = inl (⟨e.symm m.1.1, (hP.isDisorientedAt_iff _
      (hP.forall_ne_symm hm)).1 (by simpa using m.1.2)⟩, m.2) := by
  rw [liftMate, Function.extend_apply']
  · exact dif_pos ((hP.isDisorientedAt_iff _ (hP.forall_ne_symm hm)).1 (by simpa using m.1.2))
  · rintro ⟨⟨⟨_ | _, k, t⟩, hk⟩, h⟩ <;> simp [liftedMark] at h
    exact hm k (congrArg (fun x => x.1.1) h)

/-- The seams pair entries with exits. -/
theorem isSeamPairing_liftMate :
    IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B')
      (hP.liftMate hμ) := by
  refine ⟨fun z => ?_, fun z => ?_⟩ <;>
    rcases hP.mark_cases z with ⟨m, rfl⟩ | ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
  · rw [hP.liftMate_liftedMark, hP.liftMate_liftedMark]
    exact congrArg hP.liftedMark (Subtype.ext (hμ m.1 m.2).2.2)
  · rw [hP.liftMate_inl hμ hm, hP.liftMate_inr hμ (hP.forall_ne_map hm)]
    simp only [Equiv.symm_apply_apply]
    rfl
  · rw [hP.liftMate_inr hμ hm, hP.liftMate_inl hμ (hP.forall_ne_symm hm)]
    simp only [Equiv.apply_symm_apply]
    rfl
  · rw [hP.liftMate_liftedMark, hP.isEntry_liftedMark, hP.isEntry_liftedMark]
    exact (hμ m.1 m.2).2.1
  · rw [hP.liftMate_inl hμ hm]
    simp [ClarkMorrisonWalker.isEntry, disorientedSmoothing]
  · rw [hP.liftMate_inr hμ hm]
    simp [ClarkMorrisonWalker.isEntry, disorientedSmoothing]

/-- The seams are vertical off the corners. -/
theorem isVerticalOn_liftMate {K : Set (Fin D.numCrossings)}
    (hK : ∀ c, c ∈ K ↔ ∃ k, v k = c) : IsVerticalOn e Kᶜ (hP.liftMate hμ) := fun _ hm =>
  ⟨_, hP.liftMate_inl hμ (fun k hk => hm ((hK _).2 ⟨k, hk⟩)), rfl, rfl⟩

/-- The slot of a place. -/
def placeSlot (_hP : IsFramedPair D D' B B' F π v base v' base' e G) :
    Place → (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4)
  | (false, x) => inl (cornerSlot F.clockwise v base x)
  | (true, x) => inr (cornerSlot F.clockwise v' base' x)

/-- The slot of a side of a mark at a corner. -/
theorem map_markSlot_liftedMark (m : {m : Mark // F.IsMark π m}) (b : Bool) :
    Sum.map (fun n => markSlot D B n b) (fun n => markSlot D' B' n b) (hP.liftedMark m) =
      hP.placeSlot (F.markSide π m.1 b) := by
  obtain ⟨⟨_ | _, k, t⟩, hm⟩ := m
  · exact congrArg inl (hP.lower.markSlot_eq _ t b)
  · exact congrArg inr (hP.upper.markSlot_eq _ t b)

end IsFramedPair

end Canon.ClarkMorrisonWalker
