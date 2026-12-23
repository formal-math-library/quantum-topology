/-
Turning sides of two-cuts over makes a code of genus zero alternating, and is a sequence of moves.
-/
import Canon.Lemmas.Diagram.AlternatingFaces
import Canon.Lemmas.Diagram.ConnectSumAlternating
import Canon.Lemmas.Diagram.OrientedMoves
import Canon.Lemmas.StandardForms.TuraevGenusZero.CutSum
import Canon.Lemmas.StandardForms.TuraevGenusZero.Drawing.Axis
import Canon.Lemmas.StandardForms.TuraevGenusZero.Position
import Canon.Lemmas.StandardForms.TuraevGenusZero.Split

/-!
# Diagrams of Turaev genus zero of alternating links

A code of genus zero is, piece by piece, built from alternating codes by connected sums; turning
summands over, which Reidemeister moves achieve, makes it alternating.

* `StandardForms.TuraevGenusZero.IsTwoCut.reidemeisterEquivalent_flipped`: turning a side over is
  a sequence of moves.
* `StandardForms.TuraevGenusZero.exists_isFlipAlternating`: genus zero alternates after turning.
* `StandardForms.TuraevGenusZero.exists_alternating_of_turaevGenus_eq_zero`,
  `StandardForms.TuraevGenusZero.turaevGenus_eq_zero_of_isAlternating`: the two directions.
-/

open Diagram Diagram.PD

namespace StandardForms.TuraevGenusZero

variable {D : PD} {S : D.Crossing → Bool} {p q : D.Dart}

/-- **Turning one side of a two-cut over is a sequence of Reidemeister moves.** -/
theorem IsTwoCut.reidemeisterEquivalent_flipped (h : IsTwoCut D S p q)
    (hS : IsPlanarPairing (flipEdge D S)) : D.ReidemeisterEquivalent (flipped D S hS) := by
  obtain ⟨path, K, R, hp⟩ := h.exists_isAxisDrawing
  exact hp.reidemeisterEquivalent hS

/-- Turning nothing over gives the code back. -/
theorem iso_flipped_false (h : IsPlanarPairing (flipEdge D fun _ => false)) :
    D.Iso (flipped D (fun _ => false) h) := by
  refine ⟨rfl, Equiv.refl _, fun _ => 0, fun c i => ?_, fun c i => ?_⟩
  · show flipEdge D (fun _ => false) (c, i + 0) = ((D.edge (c, i)).1, (D.edge (c, i)).2 + 0)
    simp [flipEdge, flipDart]
  · show flipOver D (fun _ => false) (c, i + 0) = D.isOver (c, i)
    simp [flipOver, flipDart]

/-- The arcs after turning over twice are those after turning over the symmetric difference. -/
theorem flipEdge_flipped (X Y : D.Crossing → Bool) (h : IsPlanarPairing (flipEdge D X))
    (d : D.Dart) :
    flipEdge (flipped D X h) Y d = flipEdge D (fun c => Y c ^^ X c) d := by
  show flipDart Y (flipDart X (D.edge (flipDart X (flipDart Y d)))) = _
  rw [flipDart_comp (D := D), flipDart_comp (D := D)]
  simp [flipEdge, Bool.xor_comm]

/-- Over and under after turning over twice. -/
theorem flipOver_flipped (X Y : D.Crossing → Bool) (h : IsPlanarPairing (flipEdge D X))
    (d : D.Dart) :
    flipOver (flipped D X h) Y d = flipOver D (fun c => Y c ^^ X c) d := by
  show (D.isOver (flipDart X (flipDart Y d)) ^^ X d.1 ^^ Y d.1) = _
  rw [flipDart_comp (D := D)]
  simp [flipOver, Bool.xor_comm, Bool.xor_left_comm]

/-- A two-cut stays a two-cut when crossings are turned over. -/
theorem IsTwoCut.flipped (h : IsTwoCut D S p q) (X : D.Crossing → Bool)
    (hX : IsPlanarPairing (flipEdge D X)) :
    IsTwoCut (StandardForms.TuraevGenusZero.flipped D X hX) S (flipDart X p) (flipDart X q) :=
  h.map (D' := StandardForms.TuraevGenusZero.flipped D X hX) (fun c => c) (flipDart X) S
    (flipDart_injective X) (fun _ => rfl)
    (fun d => by
      show flipDart X (D.edge (flipDart X (flipDart X d))) = _
      rw [flipDart_flipDart])
    (fun _ => rfl) (fun d _ => ⟨flipDart X d, flipDart_flipDart X d⟩)

/-- **Turning over a sum of two-cuts is a sequence of Reidemeister moves.** -/
theorem IsCutSum.exists_reidemeisterEquivalent {X : D.Crossing → Bool} (hX : IsCutSum D X) :
    ∃ h : IsPlanarPairing (flipEdge D X), D.ReidemeisterEquivalent (flipped D X h) := by
  induction hX with
  | zero =>
    have hp : IsPlanarPairing (flipEdge D fun _ => false) := by
      have e : flipEdge D (fun _ => false) = D.edge := funext fun d => by simp [flipEdge, flipDart]
      rw [e]
      exact D.planar.out
    exact ⟨hp, Relation.ReflTransGen.single (Or.inl (iso_flipped_false hp))⟩
  | @add S X p q hS _ ih =>
    obtain ⟨h₁, hmoves⟩ := ih
    have hcut := hS.flipped X h₁
    have h₂ := hcut.isPlanarPairing_flipEdge
    have he : flipEdge (flipped D X h₁) S = flipEdge D (fun c => S c ^^ X c) :=
      funext (flipEdge_flipped X S h₁)
    have h₃ : IsPlanarPairing (flipEdge D fun c => S c ^^ X c) := by
      rw [← he]
      exact h₂
    refine ⟨h₃, (hmoves.trans (hcut.reidemeisterEquivalent_flipped h₂)).trans
      (Relation.ReflTransGen.single (Or.inl ⟨rfl, Equiv.refl _, fun _ => 0, fun c i => ?_,
        fun c i => ?_⟩))⟩
    · show flipEdge D (fun c => S c ^^ X c) (c, i + 0) =
        ((flipEdge (flipped D X h₁) S (c, i)).1, (flipEdge (flipped D X h₁) S (c, i)).2 + 0)
      simp only [add_zero]
      exact (congrFun he (c, i)).symm
    · show flipOver D (fun c => S c ^^ X c) (c, i + 0) = flipOver (flipped D X h₁) S (c, i)
      simp only [add_zero]
      exact (flipOver_flipped X S h₁ (c, i)).symm

/-- A code that alternates after turning over is, turned over, alternating. -/
theorem IsFlipAlternating.isAlternating {X : D.Crossing → Bool} (hX : IsFlipAlternating D X)
    (h : IsPlanarPairing (flipEdge D X)) :
    (StandardForms.TuraevGenusZero.flipped D X h).IsAlternating := by
  intro d
  show (D.isOver (flipDart X (flipDart X (D.edge (flipDart X d)))) ^^
      X (D.edge (flipDart X d)).1) = !(D.isOver (flipDart X d) ^^ X d.1)
  rw [flipDart_flipDart]
  exact hX (flipDart X d)

/-- A connected code of genus zero alternates after turning over a sum of two-cuts. -/
theorem exists_isFlipAlternating_of_hasMaxCircles (h : D.HasMaxCircles) :
    ∃ X, IsCutSum D X ∧ IsFlipAlternating D X :=
  HasMaxCircles.induction (motive := fun D => ∃ X, IsCutSum D X ∧ IsFlipAlternating D X)
    (fun _ _ ha => ⟨_, IsCutSum.zero, isFlipAlternating_false ha⟩)
    (fun D D₁ D₂ a b ⟨_, hX, hX'⟩ ⟨_, hY, hY'⟩ hi => by
      obtain ⟨Z, hZ, hZ'⟩ := exists_flipAlternating_connectSum hX hY hX' hY' a b
      exact exists_flipAlternating_of_iso hi.symm hZ hZ')
    h

section Split

variable {D₁ D₂ : PD} {e : D₁.Crossing ⊕ D₂.Crossing ≃ D.Crossing}

/-- Sums of two-cuts of the two codes of a splitting give one of the whole code. -/
theorem IsSplit.isCutSum (h : IsSplit D D₁ D₂ e) {X : D₁.Crossing → Bool}
    {Y : D₂.Crossing → Bool} (hX : IsCutSum D₁ X) (hY : IsCutSum D₂ Y) :
    IsCutSum D fun c => Sum.elim X Y (e.symm c) := by
  have hl : ∀ X, IsCutSum D₁ X → IsCutSum D fun c => Sum.elim X (fun _ => false) (e.symm c) := by
    intro X hX
    induction hX with
    | zero =>
      convert IsCutSum.zero (D := D) using 1
      funext c
      rcases e.symm c with x | x <;> rfl
    | @add S X p q hS _ ih =>
      have hcut := hS.map (D' := D) (fun c => e (.inl c)) (fun d => (e (.inl d.1), d.2))
        (fun c => Sum.elim S (fun _ => false) (e.symm c))
        (fun d d' hd => by
          simp only [Prod.mk.injEq, e.apply_eq_iff_eq, Sum.inl.injEq] at hd
          exact Prod.ext hd.1 hd.2)
        (fun _ => rfl) h.edge_inl (fun c => by simp) (fun d hd => by
          obtain ⟨⟨c, i⟩, rfl⟩ : ∃ x, D.edge x = d := ⟨D.edge d, D.edge_edge d⟩
          rw [D.edge_edge] at hd
          obtain ⟨x | x, rfl⟩ := e.surjective c
          · exact ⟨D₁.edge (x, i), (h.edge_inl (x, i)).symm⟩
          · simp at hd)
      convert IsCutSum.add hcut ih using 1
      funext c
      rcases e.symm c with x | x <;> simp
  have hr : ∀ Y, IsCutSum D₂ Y → IsCutSum D fun c => Sum.elim (fun _ => false) Y (e.symm c) := by
    intro Y hY
    induction hY with
    | zero =>
      convert IsCutSum.zero (D := D) using 1
      funext c
      rcases e.symm c with x | x <;> rfl
    | @add S Y p q hS _ ih =>
      have hcut := hS.map (D' := D) (fun c => e (.inr c)) (fun d => (e (.inr d.1), d.2))
        (fun c => Sum.elim (fun _ => false) S (e.symm c))
        (fun d d' hd => by
          simp only [Prod.mk.injEq, e.apply_eq_iff_eq, Sum.inr.injEq] at hd
          exact Prod.ext hd.1 hd.2)
        (fun _ => rfl) h.edge_inr (fun c => by simp) (fun d hd => by
          obtain ⟨⟨c, i⟩, rfl⟩ : ∃ x, D.edge x = d := ⟨D.edge d, D.edge_edge d⟩
          rw [D.edge_edge] at hd
          obtain ⟨x | x, rfl⟩ := e.surjective c
          · simp at hd
          · exact ⟨D₂.edge (x, i), (h.edge_inr (x, i)).symm⟩)
      convert IsCutSum.add hcut ih using 1
      funext c
      rcases e.symm c with x | x <;> simp
  convert (hl X hX).xor (hr Y hY) using 1
  funext c
  rcases e.symm c with x | x <;> simp

/-- Codes that alternate after turning over, side by side, alternate after turning over. -/
theorem IsSplit.isFlipAlternating (h : IsSplit D D₁ D₂ e) {X : D₁.Crossing → Bool}
    {Y : D₂.Crossing → Bool} (hX : IsFlipAlternating D₁ X) (hY : IsFlipAlternating D₂ Y) :
    IsFlipAlternating D fun c => Sum.elim X Y (e.symm c) := by
  rintro ⟨c, i⟩
  obtain ⟨x | x, rfl⟩ := e.surjective c
  · rw [h.edge_inl (x, i)]
    simpa [h.isOver_inl (D₁.edge (x, i)), h.isOver_inl (x, i)] using hX (x, i)
  · rw [h.edge_inr (x, i)]
    simpa [h.isOver_inr (D₂.edge (x, i)), h.isOver_inr (x, i)] using hY (x, i)

end Split

/-- **A code of genus zero alternates after turning over a sum of two-cuts.** -/
theorem exists_isFlipAlternating (hg : D.turaevGenus = 0) :
    ∃ X, IsCutSum D X ∧ IsFlipAlternating D X := by
  induction hn : D.numCrossings using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    by_cases h0 : D.numCrossings = 0
    · exact ⟨_, IsCutSum.zero, fun d => absurd d.1.isLt (by omega)⟩
    obtain ⟨D₁, D₂, e, hs, hc, hg₁, hg₂, hlt⟩ :=
      exists_split_of_turaevGenus_eq_zero hg (Nat.pos_of_ne_zero h0)
    obtain ⟨X, hX, hX'⟩ := exists_isFlipAlternating_of_hasMaxCircles
      ⟨hc, hc.turaevGenus_eq_zero_iff_numCircles.1 hg₁⟩
    obtain ⟨Y, hY, hY'⟩ := ih _ (hn ▸ hlt) hg₂ rfl
    exact ⟨_, hs.isCutSum hX hY, hs.isFlipAlternating hX' hY'⟩

/-- **A diagram of Turaev genus zero has an equivalent alternating diagram.** -/
theorem exists_alternating_of_turaevGenus_eq_zero (hg : D.turaevGenus = 0) :
    ∃ D' : PD, D.ReidemeisterEquivalent D' ∧ D'.IsAlternating := by
  obtain ⟨X, hX, hX'⟩ := exists_isFlipAlternating hg
  obtain ⟨h, hm⟩ := hX.exists_reidemeisterEquivalent
  exact ⟨_, hm, hX'.isAlternating h⟩

/-- An alternating diagram, in one piece or several, has Turaev genus zero. -/
theorem turaevGenus_eq_zero_of_isAlternating (h : D.IsAlternating) : D.turaevGenus = 0 := by
  have h1 := h.numCircles_add_numCircles D.isPlanar
  have h2 := D.two_mul_turaevGenus
  omega

end StandardForms.TuraevGenusZero
