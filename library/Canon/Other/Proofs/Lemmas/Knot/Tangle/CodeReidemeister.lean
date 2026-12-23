import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Isotopy
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosedUp
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.StepMoves
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureMarking
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeMoves
import Canon.Other.Proofs.Lemmas.Knot.Tangle.InnerPartMoves
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ProjectionExistence
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StraightIsotopy

/-!
# The Reidemeister theorem for tangle codes

Codes of isotopic tangles are joined by the Reidemeister moves on tangle codes, and the code of a
projection is planar. A motion of tangles is closed up to a moving link whose events are those of
the tangle and leave the rim and the outside alone; the codes of the tangles are the inner parts
of the codes of the links.
-/

noncomputable section

open Set

namespace Canon

namespace Tangle.Motion

variable {n m : ℕ} {T : Tangle n m} {G : T.Motion} {η : ℝ} {v : Fin T.numArcs × Fin 2 → ℝ}

/-- The code of a member is inward at the starts of the arcs. -/
lemma isInward_of_isProjectionOf_member {u : ℝ} {hu : u ∈ Icc (0 : ℝ) 1}
    {D : VirtualTangleDiagram (n + m)} (hD : D.IsProjectionOf (G.member hu)) :
    D.isInward = fun i => decide ((T.boundaryParam i).2 = 0) :=
  let ⟨_, _, _, _, _, hinward, _⟩ := hD
  funext fun i => Bool.eq_iff_iff.2 ((hinward i).trans decide_eq_true_iff.symm)

/-- Each code of the closed-up motion is planar and contains a code of its tangle. -/
lemma IsStraight.exists_isInnerPart (hG : G.IsStraight η v)
    (hg₀ : T.IsGenericOff (fun c t => G.curve c (0, t)) fun _ => ∅)
    {X : MarkedCode (TangleMark (n + m))}
    (hX : (closureFamily hG).IsCode (T.closureMarking η) X) :
    X.diagram.IsPlanar ∧ ∃ D : VirtualTangleDiagram (n + m),
      X.IsInnerPart D ∧ D.isInward = fun i => decide ((T.boundaryParam i).2 = 0) := by
  obtain ⟨τ, hτ, hX⟩ := hX
  obtain ⟨D, hD⟩ := ((IsStraight.isGeneric_link_iff hG hg₀ hτ).1 hX.1.1).exists_isProjectionOf
  exact ⟨hX.1.isPlanar, D, hD.isInnerPart (IsStraight.isClosedUp_closure hG hτ) hX,
    isInward_of_isProjectionOf_member hD⟩

end Tangle.Motion

namespace VirtualTangleDiagram

open Tangle.Motion

variable {n m : ℕ} {D D' : VirtualTangleDiagram (n + m)} {T T' : Tangle n m}

/-- The codes at the two ends of a straight motion are equivalent by moves, and planar. -/
theorem moveEquiv_of_isStraight {G : T.Motion} {η : ℝ} {v : Fin T.numArcs × Fin 2 → ℝ}
    (hG : G.IsStraight η v) (hgp : G.IsInGeneralPosition)
    (hD : D.IsProjectionOf (G.member (u := 0) ⟨le_rfl, zero_le_one⟩))
    (hD' : D'.IsProjectionOf (G.member (u := 1) ⟨zero_le_one, le_rfl⟩)) :
    D.IsPlanar ∧ D.MoveEquiv D' := by
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hg₀ : T.IsGenericOff (fun c t => G.curve c (0, t)) fun _ => ∅ :=
    (G.isGeneric_member_iff h₀).1 hD.1
  -- an end of the family is the closed-up end of the motion
  have hend : ∀ {τ u : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1),
      squeezeTime τ = u → ∀ {E : VirtualTangleDiagram (n + m)}, E.IsProjectionOf (G.member hu) →
      ∃ X : MarkedCode (TangleMark (n + m)),
        X.IsProjectionOf ((closureFamily hG).link hτ) (T.closureMarking η) ∧ X.IsInnerPart E ∧
        E.isInward = fun i => decide ((T.boundaryParam i).2 = 0) := by
    rintro τ u hτ hu rfl E hE
    obtain ⟨B, hB⟩ := ((IsStraight.isGeneric_link_iff hG hg₀ hτ).2 hE.1).exists_isProjectionOf
    obtain ⟨X, -, hX⟩ := MarkedCode.exists_isProjectionOf hB (T.closureMarking η)
    exact ⟨X, hX, hE.isInnerPart (IsStraight.isClosedUp_closure hG hτ) hX,
      isInward_of_isProjectionOf_member hE⟩
  obtain ⟨X, hX, hXD, hin⟩ := hend h₀ h₀ squeezeTime_zero hD
  obtain ⟨X', hX', hXD', hin'⟩ := hend h₁ h₁ squeezeTime_one hD'
  have hR := fun Y hY => hG.exists_isInnerPart hg₀ (X := Y) hY
  exact ⟨hXD.isPlanar hX.1.isPlanar, MarkedCode.MoveEquiv.innerPart hR
    (CurveFamily.moveEquiv_of_isJoinedAt (Tangle.Motion.isMarking_closureMarking (hG := hG))
      (IsStraight.isJoinedAt_closure hG hg₀ hgp) hX hX')
    hXD hXD' hin hin'⟩

/-- Codes of isotopic tangles are equivalent by the Reidemeister moves. -/
theorem Represents.moveEquiv (hD : D.Represents T) (hD' : D'.Represents T')
    (h : T.IsIsotopic T') : D.MoveEquiv D' := by
  obtain ⟨T₀, G, η, v, hG, hgp, h₀, h₁⟩ := Tangle.Motion.exists_straight_motion hD hD' h
  exact (moveEquiv_of_isStraight hG hgp h₀ h₁).2

/-- The code of a projection is planar. -/
theorem IsProjectionOf.isPlanar (hD : D.IsProjectionOf T) : D.IsPlanar := by
  obtain ⟨T₀, G, η, v, hG, hgp, h₀, h₁⟩ :=
    Tangle.Motion.exists_straight_motion hD.represents hD.represents (T.isIsotopic_refl)
  exact (moveEquiv_of_isStraight hG hgp h₀ h₁).1

end VirtualTangleDiagram

end Canon
