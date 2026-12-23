/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.ForkCut
import Canon.Lemmas.NormalSurfaces.Pattern.CurveClasses
import Canon.Lemmas.NormalSurfaces.Pattern.CurveSign
import Canon.Lemmas.NormalSurfaces.Pattern.FlagCut

/-!
# Reductions of a state without bigons at short gaps

In a state without bigons, a reduction at a short gap is linked with a reduction at a pair on
another curve or at a pair that is not short; with a short fill of the same side; and, for the two
sides, with one at a short gap that begins at a crossing where its own gap begins.

* `NormalSurfaces.State.IsGapPair.linkedBelow_of_short`: a short pair and one off its curve.
* `NormalSurfaces.State.linkedBelow_of_shortFill`: two short fills of one side.
* `NormalSurfaces.State.IsGapPair.linkedBelow_of_common`: two short pairs at one crossing.
-/

open Equiv StateCircles FlagSurface Relation

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q A B : State g N} {φ ψ χ ω : Q.Crossing}

/-- The ends of a gap in one face are passed in opposite directions. -/
theorem IsGapEnds.sign_ne {t : τ} {p r : Point N} (he : Q.IsGapEnds t p r φ ψ) :
    φ.sign ≠ ψ.sign := by
  classical
  obtain ⟨a, b, hab, h0, h1, h2⟩ := id he.far_left
  have h0' : ∀ c, c ≠ a → c ≠ b → p.1 c = 0 ∧ r.1 c = 0 := fun c ha hb =>
    ⟨(h0 c ha hb).1, (h0 c ha hb).2.2⟩
  have hp := Point.weight_add hab fun c ha hb => (h0' c ha hb).1
  have hr := Point.weight_add hab fun c ha hb => (h0' c ha hb).2
  obtain ⟨-, e0, ea, eb⟩ := IsGap.points_of_left (Q := Q) hab h0' (by omega) he.near_left
    he.far_left
  obtain ⟨-, u0, ub, ua⟩ := IsGap.points_of_left (φ := ψ) hab.symm
    (fun c hb ha => (h0' c ha hb).symm) (by omega) he.near_right he.far_right.symm
  have hfa : φ.face ≠ a ∧ φ.face ≠ b := by
    have hn : φ.near.1 φ.face = 0 := φ.onFace_near
    have hf : φ.far.1 φ.face = 0 := φ.onFace_far
    constructor <;> intro e <;> rw [e] at hn hf <;> omega
  have i₁ := φ.isForward_iff hab e0 ea eb
  have i₂ := ψ.isForward_iff hab.symm u0 ub ua
  rw [he.face_eq] at i₂
  have key : ∀ f x y : Fin 4, f ≠ x → f ≠ y → x ≠ y →
      ((∃ i, f.succAbove i = x ∧ f.succAbove (i + 1) = y) ↔
        ¬ ∃ i, f.succAbove i = y ∧ f.succAbove (i + 1) = x) := by decide
  have hiff : φ.IsForward ↔ ¬ ψ.IsForward := by
    rw [i₁, i₂]
    exact key _ a b hfa.1 hfa.2 hab
  intro e
  unfold Crossing.sign at e
  rw [he.face_eq] at e
  by_cases h : ψ.IsForward <;> simp [h, hiff] at e

/-- On the other side a crossing is passed in the opposite direction. -/
theorem sign_crossingDualEquiv (φ : Q.Crossing) : (Q.crossingDualEquiv φ).sign = !φ.sign := by
  classical
  have h1 := Point.key_lt φ.onFace_near
  have h2 := Point.key_lt φ.onFace_far
  have hiff : (Q.crossingDualEquiv φ).IsForward ↔ ¬ φ.IsForward := by
    have := Point.key_of_adj φ.onFace_near φ.onFace_far φ.adj
    unfold Crossing.IsForward
    change (φ.near.key φ.face = φ.far.key φ.face + 1 ∨
      φ.near.key φ.face = 0 ∧ φ.far.key φ.face + 1 = 3 * (N + 1)) ↔ _
    omega
  unfold Crossing.sign
  rw [show (Q.crossingDualEquiv φ).face = φ.face from rfl]
  by_cases h : φ.IsForward <;> simp [h, hiff]

/-- The crossings of a gap pair have different signs. -/
theorem IsGapPair.sign_ne (h : Q.IsGapPair φ ψ A) : φ.sign ≠ ψ.sign := by
  rcases h with ⟨t, p, r, ⟨-, he, -⟩ | ⟨-, he, -⟩⟩
  · exact he.sign_ne
  · have := he.sign_ne
    exact fun e => this (by rw [sign_crossingDualEquiv, sign_crossingDualEquiv, e])

/-- Joinability passes to the other face at the edge. -/
theorem Joinable.sideFlip (h : Joinable φ ψ) : Joinable φ.sideFlip ψ.sideFlip :=
  have side := fun χ : Q.Crossing => flagSetoid_apply₁ Q.endPerm Q.sidePerm Q.sheetPerm χ
  h.imp (fun e => Setoid.trans' _
      (Setoid.symm' _ (circleSetoid_apply_right Q.endPerm Q.sidePerm φ))
      (Setoid.trans' _ e (circleSetoid_apply_right Q.endPerm Q.sidePerm ψ)))
    fun e e' => e (Setoid.trans' _ (side φ) (Setoid.trans' _ e' (Setoid.symm' _ (side ψ))))

/-- Without bigons the crossings of a gap pair are not the two ends of one arc. -/
theorem IsGapPair.endFlip_ne (h : Q.IsGapPair φ ψ A) (hn : ∀ A, ¬ BigonFill Q A) :
    Q.endPerm φ ≠ ψ := by
  have key : ∀ {Q : State g N} {t : τ} {p r : Point N} {φ ψ : Q.Crossing}, Q.IsGap t p r →
      Q.IsGapEnds t p r φ ψ → Q.endPerm φ = ψ → Q.IsBigon (t, φ.face) p r := by
    intro Q t p r φ ψ hg he e
    have hrel := φ.isOtherEnd_endFlip.2.2.2.1
    rw [show φ.endFlip = ψ from e, he.tetrahedron_left, he.near_left, he.near_right] at hrel
    exact ⟨hg, hrel⟩
  intro e
  rcases h with ⟨t, p, r, ⟨hg, he, -⟩ | ⟨hg, he, -⟩⟩
  · exact hn _ (key hg he e).bigonFill
  · have := (key hg he ((Q.swap_endPerm φ).symm.trans (congrArg _ e))).bigonFill.dual
    exact hn _ (Q.dual_dual ▸ this)

/-- A short pair comes from a short fill. -/
theorem IsGapPair.step (h : Q.IsGapPair φ ψ A) (hs : circleSetoid Q.endPerm Q.sidePerm φ ψ) :
    Q.Step A := by
  have key : ∀ {Q : State g N} {t : τ} {p r : Point N} {φ ψ : Q.Crossing}, Q.IsGap t p r →
      Q.IsGapEnds t p r φ ψ → circleSetoid Q.endPerm Q.sidePerm φ ψ → Q.IsShort t p r := by
    intro Q t p r φ ψ hg he hs
    have := (sameCurve_iff.1 hs).2.1
    rw [he.tetrahedron_left, he.near_left, he.near_right] at this
    exact ⟨hg, this⟩
  rcases h with ⟨t, p, r, ⟨hg, he, hA⟩ | ⟨hg, he, hA⟩⟩
  · exact .inl ⟨t, p, r, key hg he hs, hA⟩
  · exact .inr ⟨t, p, r, key hg he
      (circleSetoid_map _ Q.swap_endPerm Q.swap_sidePerm hs), hA⟩

variable [Finite τ] (hrev : g.HasNoReversedEdge) (hQ : Q.IsSpherical)

include hrev hQ

/-- **Two short fills of one side are linked.** -/
theorem linkedBelow_of_shortFill
    (h : Q.ShortFill A ∧ Q.ShortFill B ∨ Q.dual.ShortFill A.dual ∧ Q.dual.ShortFill B.dual) :
    LinkedBelow Q.weight A B := by
  have key : ∀ {Q A B : State g N}, Q.ShortFill A → Q.ShortFill B →
      A = B ∨ ∃ C, A.ShortFill C ∧ B.ShortFill C := by
    rintro Q A B ⟨t, p, r, h, rfl⟩ ⟨t', p', r', h', rfl⟩
    rcases h.1.fill_comm h'.1 with e | ⟨hg', hg, e⟩
    · exact .inl e
    · exact .inr ⟨_, ⟨t', p', r', ⟨hg', h'.2.mono (Q.le_fill _)⟩, rfl⟩,
        ⟨t, p, r, ⟨hg, h.2.mono (Q.le_fill _)⟩, e⟩⟩
  obtain ⟨hA, hB, h⟩ : Q.Step A ∧ Q.Step B ∧ (A = B ∨ ∃ C, A.Step C ∧ B.Step C) := by
    rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact ⟨.inl hA, .inl hB,
        (key hA hB).imp_right fun ⟨C, h, h'⟩ => ⟨C, .inl h, .inl h'⟩⟩
    · refine ⟨.inr hA, .inr hB, (key hA hB).imp (fun e => ?_)
        fun ⟨C, h, h'⟩ => ⟨C.dual, .inr ?_, .inr ?_⟩⟩
      · rw [← A.dual_dual, e, dual_dual]
      all_goals rwa [dual_dual]
  rcases h with rfl | ⟨C, hAC, hBC⟩
  · exact EqvGen.refl _
  have hA' := isSpherical_of_step hrev hQ hA
  have hB' := isSpherical_of_step hrev hQ hB
  have hC := isSpherical_of_step hrev hA' hAC
  have hlA := weight_lt_of_step hA
  have hlC := (weight_lt_of_step hAC).trans hlA
  exact EqvGen.trans _ C _ (EqvGen.rel _ _ ⟨hA', hC, hlA, hlC, .inl (hAC.reduction hA')⟩)
    (EqvGen.symm _ _ (EqvGen.rel _ _
      ⟨hB', hC, weight_lt_of_step hB, hlC, .inl (hBC.reduction hB')⟩))

variable (hn : ∀ A, ¬ BigonFill Q A)
  (hone : ∀ {y a b : State g N}, y.IsSpherical → BigonFill y a → BigonFill y b →
    LinkedBelow y.weight a b)
  (hflip : ∀ {y z a b : State g N}, Flip y z → BigonFill y a → BigonFill z b →
    LinkedBelow y.weight a b)

include hn hone hflip

/-- **A short pair is linked with a pair off its curve, and with a pair that is not short.** -/
theorem IsGapPair.linkedBelow_of_short (ha : Q.IsGapPair φ ψ A) (hja : Joinable φ ψ)
    (hb : Q.IsGapPair χ ω B) (hsb : circleSetoid Q.endPerm Q.sidePerm χ ω)
    (h : ¬ circleSetoid Q.endPerm Q.sidePerm φ ψ ∨ ¬ circleSetoid Q.endPerm Q.sidePerm φ χ) :
    LinkedBelow Q.weight A B := by
  classical
  refine ha.linkedBelow_of_cut hrev hQ hn hone hflip hja hb ?_
  have hf := Q.isFlagSurface
  have hsb' := sameCurve_comm.1 hsb
  by_cases hs : circleSetoid Q.endPerm Q.sidePerm φ ψ
  · have hne := h.resolve_left (not_not.2 hs)
    have hle := FlagMove.circleSetoid_repair_le (α := Q.sidePerm) hf.invol₀ hf.ne₀ ha.ne
      (sameCurve_comm.1 hs)
    rcases FlagMove.circle_or_of_repair hf.invol₀ hf.ne₀ ha.ne hsb' with e | ⟨e, -⟩ | ⟨e, -⟩
    · exact e
    · exact absurd (sameCurve_comm.2 (Setoid.symm' _ (hle e))) hne
    · exact absurd (sameCurve_comm.2 (Setoid.trans' _
        (circleSetoid_apply_right Q.sidePerm Q.endPerm φ) (Setoid.symm' _ (hle e)))) hne
  -- a band between two curves only joins them
  refine FlagMove.circleSetoid_le_repair hf.invol₀ hf.ne₀ ha.ne ?_ hsb'
  rcases FlagMove.numCircles_repair (α := Q.sidePerm) hf.invol₁ hf.ne₁ hf.invol₀ hf.ne₀ ha.ne
      (ha.endFlip_ne hn) with ⟨-, -, e⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
  · exact e
  all_goals exact absurd (sameCurve_comm.2 e) hs

/-- **Two short pairs at one crossing are linked**: one of the two faces at the edge keeps the
second pair. -/
theorem IsGapPair.linkedBelow_of_common (ha : Q.IsGapPair φ ψ A)
    (hsa : circleSetoid Q.endPerm Q.sidePerm φ ψ) (hb : Q.IsGapPair φ ω B)
    (hsb : circleSetoid Q.endPerm Q.sidePerm φ ω) : LinkedBelow Q.weight A B := by
  classical
  have hf := Q.isFlagSurface
  have hface : ψ.face = φ.face := congrArg Prod.snd ha.faceSlot_eq
  have hend : ∀ χ : Q.Crossing, (Q.endPerm χ).face = χ.face := fun χ =>
    χ.isOtherEnd_endFlip.2.2.1
  have hside : ∀ χ : Q.Crossing, (Q.sidePerm χ).face ≠ χ.face := Crossing.sideFlip_face_ne
  rcases FlagMove.circle_repair_or (α := Q.sidePerm) hf.invol₁ hf.ne₁ hf.invol₀ hf.ne₀
      (fun χ e => hside χ (by rw [e, hend])) ha.ne (ha.endFlip_ne hn)
      (fun e => hside φ (by rw [e, hface]))
      (fun e => hside φ (by rw [← hend (Q.sidePerm φ), e, hface]))
      (fun e => hside ψ (by rw [← hend (Q.sidePerm ψ), e, hface]))
      Crossing.sign_sideFlip Crossing.sign_endFlip ha.sign_ne (sameCurve_comm.1 hsa)
      (sameCurve_comm.1 hsb) with e | e
  · exact ha.linkedBelow_of_cut hrev hQ hn hone hflip (.inl hsa) hb e
  · exact ha.sideFlip.linkedBelow_of_cut hrev hQ hn hone hflip (Joinable.sideFlip (.inl hsa))
      hb.sideFlip (Setoid.trans' _ e (circleSetoid_apply_left _ _ ω))

end NormalSurfaces.State
