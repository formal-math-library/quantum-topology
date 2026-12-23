import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.ThirdMoveInverse
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Twin

/-!
# Twin third moves

A third move whose sliding strand lies on the arc is, seen in the twin diagrams, a third move with
the first two corners of the triangle exchanged and the kept corner fixed. States in the same
places correspond, and their gauges are equal.

## Main definitions

* `LinkHomology.Twin.IsThreeStep`.

## Main results

* `LinkHomology.Twin.IsThreeStep.state_middle`, `LinkHomology.Twin.IsThreeStep.state_image`;
* `LinkHomology.Twin.IsThreeStep.gauge_image`, `LinkHomology.Twin.IsThreeStep.gauge_swap`;
* `ReidemeisterThreeData.restHeight_add`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory
open VirtualTangleDiagram (ofLinkDiagram)

namespace ReidemeisterThreeData

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')

/-- The states that differ from a state by exchanging the smoothings `1` at `a`, `0` at `b`. -/
def swapped (S : Finset (Fin D.numCrossings)) : Finset (Fin D.numCrossings) :=
  insert M.crossingB (S.erase M.crossingA)

/-- Between states that agree away from the triangle the height off the switched crossings changes
as the smoothing of `c` does. -/
theorem restHeight_add {arc : Finset (Fin D.numCrossings)} {arc' : Finset (Fin D'.numCrossings)}
    (hc : M.crossingC ∉ arc) (ha : M.crossingA ∈ arc) (hb : M.crossingB ∈ arc)
    (harc : ∀ x, M.samePlace x ∈ arc' ↔ x ∈ arc) {B : Finset (Fin D.numCrossings)}
    {C : Finset (Fin D'.numCrossings)} (h : M.AgreeOutside B C) :
    restHeight arc' C + (if M.crossingC ∈ B then 1 else 0) =
      restHeight arc B + if M.samePlace M.crossingC ∈ C then 1 else 0 := by
  have e : ((B \ arc).erase M.crossingC).image M.samePlace =
      (C \ arc').erase (M.samePlace M.crossingC) := by
    ext y
    obtain ⟨x, rfl⟩ : ∃ x, M.samePlace x = y := ⟨Fin.cast M.numCrossings_eq.symm y, rfl⟩
    simp only [M.samePlace_injective.mem_finset_image, Finset.mem_erase, Finset.mem_sdiff, harc,
      M.samePlace_injective.ne_iff]
    by_cases hx : ∀ j, M.corner j ≠ x
    · rw [h x hx]
    · push Not at hx
      obtain ⟨j, rfl⟩ := hx
      fin_cases j
      exacts [iff_of_false (fun h' => h'.2.2 ha) (fun h' => h'.2.2 ha),
        iff_of_false (fun h' => h'.2.2 hb) (fun h' => h'.2.2 hb),
        iff_of_false (fun h' => h'.1 rfl) fun h' => h'.1 rfl]
  have h₁ := congrArg Finset.card e
  rw [Finset.card_image_of_injective _ M.samePlace_injective] at h₁
  have hB := Finset.card_erase_eq_ite (s := B \ arc) (a := M.crossingC)
  have hC := Finset.card_erase_eq_ite (s := C \ arc') (a := M.samePlace M.crossingC)
  simp only [Finset.mem_sdiff, harc, hc, not_false_eq_true, and_true] at hB hC
  simp only [restHeight]
  have pB : M.crossingC ∈ B → 0 < (B \ arc).card := fun h =>
    Finset.card_pos.2 ⟨_, Finset.mem_sdiff.2 ⟨h, hc⟩⟩
  have pC : M.samePlace M.crossingC ∈ C → 0 < (C \ arc').card := fun h =>
    Finset.card_pos.2 ⟨_, Finset.mem_sdiff.2 ⟨h, fun h' => hc ((harc _).1 h')⟩⟩
  rw [hB, hC] at h₁
  by_cases hb' : M.crossingC ∈ B <;> by_cases hc' : M.samePlace M.crossingC ∈ C
  · have := pB hb'; have := pC hc'
    simp only [hb', hc', if_true] at h₁ ⊢; omega
  · have := pB hb'
    simp only [hb', hc', if_true, if_false] at h₁ ⊢; omega
  · have := pC hc'
    simp only [hb', hc', if_true, if_false] at h₁ ⊢; omega
  · simp only [hb', hc', if_false] at h₁ ⊢; omega

end ReidemeisterThreeData

namespace Twin

variable {D D' E E' : LinkDiagram}

/-- Two third moves between twins whose sliding strand is on the arc: the corners `a` and `b` are
switched and exchanged, `c` is not switched, and the slides correspond. -/
structure IsThreeStep (τ : Twin D E) (τ' : Twin D' E') (M : ReidemeisterThreeData D D')
    (M₂ : ReidemeisterThreeData E E') : Prop where
  /-- The first corner becomes the second. -/
  crossing_crossingA : τ.crossing M.crossingA = M₂.crossingB
  /-- The second corner becomes the first. -/
  crossing_crossingB : τ.crossing M.crossingB = M₂.crossingA
  /-- The kept corner stays. -/
  crossing_crossingC : τ.crossing M.crossingC = M₂.crossingC
  /-- Crossings in the same place of the order correspond. -/
  crossing_samePlace : ∀ x, τ'.crossing (M.samePlace x) = M₂.samePlace (τ.crossing x)
  /-- The sliding strand is on the arc at `a`. -/
  crossingA_mem : M.crossingA ∈ τ.arc
  /-- The sliding strand is on the arc at `b`. -/
  crossingB_mem : M.crossingB ∈ τ.arc
  /-- The kept corner is not switched. -/
  crossingC_notMem : M.crossingC ∉ τ.arc
  /-- Switched crossings stay in their places. -/
  mem_arc_iff : ∀ x, M.samePlace x ∈ τ'.arc ↔ x ∈ τ.arc
  /-- Switched crossings keep the parity of their places on the arc. -/
  odd_eq : ∀ x ∈ τ.arc, τ'.odd (M.samePlace x) = τ.odd x
  /-- The two corners lie at places of both parities. -/
  odd_ne : τ.odd M.crossingA ≠ τ.odd M.crossingB
  /-- The slides correspond. -/
  point_slidPoint : ∀ p, τ'.point (M.slidPoint p) = M₂.slidPoint (τ.point p)
  /-- The sides of the triangles correspond. -/
  isSidePoint_iff : ∀ p, M₂.IsSidePoint (τ.point p) ↔ M.IsSidePoint p

/-- A crossing is `1`-smoothed in the twin state if it is so or is switched, not both. -/
theorem crossing_mem_state_iff (τ : Twin D E) {B : Finset (Fin D.numCrossings)}
    (x : Fin D.numCrossings) :
    τ.crossing x ∈ τ.state B ↔ ¬(x ∈ B ↔ x ∈ τ.arc) := by
  rw [state_apply, Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_symmDiff]
  tauto

namespace IsThreeStep

variable {τ : Twin D E} {τ' : Twin D' E'} {M : ReidemeisterThreeData D D'}
  {M₂ : ReidemeisterThreeData E E'} (h : IsThreeStep τ τ' M M₂)
include h

theorem mem_state_corners (B : Finset (Fin D.numCrossings)) :
    (M₂.crossingA ∈ τ.state B ↔ M.crossingB ∉ B) ∧ (M₂.crossingB ∈ τ.state B ↔ M.crossingA ∉ B) ∧
      (M₂.crossingC ∈ τ.state B ↔ M.crossingC ∈ B) := by
  rw [← h.crossing_crossingA, ← h.crossing_crossingB, ← h.crossing_crossingC,
    τ.crossing_mem_state_iff,
    τ.crossing_mem_state_iff, τ.crossing_mem_state_iff]
  simp [h.crossingA_mem, h.crossingB_mem, h.crossingC_notMem]

/-- States in the same places go to states in the same places. -/
theorem state_image (X : Finset (Fin D.numCrossings)) :
    τ'.state (X.image M.samePlace) = (τ.state X).image M₂.samePlace := by
  ext y
  obtain ⟨y, rfl⟩ := τ'.crossing.surjective y
  obtain ⟨x, rfl⟩ : ∃ x, M.samePlace x = y := ⟨Fin.cast M.numCrossings_eq.symm y, rfl⟩
  rw [state_apply, Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_symmDiff,
    M.samePlace_injective.mem_finset_image, h.mem_arc_iff, h.crossing_samePlace,
    M₂.samePlace_injective.mem_finset_image, τ.crossing_mem_state_iff]
  tauto

theorem state_swapped {S : Finset (Fin D.numCrossings)} (hb : M.crossingB ∉ S) :
    τ.state (M.swapped S) = M₂.swapped (τ.state S) := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  ext y
  obtain ⟨x, rfl⟩ := τ.crossing.surjective y
  rw [τ.crossing_mem_state_iff, ReidemeisterThreeData.swapped, ReidemeisterThreeData.swapped,
    ← h.crossing_crossingA, ← h.crossing_crossingB, Finset.mem_insert, Finset.mem_erase,
    Finset.mem_insert, Finset.mem_erase, τ.crossing.injective.eq_iff,
    τ.crossing.injective.ne_iff, τ.crossing_mem_state_iff]
  by_cases hxa : x = M.crossingA
  · subst hxa
    simp [hab, h.crossingA_mem]
  by_cases hxb : x = M.crossingB
  · subst hxb
    simp [hab.symm, hb, h.crossingB_mem]
  simp [hxa, hxb]

/-- The middle states correspond. -/
theorem state_middle (B : Finset (Fin D.numCrossings)) :
    τ.state (M.middle B) = M₂.middle (τ.state B) := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨-, -, hcB⟩ := h.mem_state_corners B
  unfold ReidemeisterThreeData.middle
  by_cases hc : M.crossingC ∈ B
  · rw [if_pos hc, if_pos (hcB.2 hc)]
  rw [if_neg hc, if_neg fun h' => hc (hcB.1 h')]
  ext y
  obtain ⟨x, rfl⟩ := τ.crossing.surjective y
  rw [τ.crossing_mem_state_iff, ← h.crossing_crossingA, ← h.crossing_crossingB, Finset.mem_insert,
    Finset.mem_erase, Finset.mem_insert, Finset.mem_erase, τ.crossing.injective.eq_iff,
    τ.crossing.injective.ne_iff, τ.crossing_mem_state_iff]
  by_cases hxa : x = M.crossingA
  · subst hxa
    simp [hab, h.crossingA_mem]
  by_cases hxb : x = M.crossingB
  · subst hxb
    simp [hab.symm, h.crossingB_mem]
  simp [hxa, hxb]

theorem inSummand_state {S : Finset (Fin D.numCrossings)} :
    M₂.InSummand (τ.state S) ↔ M.InSummand S := by
  obtain ⟨ha, hb, hc⟩ := h.mem_state_corners S
  rw [ReidemeisterThreeData.InSummand, ReidemeisterThreeData.InSummand, ha, hb, hc, not_not]
  tauto

/-- States in the same places have one gauge. -/
theorem gauge_image (X : Finset (Fin D.numCrossings)) :
    τ'.gauge (X.image M.samePlace) = τ.gauge X := by
  have hlt : ∀ x y, M.samePlace x < M.samePlace y ↔ x < y := fun x y => Iff.rfl
  have hlt₂ : ∀ x y, τ'.crossing (M.samePlace x) < τ'.crossing (M.samePlace y) ↔
      τ.crossing x < τ.crossing y := fun x y => by
    rw [h.crossing_samePlace, h.crossing_samePlace]
    exact Iff.rfl
  have hsum : ∀ g : Fin D'.numCrossings → ZMod 2, ∑ y, g y = ∑ x, g (M.samePlace x) := fun g =>
    ((finCongr M.numCrossings_eq).sum_comp g).symm
  rw [gauge, gauge, switchGauge, switchGauge, hsum, hsum fun y => bit _]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => (hsum _).trans
    (Finset.sum_congr rfl fun y _ => ?_)) (Finset.sum_congr rfl fun x _ => ?_)
  · simp only [pairTerm, hlt, hlt₂, h.mem_arc_iff, M.samePlace_injective.mem_finset_image]
  · simp only [h.mem_arc_iff, M.samePlace_injective.mem_finset_image]
    by_cases hx : x ∈ τ.arc
    · rw [h.odd_eq x hx]
    · simp [hx]

/-- Moving the `1` from `a` to `b` keeps the gauge. -/
theorem gauge_swap {S : Finset (Fin D.numCrossings)} (ha : M.crossingA ∈ S)
    (hb : M.crossingB ∉ S) : τ.gauge (M.swapped S) = τ.gauge S := by
  have hab : M.crossingA < M.crossingB := M.corner_lt_corner (j := 0) (k := 1) (by decide)
  refine switchGauge_swap τ.crossing τ.arc τ.odd hab h.crossingA_mem h.crossingB_mem h.odd_ne
    (fun z hza hzb => ?_) ha hb
  rw [h.crossing_crossingA, h.crossing_crossingB]
  by_cases hz : z = M.crossingC
  · subst hz
    rw [h.crossing_crossingC]
    have hA : M₂.crossingA < M₂.crossingC := M₂.corner_lt_corner (j := 0) (k := 2) (by decide)
    have hB : M₂.crossingB < M₂.crossingC := M₂.corner_lt_corner (j := 1) (k := 2) (by decide)
    have ha' : M.crossingA < M.crossingC := M.corner_lt_corner (j := 0) (k := 2) (by decide)
    have hb' : M.crossingB < M.crossingC := M.corner_lt_corner (j := 1) (k := 2) (by decide)
    exact ⟨iff_of_false ha'.not_gt hb'.not_gt, iff_of_false hB.not_gt hA.not_gt,
      iff_of_true hB hA⟩
  have hout : ∀ k, M.corner k ≠ z := fun k e => by
    fin_cases k
    exacts [hza e.symm, hzb e.symm, hz e.symm]
  have hout₂ : ∀ k, M₂.corner k ≠ τ.crossing z := fun k e => by
    fin_cases k
    exacts [hzb (τ.crossing.injective (e.symm.trans h.crossing_crossingB.symm)),
      hza (τ.crossing.injective (e.symm.trans h.crossing_crossingA.symm)),
      hz (τ.crossing.injective (e.symm.trans h.crossing_crossingC.symm))]
  exact ⟨iff_of_true (M.lt_corner hout 0) (M.lt_corner hout 1),
    iff_of_true (M₂.lt_corner hout₂ 1) (M₂.lt_corner hout₂ 0),
    iff_of_false (M₂.lt_corner hout₂ 1).not_gt (M₂.lt_corner hout₂ 0).not_gt⟩

end IsThreeStep

end Twin

end Canon.LinkHomology
