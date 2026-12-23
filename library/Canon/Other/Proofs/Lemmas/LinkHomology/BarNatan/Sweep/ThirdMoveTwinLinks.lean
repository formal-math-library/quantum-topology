import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.CarriedLinks
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.ThirdMovePoints
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.ThirdMoveTwin

/-!
# The links of twin third moves

The links of the two inclusions of the common retract of a third move are carried to those of its
twin.

## Main results

* `LinkHomology.Twin.IsThreeStep.carriedLink_leftLink`,
  `LinkHomology.Twin.IsThreeStep.carriedLink_rightLink`;
* `LinkHomology.Twin.IsThreeStep.gauge_leftLink`, `LinkHomology.Twin.IsThreeStep.gauge_rightLink`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram
open LinkHomology.Triangle (bits)

namespace ReidemeisterThreeData

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')

theorem image_swapped (S : Finset (Fin D.numCrossings)) :
    (M.swapped S).image M.samePlace =
      insert (M.samePlace M.crossingB) ((S.image M.samePlace).erase (M.samePlace M.crossingA)) := by
  rw [swapped, Finset.image_insert, Finset.image_erase M.samePlace_injective]

/-- The middle state is one of the retract. -/
theorem inSummand_middle (B : Finset (Fin D.numCrossings)) : M.InSummand (M.middle B) := by
  unfold middle
  split_ifs with hc
  · exact .inl hc
  · exact .inr ⟨Finset.mem_insert_self _ _, by simp [M.crossing_ne.1.symm]⟩

theorem markedCircle_small {S : Finset (Fin D.numCrossings)} (hc : M.crossingC ∉ S)
    (ha : M.crossingA ∉ S) (hb : M.crossingB ∈ S) (u : MarkedPoint D.toUnorientedDiagram) :
    markedCircle u S = markedCircle (.inl (M.crossingB, M.t)) S ↔ M.IsSidePoint u := by
  rw [← M.localSlot_eq.2.2.2.2.2.1]
  exact M.markedCircle_sides (by simp [M.cornerBits_eq, ha, hb, hc]) u

theorem markedCircle_slid_small {C : Finset (Fin D'.numCrossings)}
    (hc : M.samePlace M.crossingC ∉ C) (ha : M.samePlace M.crossingA ∈ C)
    (hb : M.samePlace M.crossingB ∉ C) (u : MarkedPoint D'.toUnorientedDiagram) :
    markedCircle u C = markedCircle (M.slidPoint (.inl (M.crossingB, M.t))) C ↔
      M.IsSlidSidePoint u := by
  rw [← M.localSlot_eq.2.2.2.2.2.1]
  exact M.markedCircle_slid_sides (by simp [M.cornerBits'_eq, ha, hb, hc]) u

end ReidemeisterThreeData

namespace Twin.IsThreeStep

variable {D D' E E' : LinkDiagram} {τ : Twin D E} {τ' : Twin D' E'}
  {M : ReidemeisterThreeData D D'} {M₂ : ReidemeisterThreeData E E'} (h : IsThreeStep τ τ' M M₂)
  {X : Finset (Fin D.numCrossings)}
include h

theorem state_image_swapped (hb : M.crossingB ∉ X) :
    τ'.state ((M.swapped X).image M.samePlace) = (M₂.swapped (τ.state X)).image M₂.samePlace := by
  rw [h.state_image, h.state_swapped hb]

theorem isSlidSidePoint_iff (u : MarkedPoint D'.toUnorientedDiagram) :
    M₂.IsSlidSidePoint (τ'.point u) ↔ M.IsSlidSidePoint u := by
  constructor
  · rintro ⟨l, hl, e⟩
    obtain ⟨m, hm, hp⟩ := (h.isSidePoint_iff (τ.point.symm (.inl (M₂.localSlot l)))).1
      (by rw [Equiv.apply_symm_apply]; exact ⟨l, hl, rfl⟩)
    refine ⟨m, hm, τ'.point.injective ?_⟩
    rw [h.point_slidPoint, ← hp, Equiv.apply_symm_apply, e]
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨m, hm, hp⟩ := (h.isSidePoint_iff (.inl (M.localSlot l))).2 ⟨l, hl, rfl⟩
    exact ⟨m, hm, by rw [h.point_slidPoint, hp]⟩

/-- The links of the inclusion into the bracket before the move are carried. -/
theorem carriedLink_leftLink (hX : M.InSummand X) (A : Finset (Fin D.numCrossings)) :
    CarriedLink τ τ X A (M.leftLink X A) (M₂.leftLink (τ.state X) (τ.state A)) := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨-, -, hcX⟩ := h.mem_state_corners X
  unfold ReidemeisterThreeData.leftLink
  by_cases hA : A = X
  · subst hA
    rw [if_pos rfl, if_pos rfl]
    exact ⟨fun p q e => ⟨τ.point p, τ.point q, e ▸ rfl, rfl, rfl⟩, fun p' q' e =>
      ⟨τ.point.symm p', τ.point.symm p', rfl, by simp, by simp [← e]⟩⟩
  rw [if_neg hA, if_neg fun e => hA (τ.state.injective e)]
  by_cases hc : M.crossingC ∈ X
  · rw [if_neg fun e => e.1 hc, if_neg fun e => e.1 (hcX.2 hc)]
    trivial
  obtain ⟨ha, hb⟩ := hX.resolve_left hc
  have hswap : τ.state A = M₂.swapped (τ.state X) ↔ A = M.swapped X := by
    rw [← h.state_swapped hb, τ.state.injective.eq_iff]
  by_cases hA' : A = M.swapped X
  swap
  · rw [if_neg fun e => hA' e.2, if_neg fun e => hA' (hswap.1 e.2)]
    trivial
  rw [if_pos ⟨hc, hA'⟩, if_pos ⟨fun e => hc (hcX.1 e), hswap.2 hA'⟩]
  subst hA'
  have hmem : M.crossingC ∉ M.swapped X ∧ M.crossingA ∉ M.swapped X ∧
      M.crossingB ∈ M.swapped X := by
    simp [ReidemeisterThreeData.swapped, hc, hab, hac.symm, hbc.symm]
  obtain ⟨ha₂, hb₂, hc₂⟩ := h.mem_state_corners (M.swapped X)
  have key : ∀ p, markedCircle (τ.point p) (τ.state (M.swapped X)) =
        markedCircle (.inl (M₂.crossingB, M₂.t)) (τ.state (M.swapped X)) ↔
      markedCircle p (M.swapped X) =
        markedCircle (.inl (M.crossingB, M.t)) (M.swapped X) := fun p => by
    rw [M.markedCircle_small hmem.1 hmem.2.1 hmem.2.2,
      M₂.markedCircle_small (fun e => hmem.1 (hc₂.1 e)) (fun e => ha₂.1 e hmem.2.2)
        (hb₂.2 hmem.2.1),
      h.isSidePoint_iff]
  refine ⟨?_, ?_⟩
  · rintro p q ⟨rfl, hp⟩
    exact ⟨τ.point q, τ.point q, ⟨rfl, fun e => hp ((key q).1 e)⟩, rfl, rfl⟩
  · rintro p' q' ⟨rfl, hp⟩
    refine ⟨τ.point.symm q', _, ⟨rfl, fun e => hp ?_⟩, by simp, by simp⟩
    simpa using (key _).2 e

/-- The links of the inclusion into the bracket after the move are carried. -/
theorem carriedLink_rightLink (hX : M.InSummand X) (C : Finset (Fin D'.numCrossings)) :
    CarriedLink τ τ' X C (M.rightLink X C) (M₂.rightLink (τ.state X) (τ'.state C)) := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨haX, hbX, hcX⟩ := h.mem_state_corners X
  simp only [ReidemeisterThreeData.rightLink, ← h.state_image]
  by_cases hc : M.crossingC ∈ X
  · rw [if_pos hc, if_pos (hcX.2 hc)]
    by_cases hC : C = X.image M.samePlace
    swap
    · rw [if_neg hC, if_neg fun e => hC (τ'.state.injective e)]
      trivial
    subst hC
    rw [if_pos rfl, if_pos rfl]
    refine (carriedLink_of_circlesAgree (M.circlesAgree_isotopyPoint hc)
      (h.state_image X ▸ M₂.circlesAgree_isotopyPoint (hcX.2 hc)) fun p => ?_).2
    obtain ⟨p₀, hp₀, e⟩ := M.exists_not_isSidePoint hX p
    refine ⟨p₀, e, ?_⟩
    rw [M.isotopyPoint_of_not_isSidePoint hp₀, h.point_slidPoint,
      M₂.isotopyPoint_of_not_isSidePoint fun e => hp₀ ((h.isSidePoint_iff _).1 e)]
  obtain ⟨ha, hb⟩ := hX.resolve_left hc
  rw [if_neg hc, if_neg fun e => hc (hcX.1 e)]
  have hbig : insert (M₂.samePlace M₂.crossingB) ((τ'.state (X.image M.samePlace)).erase
        (M₂.samePlace M₂.crossingA)) =
      τ'.state ((M.swapped X).image M.samePlace) := by
    rw [h.state_image_swapped hb, M₂.image_swapped, h.state_image]
  rw [hbig, ← M.image_swapped X]
  have hbp : (∀ p, markedCircle (τ'.point (M.bigonPoint p))
        (τ'.state ((M.swapped X).image M.samePlace)) =
      markedCircle (M₂.bigonPoint (τ.point p)) (τ'.state ((M.swapped X).image M.samePlace))) ∧
      CarriedLink τ τ' X ((M.swapped X).image M.samePlace) (some fun p q => q = M.bigonPoint p)
        (some fun p q => q = M₂.bigonPoint p) := by
    refine carriedLink_of_circlesAgree (M.circlesAgree_bigonPoint hc ha hb) ?_ fun p => ?_
    · rw [h.state_image_swapped hb]
      exact M₂.circlesAgree_bigonPoint (fun e => hc (hcX.1 e)) (haX.2 hb) fun e => hbX.1 e ha
    obtain ⟨p₀, hp₀, e⟩ := M.exists_not_isSidePoint hX p
    refine ⟨p₀, e, ?_⟩
    rw [M.bigonPoint_of_not_isSidePoint hp₀, h.point_slidPoint,
      M₂.bigonPoint_of_not_isSidePoint fun e => hp₀ ((h.isSidePoint_iff _).1 e)]
  by_cases hC : C = (M.swapped X).image M.samePlace
  · subst hC
    rw [if_pos rfl, if_pos rfl]
    exact hbp.2
  rw [if_neg hC, if_neg fun e => hC (τ'.state.injective e)]
  by_cases hC' : C = X.image M.samePlace
  swap
  · rw [if_neg hC', if_neg fun e => hC' (τ'.state.injective e)]
    trivial
  subst hC'
  rw [if_pos rfl, if_pos rfl]
  have hmem : M.samePlace M.crossingC ∉ X.image M.samePlace ∧
      M.samePlace M.crossingA ∈ X.image M.samePlace ∧
      M.samePlace M.crossingB ∉ X.image M.samePlace := by
    simp [M.samePlace_injective.mem_finset_image, hc, ha, hb]
  have key : ∀ q, markedCircle (τ'.point q) (τ'.state (X.image M.samePlace)) =
        markedCircle (M₂.slidPoint (.inl (M₂.crossingB, M₂.t)))
          (τ'.state (X.image M.samePlace)) ↔
      markedCircle q (X.image M.samePlace) =
        markedCircle (M.slidPoint (.inl (M.crossingB, M.t))) (X.image M.samePlace) := fun q => by
    rw [M.markedCircle_slid_small hmem.1 hmem.2.1 hmem.2.2, h.state_image,
      M₂.markedCircle_slid_small, h.isSlidSidePoint_iff]
    · exact fun e => hc (hcX.1 (M₂.samePlace_injective.mem_finset_image.1 e))
    · exact M₂.samePlace_injective.mem_finset_image.2 (haX.2 hb)
    · exact fun e => hbX.1 (M₂.samePlace_injective.mem_finset_image.1 e) ha
  have hbig₂ : τ'.state ((M.swapped X).image M.samePlace) = insert (M₂.samePlace M₂.crossingB)
      (((τ.state X).image M₂.samePlace).erase (M₂.samePlace M₂.crossingA)) := by
    rw [h.state_image_swapped hb, M₂.image_swapped]
  refine ⟨fun p q e => ⟨τ.point p, τ'.point q, ⟨?_, fun e' => e.2 ((key q).1 e')⟩, rfl, rfl⟩,
    fun p' q' e => ⟨τ.point.symm p', τ'.point.symm q', ⟨?_, fun e' => e.2 ?_⟩, by simp, by simp⟩⟩
  · rw [← hbig₂]
    exact (hbp.1 p).symm.trans ((τ'.markedCircle_point _ _ _).2 e.1)
  · refine (τ'.markedCircle_point _ _ _).1 ((hbp.1 _).trans ?_)
    have he := e.1
    rw [← hbig₂] at he
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact he
  · simpa using (key _).2 e'

/-- A state reached from one of the retract by the inclusion before the move has its gauge. -/
theorem gauge_leftLink (hX : M.InSummand X) {A : Finset (Fin D.numCrossings)}
    (hA : M.leftLink X A ≠ none) : τ.gauge A = τ.gauge X := by
  rw [ReidemeisterThreeData.leftLink] at hA
  split_ifs at hA with h₁ h₂
  · rw [h₁]
  · obtain ⟨ha, hb⟩ := hX.resolve_left h₂.1
    rw [h₂.2]
    exact h.gauge_swap ha hb
  · exact absurd rfl hA

/-- A state reached from one of the retract by the inclusion after the move has its gauge. -/
theorem gauge_rightLink (hX : M.InSummand X) {C : Finset (Fin D'.numCrossings)}
    (hC : M.rightLink X C ≠ none) : τ'.gauge C = τ.gauge X := by
  simp only [ReidemeisterThreeData.rightLink, ← M.image_swapped] at hC
  split_ifs at hC with h₁ h₂ h₃ h₄
  · rw [h₂, h.gauge_image]
  · exact absurd rfl hC
  · obtain ⟨ha, hb⟩ := hX.resolve_left h₁
    rw [h₃, h.gauge_image, h.gauge_swap ha hb]
  · rw [h₄, h.gauge_image]
  · exact absurd rfl hC

end Twin.IsThreeStep

end Canon.LinkHomology
