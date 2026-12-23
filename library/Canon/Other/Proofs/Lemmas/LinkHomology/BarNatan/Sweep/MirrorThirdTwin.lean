import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.MirrorThirdKept
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.ThirdMoveTwinMap

/-!
# The links of twin third moves in the second configuration

A third move of twins in the second configuration is one of their mirror images, which are twins.
So the states and links of the retract correspond, and with them the signs of the links turned
upside down: a state linked to one of the retract has its gauge, and the two sums of crossings
differ alike in both twins.

## Main results

* `LinkHomology.Twin.IsThreeStep.cylinder_comp_mirrorKeptEntry`,
  `LinkHomology.Twin.IsThreeStep.cylinder_comp_mirrorInverseKeptEntry`: the kept entries are
  carried;
* `LinkHomology.Twin.IsThreeStep.gauge_mirrorKeptEntry`,
  `LinkHomology.Twin.IsThreeStep.gauge_mirrorInverseKeptEntry`: they join states of one gauge.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory
open VirtualTangleDiagram (ofLinkDiagram)

namespace ReidemeisterThreeData

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D') {X : Finset (Fin D.numCrossings)}

/-- A state linked to one of the retract before the move has its sum of crossings or one more. -/
theorem sum_leftLink (hX : M.InSummand X) {A : Finset (Fin D.numCrossings)}
    (hA : M.leftLink X A ≠ none) :
    ∑ c ∈ A, (c : ℕ) = (∑ c ∈ X, (c : ℕ)) + if A = X then 0 else 1 := by
  rw [leftLink] at hA
  split_ifs at hA with h₁ h₂
  · rw [h₁, if_pos rfl, add_zero]
  · rw [if_neg h₁, h₂.2]
    obtain ⟨ha, hb⟩ := hX.resolve_left h₂.1
    exact M.sum_exchange ha hb
  · exact absurd rfl hA

/-- A state linked to one of the retract after the move has its sum of crossings or one more. -/
theorem sum_rightLink (hX : M.InSummand X) {C : Finset (Fin D'.numCrossings)}
    (hC : M.rightLink X C ≠ none) :
    ∑ c ∈ C, (c : ℕ) = (∑ c ∈ X, (c : ℕ)) + if C = X.image M.samePlace then 0 else 1 := by
  simp only [rightLink] at hC
  split_ifs at hC with h₁ h₂ h₃ h₄
  · rw [if_pos h₂, h₂, M.sum_image_samePlace, add_zero]
  · exact absurd rfl hC
  · obtain ⟨ha, hb⟩ := hX.resolve_left h₁
    rw [h₃, M.sum_exchange' ha hb, if_neg fun e => ?_]
    have := congrArg (fun s => M.samePlace M.crossingB ∈ s) e
    simp [M.samePlace_injective.mem_finset_image, hb] at this
  · rw [if_pos h₄, h₄, M.sum_image_samePlace, add_zero]
  · exact absurd rfl hC

theorem exists_image_samePlace (C : Finset (Fin D'.numCrossings)) :
    ∃ P : Finset (Fin D.numCrossings), P.image M.samePlace = C :=
  ⟨C.image (Fin.cast M.numCrossings_eq.symm), by
    rw [Finset.image_image]; exact Finset.image_id'⟩

theorem image_samePlace_compl (S : Finset (Fin D.numCrossings)) :
    (Sᶜ).image M.samePlace = (S.image M.samePlace)ᶜ :=
  Finset.ext fun y => by
    obtain ⟨x, rfl⟩ := (finCongr M.numCrossings_eq).surjective y
    simp [samePlace, finCongr]

section Mirror

variable {k : Type*} [CommRing k] {D D' : LinkDiagram}
  (M : ReidemeisterThreeData D.mirror D'.mirror)
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {B : Finset (Fin D.numCrossings)} {C : Finset (Fin D'.numCrossings)}

theorem mirrorKeptEntry_ne_zero (h : M.mirrorKeptEntry k hD hD' B C ≠ 0) :
    M.leftLink ((M.mirrorSlidMiddle C)ᶜ : Finset (Fin D.numCrossings))
        (Bᶜ : Finset (Fin D.numCrossings)) ≠ none ∧
      M.rightLink ((M.mirrorSlidMiddle C)ᶜ : Finset (Fin D.numCrossings))
        (Cᶜ : Finset (Fin D'.numCrossings)) ≠ none := by
  constructor <;> refine fun e => h ?_ <;>
    simp [mirrorKeptEntry, mirrorEntry, mirrorLinks, linkEntry, e]

theorem mirrorInverseKeptEntry_ne_zero (h : M.mirrorInverseKeptEntry k hD hD' C B ≠ 0) :
    M.leftLink ((M.mirrorMiddle B)ᶜ : Finset (Fin D.numCrossings))
        (Bᶜ : Finset (Fin D.numCrossings)) ≠ none ∧
      M.rightLink ((M.mirrorMiddle B)ᶜ : Finset (Fin D.numCrossings))
        (Cᶜ : Finset (Fin D'.numCrossings)) ≠ none := by
  constructor <;> refine fun e => h ?_ <;>
    simp [mirrorInverseKeptEntry, mirrorEntry, mirrorLinks, linkEntry, e]

end Mirror

end ReidemeisterThreeData

namespace Twin

/-- Entries turned upside down of carried links between states whose sums of crossings differ
alike are carried. -/
theorem cylinder_comp_mirrorEntry (k : Type*) [CommRing k] {D E G G' : LinkDiagram} {τ : Twin D E}
    {σ : Twin G G'} {hD : (ofLinkDiagram D).IsPlanar} {hE : (ofLinkDiagram E).IsPlanar}
    {J : Finset (Fin D.numCrossings)}
    {hG : (ofLinkDiagram G).IsPlanar} {hG' : (ofLinkDiagram G').IsPlanar}
    {S : Finset (Fin G.numCrossings)} {l l'}
    (hl : CarriedLink τ σ J S (mirrorLinks l) (mirrorLinks l'))
    (hs : l ≠ none → ∃ e, ∑ c ∈ Sᶜ, (c : ℕ) = (∑ c ∈ Jᶜ, (c : ℕ)) + e ∧
      ∑ c ∈ (σ.state S)ᶜ, (c : ℕ) = (∑ c ∈ (τ.state J)ᶜ, (c : ℕ)) + e) :
    (σ.cylinder k S ≫ mirrorEntry k hG' hE (σ.state S) (τ.state J) l' :
        StateHom k hG hE S (τ.state J)) =
      mirrorEntry k hG hD S J l ≫ τ.cylinder k J := by
  rw [mirrorEntry_eq_smul, mirrorEntry_eq_smul, Linear.comp_smul, Linear.smul_comp,
    cylinder_comp_linkEntry (hD' := hG') (hE' := hE) hl.flip]
  rcases eq_or_ne l none with rfl | hne
  · simp only [mirrorLinks, Option.map_none, linkEntry, Option.elim_none, Limits.zero_comp,
      smul_zero]
  obtain ⟨e, h₁, h₂⟩ := hs hne
  rw [h₁, h₂]
  refine congrArg (· • _) (neg_one_pow_congr ?_)
  simp only [Nat.even_add]
  tauto

/-- The twin of a state of a mirror image, by complements. -/
theorem mirror_state {D E : LinkDiagram} (τ : Twin D E) (X : Finset (Fin D.numCrossings)) :
    τ.mirror.state X = ((τ.state Xᶜ)ᶜ : Finset (Fin E.numCrossings)) :=
  (congrArg τ.mirror.state (compl_compl X).symm).trans (mirror_state_compl Xᶜ)

namespace IsThreeStep

section General

variable {D D' E E' : LinkDiagram} {τ : Twin D E} {τ' : Twin D' E'}
  {M : ReidemeisterThreeData D D'} {M₂ : ReidemeisterThreeData E E'} (h : IsThreeStep τ τ' M M₂)
  {X : Finset (Fin D.numCrossings)}
include h

/-- Moving the `1` from `a` to `b` keeps the gauge of the complement. -/
theorem gauge_compl_swapped (ha : M.crossingA ∈ X) (hb : M.crossingB ∉ X) :
    τ.gauge (M.swapped X)ᶜ = τ.gauge Xᶜ := by
  obtain ⟨hab, -, -⟩ := M.crossing_ne
  have e : M.swapped (M.swapped X)ᶜ = Xᶜ := by
    ext x
    simp only [ReidemeisterThreeData.swapped, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_compl]
    by_cases hxa : x = M.crossingA
    · subst hxa
      simp [hab, ha]
    by_cases hxb : x = M.crossingB
    · subst hxb
      simp [hb]
    simp [hxa, hxb]
  rw [← e]
  refine (h.gauge_swap ?_ ?_).symm <;> simp [ReidemeisterThreeData.swapped, hab]

/-- The complement of a state linked to one of the retract before the move has the gauge of its
complement. -/
theorem gauge_compl_leftLink (hX : M.InSummand X) {A : Finset (Fin D.numCrossings)}
    (hA : M.leftLink X A ≠ none) : τ.gauge Aᶜ = τ.gauge Xᶜ := by
  rw [ReidemeisterThreeData.leftLink] at hA
  split_ifs at hA with h₁ h₂
  · rw [h₁]
  · obtain ⟨ha, hb⟩ := hX.resolve_left h₂.1
    rw [h₂.2]
    exact h.gauge_compl_swapped ha hb
  · exact absurd rfl hA

/-- So has the complement of one linked to it after the move. -/
theorem gauge_compl_rightLink (hX : M.InSummand X) {C : Finset (Fin D'.numCrossings)}
    (hC : M.rightLink X C ≠ none) : τ'.gauge Cᶜ = τ.gauge Xᶜ := by
  simp only [ReidemeisterThreeData.rightLink, ← M.image_swapped] at hC
  split_ifs at hC with h₁ h₂ h₃ h₄
  · rw [h₂, ← M.image_samePlace_compl, h.gauge_image]
  · exact absurd rfl hC
  · obtain ⟨ha, hb⟩ := hX.resolve_left h₁
    rw [h₃, ← M.image_samePlace_compl, h.gauge_image, h.gauge_compl_swapped ha hb]
  · rw [h₄, ← M.image_samePlace_compl, h.gauge_image]
  · exact absurd rfl hC

/-- The sums of crossings of linked states differ alike in the twins. -/
theorem sum_state_leftLink (hX : M.InSummand X) {A : Finset (Fin D.numCrossings)}
    (hA : M.leftLink X A ≠ none) :
    ∃ e, ∑ c ∈ A, (c : ℕ) = (∑ c ∈ X, (c : ℕ)) + e ∧
      ∑ c ∈ τ.state A, (c : ℕ) = (∑ c ∈ τ.state X, (c : ℕ)) + e := by
  refine ⟨_, M.sum_leftLink hX hA, (M₂.sum_leftLink (h.inSummand_state.2 hX) fun e =>
    hA ((h.carriedLink_leftLink hX A).eq_none_iff.2 e)).trans ?_⟩
  simp only [τ.state.injective.eq_iff]

theorem sum_state_rightLink (hX : M.InSummand X) {C : Finset (Fin D'.numCrossings)}
    (hC : M.rightLink X C ≠ none) :
    ∃ e, ∑ c ∈ C, (c : ℕ) = (∑ c ∈ X, (c : ℕ)) + e ∧
      ∑ c ∈ τ'.state C, (c : ℕ) = (∑ c ∈ τ.state X, (c : ℕ)) + e := by
  refine ⟨_, M.sum_rightLink hX hC, (M₂.sum_rightLink (h.inSummand_state.2 hX) fun e =>
    hC ((h.carriedLink_rightLink hX C).eq_none_iff.2 e)).trans ?_⟩
  simp only [← h.state_image, τ'.state.injective.eq_iff]

end General

variable {D D' E E' : LinkDiagram} {τ : Twin D E} {τ' : Twin D' E'}
  {M : ReidemeisterThreeData D.mirror D'.mirror} {M₂ : ReidemeisterThreeData E.mirror E'.mirror}
  (h : IsThreeStep τ.mirror τ'.mirror M M₂) (k : Type*) [CommRing k]
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {hE : (ofLinkDiagram E).IsPlanar} {hE' : (ofLinkDiagram E').IsPlanar}
  {J : Finset (Fin D.numCrossings)} (hJ : M.InSummand (Jᶜ : Finset (Fin D.numCrossings)))
include h

include hJ in
/-- The columns before the move are carried. -/
theorem cylinder_comp_mirrorEntry_leftLink (B : Finset (Fin D.numCrossings)) :
    (τ.cylinder k B ≫ mirrorEntry k hE hE (τ.state B) (τ.state J)
        (M₂.leftLink ((τ.state J)ᶜ : Finset (Fin E.numCrossings))
          ((τ.state B)ᶜ : Finset (Fin E.numCrossings))) :
        StateHom k hD hE B (τ.state J)) =
      mirrorEntry k hD hD B J (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
        (Bᶜ : Finset (Fin D.numCrossings))) ≫ τ.cylinder k J := by
  have hc := h.carriedLink_leftLink hJ (Bᶜ : Finset (Fin D.numCrossings))
  have hs := h.sum_state_leftLink hJ (A := (Bᶜ : Finset (Fin D.numCrossings)))
  rw [mirror_state_compl, mirror_state_compl] at hc hs
  exact Twin.cylinder_comp_mirrorEntry k (hc.mirrorLinks rfl rfl) hs

include hJ in
/-- The columns after the move are carried. -/
theorem cylinder_comp_mirrorEntry_rightLink (C : Finset (Fin D'.numCrossings)) :
    (τ'.cylinder k C ≫ mirrorEntry k hE' hE (τ'.state C) (τ.state J)
        (M₂.rightLink ((τ.state J)ᶜ : Finset (Fin E.numCrossings))
          ((τ'.state C)ᶜ : Finset (Fin E'.numCrossings))) :
        StateHom k hD' hE C (τ.state J)) =
      mirrorEntry k hD' hD C J (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
        (Cᶜ : Finset (Fin D'.numCrossings))) ≫ τ.cylinder k J := by
  have hc := h.carriedLink_rightLink hJ (Cᶜ : Finset (Fin D'.numCrossings))
  have hs := h.sum_state_rightLink hJ (C := (Cᶜ : Finset (Fin D'.numCrossings)))
  rw [mirror_state_compl, mirror_state_compl] at hc hs
  exact Twin.cylinder_comp_mirrorEntry k (hc.mirrorLinks rfl rfl) hs

include hJ in
/-- The links from the retract into the two brackets are carried. -/
theorem cylinder_comp_mirrorLinks :
    (∀ B, (τ.cylinder k J ≫ linkEntry k hE hE (τ.state J) (τ.state B)
        (mirrorLinks (M₂.leftLink ((τ.state J)ᶜ : Finset (Fin E.numCrossings))
          ((τ.state B)ᶜ : Finset (Fin E.numCrossings)))) :
        StateHom k hD hE J (τ.state B)) =
      linkEntry k hD hD J B (mirrorLinks (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
        (Bᶜ : Finset (Fin D.numCrossings)))) ≫ τ.cylinder k B) ∧
    ∀ C, (τ.cylinder k J ≫ linkEntry k hE hE' (τ.state J) (τ'.state C)
        (mirrorLinks (M₂.rightLink ((τ.state J)ᶜ : Finset (Fin E.numCrossings))
          ((τ'.state C)ᶜ : Finset (Fin E'.numCrossings)))) :
        StateHom k hD hE' J (τ'.state C)) =
      linkEntry k hD hD' J C (mirrorLinks (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
        (Cᶜ : Finset (Fin D'.numCrossings)))) ≫ τ'.cylinder k C := by
  refine ⟨fun B => ?_, fun C => ?_⟩
  · have hc := h.carriedLink_leftLink hJ (Bᶜ : Finset (Fin D.numCrossings))
    rw [mirror_state_compl, mirror_state_compl] at hc
    exact cylinder_comp_linkEntry (hc.mirrorLinks rfl rfl)
  · have hc := h.carriedLink_rightLink hJ (Cᶜ : Finset (Fin D'.numCrossings))
    rw [mirror_state_compl, mirror_state_compl] at hc
    exact cylinder_comp_linkEntry (hc.mirrorLinks rfl rfl)

/-- The states of the retract correspond. -/
theorem state_mirrorMiddle (B : Finset (Fin D.numCrossings)) :
    M₂.mirrorMiddle (τ.state B) = τ.state (M.mirrorMiddle B) := by
  have e := h.state_middle (Bᶜ : Finset (Fin D.numCrossings))
  rw [mirror_state_compl] at e
  replace e := (τ.mirror_state _).symm.trans e
  exact (congrArg (compl : Finset (Fin E.numCrossings) → _) e.symm).trans (compl_compl _)

theorem state_mirrorSlidMiddle (C : Finset (Fin D'.numCrossings)) :
    M₂.mirrorSlidMiddle (τ'.state C) = τ.state (M.mirrorSlidMiddle C) := by
  obtain ⟨P, hP⟩ := M.exists_image_samePlace (Cᶜ : Finset (Fin D'.numCrossings))
  have e := h.state_middle P
  have hP₂ : ((τ'.state C)ᶜ : Finset (Fin E'.numCrossings)) =
      (τ.mirror.state P).image M₂.samePlace :=
    (mirror_state_compl C).symm.trans ((congrArg τ'.mirror.state hP.symm).trans (h.state_image P))
  replace e := (τ.mirror_state _).symm.trans e
  simp only [ReidemeisterThreeData.mirrorSlidMiddle, hP₂, ← hP, M₂.inverseMiddle_image,
    M.inverseMiddle_image]
  exact (congrArg (compl : Finset (Fin E.numCrossings) → _) e.symm).trans (compl_compl _)

/-- The kept entries are carried. -/
theorem cylinder_comp_mirrorKeptEntry (B : Finset (Fin D.numCrossings))
    (C : Finset (Fin D'.numCrossings)) :
    (τ.cylinder k B ≫ M₂.mirrorKeptEntry k hE hE' (τ.state B) (τ'.state C) :
        StateHom k hD hE' B (τ'.state C)) =
      M.mirrorKeptEntry k hD hD' B C ≫ τ'.cylinder k C := by
  obtain ⟨P, hP⟩ := M.exists_image_samePlace (Cᶜ : Finset (Fin D'.numCrossings))
  have hJ : M.InSummand ((M.mirrorSlidMiddle C)ᶜ : Finset (Fin D.numCrossings)) :=
    (congrArg M.InSummand (compl_compl _)).mpr (M.inSummand_middle _)
  have hm := h.state_mirrorSlidMiddle C
  have hs : M₂.crossingC ∈ M₂.inverseMiddle ((τ'.state C)ᶜ : Finset (Fin E'.numCrossings)) ↔
      M.crossingC ∈ M.inverseMiddle (Cᶜ : Finset (Fin D'.numCrossings)) := by
    have hP₂ : ((τ'.state C)ᶜ : Finset (Fin E'.numCrossings)) =
        (τ.mirror.state P).image M₂.samePlace :=
      (mirror_state_compl C).symm.trans
        ((congrArg τ'.mirror.state hP.symm).trans (h.state_image P))
    rw [hP₂, ← hP, M₂.inverseMiddle_image, M.inverseMiddle_image, ← h.state_middle]
    exact (h.mem_state_corners _).2.2
  rw [ReidemeisterThreeData.mirrorKeptEntry, ReidemeisterThreeData.mirrorKeptEntry, hm,
    if_congr hs rfl rfl, Linear.comp_smul, Linear.smul_comp, ← Category.assoc,
    h.cylinder_comp_mirrorEntry_leftLink k hJ B, Category.assoc, Category.assoc,
    (h.cylinder_comp_mirrorLinks k hJ).2 C]

/-- States joined by a kept entry have one gauge. -/
theorem gauge_mirrorKeptEntry {B : Finset (Fin D.numCrossings)} {C : Finset (Fin D'.numCrossings)}
    (hne : M.mirrorKeptEntry k hD hD' B C ≠ 0) : τ.gauge B + τ'.gauge C = 0 := by
  have hJ : M.InSummand ((M.mirrorSlidMiddle C)ᶜ : Finset (Fin D.numCrossings)) :=
    (congrArg M.InSummand (compl_compl _)).mpr (M.inSummand_middle _)
  obtain ⟨hl, hr⟩ := M.mirrorKeptEntry_ne_zero hne
  have eB : τ.mirror.gauge B = τ.mirror.gauge (M.mirrorSlidMiddle C) := by
    exact (congrArg _ (compl_compl _)).symm.trans
      ((h.gauge_compl_leftLink hJ hl).trans (congrArg _ (compl_compl _)))
  have eC : τ'.mirror.gauge C = τ.mirror.gauge (M.mirrorSlidMiddle C) := by
    exact (congrArg _ (compl_compl _)).symm.trans
      ((h.gauge_compl_rightLink hJ hr).trans (congrArg _ (compl_compl _)))
  show τ.mirror.gauge B + τ'.mirror.gauge C = 0
  rw [eB, eC]
  exact (by decide : ∀ z : ZMod 2, z + z = 0) _

/-- The kept entries of the inverse are carried. -/
theorem cylinder_comp_mirrorInverseKeptEntry (C : Finset (Fin D'.numCrossings))
    (B : Finset (Fin D.numCrossings)) :
    (τ'.cylinder k C ≫ M₂.mirrorInverseKeptEntry k hE hE' (τ'.state C) (τ.state B) :
        StateHom k hD' hE C (τ.state B)) =
      M.mirrorInverseKeptEntry k hD hD' C B ≫ τ.cylinder k B := by
  have hJ : M.InSummand ((M.mirrorMiddle B)ᶜ : Finset (Fin D.numCrossings)) :=
    (congrArg M.InSummand (compl_compl _)).mpr (M.inSummand_middle _)
  rw [ReidemeisterThreeData.mirrorInverseKeptEntry, ReidemeisterThreeData.mirrorInverseKeptEntry,
    h.state_mirrorMiddle B, ← Category.assoc,
    h.cylinder_comp_mirrorEntry_rightLink k (hD := hD) (hE' := hE') hJ C,
    Category.assoc, Category.assoc,
    (h.cylinder_comp_mirrorLinks k (hD' := hD') (hE' := hE') hJ).1 B]

/-- States joined by a kept entry of the inverse have one gauge. -/
theorem gauge_mirrorInverseKeptEntry {C : Finset (Fin D'.numCrossings)}
    {B : Finset (Fin D.numCrossings)} (hne : M.mirrorInverseKeptEntry k hD hD' C B ≠ 0) :
    τ'.gauge C + τ.gauge B = 0 := by
  have hJ : M.InSummand ((M.mirrorMiddle B)ᶜ : Finset (Fin D.numCrossings)) :=
    (congrArg M.InSummand (compl_compl _)).mpr (M.inSummand_middle _)
  obtain ⟨hl, hr⟩ := M.mirrorInverseKeptEntry_ne_zero hne
  have eB : τ.mirror.gauge B = τ.mirror.gauge (M.mirrorMiddle B) := by
    exact (congrArg _ (compl_compl _)).symm.trans
      ((h.gauge_compl_leftLink hJ hl).trans (congrArg _ (compl_compl _)))
  have eC : τ'.mirror.gauge C = τ.mirror.gauge (M.mirrorMiddle B) := by
    exact (congrArg _ (compl_compl _)).symm.trans
      ((h.gauge_compl_rightLink hJ hr).trans (congrArg _ (compl_compl _)))
  show τ'.mirror.gauge C + τ.mirror.gauge B = 0
  rw [eB, eC]
  exact (by decide : ∀ z : ZMod 2, z + z = 0) _

end IsThreeStep

end Twin

end Canon.LinkHomology
