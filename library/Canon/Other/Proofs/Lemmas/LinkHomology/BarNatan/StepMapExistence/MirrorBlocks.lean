import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorMoveFrame
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMove

/-!
# The states of a third move in the second configuration

A state of a switched triangle is the complement of a state of the mirror image with the same
crossings. The signs of the entries between mirror images are then `1` between states that stand
for the same places and `-1` where `b` takes the place of `a`.

## Main definitions

* `Canon.LinkHomology.ReidemeisterThreeData.mirrorBlock`,
  `Canon.LinkHomology.ReidemeisterThreeData.mirrorBlock'`: the states in blocks.

## Main results

* `Canon.LinkHomology.ReidemeisterThreeData.compl_mirrorBlock`;
* `Canon.LinkHomology.ReidemeisterThreeData.exists_mirrorBlock_eq`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram VirtualTangleDiagram CategoryTheory

variable {k : Type*} [CommRing k] {D D' : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {B : Finset (Fin D.numCrossings)} {J : Finset (Fin D'.numCrossings)}
  {l : Option (MarkedPoint D'.mirror.toUnorientedDiagram →
    MarkedPoint D.mirror.toUnorientedDiagram → Prop)}

/-- An entry between mirror images whose two sums of crossings agree carries no sign. -/
theorem mirrorEntry_of_sum_eq (h : ∑ c ∈ Bᶜ, (c : ℕ) = ∑ c ∈ Jᶜ, (c : ℕ)) :
    mirrorEntry k hD hD' B J l = linkEntry k hD hD' B J
      (l.map fun R p q => ∃ q' p', R q' p' ∧ mirrorPoint D' q' = q ∧ mirrorPoint D p' = p) := by
  rw [mirrorEntry, h, Even.neg_one_pow ⟨_, rfl⟩, one_smul]

/-- An entry between mirror images whose two sums of crossings differ by one carries a sign. -/
theorem mirrorEntry_of_sum_eq_succ (h : ∑ c ∈ Bᶜ, (c : ℕ) = (∑ c ∈ Jᶜ, (c : ℕ)) + 1) :
    mirrorEntry k hD hD' B J l = (-1 : k) • linkEntry k hD hD' B J
      (l.map fun R p q => ∃ q' p', R q' p' ∧ mirrorPoint D' q' = q ∧ mirrorPoint D p' = p) := by
  rw [mirrorEntry, h, Odd.neg_one_pow ⟨∑ c ∈ Jᶜ, (c : ℕ), by ring⟩]

namespace ReidemeisterThreeData

section Sums

variable {E E' : LinkDiagram} (M : ReidemeisterThreeData E E')
  {X : Finset (Fin E.numCrossings)}

theorem crossingB_eq_succ : (M.crossingB : ℕ) = (M.crossingA : ℕ) + 1 := rfl

/-- States in the same places have one sum of crossings. -/
theorem sum_image_samePlace : ∑ c ∈ X.image M.samePlace, (c : ℕ) = ∑ c ∈ X, (c : ℕ) :=
  Finset.sum_image M.samePlace_injective.injOn

/-- Exchanging `a` for `b` raises the sum of crossings by one. -/
theorem sum_exchange (ha : M.crossingA ∈ X) (hb : M.crossingB ∉ X) :
    ∑ c ∈ insert M.crossingB (X.erase M.crossingA), (c : ℕ) = (∑ c ∈ X, (c : ℕ)) + 1 := by
  rw [Finset.sum_insert fun e => hb (Finset.mem_of_mem_erase e),
    ← Finset.add_sum_erase _ (fun c : Fin E.numCrossings => (c : ℕ)) ha, M.crossingB_eq_succ]
  ring

/-- So does exchanging them in the other diagram. -/
theorem sum_exchange' (ha : M.crossingA ∈ X) (hb : M.crossingB ∉ X) :
    ∑ c ∈ insert (M.samePlace M.crossingB) ((X.image M.samePlace).erase (M.samePlace M.crossingA)),
      (c : ℕ) = (∑ c ∈ X, (c : ℕ)) + 1 := by
  rw [← Finset.image_erase M.samePlace_injective, ← Finset.image_insert, M.sum_image_samePlace,
    M.sum_exchange ha hb]

end Sums

variable (M : ReidemeisterThreeData D.mirror D'.mirror)

/-- The states of `D` with given smoothings at the switched corners and given outer state. -/
abbrev mirrorBlock (i : Bool) (q : Bool × Bool) (B : Finset M.Outer) :
    Finset (Fin D.numCrossings) :=
  extendedState (D := D) M.mirrorOuterEmb (triangleState M.mirrorCornerEmb M.mirrorBase i q) B

/-- The states of `D'` with given smoothings at the switched corners and given outer state. -/
abbrev mirrorBlock' (i : Bool) (q : Bool × Bool) (B : Finset M.Outer) :
    Finset (Fin D'.numCrossings) :=
  extendedState (D := D') M.mirrorOuterEmb'
    (triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase i q) B

variable {i : Bool} {q : Bool × Bool} {B : Finset M.Outer}

/-- Outer crossings come first, so blocks of states carry no sign. -/
theorem blockSign_mirrorBlock :
    blockSign M.mirrorOuterEmb (triangleState M.mirrorCornerEmb M.mirrorBase i q) B = 0 ∧
      blockSign M.mirrorOuterEmb' (triangleState M.mirrorSlidCornerEmb M.mirrorSlidBase i q) B
        = 0 := by
  constructor <;> refine blockSign_eq_zero (fun _ _ h => h) (fun x y hy => ?_) B <;>
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hy
  · exact M.lt_corner x.2 (Equiv.swap 0 1 j)
  · show M.samePlace x.1 < Fin.cast M.numCrossings_eq
      (Equiv.swap M.crossingA M.crossingB (M.corner (Equiv.swap 0 1 j)))
    rw [show Equiv.swap M.crossingA M.crossingB (M.corner (Equiv.swap 0 1 j)) = M.corner j from
      (M.corner_injective.swap_apply 0 1 _).trans
        (congrArg M.corner (Equiv.swap_apply_self 0 1 j))]
    exact M.lt_corner x.2 _

/-- A state of the switched triangle stands for the opposite one of the mirror image. -/
theorem compl_mirrorBlock :
    ((M.mirrorBlock i q B)ᶜ : Finset (Fin D.numCrossings)) =
      M.blockState i (!q.2, !q.1) Bᶜ := by
  have hm := M.isTriangleMove_mirror
  have h := hm.mem_iff (i := i) (q := q)
  have hout : ∀ j, ∀ x : M.Outer, M.mirrorOuterEmb x ≠ M.mirrorCornerEmb j := fun j x e =>
    x.2 (Equiv.swap 0 1 j) e.symm
  refine M.eq_blockState (fun x => ?_) ?_ ?_ ?_
  · exact Finset.mem_compl.trans
      ((not_congr (preimage_joinState (hm.not_mem _ _) B x)).trans Finset.mem_compl.symm)
  · refine Finset.mem_compl.trans
      ((not_congr ((mem_joinState_of_local (hout 1)).trans h.2.1)).trans ?_)
    cases q.2 <;> simp
  · refine Finset.mem_compl.trans
      ((not_congr ((mem_joinState_of_local (hout 0)).trans h.1)).trans ?_)
    cases q.1 <;> simp
  · refine Finset.mem_compl.trans
      ((not_congr ((mem_joinState_of_local (hout 2)).trans h.2.2)).trans ?_)
    rw [M.mirrorBase_two]
    cases i <;> simp

/-- So does a state of the switched slid triangle. -/
theorem compl_mirrorBlock' :
    ((M.mirrorBlock' i q B)ᶜ : Finset (Fin D'.numCrossings)) =
      M.blockState' i (!q.2, !q.1) Bᶜ := by
  have hm := M.isTriangleMove_mirror
  have h := hm.symm.mem_iff (i := i) (q := q)
  have hs : ∀ j, M.mirrorSlidCornerEmb j = M.samePlace (M.corner j) := fun j =>
    congrArg (Fin.cast M.numCrossings_eq) ((M.corner_injective.swap_apply 0 1 _).trans
      (congrArg M.corner (Equiv.swap_apply_self 0 1 j)))
  have hout : ∀ j, ∀ x : M.Outer, M.mirrorOuterEmb' x ≠ M.mirrorSlidCornerEmb j := fun j x e =>
    x.2 j (M.samePlace_injective (e.trans (hs j))).symm
  refine M.eq_blockState' (fun x => ?_) ?_ ?_ ?_
  · exact Finset.mem_compl.trans
      ((not_congr (preimage_joinState (hm.not_mem' _ _) B x)).trans Finset.mem_compl.symm)
  · rw [show M.samePlace M.crossingA = M.mirrorSlidCornerEmb 0 from (hs 0).symm]
    refine Finset.mem_compl.trans
      ((not_congr ((mem_joinState_of_local (hout 0)).trans h.1)).trans ?_)
    cases q.1 <;> simp
  · rw [show M.samePlace M.crossingB = M.mirrorSlidCornerEmb 1 from (hs 1).symm]
    refine Finset.mem_compl.trans
      ((not_congr ((mem_joinState_of_local (hout 1)).trans h.2.1)).trans ?_)
    cases q.2 <;> simp
  · rw [show M.samePlace M.crossingC = M.mirrorSlidCornerEmb 2 from (hs 2).symm]
    refine Finset.mem_compl.trans
      ((not_congr ((mem_joinState_of_local (hout 2)).trans h.2.2)).trans ?_)
    rw [hm.third.trans M.mirrorBase_two]
    cases i <;> simp

/-- The states of `D'` in the same places as those of a block of `D`. -/
theorem image_compl_mirrorBlock :
    ((M.mirrorBlock i q B)ᶜ : Finset (Fin D.numCrossings)).image M.samePlace =
      ((M.mirrorBlock' i q.swap B)ᶜ : Finset (Fin D'.numCrossings)) := by
  refine (congrArg (Finset.image M.samePlace) M.compl_mirrorBlock).trans ?_
  exact (M.image_blockState (i := i) (q := (!q.2, !q.1)) (B := Bᶜ)).trans
    (M.compl_mirrorBlock' (i := i) (q := q.swap) (B := B)).symm

theorem inSummand_compl_mirrorBlock :
    M.InSummand ((M.mirrorBlock i q B)ᶜ : Finset (Fin D.numCrossings)) ↔
      i = true ∨ q = (true, false) := by
  refine (Iff.of_eq (congrArg M.InSummand M.compl_mirrorBlock)).trans
    (M.inSummand_blockState.trans (or_congr_right ?_))
  obtain ⟨x, y⟩ := q
  cases x <;> cases y <;> simp

/-- A block of `D` lies in the common retract only if it is the middle one or in the kept layer. -/
theorem exists_mirrorBlock_eq {J : Finset (Fin D.numCrossings)} (hJ : M.InSummand Jᶜ) :
    ∃ i q B, (i = true ∨ i = false ∧ q = (true, false)) ∧ M.mirrorBlock i q B = J := by
  obtain ⟨i, q, B, hi, hB⟩ := M.exists_blockState_eq hJ
  refine ⟨i, (!q.2, !q.1), Bᶜ, hi.imp_right fun h => ⟨h.1, by rw [h.2]; rfl⟩, ?_⟩
  refine compl_injective ((M.compl_mirrorBlock).trans (Eq.trans ?_ hB))
  rw [compl_compl, Bool.not_not, Bool.not_not]

end ReidemeisterThreeData

end Canon.LinkHomology

end
