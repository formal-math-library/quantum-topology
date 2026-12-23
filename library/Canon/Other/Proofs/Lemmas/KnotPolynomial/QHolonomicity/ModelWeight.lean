import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.GridRefine

/-!
# The loop weight of the model of a cable

With turnings for the crossings of a diagram the bundles carry loop weights; separating the
crossings of every grid one by one leaves each crossing of the cable as a block, so that every
state of the cable has as loop value the sum over letters of the weight of the model.
-/

namespace Canon.QHolonomicity

open LinkDiagram BracketTransfer Loops

variable {D : LinkDiagram} {j : D.Component → ℕ} {R : Type*} [CommRing R] (A : Rˣ)

/-- A point of a bundle as the last point or the port of its parallel. -/
def rimPoint : BundlePoint D j → ModelPoint D j
  | (q, true) => lastPoint q
  | (q, false) => .inl (q, false)

theorem rimPoint_injective : Function.Injective (rimPoint (D := D) (j := j)) := by
  rintro ⟨q, _ | _⟩ ⟨r, _ | _⟩ h <;> simp only [rimPoint] at h
  · simpa using h
  · exact absurd h.symm (lastPoint_ne_port r q)
  · exact absurd h (lastPoint_ne_port q r)
  · have h' := congrArg modelEdge h
    simp only [modelEdge_lastPoint, Sum.inl.injEq, Prod.mk.injEq, and_true] at h'
    simpa using congrArg Parallel.prev h'

theorem modelEdge_rimPoint (a : BundlePoint D j) :
    modelEdge (rimPoint a) = rimPoint (bundleEdge a) := by
  obtain ⟨q, _ | _⟩ := a
  · rfl
  · exact modelEdge_lastPoint q

theorem visiblePoints_univ :
    visiblePoints (Finset.univ : Finset (Fin (D.cable j).numCrossings)) =
      (Finset.univ : Finset (BundlePoint D j)).image rimPoint := by
  ext z
  simp only [mem_visiblePoints, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hz
    obtain ⟨q, o⟩ | ⟨a, o⟩ := z <;> cases o
    · exact ⟨(q, false), rfl⟩
    · by_cases h : 0 < D.crossedCopies j q.1
      · exact absurd ⟨⟨q.1, q.2, ⟨0, h⟩⟩, Finset.mem_univ _, .inr (by simp [modelEdge])⟩ hz
      · exact ⟨(q, true), by simp [rimPoint, lastPoint, h]⟩
    · exact absurd ⟨a, Finset.mem_univ _, .inl rfl⟩ hz
    · by_cases h : (a.2.2 : ℕ) + 1 < D.crossedCopies j a.1
      · refine absurd ⟨⟨a.1, a.2.1, ⟨a.2.2 + 1, h⟩⟩, Finset.mem_univ _, .inr ?_⟩ hz
        simp [modelEdge]
      · refine ⟨(⟨a.1, a.2.1⟩, true), ?_⟩
        have := a.2.2.isLt
        simp only [rimPoint, lastPoint, dif_pos a.2.2.pos]
        exact congrArg (fun r => Sum.inr (r, true))
          (D.cableVisit_ext j rfl rfl (by simp only; omega))
  · rintro ⟨⟨q, _ | _⟩, rfl⟩
    · exact (not_isHidden_lastPoint _ q).2
    · exact (not_isHidden_lastPoint _ q).1

theorem frameBlock_rimPoint (a : BundlePoint D j) :
    frameBlock Finset.univ (rimPoint a) = .inl a.1.1.1 := by
  obtain ⟨q, _ | _⟩ := a
  · rfl
  · simp only [rimPoint, lastPoint]
    split <;> simp [frameBlock]

theorem framePlace_rimPoint (a : BundlePoint D j) :
    framePlace Finset.univ (rimPoint a) =
      if a.2 then heightPlace a.1 (D.crossedCopies j a.1.1)
      else modelPlace D j (.inl (a.1, false)) := by
  obtain ⟨q, _ | _⟩ := a
  · rfl
  · simp only [rimPoint, lastPoint, if_true]
    split
    · rename_i h
      simp only [framePlace, Finset.mem_univ, if_true, pointParallel, pointHeight]
      rw [Nat.sub_add_cancel h]
    · rename_i h
      simp [framePlace, modelPlace, heightPlace, Nat.eq_zero_of_not_pos h]

theorem idxOf_crossingSlots (a : BundlePoint D j) :
    (D.crossingSlots a.1.1.1).idxOf (bundleSlot a) =
      if a.2 then (if isLeftVisit D a.1.1 then 2 else 1)
      else if isLeftVisit D a.1.1 then 0 else 3 := by
  obtain ⟨⟨⟨c, o⟩, k⟩, s⟩ := a
  cases o <;> cases s <;> cases hp : D.isPositive c <;>
    simp [crossingSlots, bundleSlot, inSlot, outSlot, isLeftVisit, hp]

/-- The rims of the grids fit the vertices of the diagram. -/
theorem fits_rimPoint :
    Fits ((List.finRange D.numCrossings).map D.crossingSlots)
      (fun a : BundlePoint D j => (a.1.1.1 : ℕ))
      fun a => framePlace Finset.univ (rimPoint a) := by
  have hfst : ∀ (c : Fin D.numCrossings) {x}, x ∈ D.crossingSlots c → x.1 = c := by
    intro c x hx
    unfold crossingSlots at hx
    cases hp : D.isPositive c <;> simp [hp] at hx <;> rcases hx with rfl | rfl | rfl | rfl <;> rfl
  have hmem : ∀ a : BundlePoint D j, bundleSlot a ∈ D.crossingSlots a.1.1.1 := by
    intro a
    rw [← List.idxOf_lt_length_iff, idxOf_crossingSlots]
    unfold crossingSlots
    split_ifs <;> simp
  refine ⟨fun a b _ _ => ⟨fun h => ?_, ?_⟩, fun l hl a b ha hb => ?_⟩
  · refine ⟨D.crossingSlots a.1.1.1, List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩, hmem a, ?_⟩
    rw [Fin.ext h]
    exact hmem b
  · rintro ⟨l, hl, ha, hb⟩
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hl
    exact congrArg Fin.val ((hfst c ha).trans (hfst c hb).symm)
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hl
    have hn : (D.crossingSlots c).Nodup := by
      unfold crossingSlots
      split <;> simp
    obtain ⟨⟨⟨c₁, o⟩, k⟩, s⟩ := a
    obtain ⟨⟨⟨c₂, o'⟩, k'⟩, s'⟩ := b
    obtain rfl : c₁ = c := hfst c ha
    obtain rfl : c₂ = c₁ := hfst c₁ hb
    have i1 := idxOf_crossingSlots (j := j) (⟨(c₂, o), k⟩, s)
    have i2 := idxOf_crossingSlots (j := j) (⟨(c₂, o'), k'⟩, s')
    have hk := k.isLt
    have hk' := k'.isLt
    simp only [IsBefore, sublist_pair_iff hn ha hb, bundleSlot_eq_iff, framePlace_rimPoint]
    simp only at i1 i2
    rw [i1, i2]
    cases o <;> cases o' <;> cases s <;> cases s' <;> cases hp : D.isPositive c₂ <;>
      simp [isLeftVisit, hp, modelPlace, heightPlace, bundleOffset, crossedCopies] <;> omega

theorem frameWeight_univ (e : Fin D.numCrossings × Bool → ℤ) (t : Finset (BundlePoint D j)) :
    frameWeight A e Finset.univ (t.image rimPoint) =
      bundleWeight A ((List.finRange D.numCrossings).map D.crossingSlots) e t := by
  have hls : ∀ q : Parallel D j,
      bundleSlot (q, true) ∈ ((List.finRange D.numCrossings).map D.crossingSlots).flatten := by
    intro q
    refine List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨q.1.1, List.mem_finRange _, rfl⟩, ?_⟩
    rw [← List.idxOf_lt_length_iff, idxOf_crossingSlots]
    unfold crossingSlots
    split_ifs <;> simp
  rw [frameWeight, bundleWeight, Finset.filter_true_of_mem fun q _ => hls q,
    Finset.filter_false_of_mem fun a _ => not_not.2 (Finset.mem_univ _), Finset.prod_empty, mul_one]
  refine Finset.prod_congr rfl fun q _ => ?_
  have h1 : lastPoint q ∈ t.image rimPoint ↔ (q, true) ∈ t :=
    rimPoint_injective.mem_finset_image (a := (q, true))
  have h2 : (Sum.inl (q.next, false) : ModelPoint D j) ∈ t.image rimPoint ↔
      (q.next, false) ∈ t := rimPoint_injective.mem_finset_image (a := (q.next, false))
  rw [decide_eq_decide.2 h1, decide_eq_decide.2 h2]

theorem isLoopWeight_visiblePoints_univ {e : Fin D.numCrossings × Bool → ℤ}
    (h : HasTurning D A ((List.finRange D.numCrossings).map D.crossingSlots) e) :
    IsLoopWeight A modelEdge (visiblePoints (Finset.univ : Finset (Fin (D.cable j).numCrossings)))
      (frameBlock Finset.univ) (framePlace Finset.univ) (frameWeight A e Finset.univ) := by
  have hall : bundlePoints D j ((List.finRange D.numCrossings).map D.crossingSlots) =
      Finset.univ := by
    ext a
    simp only [mem_bundlePoints, Finset.mem_univ, iff_true]
    refine List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨a.1.1.1, List.mem_finRange _, rfl⟩, ?_⟩
    rw [← List.idxOf_lt_length_iff, idxOf_crossingSlots]
    unfold crossingSlots
    split_ifs <;> simp
  have h0 := h j _ _ fits_rimPoint
  rw [hall] at h0
  rw [visiblePoints_univ]
  refine IsLoopWeight.map A rimPoint_injective ?_ modelEdge_rimPoint
    fun t _ => frameWeight_univ A e t
  have hb : ∀ a : BundlePoint D j,
      (frameBlock Finset.univ ∘ rimPoint) a = .inl a.1.1.1 := frameBlock_rimPoint
  refine h0.of_refines A (fun a _ b _ hab => ?_) (fun a _ b _ _ => Iff.rfl)
    (fun a _ b _ hab hp => ?_) fun a _ b _ c _ d _ _ _ hab hne => absurd ?_ hne
  · rw [hb, hb] at hab
    exact congrArg Fin.val (Sum.inl.inj hab)
  · refine rimPoint_injective (framePlace_injective (U := Finset.univ)
      (fun _ _ _ _ _ _ => Finset.mem_univ _) ?_ ?_ ?_ hp)
    · exact mem_visiblePoints.1 (visiblePoints_univ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a))
    · exact mem_visiblePoints.1 (visiblePoints_univ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b))
    · rw [frameBlock_rimPoint, frameBlock_rimPoint, Fin.ext hab]
  · rw [hb, hb, Fin.ext hab]

theorem isLoopWeight_visiblePoints {e : Fin D.numCrossings × Bool → ℤ}
    (h : HasTurning D A ((List.finRange D.numCrossings).map D.crossingSlots) e)
    (U : Finset (Fin (D.cable j).numCrossings)) (hU : IsLower U) :
    IsLoopWeight A modelEdge (visiblePoints U) (frameBlock U) (framePlace U)
      (frameWeight A e U) := by
  by_cases hne : U = Finset.univ
  · subst hne
    exact isLoopWeight_visiblePoints_univ A h
  · obtain ⟨x, hx, hV⟩ := exists_minimal_of_ne_univ hU hne
    exact isLoopWeight_separate A e hU hx hV (isLoopWeight_visiblePoints h (insert x U) hV)
termination_by Uᶜ.card
decreasing_by
  rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.2 hx)]
  exact Nat.sub_lt (Finset.card_pos.2 ⟨x, Finset.mem_compl.2 hx⟩) one_pos

theorem slotPoint_apply (x : Fin (D.cable j).numCrossings) (s : Fin 4) :
    slotPoint D j (x, s) =
      (D.cableVisitEquiv j ((D.cableNumbering j).symm x, decide (s = 1 ∨ s = 3)),
        ![false, D.isPositive ((D.cableNumbering j).symm x).1, true,
          !D.isPositive ((D.cableNumbering j).symm x).1] s) :=
  rfl

theorem modelPlace_slotPoint (x : Fin (D.cable j).numCrossings) (s : Fin 4) :
    modelPlace D j (.inr (slotPoint D j (x, s))) =
      if D.isPositive ((D.cableNumbering j).symm x).1 then 3 - ((s : ℕ) : ℤ)
      else ((![0, 3, 2, 1] s : ℕ) : ℤ) := by
  rw [slotPoint_apply]
  generalize (D.cableNumbering j).symm x = y
  obtain ⟨c, u, w⟩ := y
  fin_cases s <;> cases hp : D.isPositive c <;>
    simp [modelPlace, isLeftVisit, cableVisitEquiv, hp]

theorem frameBlock_empty_slotPoint (x : Fin (D.cable j).numCrossings) (s : Fin 4) :
    frameBlock ∅ (.inr (slotPoint D j (x, s))) = .inr x := by
  simp only [slotPoint_apply, frameBlock, visitCrossing, Equiv.symm_apply_apply]
  exact congrArg Sum.inr ((D.cableNumbering j).apply_symm_apply x)

theorem isPlanarPairing_modelPairing (B : Finset (Fin (D.cable j).numCrossings)) :
    IsPlanarPairing Finset.univ (frameBlock ∅) (modelPlace D j) (modelPairing D j B) := by
  have hinv := (D.cable j).smoothPartner_involutive B
  have hne := (D.cable j).smoothPartner_ne B
  have hfst : ∀ x, ((D.cable j).smoothPartner B x).1 = x.1 := fun _ => rfl
  have hplace : ∀ z : ModelPoint D j, framePlace ∅ z = modelPlace D j z := by
    rintro (z | ⟨a, o⟩) <;> simp [framePlace]
  refine ⟨fun _ _ => Finset.mem_univ _, ?_, ?_, ?_, fun a _ b _ hab hp => ?_, ?_⟩
  · rintro (⟨q, o⟩ | a) -
    · simp [modelPairing]
    · simp [modelPairing, hinv _]
  · rintro (⟨q, o⟩ | a) - h
    · simp [modelPairing] at h
    · simp only [modelPairing, Sum.inr.injEq] at h
      exact hne _ (by rw [← (slotPoint D j).symm_apply_eq.2 h.symm])
  · rintro (⟨q, o⟩ | a) -
    · rfl
    · obtain ⟨⟨x, s⟩, rfl⟩ := (slotPoint D j).surjective a
      simp only [modelPairing, Equiv.symm_apply_apply]
      rw [show (D.cable j).smoothPartner B (x, s) = (x, _) from rfl, frameBlock_empty_slotPoint,
        frameBlock_empty_slotPoint]
  · refine framePlace_injective (U := ∅) (fun _ _ h => absurd h (by simp)) ?_ ?_ hab
      (by rw [hplace, hplace, hp])
    all_goals simp [IsHidden]
  · rintro (⟨⟨⟨c, o⟩, k⟩, u⟩ | a) - (⟨⟨⟨c', o'⟩, k'⟩, u'⟩ | a') - hab
    · obtain rfl : c = c' := Sum.inl.inj hab
      have hk := k.isLt
      have hk' := k'.isLt
      cases o <;> cases o' <;> cases u <;> cases u' <;> cases hp : D.isPositive c <;>
        simp [modelPairing, modelPlace, isLeftVisit, crossedCopies, hp] <;> omega
    · obtain ⟨⟨x, s⟩, rfl⟩ := (slotPoint D j).surjective a'
      rw [frameBlock_empty_slotPoint] at hab
      exact absurd hab (by simp [frameBlock])
    · obtain ⟨⟨x, s⟩, rfl⟩ := (slotPoint D j).surjective a
      rw [frameBlock_empty_slotPoint] at hab
      exact absurd hab (by simp [frameBlock])
    · obtain ⟨⟨x, s⟩, rfl⟩ := (slotPoint D j).surjective a
      obtain ⟨⟨y, r⟩, rfl⟩ := (slotPoint D j).surjective a'
      rw [frameBlock_empty_slotPoint, frameBlock_empty_slotPoint] at hab
      obtain rfl : x = y := Sum.inr.inj hab
      simp only [modelPairing, Equiv.symm_apply_apply, UnorientedDiagram.smoothPartner,
        modelPlace_slotPoint]
      by_cases hB : x ∈ B <;> cases hp : D.isPositive ((D.cableNumbering j).symm x).1 <;>
        fin_cases s <;> fin_cases r <;> simp [hB]

/-- Turnings of the crossings of a diagram give the loop weight of the model of every cable. -/
theorem hasModelWeight_of_hasTurning {e : Fin D.numCrossings × Bool → ℤ}
    (h : HasTurning D A ((List.finRange D.numCrossings).map D.crossingSlots) e) :
    HasModelWeight (j := j) A e := by
  intro B
  have hU : IsLower (∅ : Finset (Fin (D.cable j).numCrossings)) :=
    fun _ _ ha => absurd ha (by simp)
  have h0 := isLoopWeight_visiblePoints A h ∅ hU
  have hs : visiblePoints (∅ : Finset (Fin (D.cable j).numCrossings)) =
      (Finset.univ : Finset (ModelPoint D j)) := by
    ext z
    simp [mem_visiblePoints, IsHidden]
  have hp : framePlace (D := D) (j := j) ∅ = modelPlace D j := by
    funext z
    obtain z | ⟨a, o⟩ := z <;> simp [framePlace]
  have hw : (frameWeight A e ∅ : Finset (ModelPoint D j) → R) = modelWeight D j A e := by
    funext t
    simp [frameWeight, modelWeight, innerWeight]
  rw [hs, hp, hw] at h0
  exact h0 _ (isPlanarPairing_modelPairing B)

/-- For a planar diagram there is a turning that serves all numbers of parallels. -/
theorem exists_hasModelWeight (hP : D.IsPlanar) :
    ∃ e, ∀ j : D.Component → ℕ, HasModelWeight (j := j) A e :=
  (exists_hasTurning A hP).imp fun _ he _ => hasModelWeight_of_hasTurning A he

end Canon.QHolonomicity
