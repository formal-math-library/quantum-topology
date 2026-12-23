import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.PointTransfer

/-!
# The cube of saddles squares to zero

Two successive saddles stack to the surface between the outer states, whichever comes first, and
the signs of the two ways round a square are opposite. So the squares of the cube of any diagram
code anticommute.

## Main results

* `Canon.ClarkMorrisonWalker.edgeMap_comp_edgeMap`.
* `Canon.ClarkMorrisonWalker.isSquareZero`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory Limits LinkHomology

variable {D : LinkDiagram} {A B C : Finset (Fin D.numCrossings)}

/-- Turning a crossing changes whether it is disoriented, and nothing elsewhere. -/
theorem isDisorientedAt_insert {d : Fin D.numCrossings} (hd : d ∉ A) (x : Fin D.numCrossings) :
    IsDisorientedAt D (insert d A) x ↔
      if x = d then ¬IsDisorientedAt D A x else IsDisorientedAt D A x := by
  unfold IsDisorientedAt
  split_ifs with h
  · subst h
    cases D.isPositive x <;> simp [hd]
  · simp [h]

/-- The two ways round a square of the cube carry opposite signs. -/
theorem edgeSign_mul_edgeSign {c d : Fin D.numCrossings} (hc : c ∉ A) (hd : d ∉ A) (hcd : c ≠ d) :
    edgeSign D A (insert c A) * edgeSign D (insert c A) (insert d (insert c A)) =
      -(edgeSign D A (insert d A) * edgeSign D (insert d A) (insert c (insert d A))) := by
  have hone : ∀ {B : Finset (Fin D.numCrossings)} {x}, x ∉ B →
      laterDisoriented D B (insert x B) =
        ∑ y, if x < y ∧ IsDisorientedAt D B y then 1 else 0 := fun hx => by
    rw [laterDisoriented, Finset.insert_sdiff_of_notMem _ hx, Finset.sdiff_self,
      insert_empty_eq, Finset.sum_singleton, Finset.card_filter]
  -- of two crossings only the earlier one counts the other
  have key : ∀ c d, c ∉ A → d ∉ A → c < d →
      edgeSign D (insert d A) (insert c (insert d A)) = -edgeSign D A (insert c A) ∧
        edgeSign D (insert c A) (insert d (insert c A)) = edgeSign D A (insert d A) := by
    intro c d hc hd hlt
    have hc' : c ∉ insert d A := by simp [hc, hlt.ne]
    have hd' : d ∉ insert c A := by simp [hd, hlt.ne']
    simp only [edgeSign, hone hc, hone hd, hone hc', hone hd']
    constructor
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ d), pow_add, pow_add,
        Finset.sum_congr rfl (g := fun y => if c < y ∧ IsDisorientedAt D A y then 1 else 0)
          fun y hy => by simp [isDisorientedAt_insert hd, Finset.ne_of_mem_erase hy]]
      by_cases h : IsDisorientedAt D A d <;> simp [isDisorientedAt_insert hd, hlt, h]
    · refine congrArg ((-1 : ℤ) ^ ·) (Finset.sum_congr rfl fun y _ => ?_)
      by_cases hy : y = c
      · simp [hy, lt_asymm hlt]
      · simp [isDisorientedAt_insert hc, hy]
  rcases lt_or_gt_of_ne hcd with h | h
  · rw [(key c d hc hd h).1, (key c d hc hd h).2]
    ring
  · rw [(key d c hd hc h).1, (key d c hd hc h).2]
    ring

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- If each crossing changes at most once on the way through a middle state, the surfaces between
the states compose to the surface between the outer ones. -/
theorem stateHom_comp_stateHom (hmid : ChangesOnce (Equiv.refl _) (Equiv.refl _) B A C) :
    stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) B A) (samePoint D) ≫
        stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) A C) (samePoint D) =
      stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) B C) (samePoint D) := by
  classical
  have h := isCarried_self D
  refine stateHom_comp_eq_single hmid
    (isPointSurface_stack_stateSurface hmid (h.isPointSurface B A h.samePoint_iff)
      (h.isPointSurface A C h.samePoint_iff) (fun e he => absurd he (Option.some_ne_none e))
      fun e _ => ⟨e, Setoid.refl' _ e, .inl (Option.some_ne_none e)⟩)
    (Equiv.refl_trans _) (h.isPointSurface B C h.samePoint_iff) ?_ (funext fun e => ?_)
  · rw [carriedStrands_sup]
    refine congrArg _ (funext fun c => propext ?_)
    have := hmid c
    simp only [Equiv.refl_apply] at this ⊢
    tauto
  · rcases e with x | i
    · have := hmid x.1
      simp only [Equiv.refl_apply] at this
      simp only [Pi.add_apply, cylinderWeight, Equiv.refl_apply]
      by_cases IsDisorientedAt D B x.1 <;> by_cases IsDisorientedAt D A x.1 <;>
        by_cases IsDisorientedAt D C x.1 <;> simp_all
    · simp [cylinderWeight]

/-- Two successive edges compose to the surface between their outer states, with both signs. -/
theorem edgeMap_comp_edgeMap (h : IsEdge B A) (h' : IsEdge A C) :
    edgeMap ω D B A ≫ edgeMap ω D A C = ((edgeSign D B A * edgeSign D A C : ℤ) : R) •
      stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) B C) (samePoint D) := by
  rw [edgeMap, edgeMap, if_pos h, if_pos h', Linear.smul_comp, Linear.comp_smul, smul_smul,
    Int.cast_mul]
  refine congrArg _ (stateHom_comp_stateHom fun c => ?_)
  by_cases hA : c ∈ A
  · exact .inr (by simp [IsDisorientedAt, hA, h'.1 hA])
  · have hB : c ∉ B := fun hB => hA (h.1 hB)
    exact .inl (by simp [IsDisorientedAt, hA, hB])

variable (R ω) in
/-- **The saddles square to zero**, for every diagram code. -/
theorem isSquareZero (D : LinkDiagram) : IsSquareZero R ω D := by
  intro r
  refine funext fun B => funext fun C => ?_
  show ∑ A : StateLayer D (r + 1), edgeMap ω D B.1 A.1 ≫ edgeMap ω D A.1 C.1 = 0
  obtain ⟨B, hB⟩ := B
  obtain ⟨C, hC⟩ := C
  by_cases hBC : B ⊆ C
  swap
  · refine Finset.sum_eq_zero fun A _ => ?_
    by_cases h : IsEdge B A.1
    · have h' : ¬IsEdge A.1 C := fun h' => hBC (h.1.trans h'.1)
      rw [edgeMap, edgeMap, if_neg h', comp_zero]
    · rw [edgeMap, if_neg h, zero_comp]
  obtain ⟨c, d, hcd, hCB⟩ : ∃ c d, c ≠ d ∧ C \ B = {c, d} :=
    Finset.card_eq_two.1 (by rw [Finset.card_sdiff_of_subset hBC]; omega)
  have hmem : ∀ x, x ∈ C ∧ x ∉ B ↔ x = c ∨ x = d := fun x => by
    simpa using Finset.ext_iff.1 hCB x
  obtain ⟨hcC, hcB⟩ := (hmem c).2 (.inl rfl)
  obtain ⟨hdC, hdB⟩ := (hmem d).2 (.inr rfl)
  have hC' : insert d (insert c B) = C := by
    ext x
    by_cases hx : x ∈ B
    · simp [hx, hBC hx]
    · have := hmem x
      simp only [hx, not_false_iff, and_true] at this
      simp [hx, this, or_comm]
  have edges : ∀ {x y}, x ∉ B → y ∉ B → x ≠ y → insert y (insert x B) = C →
      IsEdge B (insert x B) ∧ IsEdge (insert x B) C := fun hx hy hxy e =>
    ⟨⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem hx⟩, e ▸ Finset.subset_insert _ _,
      e ▸ Finset.card_insert_of_notMem (by simp [hy, hxy.symm])⟩
  have hc := edges hcB hdB hcd hC'
  have hd := edges hdB hcB hcd.symm ((Finset.insert_comm _ _ _).trans hC')
  rw [Fintype.sum_eq_add
      (⟨insert c B, by rw [hc.1.2]; push_cast; omega⟩ : StateLayer D (r + 1))
      ⟨insert d B, by rw [hd.1.2]; push_cast; omega⟩,
    edgeMap_comp_edgeMap hc.1 hc.2, edgeMap_comp_edgeMap hd.1 hd.2, ← add_smul, ← Int.cast_add]
  · convert zero_smul R _
    rw [← hC']
    nth_rw 2 [Finset.insert_comm]
    rw [edgeSign_mul_edgeSign hcB hdB hcd]
    simp
  · exact fun e => hcd ((Finset.insert_inj hcB).1 (congrArg Subtype.val e))
  rintro ⟨A, hA⟩ ⟨hAc, hAd⟩
  by_cases h : IsEdge B A
  · by_cases h' : IsEdge A C
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.1
        (by rw [Finset.card_sdiff_of_subset h.1]; omega : (A \ B).card = 1)
      have hxA := Finset.mem_sdiff.1 (hx ▸ Finset.mem_singleton_self x)
      have e : A = insert x B := by
        rw [← Finset.sdiff_union_of_subset h.1, hx, Finset.insert_eq]
      rcases (hmem x).1 ⟨h'.1 hxA.1, hxA.2⟩ with rfl | rfl
      exacts [absurd (Subtype.ext e) hAc, absurd (Subtype.ext e) hAd]
    · rw [edgeMap, edgeMap, if_neg h', comp_zero]
  · rw [edgeMap, if_neg h, zero_comp]

end Canon.ClarkMorrisonWalker

end
