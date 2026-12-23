import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.PointTransfer

/-!
# Steps that keep the crossings

Along carried points the surface between a state and its copy commutes with the edges, so these
surfaces with signs that follow the signs of the edges are the entries of a chain map, which is
homogeneous of the degree of one surface.

## Main results

* `ClarkMorrisonWalker.IsCarried.stateHom_comp_edge`;
* `ClarkMorrisonWalker.IsCarried.exists_stepMap`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum DisorientedSurface CategoryTheory

variable {D D' : LinkDiagram} {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {E : Type} [Fintype E] {p : E → Option (MarkedPoint D.toUnorientedDiagram)}
  {q : E → Option (MarkedPoint D'.toUnorientedDiagram)}
  {slot : Fin D.numCrossings × Fin 4 → E}

namespace IsCarried

variable (h : IsCarried σ p q slot)
include h

omit [Fintype E] in
theorem isDisorientedAt_image (B : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    IsDisorientedAt D' (B.image σ) (σ c) ↔ IsDisorientedAt D B c := by
  simp [IsDisorientedAt, h.isPositive_eq, σ.injective.eq_iff]

omit [Fintype E] in
/-- A point at a slot of the second diagram is at that slot of the first. -/
theorem lower_of_upper {e : E} {y : Fin D'.numCrossings × Fin 4} (hq : q e = some (.inl y)) :
    ∃ x, y = Prod.map σ id x ∧ p e = some (.inl x) := by
  obtain ⟨x, rfl⟩ := (σ.surjective.prodMap (surjective_id (α := Fin 4))) y
  exact ⟨x, rfl, (h.upper_eq e x).1 hq ▸ h.lower_slot x⟩

omit [Fintype E] in
/-- The weights of a state and its copy are those of any other state and its copy. -/
theorem cylinderWeight_image (B C : Finset (Fin D.numCrossings)) :
    cylinderWeight σ p q B (B.image σ) = cylinderWeight σ p q C (C.image σ) := by
  funext e
  unfold cylinderWeight
  rcases p e with _ | (x | i) <;> simp [h.isDisorientedAt_image]

omit [Fintype E] in
/-- An edge has the same weights at both ends. -/
theorem cylinderWeight_edge (B C : Finset (Fin D.numCrossings)) :
    cylinderWeight (Equiv.refl _) q q (B.image σ) (C.image σ) =
      cylinderWeight (Equiv.refl _) p p B C := by
  funext e
  unfold cylinderWeight
  rcases hq : q e with _ | (y | i)
  · rcases hp : p e with _ | (x | i) <;> simp
    exact absurd ((h.lower_eq e x).1 hp) (h.ne_slot_of_upper_none hq x)
  · obtain ⟨x, rfl, hp⟩ := h.lower_of_upper hq
    simp [hp, h.isDisorientedAt_image]
    congr
  · rcases hp : p e with _ | (x | k) <;> simp
    rw [(h.lower_eq e x).1 hp, h.upper_slot] at hq
    exact absurd (Option.some.inj hq) inl_ne_inr

variable {join : EndPoint D D' → EndPoint D D' → Prop}
  (hjoin : ∀ z z', join z z' ↔
    ∃ e P Q, z = inl P ∧ z' = inr Q ∧ p e = some P ∧ q e = some Q)
include hjoin

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The surfaces between states and their copies commute with the edges. -/
theorem stateHom_comp_edge (B C : Finset (Fin D.numCrossings)) :
    stateHom R ω (isSeamPairing_crossingMate σ B (B.image σ)) join ≫
        stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) (B.image σ) (C.image σ))
          (samePoint D') =
      stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) B C) (samePoint D) ≫
        stateHom R ω (isSeamPairing_crossingMate σ C (C.image σ)) join := by
  have hf := h.isPointSurface B (B.image σ) hjoin
  have hg := h.upperSelf.isPointSurface (B.image σ) (C.image σ) h.upperSelf.samePoint_iff
  have hf' := h.lowerSelf.isPointSurface B C h.lowerSelf.samePoint_iff
  have hg' := h.isPointSurface C (C.image σ) hjoin
  have hslot : ∀ {e}, q e = none → ∀ x : Fin D'.numCrossings × Fin 4,
      e ≠ (slot ∘ Prod.map σ.symm id) x := fun he x => h.ne_slot_of_upper_none he _
  have hmid : ChangesOnce σ (Equiv.refl _) B (B.image σ) (C.image σ) := fun c =>
    .inl (h.isDisorientedAt_image B c).symm
  have hmid' : ChangesOnce (Equiv.refl _) σ B C (C.image σ) := fun c =>
    .inr (h.isDisorientedAt_image C c).symm
  refine stateHom_comp_eq_comp hmid hmid'
    (isPointSurface_stack_stateSurface hmid hf hg
      (fun e he => .inr ⟨he, fun _ => eq_of_carriedStrands (hslot he)⟩)
      fun e he => ⟨e, Setoid.refl' _ e, .inr he⟩)
    (isPointSurface_stack_stateSurface hmid' hf' hg'
      (fun e he => .inl ⟨he, fun _ => eq_of_carriedStrands (h.ne_slot_of_lower_none he)⟩)
      fun e he => ⟨e, Setoid.refl' _ e, .inl he⟩)
    ((Equiv.trans_refl σ).trans (Equiv.refl_trans σ).symm) ?_ ?_
  · rw [carriedStrands_upperSelf h, carriedStrands_sup, carriedStrands_sup]
    refine congrArg _ (funext fun c => propext ?_)
    simp only [Equiv.refl_apply, h.isDisorientedAt_image]
    tauto
  · rw [h.cylinderWeight_edge, h.cylinderWeight_image B C, add_comm]

omit [Fintype E] hjoin in
theorem stateHeight_image (B : Finset (Fin D.numCrossings)) :
    stateHeight D' (B.image σ) = stateHeight D B := by
  have : D'.numNegative = D.numNegative := by
    simp only [LinkDiagram.numNegative]
    exact (Finset.card_equiv σ fun c => by simp [h.isPositive_eq]).symm
  simp [stateHeight, this, Finset.card_image_of_injective _ σ.injective]

omit [Fintype E] hjoin in
theorem stateShift_image (B : Finset (Fin D.numCrossings)) :
    stateShift D' (B.image σ) = stateShift D B := by
  unfold stateShift
  refine (Fintype.sum_equiv σ _ _ fun c => ?_).symm
  simp [h.isPositive_eq, σ.injective.eq_iff]

/-- Surfaces between states and their copies, with signs that follow those of the edges, are a
chain map. -/
theorem exists_stepMap {hD : IsSquareZero R ω D} {hD' : IsSquareZero R ω D'}
    {s : Finset (Fin D.numCrossings) → ℤ}
    (hs : ∀ B C, IsEdge B C →
      s B * edgeSign D' (B.image σ) (C.image σ) = edgeSign D B C * s C) :
    ∃ φ : disorientedComplex D hD ⟶ disorientedComplex D' hD', ∀ B B', mapEntry φ B B' =
      if B' = B.image σ then (s B : R) • stateHom R ω (isSeamPairing_crossingMate σ B B') join
      else 0 := by
  let x : ∀ B B', StateHom R ω B B' := fun B B' =>
    if B' = B.image σ then (s B : R) • stateHom R ω (isSeamPairing_crossingMate σ B B') join
    else 0
  refine ⟨ofEntries x (fun B B' hne => if_neg fun e => hne (by rw [e, h.stateHeight_image])) ?_,
    mapEntry_ofEntries _ _ _⟩
  intro B C' _
  obtain ⟨C, rfl⟩ : ∃ C, C.image σ = C' :=
    ⟨C'.image σ.symm, by simp [Finset.image_image]⟩
  rw [Finset.sum_eq_single (B.image σ) (fun B' _ hne => by
      simp only [x, if_neg hne, Limits.zero_comp]) (fun hn => absurd (Finset.mem_univ _) hn),
    Finset.sum_eq_single C (fun A _ hne => by
      simp only [x, if_neg ((Finset.image_injective σ.injective).ne hne).symm, Limits.comp_zero])
      (fun hn => absurd (Finset.mem_univ _) hn)]
  simp only [x, if_true]
  by_cases hedge : IsEdge B C
  · have hedge' : IsEdge (B.image σ) (C.image σ) := by
      simpa [IsEdge, Finset.image_subset_image_iff σ.injective,
        Finset.card_image_of_injective _ σ.injective] using hedge
    rw [edgeMap, if_pos hedge', edgeMap, if_pos hedge, Linear.smul_comp, Linear.comp_smul,
      Linear.comp_smul, Linear.smul_comp, smul_smul, smul_smul, h.stateHom_comp_edge hjoin,
      ← Int.cast_mul, ← Int.cast_mul, hs B C hedge, mul_comm]
  · have hedge' : ¬IsEdge (B.image σ) (C.image σ) := by
      simpa [IsEdge, Finset.image_subset_image_iff σ.injective,
        Finset.card_image_of_injective _ σ.injective] using hedge
    rw [edgeMap, if_neg hedge', edgeMap, if_neg hedge, Limits.comp_zero, Limits.zero_comp]

/-- Such a map is homogeneous of the Euler characteristic of one surface. -/
theorem isHomogeneous_stepMap {hD : IsSquareZero R ω D} {hD' : IsSquareZero R ω D'}
    {s : Finset (Fin D.numCrossings) → ℤ}
    {φ : disorientedComplex D hD ⟶ disorientedComplex D' hD'}
    (hφ : ∀ B B', mapEntry φ B B' =
      if B' = B.image σ then (s B : R) • stateHom R ω (isSeamPairing_crossingMate σ B B') join
      else 0)
    {d : ℤ} (hd : ∑ e, cylinderWeight σ p q ∅ ((∅ : Finset (Fin D.numCrossings)).image σ) e =
      4 * d) :
    IsHomogeneous φ d := by
  refine isHomogeneous_of_mapEntry fun B B' _ => ?_
  rw [hφ]
  split_ifs with hB
  · subst hB
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, ?_, rfl⟩)
    have := (h.isPointSurface B (B.image σ) hjoin).four_mul_eulerChar
    rw [h.cylinderWeight_image B ∅, hd] at this
    rw [h.stateShift_image]
    omega
  · exact Submodule.zero_mem _

end IsCarried

end Canon.ClarkMorrisonWalker
