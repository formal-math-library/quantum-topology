import Canon.Other.Proofs.Knot.Diagram.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister
import Canon.Other.Proofs.Lemmas.Knot.SmoothingCircles

/-!
# The switch and the two smoothings of a kink

Switching a kink gives one of the other sign with the same erasure. Smoothing it one way takes it
out; the other way also leaves its loop as a free circle.
-/

namespace Canon.UnorientedDiagram

variable {D D' : UnorientedDiagram} {c : Fin D.numCrossings} {s : Fin 4}
  {e : Fin D'.numCrossings → Fin D.numCrossings}

/-- Either smoothing splices the two outer ends of a kink. -/
theorem IsKink.map_edge_eq_bypass (hk : D.IsKink c s) (he : D.IsErasure {c} D' e) (b : Bool)
    (y : Fin D'.numCrossings × Fin 4) :
    Prod.map e id (D'.edge y) = D.bypass c b (Prod.map e id y) := by
  have hy : (Prod.map e id y).1 ≠ c := by simpa using he.apply_not_mem y.1
  by_cases h₁ : (D.edge (Prod.map e id y)).1 = c
  swap
  · obtain ⟨z, hz⟩ := (he.mem_range_map _).2 (by simpa using h₁)
    rw [he.edge_eq_of_edge hz.symm, hz, bypass, if_pos h₁]
  obtain ⟨r, hr⟩ : ∃ r, D.edge (Prod.map e id y) = (c, r) := ⟨_, Prod.ext h₁ rfl⟩
  have hin : D.edge (c, r) = Prod.map e id y := by rw [← hr, D.edge_edge]
  have hk' : D.edge (c, s + 1) = (c, s) := by rw [← hk, D.edge_edge]
  have houter : r = s + 2 ∨ r = s + 3 := by
    have h0 : r ≠ s := fun h => hy (by rw [← hin, h, hk])
    have h1 : r ≠ s + 1 := fun h => hy (by rw [← hin, h, hk'])
    clear hk hk' hr hin; revert r s; decide
  -- the slot `r'` by which the spliced edge goes on
  obtain ⟨r', hrr', harc⟩ : ∃ r', (r = s + 2 ∧ r' = s + 3 ∨ r = s + 3 ∧ r' = s + 2) ∧
      (D.arcPartner b (c, r) = (c, r') ∨
        (D.edge (D.arcPartner b (c, r))).1 = c ∧
          D.arcPartner b (D.edge (D.arcPartner b (c, r))) = (c, r')) := by
    have ht : ∀ q, D.arcPartner b (c, q) = (c, if b then ![3, 2, 1, 0] q else ![1, 0, 3, 2] q) :=
      fun q => by cases b <;> simp [arcPartner, smoothPartner]
    have hq : ∀ (s : Fin 4) (b : Bool),
        let q : Fin 4 → Fin 4 := fun t => if b then ![3, 2, 1, 0] t else ![1, 0, 3, 2] t
        (q (s + 2) = s + 3 ∨ q (s + 2) = s + 1 ∧ q s = s + 3) ∧
          (q (s + 3) = s + 2 ∨ q (s + 3) = s ∧ q (s + 1) = s + 2) := by decide
    obtain ⟨h₂, h₃⟩ := hq s b
    simp only at h₂ h₃
    rcases houter with rfl | rfl
    · refine ⟨s + 3, .inl ⟨rfl, rfl⟩, ?_⟩
      rcases h₂ with h | ⟨h, h'⟩
      · exact .inl (by rw [ht, h])
      · exact .inr (by rw [ht, h, hk', ht, h']; exact ⟨rfl, rfl⟩)
    · refine ⟨s + 2, .inr ⟨rfl, rfl⟩, ?_⟩
      rcases h₃ with h | ⟨h, h'⟩
      · exact .inl (by rw [ht, h])
      · exact .inr (by rw [ht, h, hk, ht, h']; exact ⟨rfl, rfl⟩)
  have hout : (D.edge (c, r')).1 ≠ c := by
    intro hc
    obtain ⟨q, hq⟩ : ∃ q, D.edge (c, r') = (c, q) := ⟨_, Prod.ext hc rfl⟩
    have hback : D.edge (c, q) = (c, r') := by rw [← hq, D.edge_edge]
    have hne : ∀ s : Fin 4, s + 1 ≠ s + 2 ∧ s + 1 ≠ s + 3 ∧ s ≠ s + 2 ∧ s ≠ s + 3 := by decide
    have hall : ∀ s q : Fin 4, q = s ∨ q = s + 1 ∨ q = s + 2 ∨ q = s + 3 := by decide
    obtain ⟨n₁, n₂, n₃, n₄⟩ := hne s
    have h0 : q ≠ s := fun h => by
      rw [h, hk, Prod.mk.injEq] at hback
      rcases hrr' with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [n₂ hback.2, n₁ hback.2]
    have h1 : q ≠ s + 1 := fun h => by
      rw [h, hk', Prod.mk.injEq] at hback
      rcases hrr' with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [n₄ hback.2, n₃ hback.2]
    have h2 : q ≠ r' := fun h => D.edge_ne _ (hq.trans (by rw [h]))
    have h3 : q ≠ r := fun h => hy (by rw [← hin, ← h, hback])
    rcases hrr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hall s q with h | h | h | h <;>
      contradiction
  obtain ⟨z, hz⟩ := (he.mem_range_map _).2 (by simpa using hout)
  have hspl : D'.edge y = z := by
    rcases hrr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hk.edge_eq he hin hz.symm
    · rw [← hk.edge_eq he hz.symm hin, D'.edge_edge]
  rw [hspl, hz, bypass, if_neg (not_not.2 h₁), hr]
  rcases harc with h | ⟨h, h'⟩
  · rw [h, if_pos hout]
  · rw [if_neg (not_not.2 h), h']

/-- A smoothing of a kink is the erased diagram, with one more circle if it splits off the loop. -/
theorem IsKink.smooth_isIso (hk : D.IsKink c s) (he : D.IsErasure {c} D' e) (b : Bool) :
    (D.smooth c b).IsIso (if b = decide ((s : ℕ) % 2 = 0) then D' else D'.addCircle) := by
  have hmem : ∀ i, ((skipEquiv c).symm i : Fin D.numCrossings) ∈ Set.range e := fun i =>
    (he.mem_range _).2 (by simpa using ((skipEquiv c).symm i).2)
  choose φ hφ using hmem
  have hbij : Function.Bijective φ := by
    refine ⟨fun i j h => (skipEquiv c).symm.injective (Subtype.ext ?_), fun d =>
      ⟨skipEquiv c ⟨e d, by simpa using he.apply_not_mem d⟩, he.injective (by simp [hφ])⟩⟩
    rw [← hφ i, ← hφ j, h]
  have hedge : ∀ x, ((φ ((D.smooth c b).edge x).1, ((D.smooth c b).edge x).2) :
      Fin D'.numCrossings × Fin 4) = D'.edge (φ x.1, x.2) := fun x => by
    apply he.map_injective
    obtain ⟨w, rfl⟩ := (D.slotsAway c).surjective x
    have hmap : ∀ w : {z : Fin D.numCrossings × Fin 4 // z.1 ≠ c},
        Prod.map e id (φ (D.slotsAway c w).1, (D.slotsAway c w).2) = w.1 := fun w => by
      simp [slotsAway, hφ, Equiv.prodSubtypeFstEquivSubtypeProd]
    have hsm : (D.smooth c b).edge (D.slotsAway c w) = D.slotsAway c (D.bypassPerm c b w) :=
      congrArg (fun z => D.slotsAway c (D.bypassPerm c b z))
        ((D.slotsAway c).symm_apply_apply w)
    rw [hk.map_edge_eq_bypass he b, hmap]
    erw [hsm]
    exact hmap _
  -- the free circles are counted by the circles of a state
  have hclasses : numClassesUnder (D.smooth c b).edge
      ((D.smooth c b).smoothPartner (∅ : Finset (Fin (D.numCrossings - 1)))) =
      numClassesUnder D'.edge (D'.smoothPartner ∅) :=
    numClassesUnder_congr ((Equiv.ofBijective φ hbij).prodCongr (Equiv.refl (Fin 4)))
      (fun x => hedge x) fun x => by simp [smoothPartner]; rfl
  have hcount := (D.stateCircles_smooth c b ∅).trans (hk.stateCircles_eq he (B' := ∅)
    (B := D.extendState c b ∅) fun x => by
      simp [D.mem_extendState c b ∅ (by simpa using he.apply_not_mem x : e x ≠ c)])
  simp only [stateCircles] at hcount
  have hif : (b = decide ((s : ℕ) % 2 = 0)) ↔ (c ∈ D.extendState c b ∅ ↔ (s : ℕ) % 2 = 0) := by
    rw [D.mem_extendState_self]
    cases b <;> simp
  by_cases hb : b = decide ((s : ℕ) % 2 = 0)
  · rw [if_pos hb]
    rw [if_pos (hif.1 hb)] at hcount
    exact ⟨by omega, Equiv.ofBijective φ hbij, fun _ => false, fun x => by
      simp only [Bool.false_eq_true, if_false, add_zero]
      exact hedge x⟩
  · rw [if_neg hb]
    rw [if_neg (mt hif.2 hb)] at hcount
    exact ⟨show _ = D'.numFreeCircles + 1 by omega, Equiv.ofBijective φ hbij, fun _ => false,
      fun x => by simp only [Bool.false_eq_true, if_false, add_zero]; exact hedge x⟩

/-- Switching a kink makes it a kink of the other sign. -/
theorem IsKink.switchCrossing (hk : D.IsKink c s) : (D.switchCrossing c).IsKink c (s + 3) := by
  have h : s + 3 + 1 = s := by clear hk; revert s; decide
  have h' : s + 1 - 1 = s := by clear hk h; revert s; decide
  unfold IsKink at *
  erw [rotate_edge]
  simp [h, h', hk]
  rfl

/-- Erasing a crossing forgets whether it was switched. -/
theorem IsErasure.switchCrossing (he : D.IsErasure {c} D' e) :
    (D.switchCrossing c).IsErasure {c} D' e := by
  obtain ⟨hinj, hrange, hmem, hcomp⟩ := he
  refine ⟨hinj, hrange, fun x => ?_, hcomp.trans (D.numComponents_rotate _).symm⟩
  let φ : Fin D.numCrossings × Fin 4 ≃ Fin D.numCrossings × Fin 4 :=
    D.rotateSlots fun d => if d = c then 1 else 0
  have hfix : ∀ y : Fin D'.numCrossings × Fin 4, φ (Prod.map e id y) = Prod.map e id y :=
    fun y => Prod.ext rfl (by
      have : e y.1 ≠ c := by simpa using (hrange (e y.1)).1 ⟨y.1, rfl⟩
      simp [φ, rotateSlots, this])
  have hpass : ∀ y, φ ((D.switchCrossing c).passThrough {c} y) = D.passThrough {c} (φ y) := by
    rintro ⟨d, r⟩
    by_cases hd : d ∈ ({c} : Finset _)
    · exact (congrArg φ (if_pos hd)).trans
        ((show φ (d, r + 2) = D.opposite (φ (d, r)) from
          Prod.ext rfl (add_right_comm r 2 _)).trans (if_pos hd).symm)
    · exact (congrArg φ (if_neg hd)).trans (if_neg hd).symm
  have heq := closureUnder_map φ (f := (D.switchCrossing c).edge) (f' := D.edge)
    (fun y => φ.apply_symm_apply _) hpass (Prod.map e id x)
  have hx := hmem x
  rw [← hfix x, ← heq] at hx
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx
  rw [← hfix (D'.edge x)] at hyx
  exact φ.injective hyx ▸ hy

end Canon.UnorientedDiagram
