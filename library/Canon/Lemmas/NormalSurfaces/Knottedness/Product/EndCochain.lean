/-
The cochain of a complex that a face cochain of the ends of a product part gives.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Product.Part

/-!
# Ends and the complex

The two ends of a product part cover its base. So potentials at the corners of the ends that are
consistent across the unmarked rims give a cochain of the whole complex in the permutations of two
copies of the group: crossing a glued side acts on each copy by the crossing of the rim at that
end. The value of a walk in this cochain shows the value of its lift to each end.

## Main definitions

* `PatternedComplex.sheetPerm`, `sideStep`, `headPotential`.
* `PatternedComplex.IsProductPart.endCochain`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} {A : Type*} [Group A]

/-- The copy `true` goes to `b` and is moved by `x`, the other one to the other one by `y`. -/
def sheetPerm (b : Bool) (x y : A) : Perm (Bool × A) where
  toFun p := (p.1 == b, (if p.1 then x else y) * p.2)
  invFun p := (p.1 == b, (if p.1 == b then x else y)⁻¹ * p.2)
  left_inv p := by
    obtain ⟨s, z⟩ := p
    cases s <;> cases b <;> simp
  right_inv p := by
    obtain ⟨s, z⟩ := p
    cases s <;> cases b <;> simp

/-- The permutation of the copies and its values. -/
@[simp]
theorem sheetPerm_apply (b : Bool) (x y : A) (p : Bool × A) :
    sheetPerm b x y p = (p.1 == b, (if p.1 then x else y) * p.2) := rfl

/-- The inverse of the permutation of the copies. -/
@[simp]
theorem sheetPerm_symm_apply (b : Bool) (x y : A) (p : Bool × A) :
    (sheetPerm b x y).symm p = (p.1 == b, (if p.1 == b then x else y)⁻¹ * p.2) := rfl

variable (C)

/-- The crossing of the glued rim at the end of a vertical dart. -/
def endCrossing (c : Fin C.size → A) (v : Fin C.size) : A :=
  c v * (c (C.endNext (C.endPartner v)))⁻¹

/-- Crossing a side out of the cell of the dart: each end moves by the crossing of its rim. -/
def sideStep (top : Fin C.size → Bool) (c : Fin C.size → A) (v : Fin C.size) : Perm (Bool × A) :=
  sheetPerm (top v) (C.endCrossing c v) (C.endCrossing c (C.opposite v)) *
    (sheetPerm (top (C.endPartner v)) 1 1)⁻¹

/-- The potential along a vertical edge: its head and its tail are corners of the two ends. -/
def headPotential (top : Fin C.size → Bool) (c : Fin C.size → A) (v : Fin C.size) :
    Perm (Bool × A) :=
  sheetPerm (top v) (c (C.endNext v)) (c (C.endNext (C.flip v)))

namespace IsProductPart

variable {C} {vert : Finset (Fin C.size)} {top : Fin C.size → Bool}
  (h : C.IsProductPart vert top) {v : Fin C.size} {c : Fin C.size → A}

include h

omit h in
/-- Going on from a flipped side gives the other vertical edge of the side. -/
theorem endNext_flip (v : Fin C.size) : C.endNext (C.flip v) = C.opposite v := by
  rw [endNext_apply, C.flip_flip]

/-- The flipped vertical dart has the potential with the ends exchanged. -/
theorem headPotential_flip (hv : v ∈ vert) (p : Bool × A) :
    C.headPotential top c (C.flip v) p = C.headPotential top c v (!p.1, p.2) := by
  obtain ⟨s, z⟩ := p
  simp only [headPotential, sheetPerm_apply, C.flip_flip, h.top_flip v hv]
  cases s <;> cases top v <;> rfl

omit h in
/-- A crossing of a glued rim takes its end to the end across. -/
theorem sideStep_apply (v : Fin C.size) (z : A) :
    C.sideStep top c v (top (C.endPartner v), z) = (top v, C.endCrossing c v * z) := by
  simp [sideStep, Perm.inv_def]

omit h in
/-- A crossing of a side takes the other end likewise. -/
theorem sideStep_apply_other (v : Fin C.size) (z : A) :
    C.sideStep top c v (!top (C.endPartner v), z) =
      (!top v, C.endCrossing c (C.opposite v) * z) := by
  simp [sideStep, Perm.inv_def]

/-- The two vertical darts of a side give one crossing. -/
theorem sideStep_opposite (hv : v ∈ vert) :
    C.sideStep top c (C.opposite v) = C.sideStep top c v := by
  have hp : top (C.endPartner (C.opposite v)) = !top (C.endPartner v) := by
    by_cases hg : C.kind v = .glued
    · rw [endPartner, if_pos ((C.kind_opposite v).trans hg), endPartner, if_pos hg,
        h.glue_opposite hv hg, h.opposite_opposite _ (h.glue_vert v hv),
        h.top_opposite _ (h.glue_vert v hv), Bool.not_not]
    · rw [endPartner, if_neg (by rwa [C.kind_opposite v]), endPartner, if_neg hg,
        h.top_opposite v hv]
  refine Equiv.ext fun p => ?_
  obtain ⟨s, z⟩ := p
  simp only [sideStep, Perm.mul_apply, Perm.inv_def, sheetPerm_symm_apply, sheetPerm_apply,
    h.opposite_opposite v hv, h.top_opposite v hv, hp]
  cases s <;> cases top (C.endPartner v) <;> cases top v <;> simp

/-- Crossing back inverts, when the rims do. -/
theorem sideStep_mul_glue (hv : v ∈ vert) (hg : C.kind v = .glued)
    (hc : ∀ v ∈ vert, C.kind v = .glued →
      C.endCrossing c (C.endPartner v) * C.endCrossing c v = 1) :
    C.sideStep top c (C.glue v) * C.sideStep top c v = 1 := by
  have hgv : C.kind (C.glue v) = .glued := (C.kind_glue v).trans hg
  have e₁ : C.endPartner v = C.opposite (C.glue v) := if_pos hg
  have e₂ : C.endPartner (C.glue v) = C.opposite v := by
    rw [endPartner, if_pos hgv, C.glue_glue]
  have ho := h.opposite_mem v hv
  have hgm := h.glue_vert v hv
  have e₃ : C.endPartner (C.opposite v) = C.glue v := by
    rw [endPartner, if_pos ((C.kind_opposite v).trans hg), h.glue_opposite hv hg,
      h.opposite_opposite _ hgm]
  have h₁ := hc v hv hg
  have h₂ := hc _ ho ((C.kind_opposite v).trans hg)
  rw [e₁] at h₁
  rw [e₃] at h₂
  refine Equiv.ext fun p => ?_
  obtain ⟨s, z⟩ := p
  rw [Perm.mul_apply]
  by_cases hs : s = top (C.endPartner v)
  · subst hs
    rw [sideStep_apply, show top v = !top (C.endPartner (C.glue v)) by
      rw [e₂, h.top_opposite v hv, Bool.not_not],
      sideStep_apply_other, ← mul_assoc, ← e₁]
    rw [← e₁] at h₁
    rw [h₁, one_mul, e₁, h.top_opposite _ hgm]
    simp
  · obtain rfl : s = !top (C.endPartner v) := by
      revert hs; cases s <;> cases top (C.endPartner v) <;> simp
    rw [sideStep_apply_other, show (!top v) = top (C.endPartner (C.glue v)) by
      rw [e₂, h.top_opposite v hv],
      sideStep_apply, ← mul_assoc, h₂, one_mul, e₁, h.top_opposite _ hgm]
    simp

/-- Along a vertical edge the potential changes by the side crossed. -/
theorem headPotential_step (hv : v ∈ vert) (hg : C.kind v = .glued)
    (hc : ∀ v ∈ vert, C.kind v = .glued →
      C.endCrossing c (C.endPartner v) * C.endCrossing c v = 1) :
    C.headPotential top c v =
      C.sideStep top c v * C.headPotential top c (C.flip (C.glue v)) := by
  set u := C.flip (C.glue v) with hu
  have hgm := h.glue_vert v hv
  have hun : C.endNext u = C.opposite (C.glue v) := endNext_flip _
  have hup : C.endNext (C.flip u) = C.endNext (C.glue v) := by rw [hu, C.flip_flip]
  have e₁ : C.endPartner v = C.opposite (C.glue v) := if_pos hg
  have htu : top u = top (C.endPartner v) := by
    rw [e₁, h.top_opposite _ hgm, h.top_flip _ hgm]
  have e₃ : C.endPartner (C.opposite v) = C.glue v := by
    rw [endPartner, if_pos ((C.kind_opposite v).trans hg), h.glue_opposite hv hg,
      h.opposite_opposite _ hgm]
  refine Equiv.ext fun p => ?_
  obtain ⟨s, z⟩ := p
  rw [Perm.mul_apply]
  cases s
  · rw [show C.headPotential top c u (false, z) =
        (!top (C.endPartner v), c (C.endNext (C.glue v)) * z) by
      simp [headPotential, htu, hup], sideStep_apply_other]
    simp only [headPotential, sheetPerm_apply, endCrossing, e₃, endNext_flip,
      Bool.false_eq_true, ↓reduceIte]
    group
    simp
  · rw [show C.headPotential top c u (true, z) =
        (top (C.endPartner v), c (C.endPartner v) * z) by
      simp [headPotential, htu, hun, e₁], sideStep_apply]
    simp only [headPotential, sheetPerm_apply, ↓reduceIte]
    have h₁ := eq_inv_of_mul_eq_one_right (hc v hv hg)
    rw [show C.endCrossing c (C.endPartner v) = c (C.endPartner v) *
      (c (C.endNext v))⁻¹ by rw [endCrossing, h.endPartner_endPartner hv]] at h₁
    rw [h₁]
    group
    simp

/-- Off the part none of the darts before is vertical. -/
theorem not_mem_of_not_dartSet {d : Fin C.size} (hd : ¬ h.dartSet d) :
    d ∉ vert ∧ C.next.symm d ∉ vert ∧ C.endRim.symm d ∉ vert :=
  ⟨fun hv => hd (.inl hv), fun hv => hd (.inr ⟨_, hv, .inl (Equiv.apply_symm_apply _ d).symm⟩),
    fun hv => hd (.inr ⟨_, hv, .inr (Equiv.apply_symm_apply _ d).symm⟩)⟩

/-- The rim at an end follows no vertical dart. -/
theorem not_endRim_eq_next (hv : v ∈ vert) :
    ¬ (C.next.symm (C.endRim v) ∈ vert) := fun hu => by
  have e := h.next_endRim hv
  have h₁ := h.opposite_mem _ hu
  rw [opposite_apply, Equiv.apply_symm_apply, e] at h₁
  exact h.endRim_not_mem _ (h.endNext_mem hv) h₁

/-- Across a glued edge the rims of sides go to rims of sides. -/
private theorem next_symm_glue_not_mem {d : Fin C.size} (hd : C.kind d = .glued)
    (hp : C.next.symm d ∉ vert) : C.next.symm (C.glue d) ∉ vert := fun e => hp (by
  obtain ⟨u, hu⟩ := C.next.surjective (C.glue d)
  rw [← hu, Equiv.symm_apply_apply] at e
  have hug : C.kind u = .glued := by
    rw [← show C.kind (C.next u) = C.kind u from C.kind_next u, hu, C.kind_glue, hd]
  have := h.glue_next e hug
  rw [hu, C.glue_glue] at this
  rw [this, Equiv.symm_apply_apply]
  exact h.endPartner_mem e)

/-- Past a glued edge comes no glued rim of a side. -/
private theorem not_glued_rim_flip_glue {d : Fin C.size} (hd : C.kind d = .glued) :
    ¬ (C.next.symm (C.flip (C.glue d)) ∈ vert ∧ C.kind (C.flip (C.glue d)) = .glued) := by
  rintro ⟨e, -⟩
  obtain ⟨u, hu⟩ := C.next.surjective (C.flip (C.glue d))
  rw [← hu, Equiv.symm_apply_apply] at e
  have := h.kind_endRim u e
  rw [endRim_apply, hu, C.flip_flip, C.kind_glue, hd] at this
  cases this

/-- At an end the potential steps from the partner to the side across. -/
private theorem headPotential_flip_opposite {v : Fin C.size} (hv : v ∈ vert)
    (hg : C.kind v = .glued) (hc : ∀ v ∈ vert, C.kind v = .glued →
      C.endCrossing c (C.endPartner v) * C.endCrossing c v = 1) :
    C.headPotential top c (C.flip (C.opposite v)) =
      C.sideStep top c v * C.headPotential top c (C.endPartner v) := by
  have ho := h.opposite_mem v hv
  have hp := h.endPartner_mem hv
  have hs := h.headPotential_step ho ((C.kind_opposite v).trans hg) hc
  rw [h.sideStep_opposite hv, h.glue_opposite hv hg, ← show C.endPartner v =
    C.opposite (C.glue v) from if_pos hg] at hs
  exact Equiv.ext fun p => by
    rw [h.headPotential_flip ho, hs, Perm.mul_apply, Perm.mul_apply,
      h.headPotential_flip hp]
    simp

variable (c)

open Classical in
/-- **The cochain of the complex from potentials at the corners of the ends.** -/
noncomputable def endCochain (hc : ∀ v ∈ vert, C.kind v = .glued →
    C.endCrossing c (C.endPartner v) * C.endCrossing c v = 1) :
    C.Cochain (Perm (Bool × A)) where
  cross d :=
    if d ∈ vert then C.sideStep top c d
    else if C.next.symm d ∈ vert then C.sideStep top c (C.next.symm d) else 1
  edge d :=
    if d ∈ vert then C.headPotential top c d
    else if C.next.symm d ∈ vert ∧ C.kind d = .glued then C.sideStep top c (C.next.symm d) else 1
  corner d :=
    if d ∈ vert then C.headPotential top c (C.flip d)
    else if C.next.symm d ∈ vert then C.headPotential top c (C.next.symm d)
    else if C.endRim.symm d ∈ vert then
      C.headPotential top c (C.flip (C.opposite (C.endRim.symm d)))
    else 1
  cross_next d := by
    simp only [Equiv.symm_apply_apply]
    by_cases hd : d ∈ vert
    · simp [hd, h.next_not_mem d hd, -next_apply]
    by_cases hp : C.next.symm d ∈ vert
    · obtain ⟨v, rfl⟩ := C.next.surjective d
      rw [Equiv.symm_apply_apply] at hp ⊢
      rw [if_neg hd, if_pos hp, ← opposite_apply, if_pos (h.opposite_mem v hp),
        h.sideStep_opposite hp, if_neg hd]
    · have hn : C.next d ∉ vert := fun hn => hp (by
        have e := h.next_next_opposite hn
        rw [← C.next.injective e, Equiv.symm_apply_apply]
        exact h.opposite_mem _ hn)
      simp [hd, hp, hn, -next_apply]
  cross_glue d hd := by
    by_cases hv : d ∈ vert
    · rw [if_pos (h.glue_vert d hv), if_pos hv, h.sideStep_mul_glue hv hd hc]
    by_cases hp : C.next.symm d ∈ vert
    · obtain ⟨v, rfl⟩ := C.next.surjective d
      rw [Equiv.symm_apply_apply] at hp
      have hg : C.kind v = .glued := by rwa [← show C.kind (C.next v) = C.kind v from C.kind_next v]
      have hm := h.endPartner_mem hp
      rw [h.glue_next hp hg, if_neg (h.next_not_mem _ hm), if_neg (h.next_not_mem _ hp),
        Equiv.symm_apply_apply, Equiv.symm_apply_apply, if_pos hm, if_pos hp, endPartner, if_pos hg,
        h.sideStep_opposite (h.glue_vert v hp), h.sideStep_mul_glue hp hg hc]
    · have h₁ : C.glue d ∉ vert := fun e => hv (by
        have := h.glue_vert _ e
        rwa [C.glue_glue] at this)
      have h₂ : C.next.symm (C.glue d) ∉ vert := h.next_symm_glue_not_mem hd hp
      simp [hv, hp, h₁, h₂]
  edge_step d hd := by
    by_cases hv : d ∈ vert
    · rw [if_pos hv, if_pos hv, if_pos (h.flip_mem _ (h.glue_vert d hv))]
      exact h.headPotential_step hv hd hc
    have h₁ : C.flip (C.glue d) ∉ vert := fun e => hv (by
      have := h.glue_vert _ (h.flip_mem _ e)
      rwa [C.flip_flip, C.glue_glue] at this)
    have h₂ := h.not_glued_rim_flip_glue hd
    by_cases hp : C.next.symm d ∈ vert
    · simp only [hv, hp, hd, h₁, h₂, and_self, if_true, if_false, mul_one]
    · simp only [hv, hp, h₁, h₂, false_and, if_false, mul_one]
  edge_corner d hd := by
    by_cases hD : h.dartSet d
    swap
    · have hM : ¬ h.dartSet (C.boundaryMate d) := fun e => hD (by
        have := h.dartSet_boundaryMate e
        rwa [boundaryMate_boundaryMate] at this)
      have hF : ¬ h.dartSet (C.flip d) := fun e => hD (by
        have := h.dartSet_flip e
        rwa [C.flip_flip] at this)
      have hT : ¬ h.dartSet (C.turn d) := fun e => hM (h.dartSet_of_next e)
      simp [crossing, h.not_mem_of_not_dartSet hD, h.not_mem_of_not_dartSet hM,
        h.not_mem_of_not_dartSet hF, h.not_mem_of_not_dartSet hT]
    rcases hD with hv | ⟨v, hv, rfl | rfl⟩
    · have hMv := h.boundaryMate_mem hv
      simp only [crossing, turn_apply, hv, h.flip_mem d hv, hMv, h.next_not_mem _ hMv, if_true,
        if_false, Equiv.symm_apply_apply]
    · have hg : C.kind v ≠ .glued := (kind_next_ne_iff v).1 hd
      simp only [crossing, turn_apply, h.boundaryMate_next hv hg, h.next_endRim hv,
        ← endRim_apply, h.next_not_mem v hv, h.endRim_not_mem v hv,
        h.endRim_not_mem _ (h.endNext_mem hv), h.not_endRim_eq_next hv,
        h.not_endRim_eq_next (h.endNext_mem hv), h.endNext_mem hv, hv, if_true, if_false,
        false_and, Equiv.symm_apply_apply]
      rw [endNext_apply, h.opposite_opposite _ (h.flip_mem v hv), C.flip_flip]
      group
    · have ho := h.opposite_mem v hv
      by_cases hg : C.kind v = .glued
      · have hp := h.endPartner_mem hv
        have hs' := h.headPotential_flip_opposite hv hg hc
        simp only [crossing, turn_apply, h.boundaryMate_endRim_of_glued hv hg,
          h.next_endRim hp, flip_endRim, h.next_not_mem v hv, h.endRim_not_mem v hv,
          h.endRim_not_mem _ hp, h.endRim_not_mem _ (h.endNext_mem hp),
          h.not_endRim_eq_next hv, h.not_endRim_eq_next hp,
          h.not_endRim_eq_next (h.endNext_mem hp), h.endNext_mem hp, hv, if_true, if_false,
          Equiv.symm_apply_apply, false_and, hs']
        have hk : C.kind (C.next v) = .glued := by
          rw [show C.kind (C.next v) = C.kind v from C.kind_next v, hg]
        simp only [hk, and_self, if_true, endNext_apply,
          h.opposite_opposite _ (h.flip_mem _ hp), C.flip_flip]
        group
      · have hk : C.kind (C.next v) ≠ .glued := (kind_next_ne_iff v).2 hg
        simp only [crossing, turn_apply, h.boundaryMate_endRim_of_lake hv hg, ← opposite_apply,
          flip_endRim, h.next_not_mem v hv, h.endRim_not_mem v hv,
          h.not_endRim_eq_next hv, hv, ho, hk, and_false, if_true, if_false,
          Equiv.symm_apply_apply]
        group

end IsProductPart

end NormalSurfaces.Knottedness.PatternedComplex
