import Canon.Lemmas.StringNet.Mirror
import Canon.TuraevViro.CombinatorialManifold

/-!
# The two sides of an interior 2-cell

The side of an interior 2-cell of a combinatorial 3-manifold that lies in the other 3-cell runs
along the same edges in the opposite order.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.partner`: the other side of a 2-cell, the cell itself
  when it is free.

## Main results

* `TuraevViro.CombinatorialThreeManifold.sides_partner`: the sides of the other side.
-/

namespace TuraevViro.CombinatorialThreeManifold

open Function

variable (M : CombinatorialThreeManifold)

/-- A 2-cell on the boundary of a 3-cell and the sides glued to it: moving a step forward along one
is moving a step back along the other. -/
theorem glue_step_symm {d : Σ p, M.Dart p} (hd : M.toCellGluing.IsInterior d) :
    M.glue (M.toCellGluing.step.symm d) = M.toCellGluing.step (M.glue d) := by
  have h := M.step_glue_step (M.toCellGluing.step.symm d)
    ((M.isInterior_step _).1 (by simpa using hd))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Being interior is kept by a step backwards. -/
theorem isInterior_step_symm {d : Σ p, M.Dart p} :
    M.toCellGluing.IsInterior (M.toCellGluing.step.symm d) ↔ M.toCellGluing.IsInterior d :=
  (M.isInterior_step _).symm.trans (by rw [Equiv.apply_symm_apply])

/-- Steps forwards along the other side are steps backwards along the first. -/
theorem step_iterate_glue (j : ℕ) {d : Σ p, M.Dart p} (hd : M.toCellGluing.IsInterior d) :
    (⇑M.toCellGluing.step)^[j] (M.glue d) = M.glue ((⇑M.toCellGluing.step.symm)^[j] d) ∧
      M.toCellGluing.IsInterior ((⇑M.toCellGluing.step.symm)^[j] d) := by
  induction j with
  | zero => exact ⟨rfl, hd⟩
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih.1, M.glue_step_symm ih.2]
    exact ⟨rfl, M.isInterior_step_symm.2 ih.2⟩

/-- A step stays on the boundary of its 3-cell. -/
theorem step_iterate_mk (j : ℕ) (p : M.Cell) (d : M.Dart p) :
    (⇑M.toCellGluing.step)^[j] ⟨p, d⟩ =
      ⟨p, (⇑((M.sphere p).rot⁻¹ * (M.sphere p).flip))^[j] d⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    rfl

/-- Two sides have the same 2-cell when steps lead from one to the other. -/
theorem exists_step_iterate_of_faceOf_eq {d d' : Σ p, M.Dart p}
    (h : M.toCellGluing.faceOf d = M.toCellGluing.faceOf d') :
    ∃ j : ℕ, (⇑M.toCellGluing.step)^[j] d = d' := by
  obtain ⟨p, d⟩ := d
  obtain ⟨q, d'⟩ := d'
  obtain rfl : p = q := congrArg Sigma.fst h
  obtain ⟨j, hj⟩ := (((M.sphere p).face_eq_iff d d').1
    (eq_of_heq (Sigma.mk.injEq .. ▸ h).2)).exists_nat_pow_eq
  exact ⟨j, by rw [M.step_iterate_mk, Equiv.Perm.iterate_eq_pow, hj]⟩

/-- A step stays in its 2-cell. -/
theorem faceOf_step (d : Σ p, M.Dart p) :
    M.toCellGluing.faceOf (M.toCellGluing.step d) = M.toCellGluing.faceOf d := by
  obtain ⟨p, d⟩ := d
  refine congrArg (Sigma.mk p) ?_
  exact ((M.sphere p).face_eq_iff _ _).2 (Equiv.Perm.sameCycle_apply_left.2 .rfl)

/-- All steps stay in their 2-cell. -/
theorem faceOf_step_iterate (j : ℕ) (d : Σ p, M.Dart p) :
    M.toCellGluing.faceOf ((⇑M.toCellGluing.step)^[j] d) = M.toCellGluing.faceOf d := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply', M.faceOf_step, ih]

/-- Sides of one 2-cell are all interior or all free. -/
theorem isInterior_congr {d d' : Σ p, M.Dart p}
    (h : M.toCellGluing.faceOf d = M.toCellGluing.faceOf d') :
    M.toCellGluing.IsInterior d ↔ M.toCellGluing.IsInterior d' := by
  obtain ⟨j, rfl⟩ := M.exists_step_iterate_of_faceOf_eq h
  induction j generalizing d with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply', M.isInterior_step]
    exact ih (M.faceOf_step_iterate j d).symm

/-- Sides of one 2-cell are glued to sides of one 2-cell. -/
theorem faceOf_glue_congr {d d' : Σ p, M.Dart p}
    (h : M.toCellGluing.faceOf d = M.toCellGluing.faceOf d') :
    M.toCellGluing.faceOf (M.glue d) = M.toCellGluing.faceOf (M.glue d') := by
  by_cases hd : M.toCellGluing.IsInterior d
  · obtain ⟨j, rfl⟩ := M.exists_step_iterate_of_faceOf_eq h
    obtain ⟨e, he, hd'⟩ : ∃ e, (⇑M.toCellGluing.step)^[j] d = e ∧
        M.toCellGluing.IsInterior e := ⟨_, rfl, (M.isInterior_congr h).1 hd⟩
    have h' := M.step_iterate_glue j hd'
    rw [show (⇑M.toCellGluing.step.symm)^[j] e = d by
      rw [← he]
      exact (LeftInverse.iterate M.toCellGluing.step.symm_apply_apply j) d] at h'
    rw [he, ← h'.1, M.faceOf_step_iterate]
  · have hd' := mt (M.isInterior_congr h).2 hd
    rw [CellGluing.IsInterior, not_not] at hd hd'
    rw [hd, hd', h]

/-- The first side of a 2-cell, among all darts. -/
def firstSide (b : M.FirstSides) (i : Σ p, M.Face p) : Σ p, M.Dart p :=
  ⟨i.1, (b.1 i.1).1 i.2⟩

/-- The first side of a 2-cell is a side of it. -/
theorem faceOf_firstSide (b : M.FirstSides) (i : Σ p, M.Face p) :
    M.toCellGluing.faceOf (M.firstSide b i) = i :=
  congrArg (Sigma.mk i.1) ((b.1 i.1).2 i.2)

/-- The 2-cell glued to a 2-cell of the boundary of a 3-cell; the cell itself when it is free. -/
def partner (b : M.FirstSides) (i : Σ p, M.Face p) : Σ p, M.Face p :=
  M.toCellGluing.faceOf (M.glue (M.firstSide b i))

/-- The partner of the 2-cell of a side is the 2-cell of the side glued to it. -/
theorem partner_faceOf (b : M.FirstSides) (d : Σ p, M.Dart p) :
    M.partner b (M.toCellGluing.faceOf d) = M.toCellGluing.faceOf (M.glue d) :=
  M.faceOf_glue_congr (M.faceOf_firstSide b _)

/-- The partner of the partner is the 2-cell itself. -/
theorem involutive_partner (b : M.FirstSides) : Involutive (M.partner b) := fun i => by
  change M.partner b (M.toCellGluing.faceOf (M.glue (M.firstSide b i))) = i
  rw [M.partner_faceOf, M.glue_glue, M.faceOf_firstSide]

/-- The free 2-cells are the fixed points of the partner. -/
theorem partner_eq_self_iff (b : M.FirstSides) (i : Σ p, M.Face p) :
    M.partner b i = i ↔ ∀ d, M.toCellGluing.faceOf d = i → ¬ M.toCellGluing.IsInterior d := by
  constructor
  · rintro h d rfl hd
    exact M.faceOf_glue_ne d hd ((M.partner_faceOf b d).symm.trans h)
  · intro h
    have h' := h _ (M.faceOf_firstSide b i)
    rw [CellGluing.IsInterior, not_not] at h'
    rw [partner, h', M.faceOf_firstSide]

/-- An interior 2-cell has an interior first side. -/
theorem isInterior_firstSide (b : M.FirstSides) {i : Σ p, M.Face p} (h : M.partner b i ≠ i) :
    M.toCellGluing.IsInterior (M.firstSide b i) := fun h' => h (by
  rw [partner, h', M.faceOf_firstSide])

/-- The first side of the partner is glued to the last side. -/
theorem firstSide_partner (b : M.FirstSides) {i : Σ p, M.Face p} (h : M.partner b i ≠ i) :
    M.firstSide b (M.partner b i) = M.glue (M.toCellGluing.step.symm (M.firstSide b i)) := by
  have hd := M.isInterior_firstSide b h
  have hi : M.partner b i =
      M.toCellGluing.faceOf (M.glue (M.toCellGluing.step.symm (M.firstSide b i))) := by
    rw [M.glue_step_symm hd, M.faceOf_step]
    rfl
  rw [hi]
  exact congrArg (Sigma.mk _) (b.2 i.1 i.2 _ _ hd rfl)

/-- The sides of a 2-cell in the order of the walk along it, among all darts. -/
noncomputable def sides (b : M.FirstSides) (i : Σ p, M.Face p) : List (Σ p, M.Dart p) :=
  List.iterate (⇑M.toCellGluing.step) (M.firstSide b i)
    (minimalPeriod (⇑M.toCellGluing.step) (M.firstSide b i))

/-- The sides are the walk on the boundary sphere. -/
theorem sides_eq_map_walk (b : M.FirstSides) (i : Σ p, M.Face p) :
    M.sides b i = (StringNet.walk (M.sphere i.1) ((b.1 i.1).1 i.2)).map (Sigma.mk i.1) := by
  have hp : minimalPeriod (⇑M.toCellGluing.step) (M.firstSide b i) =
      minimalPeriod (⇑((M.sphere i.1).rot⁻¹ * (M.sphere i.1).flip)) ((b.1 i.1).1 i.2) :=
    minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
      rw [IsPeriodicPt, IsFixedPt, IsPeriodicPt, IsFixedPt, firstSide, M.step_iterate_mk]
      simp
  refine List.ext_getElem (by simp [sides, hp]) fun j h₁ h₂ => ?_
  simp [sides, firstSide, M.step_iterate_mk]

/-- The partner of an interior 2-cell runs along the sides glued to the sides of the cell, in the
opposite order. -/
theorem sides_partner (b : M.FirstSides) {i : Σ p, M.Face p} (h : M.partner b i ≠ i) :
    M.sides b (M.partner b i) = (M.sides b i).reverse.map M.glue := by
  have hd := M.isInterior_firstSide b h
  have hd' := M.isInterior_step_symm.2 hd
  unfold sides
  rw [M.firstSide_partner b h]
  generalize hs : M.firstSide b i = d at *
  have hper : minimalPeriod (⇑M.toCellGluing.step) (M.glue (M.toCellGluing.step.symm d)) =
      minimalPeriod (⇑M.toCellGluing.step) d :=
    minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
      rw [IsPeriodicPt, IsFixedPt, IsPeriodicPt, IsFixedPt, (M.step_iterate_glue n hd').1,
        M.glue.apply_eq_iff_eq, ← iterate_succ_apply, iterate_succ_apply',
        M.toCellGluing.step.symm.apply_eq_iff_eq]
      constructor <;> intro h'
      · exact (congrArg (⇑M.toCellGluing.step)^[n] h'.symm).trans
          ((RightInverse.iterate M.toCellGluing.step.apply_symm_apply n) d)
      · exact (congrArg (⇑M.toCellGluing.step.symm)^[n] h'.symm).trans
          ((LeftInverse.iterate M.toCellGluing.step.symm_apply_apply n) d)
  rw [hper]
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  have hj : j < minimalPeriod (⇑M.toCellGluing.step) d := by simpa using h₁
  simp only [List.getElem_iterate, List.getElem_map, List.getElem_reverse, List.length_iterate]
  rw [(M.step_iterate_glue j hd').1, ← iterate_succ_apply, M.glue.apply_eq_iff_eq]
  refine M.toCellGluing.step.injective.iterate (j + 1) ?_
  rw [(LeftInverse.iterate M.toCellGluing.step.apply_symm_apply (j + 1)) d, ← iterate_add_apply,
    show j + 1 + (minimalPeriod (⇑M.toCellGluing.step) d - 1 - j) =
      minimalPeriod (⇑M.toCellGluing.step) d by omega, isPeriodicPt_minimalPeriod]

end TuraevViro.CombinatorialThreeManifold
