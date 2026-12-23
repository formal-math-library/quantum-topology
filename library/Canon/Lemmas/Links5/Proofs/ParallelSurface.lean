/-
The surface parallel to a set of regions draws the pattern of its pushoff.
-/
import Canon.Lemmas.Links5.Proofs.PushoffCurve

/-!
# The surface parallel to a set of regions

The points of nearness one half to a set of regions of a patterned complex make up a surface. In the
regions of the complex it draws the pushoff of the set.

## Main definitions

* `Links5.regionChanges`: the regions of a complex, glued along some edges.
* `Links5.edgePoint`: the edges of the regions.

## Main results

* `Links5.exists_drawsPattern_pushoff`: the surface draws the pushoff.
-/

open Equiv Set Topology
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex

namespace Links5

variable {C : PatternedComplex} {g : Perm (Fin C.size)} {S : Finset (Fin C.size)}

variable (C) in
/-- The changes of the corner, the edge and the region of a flag, where regions are glued along
edges by `g`. -/
def regionChanges (g : Perm (Fin C.size)) : Fin 3 → Perm (Fin C.size × Bool) :=
  ![dartChanges C g 0, dartChanges C g 1, dartChanges C g 3]

/-- The point at a time on the edge of a dart, in the region of the dart. -/
noncomputable def edgePoint (g : Perm (Fin C.size)) (d : Fin C.size) (x : Ico (0 : ℝ) 1) :
    FlagSpace (regionChanges C g) :=
  .point _ (d, decide (1 / 2 < (x : ℝ))) ⟨![|1 - 2 * (x : ℝ)|, 1 - |1 - 2 * (x : ℝ)|, 0], by
    have hx := x.2
    refine ⟨fun i => ?_, by simp [Fin.sum_univ_three]⟩
    fin_cases i
    · exact abs_nonneg _
    · exact sub_nonneg.2 (abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    · exact le_rfl⟩

/-- The times in the middle between an edge and its ends. -/
noncomputable def endTime (b : Bool) : Ico (0 : ℝ) 1 :=
  if b then ⟨3 / 4, by norm_num, by norm_num⟩ else ⟨1 / 4, by norm_num, by norm_num⟩

/-- The tail comes first. -/
theorem endTime_lt_endTime : endTime false < endTime true :=
  Subtype.mk_lt_mk.2 (by norm_num)

/-- The points in the middle between an edge and its ends. -/
theorem edgePoint_endTime (d : Fin C.size) (b : Bool) :
    edgePoint g d (endTime b) = .point _ (d, b) (sideMiddle 2) := by
  have e : (sideMiddle 2).1 = ![1 / 2, 1 / 2, 0] := funext fun i => match i with
    | 0 | 1 | 2 => rfl
  rw [edgePoint]
  cases b <;>
    exact congrArg₂ _ (Prod.ext rfl (by norm_num [endTime]))
      (Subtype.ext (e ▸ by norm_num [endTime]))

/-- Where the parallel surface meets the edges. -/
theorem exists_endTime_eq (hl : IsLevel (regionChanges C g) (regionLevel S)) {d : Fin C.size}
    {x : Ico (0 : ℝ) 1} (hx : edgePoint g d x ∈ levelCurve hl) :
    ∃ b, endTime b = x ∧ regionLevel S (d, b) = 1 := by
  obtain ⟨h₁, h₂⟩ := (eq_of_initialSum hx).2 rfl
  have h₁ : regionLevel S (d, decide (1 / 2 < (x : ℝ))) = 1 := h₁
  refine ⟨_, ?_, h₁⟩
  rcases (abs_eq (by norm_num)).1 (show |1 - 2 * (x : ℝ)| = 1 / 2 from h₂) with h₂ | h₂
  · have hx : (x : ℝ) = 1 / 4 := by linarith
    rw [hx, decide_eq_false (by norm_num)]
    exact Subtype.ext hx.symm
  · have hx : (x : ℝ) = 3 / 4 := by linarith
    rw [hx, decide_eq_true (by norm_num)]
    exact Subtype.ext hx.symm

/-- In regions that are glued only along edges on `S` the level curve runs beside `S`. -/
theorem runsBeside_id (hl : IsLevel (regionChanges C g) (regionLevel S))
    (hg : ∀ d, g d ≠ d → C.flip d ∈ S) :
    RunsBeside S hl id fun x => IsNextOff S (if x.2 then x.1 else C.next⁻¹ x.1) where
  level _ := id
  next d := (curveThrough_one hl (d, true)).symm
  edge d hd hd' := curveThrough_zero hl (x := (d, true)) (by
    simp only [regionLevel, if_neg hd, if_pos hd'])
  apply_eq _ := rfl
  zero := by
    rintro ⟨d, b⟩ hx
    have key : IsNextOff S d = IsNextOff S (C.next⁻¹ d) := by
      have e : C.next (C.next⁻¹ d) = d := C.next.apply_symm_apply d
      rw [← isNextOff_next (d := C.next⁻¹ d), e]
      rw [e]
      by_contra hd
      rw [regionLevel, if_neg hd] at hx
      split_ifs at hx <;> omega
    cases b
    exacts [key, key.symm]
  one := by
    rintro ⟨d, b⟩
    cases b
    · rfl
    · exact congrArg (IsNextOff S) (C.next.symm_apply_apply d)
  two := by
    rintro ⟨d, b⟩ hx
    have hd : g d = d := by
      by_contra hd
      rw [regionLevel, if_pos (hg d hd)] at hx
      split_ifs at hx <;> omega
    exact congrArg (fun x : Fin C.size × Bool => IsNextOff S (if x.2 then x.1 else C.next⁻¹ x.1))
      (if_pos hd)

/-- **The parallel surface draws the pushoff.** -/
theorem exists_drawsPattern_pushoff (hl : IsLevel (regionChanges C g) (regionLevel S))
    (hg : ∀ d, g d ≠ d → C.flip d ∈ S) (h : C.IsPushable S) :
    ∃ t, DrawsPattern (edgePoint g) (levelCurve hl) (pushoff h) t :=
  ⟨_, (runsBeside_id hl hg).drawsPattern h (τ := fun x => endTime x.2) (fun _ => endTime_lt_endTime)
    (fun x => edgePoint_endTime x.1 x.2) fun _ _ => exists_endTime_eq hl⟩

end Links5
