/-
The cut complex with its new lakes glued back.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses

/-!
# Resewing a cut

The complex cut along a pattern with the two new lakes at every sheet glued to one another is the
complex subdivided by the pattern: the cells are the pieces, the old regions are divided along the
arcs and the new regions, the discs of the surface, are glued. Only the old edges keep their marks.

## Main definitions

* `PatternedComplex.resew`: the subdivided complex, numbered as the cut.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- Two involutions without fixed points never lead from a point to its image. -/
theorem mul_pow_ne_apply {α : Type*} {f g : Perm α} (hf : ∀ x, f (f x) = x) (hf' : ∀ x, f x ≠ x)
    (hg : ∀ x, g (g x) = x) (hg' : ∀ x, g x ≠ x) :
    ∀ (n : ℕ) (x : α), ((f * g) ^ n) x ≠ f x := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact fun x h => hf' x h.symm
  | one =>
    intro x h
    rw [pow_one, Perm.mul_apply] at h
    exact hg' x (f.injective h)
  | more n ih _ =>
    intro x h
    refine ih (f (g x)) ?_
    have e : ((f * g) ^ (n + 1)) (f (g x)) = f x := by
      rw [← h, pow_succ (f * g) (n + 1), Perm.mul_apply (_ ^ (n + 1)), Perm.mul_apply]
    rw [pow_succ', Perm.mul_apply, Perm.mul_apply] at e
    have := congrArg (fun y => g y) (f.injective e)
    rw [hg] at this
    rw [this, hf]

namespace Pattern

variable (P : C.Pattern)

/-- The kinds when the sheets are glued back. -/
def resewKind : P.CutDart → RegionKind
  | .beside _ => .glued
  | u => P.cutKind u

/-- The gluing with the sheets glued back. -/
def resewGlue : P.CutDart → P.CutDart
  | .beside p => .beside (P.arc p)
  | u => P.cutGlue u

/-- The marks of the old edges. -/
def resewMark : P.CutDart → Bool
  | .seg x => C.mark x.1
  | _ => false

/-- A region of the cut is a new lake or holds no dart of one. -/
theorem cutNext_ne_beside {u : P.CutDart} (h : ∀ p, u ≠ .beside p) :
    ∀ p, P.cutNext u ≠ .beside p :=
  (P.sameRegion_origin_cutNext h).2

/-- Off the new lakes the kinds are those of the cut. -/
theorem resewKind_eq {u : P.CutDart} (h : ∀ p, u ≠ .beside p) :
    P.resewKind u = P.cutKind u := by
  rcases u with x | p | p
  exacts [rfl, rfl, absurd rfl (h p)]

/-- Off the new lakes the gluing is that of the cut. -/
theorem resewGlue_eq {u : P.CutDart} (h : ∀ p, u ≠ .beside p) :
    P.resewGlue u = P.cutGlue u := by
  rcases u with x | p | p
  exacts [rfl, rfl, absurd rfl (h p)]

/-- The gluing keeps the new lakes apart. -/
theorem cutGlue_ne_beside {u : P.CutDart} (h : ∀ p, u ≠ .beside p) :
    ∀ p, P.cutGlue u ≠ .beside p := by
  intro p e
  have := P.cutGlue_cutGlue u
  rw [e] at this
  exact h p this.symm

/-- Gluing twice does nothing. -/
theorem resewGlue_resewGlue (u : P.CutDart) : P.resewGlue (P.resewGlue u) = u := by
  by_cases h : ∀ p, u ≠ .beside p
  · rw [P.resewGlue_eq h, P.resewGlue_eq (P.cutGlue_ne_beside h), P.cutGlue_cutGlue]
  · push Not at h
    obtain ⟨p, rfl⟩ := h
    exact congrArg CutDart.beside (P.arc_arc p)

/-- A region has one kind. -/
theorem resewKind_cutNext (u : P.CutDart) : P.resewKind (P.cutNext u) = P.resewKind u := by
  by_cases h : ∀ p, u ≠ .beside p
  · rw [P.resewKind_eq h, P.resewKind_eq (P.cutNext_ne_beside h), P.cutKind_cutNext]
  · push Not at h
    obtain ⟨p, rfl⟩ := h
    rfl

/-- The gluing keeps the kinds. -/
theorem resewKind_resewGlue (u : P.CutDart) : P.resewKind (P.resewGlue u) = P.resewKind u := by
  by_cases h : ∀ p, u ≠ .beside p
  · rw [P.resewGlue_eq h, P.resewKind_eq h, P.resewKind_eq (P.cutGlue_ne_beside h),
      P.cutKind_cutGlue]
  · push Not at h
    obtain ⟨p, rfl⟩ := h
    rfl

/-- Exactly the darts of glued regions are moved. -/
theorem resewGlue_ne_iff (u : P.CutDart) : P.resewGlue u ≠ u ↔ P.resewKind u = .glued := by
  by_cases h : ∀ p, u ≠ .beside p
  · rw [P.resewGlue_eq h, P.resewKind_eq h, P.cutGlue_ne_iff]
  · push Not at h
    obtain ⟨p, rfl⟩ := h
    simp [resewGlue, resewKind, P.arc_ne]

/-- The gluing reverses the rims of glued regions. -/
theorem cutNext_resewGlue_cutNext (u : P.CutDart) (h : P.resewKind u = .glued) :
    P.cutNext (P.resewGlue (P.cutNext u)) = P.resewGlue u := by
  by_cases hu : ∀ p, u ≠ .beside p
  · rw [P.resewGlue_eq hu, P.resewGlue_eq (P.cutNext_ne_beside hu),
      P.cutNext_cutGlue_cutNext u (P.resewKind_eq hu ▸ h)]
  · push Not at hu
    obtain ⟨p, rfl⟩ := hu
    simp [cutNext, resewGlue, P.arc_arc]

/-- A mark belongs to an edge. -/
theorem resewMark_cutFlip (u : P.CutDart) : P.resewMark (P.cutFlip u) = P.resewMark u := by
  rcases u with x | p | p
  exacts [C.mark_flip x.1, rfl, rfl]

/-- A mark belongs to an edge of the complex. -/
theorem resewMark_resewGlue (u : P.CutDart) : P.resewMark (P.resewGlue u) = P.resewMark u := by
  rcases u with x | p | p
  · simp only [resewGlue, cutGlue]
    split_ifs
    · exact C.mark_glue x.1
    · rfl
  · simp only [resewGlue, cutGlue]
    split_ifs <;> rfl
  · rfl

/-- Marks avoid the caps. -/
theorem resewKind_ne_cap_of_resewMark (u : P.CutDart) (h : P.resewMark u = true) :
    P.resewKind u ≠ .cap := by
  rcases u with x | p | p
  · exact C.kind_ne_cap_of_mark _ h
  · cases h
  · cases h

/-- The gluing of the resewn complex. -/
def resewGluePerm : Perm P.CutDart where
  toFun := P.resewGlue
  invFun := P.resewGlue
  left_inv := P.resewGlue_resewGlue
  right_inv := P.resewGlue_resewGlue

/-- Crossing a rim of a new lake does not lead to its other side. -/
theorem cutNext_iterate_beside (n : ℕ) (p : Point P.count) :
    P.cutNext^[n] (.beside p) = .beside (((P.arc * P.flipPoint) ^ n) p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Perm.mul_apply, Perm.mul_apply]
    rfl

end Pattern

/-- The complex subdivided by a pattern: the cut with the new lakes glued back. -/
noncomputable def resew (C : PatternedComplex) (P : C.Pattern) : PatternedComplex where
  size := (C.cut P).size
  rot := (C.cut P).rot
  flip := (C.cut P).flip
  kind d := P.resewKind ((cutEquiv P).symm d)
  glue := (cutEquiv P).permCongr P.resewGluePerm
  mark d := P.resewMark ((cutEquiv P).symm d)
  rot_rot_rot := (C.cut P).rot_rot_rot
  rot_ne := (C.cut P).rot_ne
  flip_flip := (C.cut P).flip_flip
  flip_ne := (C.cut P).flip_ne
  kind_next d := by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    simp [P.cutFlip_cutFlip, P.resewKind_cutNext]
  glue_glue d := by simp [Pattern.resewGluePerm, P.resewGlue_resewGlue]
  glue_ne_iff d := by
    rw [← P.resewGlue_ne_iff]
    simp [Pattern.resewGluePerm, Equiv.eq_symm_apply]
  kind_glue d := by simp [Pattern.resewGluePerm, P.resewKind_resewGlue]
  next_glue_next d h := by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    simp only [Equiv.symm_apply_apply] at h
    simp [Pattern.resewGluePerm, P.cutFlip_cutFlip, P.cutNext_resewGlue_cutNext _ h]
  glue_not_sameCycle d h hs := by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    simp only [Equiv.symm_apply_apply] at h
    change (C.cut P).next.SameCycle _ _ at hs
    simp only [Equiv.permCongr_apply, Pattern.resewGluePerm, Equiv.coe_fn_mk,
      Equiv.symm_apply_apply] at hs
    by_cases hu : ∀ p, u ≠ .beside p
    · refine (C.cut P).glue_not_sameCycle (cutEquiv P u) ?_ ?_
      · rw [cut_kind, ← P.resewKind_eq hu, h]
      · rw [cut_glue, ← P.resewGlue_eq hu]
        exact hs
    · push Not at hu
      obtain ⟨p, rfl⟩ := hu
      obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
      have key : ∀ m, ((C.cut P).next ^ m) (cutEquiv P (.beside p)) =
          cutEquiv P (P.cutNext^[m] (.beside p)) := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', Perm.mul_apply, ih, cut_next, Function.iterate_succ_apply']
      rw [key, P.cutNext_iterate_beside] at hn
      exact mul_pow_ne_apply P.arc_arc P.arc_ne P.flipPoint_flipPoint P.flipPoint_ne n p
        (Pattern.CutDart.beside.inj ((cutEquiv P).injective hn))
  mark_flip d := by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    simp [P.resewMark_cutFlip]
  mark_glue d := by simp [Pattern.resewGluePerm, P.resewMark_resewGlue]
  kind_ne_cap_of_mark d h := P.resewKind_ne_cap_of_resewMark _ h

variable (P : C.Pattern)

/-- A numbering of the darts of the resewn complex: that of the cut. -/
noncomputable def resewEquiv : P.CutDart ≃ Fin (C.resew P).size :=
  cutEquiv P

/-- The next dart along a rim of the resewn complex. -/
theorem resew_next (u : P.CutDart) :
    (C.resew P).next (resewEquiv P u) = resewEquiv P (P.cutNext u) :=
  cut_next P u

/-- The flip of the resewn complex on its darts. -/
@[simp]
theorem resew_flip (u : P.CutDart) :
    (C.resew P).flip (resewEquiv P u) = resewEquiv P (P.cutFlip u) :=
  cut_flip P u

/-- The gluing of the resewn complex on its darts. -/
@[simp]
theorem resew_glue (u : P.CutDart) :
    (C.resew P).glue (resewEquiv P u) = resewEquiv P (P.resewGlue u) :=
  congrArg (fun w => cutEquiv P (P.resewGlue w)) ((cutEquiv P).symm_apply_apply u)

/-- The kinds in the resewn complex. -/
@[simp]
theorem resew_kind (u : P.CutDart) : (C.resew P).kind (resewEquiv P u) = P.resewKind u :=
  congrArg P.resewKind ((cutEquiv P).symm_apply_apply u)

/-- The marks in the resewn complex. -/
@[simp]
theorem resew_mark (u : P.CutDart) : (C.resew P).mark (resewEquiv P u) = P.resewMark u :=
  congrArg P.resewMark ((cutEquiv P).symm_apply_apply u)

end NormalSurfaces.Knottedness.PatternedComplex
