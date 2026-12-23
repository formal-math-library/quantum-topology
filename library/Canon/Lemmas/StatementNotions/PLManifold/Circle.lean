/-
A circle is covered by two arcs.
-/
import Canon.Lemmas.StatementNotions.PLManifold.Square

/-!
# Covers of a circle by two arcs

The boundary of the square is a circle.  Two opposite corners cut it into two arcs.

## Main results

* `PLBlob.square.isCover_side`: a circle is covered by two arcs that meet in their ends.
* `PLBlob.square.exists_flip`: a reflection exchanges the two pairs of opposite corners.
-/

open Set Function

noncomputable section

namespace PLBlob.square

/-- A **circle** is covered by two arcs that meet in their ends. -/
theorem isCover_side {X : Manifold 1} (e : square.boundary.Homeo X) :
    PLTopology.IsCover (e ∘ side false) (e ∘ side true) (id : interval.boundary → _) id where
  isPL_left := e.isPL.comp (isPL_side _)
  isPL_right := e.isPL.comp (isPL_side _)
  injective_left := (EquivLike.injective e).comp (side_injective _)
  injective_right := (EquivLike.injective e).comp (side_injective _)
  mem_or_mem x := by
    obtain ⟨x, rfl⟩ := EquivLike.surjective e x
    obtain ⟨_ | _, h⟩ := (mem_range_incl_iff _).1 (mem_range_self x)
    exacts [.inl ⟨_, congrArg e (square.incl_injective (eq_side h)).symm⟩,
      .inr ⟨_, congrArg e (square.incl_injective (eq_side h)).symm⟩]
  isPL_seam_left := isPL_id
  isPL_seam_right := isPL_id
  seam_left_injective := injective_id
  seam_right_injective := injective_id
  eq_iff t u := by
    refine (EquivLike.injective e).eq_iff.trans ⟨fun h => ?_, ?_⟩
    · have htu : t = u := by
        rw [← proj_side false t, ← proj_side true u, h]
      subst htu
      have h' : height false (interval.coord t) = height true (interval.coord t) :=
        congrArg (fun x => (square.incl x).1 1) h
      obtain ⟨p, hp⟩ := (interval.mem_range_incl_iff t).2 (by
        rcases max_choice (2 * interval.coord t - 1) 0 with h1 | h1 <;>
          rcases min_choice (2 * interval.coord t) 1 with h2 | h2 <;>
          rw [height, height, h1, h2] at h'
        · linarith
        · exact .inr (by linarith)
        · exact .inl (by linarith)
        · linarith)
      exact ⟨p, hp.symm, hp.symm⟩
    · rintro ⟨p, rfl, rfl⟩
      refine Subtype.ext (congrArg (point _) ?_)
      rcases (interval.mem_range_incl_iff _).1 (mem_range_self p) with h | h <;>
        rw [id, h] <;> norm_num [height]

/-- The ends of the arcs are two opposite corners. -/
theorem side_incl_apply (b : Bool) (p : interval.boundary) (i : Fin 2) :
    (square.incl (side b (interval.incl p))).1 i = interval.coord (interval.incl p) := by
  revert i
  refine Fin.forall_fin_two.2 ?_
  show 2 * interval.coord _ - height b (interval.coord _) = interval.coord _ ∧
    height b (interval.coord _) = interval.coord _
  rcases (interval.mem_range_incl_iff _).1 (mem_range_self p) with h | h <;> rw [h] <;>
    cases b <;> norm_num [height]

/-- A reflection exchanges the two pairs of opposite corners. -/
theorem exists_flip : ∃ (e : square.boundary.Homeo square.boundary)
    (l : C(square.boundary, unitInterval)), (∀ b p, l (side b (interval.incl p)) = 0) ∧
      ∀ b p, l (e (side b (interval.incl p))) = 1 := by
  classical
  have hc : Continuous (reflect {(0 : Fin 2)}) := (reflect _).continuous_of_finiteDimensional
  let e : square.Homeo square := .ofAffine (reflect {0}) (reflect {0}) hc hc
    (fun z hz => reflect_mem _ hz) (fun z hz => reflect_mem _ hz) (fun z _ => reflect_reflect _ z)
    fun z _ => reflect_reflect _ z
  have he (x : square) (i : Fin 2) : (e x).1 i = if i = 0 then 1 - x.1 i else x.1 i :=
    (reflect_apply {0} x.1 i).trans (by simp)
  have h (x : square) (i : Fin 2) : 0 ≤ x.1 i ∧ x.1 i ≤ 1 := ⟨x.2.1 i, x.2.2 i⟩
  let d (x : square) : unitInterval := ⟨|x.1 0 - x.1 1|, abs_nonneg _,
    abs_sub_le_iff.2 ⟨by linarith [h x 0, h x 1], by linarith [h x 0, h x 1]⟩⟩
  have hx (i : Fin 2) : Continuous fun x : square => x.1 i :=
    (continuous_apply i).comp continuous_subtype_val
  have hd : Continuous d := ((hx 0).sub (hx 1)).abs.subtype_mk _
  refine ⟨e.boundary, ⟨d ∘ square.incl, hd.comp square.isPL_incl.continuous⟩,
    fun b p => Subtype.ext ?_, fun b p => Subtype.ext ?_⟩
  · show |(square.incl _).1 0 - (square.incl _).1 1| = 0
    rw [side_incl_apply, side_incl_apply, sub_self, abs_zero]
  · show |(e (square.incl _)).1 0 - (e (square.incl _)).1 1| = 1
    rw [he, he, if_pos rfl, if_neg one_ne_zero, side_incl_apply, side_incl_apply]
    rcases (interval.mem_range_incl_iff _).1 (mem_range_self p) with h | h <;> rw [h] <;> norm_num

end PLBlob.square

end
