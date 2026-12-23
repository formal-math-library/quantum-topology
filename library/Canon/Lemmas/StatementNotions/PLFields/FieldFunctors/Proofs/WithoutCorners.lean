import Canon.Lemmas.StatementNotions.PLBlobs.Summands
import Canon.Lemmas.StatementNotions.PLFields.FieldFunctors.Proofs.Equivalence
import Canon.Lemmas.StatementNotions.PLFields.GluingWithCorners

/-!
# Gluing the functors of fields without corners

Let the boundary of `X` be the disjoint union of two copies of a closed manifold `Y` and of a rest,
and let `W` be `X`, glued to itself along the copies of `Y`.  Boundary values and disjoint unions
give two maps from the fields on `X` to the fields on `Y`.  The fields in their equalizer are those
that can be glued, and up to extended isotopy all fields on `W` are glued.

See more: Morrison and Walker, *Blob homology*, Section 2.1.

## Main results

* `PLBlob.FieldFunctors.exists_glue_without_corners`.
-/

open Set Function PLTopology

noncomputable section

namespace PLBlob

variable {n k : ℕ}

/-- If the seam has no boundary, then its two copies are a summand of the boundary. -/
theorem Gluing.exists_isSum_seams {X W : Manifold (k + 1)} (g : Gluing X W)
    (hg : g.seam.rim = ∅) : ∃ (T R : Manifold k) (i j : g.seam → T) (a : T → X.boundary)
      (b : R → X.boundary), Manifold.IsSum i j ∧ Manifold.IsSum a b ∧ a ∘ i = g.fst ∧
        a ∘ j = g.snd := by
  obtain ⟨T, i, j, h⟩ := exists_isSum g.seam g.seam
  obtain ⟨a, ha, hai, haj⟩ := IsSum.exists_desc h g.isPL_fst g.isPL_snd
  have hne (p q) : g.fst p ≠ g.snd q := fun hpq => g.incl_fst_ne p q (congrArg X.incl hpq)
  have ha' : Injective a := fun x y hxy => by
    rcases IsSum.exists_left_or_right h x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases IsSum.exists_left_or_right h y with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
      simp only [hai, haj] at hxy
    exacts [congrArg i (g.fst_injective hxy), (hne _ _ hxy).elim, (hne _ _ hxy.symm).elim,
      congrArg j (g.snd_injective hxy)]
  have ho : IsClopen (range a) := by
    refine ⟨(isCompact_range ha.continuous).isClosed, isOpen_iff_mem_nhds.2 ?_⟩
    rintro _ ⟨t, rfl⟩
    refine (Manifold.range_mem_nhds_iff ha ha').2 fun ht => ?_
    rcases IsSum.exists_left_or_right h t with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact (hg ▸ h.mem_rim_left.1 ht : p ∈ (∅ : Set g.seam))
    · exact (hg ▸ (IsSum.symm h).mem_rim_left.1 ht : p ∈ (∅ : Set g.seam))
  obtain ⟨R, b, hb⟩ := Manifold.exists_isSum ha ha' ho
  exact ⟨T, R, i, j, a, b, h, hb, funext hai, funext haj⟩

namespace FieldFunctors

/-- **Gluing without corners.**  Let the seam `Y` of `X` have no boundary.  The boundary of `X` is
the disjoint union of two copies of `Y` and a rest, so that boundary values and disjoint unions give
two maps from the fields on `X` to the fields on `Y`.  The fields that can be glued are their
equalizer, and up to extended isotopy all fields on the glued manifold `W` are glued. -/
theorem exists_glue_without_corners (F : FieldFunctors n) {X W : Manifold (k + 1)} (g : Gluing X W)
    (hg : g.seam.rim = ∅) : ∃ (T R : Manifold k) (i j : g.seam → T) (a : T → X.boundary)
      (b : R → X.boundary) (h : Manifold.IsSum i j) (h' : Manifold.IsSum a b), a ∘ i = g.fst ∧
        a ∘ j = g.snd ∧ (∀ x, (F.glue g x).Dom ↔
          (F.sum h (F.sum h' (F.bd x)).1).1 = (F.sum h (F.sum h' (F.bd x)).1).2) ∧
            ∀ w, ∃ x, ∃ w' ∈ F.glue g x, F.ExtendedIsotopic w w' := by
  obtain ⟨T, R, i, j, a, b, h, h', hi, hj⟩ := g.exists_isSum_seams hg
  refine ⟨T, R, i, j, a, b, h, h', hi, hj, fun x => ?_, ?_⟩
  · have hl : F.Restricts (X.incl ∘ a) x (F.sum h' (F.bd x)).1 := .comp (.boundary x) (.left h' _)
    rw [F.dom_glue_iff, ← hi, ← hj]
    constructor
    · rintro ⟨y, hy, hy'⟩
      exact (F.restricts_unique (.left h _) (.of_comp h.isPL_left hl hy)).trans
        (F.restricts_unique (.right h _) (.of_comp h.isPL_right hl hy')).symm
    · exact fun hx => ⟨_, hl.comp (.left h _), hx ▸ hl.comp (.right h _)⟩
  · obtain ⟨S, hS⟩ := F.exists_fieldMaps_eq
    rw [← hS]
    intro w
    obtain ⟨x, hx⟩ := S.exists_extendedIsotopic_glueEquiv g hg w
    exact ⟨x.1, _, (S.mem_glue_fieldMaps_iff g).2 (S.restricts_glueEquiv g x),
      S.extendedIsotopic_fieldMaps_iff.2 hx⟩

end FieldFunctors

end PLBlob

end
