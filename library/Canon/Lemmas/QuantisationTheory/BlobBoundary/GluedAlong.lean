/-
The boundary of two manifolds glued along a part of their boundaries.
-/
import Canon.BlobComplex.CollaredGluing
import Canon.Lemmas.QuantisationTheory.BlobBoundary.Gluing

/-!
# The boundary of two manifolds glued along a part of their boundaries

When `M` and `M'` are glued along `Y`, the boundary of the result is made of the two rests, and
the result is closed exactly if nothing is left of the two boundaries.

## Main results

* `QuantisationTheory.BlobBoundary.boundarySet_gluedAlong`.
* `QuantisationTheory.BlobBoundary.isEmpty_boundary_gluedAlong_iff`.
-/

open Set Topology BlobComplex

noncomputable section

namespace QuantisationTheory.BlobBoundary

/-- A homeomorphism keeps the rim. -/
theorem rim_iff_of_homeomorph {k : ℕ} {Y Z : Manifold k} (e : Y ≃ₜ Z) (y : Y) :
    e y ∈ Z.rim ↔ y ∈ Y.rim := by
  cases k with
  | zero => exact Iff.rfl
  | succ k => exact TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding y

variable {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k} {p : BoundaryPart M Y}
  {p' : BoundaryPart M' Y}

/-- **The boundary of `M ∪_Y M'`** consists of the rests of the boundaries of `M` and `M'`. -/
theorem boundarySet_gluedAlong (W : p.GluedAlong p') :
    W.total.boundarySet = range (fun a => W.gluing.proj (Sum.inl (p.restIncl a).1)) ∪
      range fun a => W.gluing.proj (Sum.inr (p'.restIncl a).1) := by
  rw [boundarySet_gluing W.gluing]
  refine Set.Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨⟨x | x, hx⟩, hn, rfl⟩
    · rcases p.mem_range_or ⟨x, (Manifold.inl_mem_boundarySet x).1 hx⟩ with ⟨y, hy⟩ | ⟨a, ha⟩
      · by_cases hr : y ∈ Y.rim
        · obtain ⟨a, ha⟩ := (p.incl_mem_range_restIncl_iff y).2 hr
          exact Or.inl ⟨a, congrArg (fun z => W.gluing.proj (Sum.inl z))
            (congrArg Subtype.val (ha.trans hy))⟩
        · exact (hn (Or.inl ⟨W.seamEquiv y, fun h => hr ((rim_iff_of_homeomorph _ y).1 h),
            Subtype.ext ((W.fst_eq y).trans (congrArg (fun z => Sum.inl z.1) hy))⟩)).elim
      · exact Or.inl ⟨a, congrArg (fun z => W.gluing.proj (Sum.inl z)) (congrArg Subtype.val ha)⟩
    · rcases p'.mem_range_or ⟨x, (Manifold.inr_mem_boundarySet x).1 hx⟩ with ⟨y, hy⟩ | ⟨a, ha⟩
      · by_cases hr : y ∈ Y.rim
        · obtain ⟨a, ha⟩ := (p'.incl_mem_range_restIncl_iff y).2 hr
          exact Or.inr ⟨a, congrArg (fun z => W.gluing.proj (Sum.inr z))
            (congrArg Subtype.val (ha.trans hy))⟩
        · exact (hn (Or.inr ⟨W.seamEquiv y, fun h => hr ((rim_iff_of_homeomorph _ y).1 h),
            Subtype.ext ((W.snd_eq y).trans (congrArg (fun z => Sum.inr z.1) hy))⟩)).elim
      · exact Or.inr ⟨a, congrArg (fun z => W.gluing.proj (Sum.inr z)) (congrArg Subtype.val ha)⟩
  · rintro _ ⟨a, rfl⟩
    refine ⟨⟨Sum.inl (p.restIncl a).1, (Manifold.inl_mem_boundarySet _).2 (p.restIncl a).2⟩,
      ?_, rfl⟩
    rintro (⟨q, hq, h⟩ | ⟨q, hq, h⟩) <;> obtain ⟨y, rfl⟩ := W.seamEquiv.surjective q
    · have h' : p.incl y = p.restIncl a :=
        Subtype.ext (Sum.inl.inj ((W.fst_eq y).symm.trans (congrArg Subtype.val h)))
      exact hq ((rim_iff_of_homeomorph _ y).2
        ((p.incl_mem_range_restIncl_iff y).1 ⟨a, h'.symm⟩))
    · exact Sum.inr_ne_inl ((W.snd_eq y).symm.trans (congrArg Subtype.val h))
  · rintro _ ⟨a, rfl⟩
    refine ⟨⟨Sum.inr (p'.restIncl a).1, (Manifold.inr_mem_boundarySet _).2 (p'.restIncl a).2⟩,
      ?_, rfl⟩
    rintro (⟨q, hq, h⟩ | ⟨q, hq, h⟩) <;> obtain ⟨y, rfl⟩ := W.seamEquiv.surjective q
    · exact Sum.inl_ne_inr ((W.fst_eq y).symm.trans (congrArg Subtype.val h))
    · have h' : p'.incl y = p'.restIncl a :=
        Subtype.ext (Sum.inr.inj ((W.snd_eq y).symm.trans (congrArg Subtype.val h)))
      exact hq ((rim_iff_of_homeomorph _ y).2
        ((p'.incl_mem_range_restIncl_iff y).1 ⟨a, h'.symm⟩))

/-- `M ∪_Y M'` is closed exactly if nothing is left of the two boundaries. -/
theorem isEmpty_boundary_gluedAlong_iff (W : p.GluedAlong p') :
    IsEmpty W.total.boundary ↔ IsEmpty p.rest ∧ IsEmpty p'.rest := by
  show IsEmpty ↥W.total.boundarySet ↔ _
  rw [Set.isEmpty_coe_sort, boundarySet_gluedAlong, union_empty_iff, range_eq_empty_iff,
    range_eq_empty_iff]

end QuantisationTheory.BlobBoundary

end
