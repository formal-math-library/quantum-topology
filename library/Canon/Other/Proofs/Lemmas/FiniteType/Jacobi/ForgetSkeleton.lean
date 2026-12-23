import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.OneColour
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.MapSkeleton

/-!
# The part of a space of diagrams without vertices on the skeleton

For one colour, deleting the diagrams with a vertex on the skeleton kills the link relations.

## Main results

* `Canon.FiniteType.JacobiSpace.pointFreePart_eq_zero_of_mem_linkRelations`.
-/

namespace Canon.FiniteType

open JacobiDiagram

variable {X : Skeleton} {C : Type*}

namespace JacobiDiagram

set_option backward.isDefEq.respectTransparency false in
/-- Grafting commutes with forgetting an empty skeleton. -/
theorem forgetSkeleton_graft (D : JacobiDiagram X C) (h : ∀ x, D.numPoints x = 0)
    (a b : Fin D.numLegs) (hab : b ≠ a) :
    Nonempty (((D.graft a b hab).forgetSkeleton h).Iso ((D.forgetSkeleton h).graft a b hab)) := by
  refine ⟨Iso.ofParam (Equiv.refl (Fin (D.numVertices + 1))) rfl
    (Equiv.refl (Fin (D.numLegs - 1))) (fun _ => rfl) (Sum.map D.mate Fin.rev)
    (Sum.map id (forgetEnd h) ∘ D.graftEnd a b hab)
    ((Function.bijective_id.sumMap (forgetEnd_bijective h)).2.comp
      (D.graftEnd_bijective a b hab).2)
    (fun x => (D.forgetSkeleton h).graftEnd a b hab (Sum.map (Sum.map id (forgetEnd h)) id x))
    (fun x => (mate_forgetSkeleton (D.graft a b hab) h _).trans
      (congrArg (Sum.map id _) (D.mate_graft a b hab x))) (fun x => ?_) (fun x => ?_)⟩
  · refine ((D.forgetSkeleton h).mate_graft _ _ _ _).trans (congrArg _ ?_)
    rcases x with x | i
    · exact congrArg Sum.inl (D.mate_forgetSkeleton h x)
    · rfl
  · apply endVal_injective
    rcases x with (⟨w, i⟩ | ⟨y, j⟩ | j) | i
    · simp [graftEnd, relabelEnd, endVal]
      rfl
    · exact (Fin.cast (h y) j).elim0
    · rcases eq_or_ne j a with rfl | hja
      · simp [graftEnd, forgetEnd, relabelEnd, endVal]
        rfl
      rcases eq_or_ne j b with rfl | hjb
      · simp [graftEnd, forgetEnd, relabelEnd, endVal, hja]
        rfl
      · simp [graftEnd, forgetEnd, relabelEnd, endVal, hja, hjb]
        rfl
    · fin_cases i <;> simp [graftEnd, forgetEnd, relabelEnd, endVal] <;> rfl

end JacobiDiagram

namespace JacobiSpace

variable {R : Type*} [CommRing R]

/-- For one colour the link relations have no part without vertices on the skeleton. -/
theorem pointFreePart_eq_zero_of_mem_linkRelations [Invertible (2 : R)] [Subsingleton C]
    [DecidableEq C] {v : StarredSpace R X C} (hv : v ∈ linkRelations R) :
    pointFreePart R v = 0 := by
  induction hv using Submodule.span_induction with
  | zero => simp
  | add u w _ _ hu hw => rw [map_add, hu, hw, add_zero]
  | smul c u _ hu => rw [map_smul, hu, smul_zero]
  | mem v hv =>
    obtain ⟨E, a, y, hg, hE, rfl⟩ := hv
    rw [map_sum]
    simp only [pointFreePart_mk]
    by_cases h : ∀ x, E.numPoints x = 0
    · refine (Submodule.mem_bot R).1 (linkRelations_eq_bot_of_subsingleton (C := C) (R := R) ▸ ?_)
      have hF : (E.forgetSkeleton h).HasNoClosedComponent :=
        hE.reboundary _ _ (forgetEnd_bijective h)
      refine Submodule.subset_span ⟨E.forgetSkeleton h, a, y,
        fun b => ((E.forgetSkeleton h).hasNoClosedComponent_graft _ _ _).2 hF, hF, ?_⟩
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [forgetClass_of R (D := E.graft a b.1 b.2.1) h, ← cls_of]
      exact cls_eq_of_iso (Classical.choice (E.forgetSkeleton_graft h a b.1 b.2.1))
    · obtain ⟨x, hx⟩ := not_forall.1 h
      exact Finset.sum_eq_zero fun b _ => forgetClass_of_not R (D := E.graft a b.1 b.2.1) hx

end JacobiSpace

end Canon.FiniteType
