/-
Complexes of balls.
-/
import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.PatternedComplex
import Canon.Lemmas.Links3.Surface.FlagCells
import Canon.Lemmas.StateCircles.ThreeTransitions
import Canon.Published3.PolyhedralGluing.Spherical

/-!
# Patterned cell complexes of balls

The certificate of knottedness and the official gluings of polyhedra count the corners, the edges,
the regions and the cells in order to say that the cells are balls.

## Main result

* `Published3.Links.PatternedComplex.isSpherical_iff`: the two conditions are the same.
-/

open Equiv StateCircles

namespace Published3.Links.PatternedComplex

/-- The classes that a permutation generates are its cycles. -/
theorem circleSetoid_self {D : Type*} (f : Perm D) :
    circleSetoid f f = Perm.SameCycle.setoid f := by
  refine le_antisymm (circleSetoid_le (fun x => ⟨1, by simp⟩) fun x => ⟨1, by simp⟩) ?_
  rintro x _ ⟨k, rfl⟩
  induction k using Int.induction_on with
  | zero => exact Setoid.refl' _ _
  | succ k ih =>
    rw [add_comm, zpow_one_add, Perm.mul_apply]
    exact Setoid.trans' _ ih (circleSetoid_left f f _)
  | pred k ih =>
    refine Setoid.trans' _ ih (Setoid.symm' _ ?_)
    have h := circleSetoid_left f f ((f ^ (-(k : ℤ) - 1)) x)
    rwa [← Perm.mul_apply, ← zpow_one_add, add_sub_cancel] at h

/-- The classes that the rotation and the flip generate are the orbits of the group that the steps
along the regions and the flip generate. -/
theorem circleSetoid_rot_flip (C : NormalSurfaces.Knottedness.PatternedComplex) :
    circleSetoid C.rot C.flip =
      MulAction.orbitRel (Subgroup.closure {C.next, C.flip}) (Fin C.size) := by
  have h0 : C.next * C.flip = C.rot := Equiv.ext fun d => congrArg C.rot (C.flip_flip d)
  have h : Subgroup.closure {C.next, C.flip} = Subgroup.closure {C.rot, C.flip} := by
    refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_) <;>
      rintro _ (rfl | rfl)
    · exact mul_mem (Subgroup.subset_closure (.inl rfl)) (Subgroup.subset_closure (.inr rfl))
    · exact Subgroup.subset_closure (.inr rfl)
    · rw [← h0]
      exact mul_mem (Subgroup.subset_closure (.inl rfl)) (Subgroup.subset_closure (.inr rfl))
    · exact Subgroup.subset_closure (.inr rfl)
  ext x y
  rw [h, FlagSurface.orbitRel_closure_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  rfl

/-- **Complexes of balls**: the cells of a patterned complex are balls exactly when those of its
gluing of polyhedra are. -/
theorem isSpherical_iff (C : NormalSurfaces.Knottedness.PatternedComplex) :
    (gluing C).IsSpherical ↔ C.IsSpherical := by
  have h : C.next * C.flip = C.rot := Equiv.ext fun d => congrArg C.rot (C.flip_flip d)
  change Nat.card (Quotient (Perm.SameCycle.setoid (C.next * C.flip))) +
      Nat.card (Quotient (Perm.SameCycle.setoid C.next)) =
    Nat.card (Quotient (Perm.SameCycle.setoid C.flip)) +
      2 * Nat.card (Quotient
        (MulAction.orbitRel (Subgroup.closure {C.next, C.flip}) (Fin C.size))) ↔ _
  rw [NormalSurfaces.Knottedness.PatternedComplex.IsSpherical, numCircles, numCircles,
    circleSetoid_self, circleSetoid_rot_flip, h]
  omega

end Published3.Links.PatternedComplex
