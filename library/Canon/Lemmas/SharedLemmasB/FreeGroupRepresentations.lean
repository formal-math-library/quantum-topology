/-
The representation ring of a free group as the ring of families of matrices.
-/
import Canon.CharacterVariety.CharRing
import Canon.Skein.CharacterVariety.Reduced

/-!
# Representations of a free group

A representation of a free group in `SL₂` is a family of matrices of determinant `1`, one for each
generator.  So the universal representation ring of the free group is the coordinate ring of the
families of matrices.

## Main results

* `SharedLemmasB.FreeGroupRepresentations.repRingEquiv`: the isomorphism.
* `SharedLemmasB.FreeGroupRepresentations.map_repRingEquiv`: it carries the universal matrices of the
  generators to the generic matrices.
-/

open CharacterVariety Matrix
open scoped MatrixGroups

namespace SharedLemmasB.FreeGroupRepresentations

variable (k : Type*) [CommRing k] (α : Type*)

/-- The map from the universal representation ring that the generic matrices give. -/
noncomputable def toTuples : RepRing k (FreeGroup α) →ₐ[k] Skein.SL2TupleRing k α :=
  RepRing.liftHom (FreeGroup.lift Skein.SL2TupleRing.matrix)

/-- The map to the universal representation ring that the universal matrices of the generators
give. -/
noncomputable def ofTuples : Skein.SL2TupleRing k α →ₐ[k] RepRing k (FreeGroup α) :=
  Skein.SL2TupleRing.lift fun a => RepRing.univRep k (FreeGroup α) (FreeGroup.of a)

variable {α}

/-- The universal matrix of a generator goes to its generic matrix. -/
theorem map_toTuples (a : α) : (RepRing.univMatrix k (FreeGroup α) (FreeGroup.of a)).map
    (toTuples k α) = (Skein.SL2TupleRing.matrix a).1 :=
  (RepRing.map_liftHom_univMatrix (k := k) (FreeGroup.lift Skein.SL2TupleRing.matrix) _).trans
    (congrArg (fun A : SL(2, Skein.SL2TupleRing k α) => A.1) FreeGroup.lift_apply_of)

/-- The generic matrix of a generator goes to its universal matrix. -/
theorem map_ofTuples (a : α) : (Skein.SL2TupleRing.matrix a).1.map (ofTuples k α) =
    RepRing.univMatrix k (FreeGroup α) (FreeGroup.of a) := by
  ext i j
  exact MvPolynomial.aeval_X _ _

variable (α)

/-- The universal representation ring of a free group is the coordinate ring of the families of
matrices of determinant `1`. -/
noncomputable def repRingEquiv : RepRing k (FreeGroup α) ≃ₐ[k] Skein.SL2TupleRing k α :=
  AlgEquiv.ofAlgHom (toTuples k α) (ofTuples k α)
    (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun x =>
      (congrArg (toTuples k α) (congrFun₂ (map_ofTuples k x.1) x.2.1 x.2.2)).trans
        (congrFun₂ (map_toTuples k x.1) x.2.1 x.2.2)))
    (RepRing.algHom_ext_univMatrix k _ fun γ => by
      have h : (SpecialLinearGroup.map (ofTuples k α : Skein.SL2TupleRing k α →+* _)).comp
          (FreeGroup.lift Skein.SL2TupleRing.matrix) = RepRing.univRep k (FreeGroup α) := by
        refine FreeGroup.ext_hom _ _ fun a => Subtype.ext ?_
        rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
        exact map_ofTuples k a
      ext i j
      exact (congrArg (ofTuples k α) (congrFun₂ (RepRing.map_liftHom_univMatrix (k := k)
        (FreeGroup.lift Skein.SL2TupleRing.matrix) γ) i j)).trans
          (congrFun₂ (congrArg Subtype.val (DFunLike.congr_fun h γ)) i j))

variable {α}

/-- The isomorphism carries the universal matrices of the generators to the generic matrices. -/
theorem map_repRingEquiv (a : α) : (RepRing.univMatrix k (FreeGroup α) (FreeGroup.of a)).map
    (repRingEquiv k α) = (Skein.SL2TupleRing.matrix a).1 :=
  map_toTuples k a

end SharedLemmasB.FreeGroupRepresentations
