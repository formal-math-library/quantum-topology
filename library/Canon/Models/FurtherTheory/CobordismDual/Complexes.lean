/-
The dual of a complex of shifted smoothings and dotted cobordisms.
-/
import Canon.BarNatan.BoundedAboveOperation
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector
import Canon.Models.FurtherTheory.CobordismDual.Shifted
import Mathlib.Algebra.Homology.Opposite

/-!
# Dual complexes

The dual of a complex of formal sums of shifted smoothings has the same summands in the same
degrees, with the opposite shifts, and the transposed differentials, the dotted cobordisms in them
turned upside down.  So the dual of a complex with falling differentials has rising ones.

## Main definitions

* `FurtherTheory.CobordismDual.dualMat`: the dual of a formal sum, as a functor.
* `FurtherTheory.CobordismDual.dualComplex`: the dual of a complex.
-/

namespace FurtherTheory

namespace CobordismDual

open BarNatan CategoryTheory Opposite

variable {k : ℕ} {R : Type} [CommRing R]

/-- The dual of zero is zero. -/
theorem dualMap_zero (X Y : ShiftedDotted R k) : dualMap (0 : X ⟶ Y) = 0 :=
  WideSubcategory.hom_ext _ (map_zero (dualHom _ _))

/-- The dual of a sum is the sum of the duals. -/
theorem dualMap_sum {ι : Type*} (s : Finset ι) {X Y : ShiftedDotted R k} (f : ι → (X ⟶ Y)) :
    dualMap (∑ i ∈ s, f i) = ∑ i ∈ s, dualMap (f i) :=
  map_sum (AddMonoidHom.mk' (dualMap (X := X) (Y := Y)) dualMap_add) f s

variable (k R) in
/-- The dual of a formal sum of shifted smoothings and of a matrix of morphisms between two of
them, which is transposed. -/
noncomputable def dualMat : (Mat_ (ShiftedDotted R k))ᵒᵖ ⥤ Mat_ (ShiftedDotted R k) where
  obj M := ⟨M.unop.ι, fun i => dualObj (M.unop.X i)⟩
  map f := fun i j => dualMap (f.unop j i)
  map_id M := by
    ext i j
    by_cases h : i = j
    · subst h
      exact ((congrArg dualMap (Mat_.id_apply_self M.unop i)).trans (dualMap_id _)).trans
        (Mat_.id_apply_self _ i).symm
    · exact ((congrArg dualMap (Mat_.id_apply_of_ne M.unop j i (Ne.symm h))).trans
        (dualMap_zero _ _)).trans (Mat_.id_apply_of_ne _ i j h).symm
  map_comp f g := by
    ext i j
    exact (dualMap_sum _ _).trans (Finset.sum_congr rfl fun l _ => dualMap_comp _ _)

instance : (dualMat k R).Additive where
  map_add {_ _ f g} := by
    ext i j
    exact dualMap_add (f.unop j i) (g.unop j i)

variable {c : ComplexShape ℤ}

/-- **The dual of a complex**: the same smoothings in the same degrees with the opposite shifts, and
the transposed differentials, turned upside down. -/
noncomputable def dualComplex (K : HomologicalComplex (Mat_ (ShiftedDotted R k)) c) :
    HomologicalComplex (Mat_ (ShiftedDotted R k)) c.symm :=
  ((dualMat k R).mapHomologicalComplex c.symm).obj K.op

/-- The dual of a homotopy equivalence. -/
noncomputable def dualHomotopyEquiv {K L : HomologicalComplex (Mat_ (ShiftedDotted R k)) c}
    (e : HomotopyEquiv K L) : HomotopyEquiv (dualComplex L) (dualComplex K) :=
  (dualMat k R).mapHomotopyEquiv
    { hom := (HomologicalComplex.opFunctor _ c).map e.hom.op
      inv := (HomologicalComplex.opFunctor _ c).map e.inv.op
      homotopyHomInvId := e.homotopyInvHomId.op
      homotopyInvHomId := e.homotopyHomInvId.op }

/-- The dual of an isomorphism. -/
noncomputable def dualComplexIso {K L : HomologicalComplex (Mat_ (ShiftedDotted R k)) c}
    (e : K ≅ L) : dualComplex K ≅ dualComplex L :=
  ((dualMat k R).mapHomologicalComplex c.symm).mapIso
    ((HomologicalComplex.opFunctor _ c).mapIso e.symm.op)

/-- The dual of a contractible complex is contractible. -/
theorem isContractibleComplex_dualComplex
    {K : HomologicalComplex (Mat_ (ShiftedDotted R k)) c} (h : IsContractibleComplex K) :
    IsContractibleComplex (dualComplex K) := by
  obtain ⟨h⟩ := h
  let F := HomologicalComplex.opFunctor (Mat_ (ShiftedDotted R k)) c ⋙
    (dualMat k R).mapHomologicalComplex c.symm
  exact ⟨(Homotopy.ofEq (F.map_id (op K)).symm).trans
    (((dualMat k R).mapHomotopy h.op).trans (Homotopy.ofEq (F.map_zero (op K) (op K))))⟩

/-- The dual of an empty formal sum is empty. -/
theorem isZero_dualMat {M : Mat_ (ShiftedDotted R k)} (h : Limits.IsZero M) :
    Limits.IsZero ((dualMat k R).obj (op M)) :=
  (dualMat k R).map_isZero h.op

/-- The dual of a complex bounded above is bounded above. -/
theorem boundedAbove_dualComplex {K : HomologicalComplex (Mat_ (ShiftedDotted R k)) c}
    (h : boundedAbove K) : boundedAbove (dualComplex K) :=
  h.imp fun _ h i hi => isZero_dualMat (h i hi)

end CobordismDual

end FurtherTheory
