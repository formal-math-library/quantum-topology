import Canon.Lemmas.Links3.Proofs.RingTheory.BasedRing
import Canon.Other.Proofs.Lemmas.Category.Modular.CharacterTable
import Canon.Other.Proofs.Lemmas.Category.Modular.GaussSum
import Canon.Published3.BasedRing.FormalCodegree

/-!
# The formal codegrees of the rows of the S-matrix

A row of the S-matrix of a ribbon fusion category, divided by the dimension of its object, is a
character of the Grothendieck ring. The proofs pair this character with that of the dual row; its
official formal codegree pairs the values at dual basis elements. The two sums are equal, since the
entry of the S-matrix at `X*` and `Y` is the entry at `X` and `Y*`.

## Main definitions

* `Published3.Links.RowCodegree.basedRing k C`: the Grothendieck ring as an official based ring.

## Main results

* `Published3.Links.RowCodegree.rowCodegree_eq_formalCodegree`: the codegrees agree.
-/

universe w v u

open CategoryTheory MonoidalCategory Canon Canon.GrothendieckRing

noncomputable section

namespace Published3.Links.RowCodegree

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Finite (SimpleClass C)]

/-- The Grothendieck ring as an official based ring: its basis consists of the classes of the simple
objects, and its involution sends a class to that of the dual object. -/
def basedRing : BasedRing (SimpleClass C) (GrothendieckRing k C) :=
  let R : ZPlusRing (SimpleClass C) (GrothendieckRing k C) :=
    ⟨basis k C, (isZPlusRing k).isZPlusBasis, (isZPlusRing k).repr_one_nonneg⟩
  have h := (BasedRing.isBasedInvolution_iff R (dualClass k)).1 (isBasedInvolution_dualClass k)
  ⟨R, dualClass k, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

variable {k C}

omit [IsAlgClosed k] [RibbonCategory C] [Finite (SimpleClass C)] in
/-- The multiplicity of a class in a tensor product does not depend on the order of the factors. -/
theorem multiplicity_tensor_comm (X Y : C) :
    multiplicity k (X ⊗ Y) = multiplicity k (Y ⊗ X) :=
  multiplicity_congr k (β_ X Y)

/-- The dual of the first index of the S-matrix may be moved to the second. -/
theorem sMatrix_dualClass (X Y : SimpleClass C) :
    sMatrix k C (dualClass k X) Y = sMatrix k C X (dualClass k Y) := by
  have hX := twist_mul_twist_mul_hopfLinkScalar (k := k) (dualClass k X).rep Y.rep
  have hY := twist_mul_twist_mul_hopfLinkScalar (k := k) X.rep (dualClass k Y).rep
  have hD : Function.Involutive (dualClass k (C := C)) := dualClass_dualClass k
  rw [twistScalar_dualClass] at hX hY
  refine mul_left_cancel₀ (mul_ne_zero (twistScalar_ne_zero (k := k) X.rep)
    (twistScalar_ne_zero (k := k) Y.rep)) (hX.trans (Eq.trans ?_ hY.symm))
  refine Fintype.sum_equiv hD.toPerm _ _ fun W => ?_
  rw [hD.coe_toPerm, twistScalar_dualClass, qdim_dualClass, multiplicity_dualClass_tensor,
    multiplicity_tensor_comm X.rep (dualClass k Y).rep, multiplicity_dualClass_tensor,
    multiplicity_tensor_comm Y.rep, multiplicity_dualClass_tensor, multiplicity_tensor_comm W.rep]

/-- **The formal codegree of a row** is the official formal codegree of its character. -/
theorem rowCodegree_eq_formalCodegree [CharZero k] (X : SimpleClass C) :
    rowCodegree (k := k) X = formalCodegree (basedRing k C) (algebraicChar X) := by
  refine Finset.sum_congr rfl fun Y _ => congrArg _ (Subtype.ext ?_)
  rw [coe_algebraicChar_basis, sMatrix_dualClass, qdim_dualClass]
  exact (coe_algebraicChar_basis X (dualClass k Y)).symm

end Published3.Links.RowCodegree
