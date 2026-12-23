/-
Finite bimodule categories and presentable bimodule categories with finite compact part.
-/
import Canon.Lemmas.SharedLemmasB.BimoduleCells.CompactEquivalence
import Canon.Lemmas.SharedLemmasB.BimoduleCells.FiniteInCocomplete

/-!
# Presentable bimodule categories with finite compact part

A tensor category with finite colimits is a finite tensor category as soon as its linear category is
finite and its objects have duals. When this holds for the compact objects of two tensor categories
in the presentable setting, the bimodule categories over them whose compact objects form a finite
linear category are compared with the finite bimodule categories: restriction to compact objects is
an equivalence on bimodule functors.

* `SharedLemmasB.finiteTensor`, `SharedLemmasB.finiteBimod`: from finitely cocomplete to finite
  categories.
* `SharedLemmasB.finiteCompactTensor`, `SharedLemmasB.finiteCompactBimod`: the finite categories of
  compact objects.
* `SharedLemmasB.isEquivalence_finiteRestriction`: the comparison.
-/

universe u

open CategoryTheory PrTensor HigherFusion HigherFusion.IsInvertibleBraidedCategory TensorCat

namespace SharedLemmasB

variable {k : Type u} [Field k]

section Cocomplete

/-- The linear category of the tensor category `A` is finite and its objects have duals. -/
structure IsFiniteTensor (A : TensorCatC k) : Prop where
  /-- The linear category is finite. -/
  isFiniteAbelian : IsFiniteAbelian k A.carrier
  /-- Every object has a left and a right dual. -/
  rigid : Nonempty (RigidCategory A.carrier)

/-- A tensor category whose linear category is finite and whose objects have duals, as a finite
tensor category. -/
@[reducible]
def finiteTensor (A : TensorCatC k) (h : IsFiniteTensor A) : FinTensorCat.{u, u, u + 1} k where
  carrier := A.carrier
  isFiniteAbelian := h.isFiniteAbelian
  tensor_bilinear := A.tensor_bilinear
  rigid := h.rigid

variable {A B : TensorCatC k} (hA : IsFiniteTensor A) (hB : IsFiniteTensor B)

/-- A bimodule category whose linear category is finite, as a finite bimodule category. -/
@[reducible]
def finiteBimod (M : BimodCatC k B A) (h : IsFiniteAbelian k M.carrier) :
    FinBimodCat k (finiteTensor A hA) (finiteTensor B hB) where
  carrier := M.carrier
  leftAction := M.leftAction
  rightAction := M.rightAction
  bimodule := M.bimodule
  isFiniteAbelian := h
  leftAction_bilinear := M.leftAction_bilinear
  rightAction_bilinear := M.rightAction_bilinear

/-- A finite bimodule category is not changed by being regarded as one with finite colimits. -/
theorem finiteBimodules_obj_finiteBimod (M : BimodCatC k B A) (h : IsFiniteAbelian k M.carrier) :
    (finiteBimodules _ _).obj (finiteBimod hA hB M h) = M :=
  rfl

end Cocomplete

/-- The compact objects of the tensor category `C` form a finite tensor category. -/
structure IsCompactlyFinite (C : TensCat k) : Prop where
  /-- The category is compactly generated, with compact unit object and tensor products. -/
  isTensor : IsTensor C
  /-- The compact objects form a finite linear category with duals. -/
  isFiniteTensor : IsFiniteTensor (compactTensor C isTensor)

/-- The finite tensor category of compact objects. -/
@[reducible]
def finiteCompactTensor (C : TensCat k) (h : IsCompactlyFinite C) : FinTensorCat.{u, u, u + 1} k :=
  finiteTensor _ h.isFiniteTensor

variable {C D : TensCat k}

/-- The compact objects of the bimodule category `M` form a finite bimodule category. -/
structure IsCompactlyFiniteBimod (hC : IsCompactlyFinite C) (hD : IsCompactlyFinite D)
    (M : BimodCatB C D) : Prop where
  /-- The bimodule category is compactly generated and the actions preserve compact objects. -/
  isCompactBimod : IsCompactBimod M
  /-- The compact objects form a finite linear category. -/
  isFiniteAbelian :
    IsFiniteAbelian k (compactBimod hC.isTensor hD.isTensor M isCompactBimod).carrier

variable {hC : IsCompactlyFinite C} {hD : IsCompactlyFinite D} {M N : BimodCatB C D}

/-- The finite bimodule category of compact objects. -/
@[reducible]
def finiteCompactBimod (h : IsCompactlyFiniteBimod hC hD M) :
    FinBimodCat k (finiteCompactTensor C hC) (finiteCompactTensor D hD) :=
  finiteBimod _ _ _ h.isFiniteAbelian

variable (hM : IsCompactlyFiniteBimod hC hD M) (hN : IsCompactlyFiniteBimod hC hD N)

/-- The restriction of cocontinuous bimodule functors to finite bimodule categories of compact
objects. -/
@[reducible]
def finiteRestriction :
    (preservesCompact M N).FullSubcategory ⥤ (finiteCompactBimod hM ⟶ finiteCompactBimod hN) :=
  compactRestriction hC.isTensor hD.isTensor hM.isCompactBimod hN.isCompactBimod

/-- **Bimodule functors in the finite and in the presentable setting.** Restriction to compact
objects is an equivalence from the cocontinuous bimodule functors that preserve compact objects to
the bimodule functors between the finite bimodule categories of compact objects. -/
theorem isEquivalence_finiteRestriction : (finiteRestriction hM hN).IsEquivalence :=
  isEquivalence_compactRestriction _ _ _ _

end SharedLemmasB
