import Canon.Other.Proofs.Category.Fusion.GlobalDim
import Canon.Other.Proofs.Lemmas.Category.DoubleDual.Tensor
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.QuantumTrace.Scalar

/-!
# The squared norm does not depend on the choices
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

/-- Any isomorphism with the double dual computes the squared norm. -/
theorem squaredNorm_eq [IsAlgClosed k] (X : C) [Simple X] (a : X ≅ (Xᘁ)ᘁ) :
    squaredNorm k X = squaredNormOf k a := by
  rw [squaredNorm, squaredNormOf, squaredNormOf]
  exact endScalar_quantumTraces_eq k _ a

/-- Isomorphic simple objects have the same squared norm. -/
theorem squaredNorm_congr [IsAlgClosed k] {X Y : C} [Simple X] [Simple Y] (e : X ≅ Y) :
    squaredNorm k X = squaredNorm k Y := by
  let ψ := (nonempty_doubleDual_iso k X).some
  rw [squaredNorm_eq k Y (e.symm ≪≫ ψ ≪≫ rightDualMapIso (rightDualMapIso e)),
    squaredNorm_eq k X ψ, squaredNormOf, squaredNormOf]
  congr 2
  · simp only [rightDualMapIso, Iso.trans_hom, Iso.symm_hom]
    rw [leftQuantumTrace_comp, Category.assoc, ← comp_rightAdjointMate, ← comp_rightAdjointMate,
      e.hom_inv_id, rightAdjointMate_id, rightAdjointMate_id, Category.comp_id]
  · simp only [rightDualMapIso, Iso.trans_inv, Iso.symm_inv]
    rw [rightQuantumTrace_comp, ← Category.assoc, ← comp_rightAdjointMate,
      ← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id, rightAdjointMate_id,
      Category.id_comp]

/-- The squared norm of the unit is one. -/
theorem squaredNorm_unit [IsAlgClosed k] [Simple (𝟙_ C)] : squaredNorm k (𝟙_ C) = 1 := by
  refine (squaredNorm_eq k (𝟙_ C) (unitDoubleDualIso (C := C)).symm).trans ?_
  change endScalar k (leftQuantumTrace (unitDoubleDualIso (C := C)).inv) *
    endScalar k (rightQuantumTrace (unitDoubleDualIso (C := C)).hom) = 1
  rw [leftQuantumTrace_unitDoubleDualIso, rightQuantumTrace_unitDoubleDualIso, endScalar_id,
    one_mul]

end Canon
