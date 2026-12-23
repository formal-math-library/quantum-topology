import Canon.Other.Proofs.Category.Fusion.Pivotalization
import Canon.Other.Proofs.Lemmas.Category.DoubleDual.Tensor
import Canon.Other.Proofs.Lemmas.Category.Fusion.FourthDualIso

/-!
# Duals in the pivotalization

The dual of `(V, ψ)` in the pivotalization is the dual of `V` with the inverse transpose of `ψ`.

## Main definitions

* `Canon.Pivotalization.dualObj X`.
-/

open CategoryTheory MonoidalCategory

namespace Canon.Pivotalization

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

/-- The dual object of `(V, ψ)` in the pivotalization: `(V*, (ψ*)⁻¹)`.


-/
@[simps, implicit_reducible]
noncomputable def dualObj (X : Pivotalization k C) : Pivotalization k C where
  obj := (X.obj)ᘁ
  iso := (rightDualMapIso X.iso).symm
  iso_comp := by
    change _ = (fourthDualComponent k (X.obj)ᘁ).hom
    rw [← cancel_mono (fourthDualComponent k (X.obj)ᘁ).inv, Iso.hom_inv_id,
      fourthDualComponent_rightDual,
      ← X.iso_comp_component, comp_rightAdjointMate]
    simp [rightDualMapIso, ← comp_rightAdjointMate, ← comp_rightAdjointMate_assoc]

end Canon.Pivotalization
