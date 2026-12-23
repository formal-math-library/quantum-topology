/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.TensorCat.ModularFactor

/-!
# Entries of modular matrices on any representatives

The T-matrix and the S-matrix of a factor of the unit object are read on chosen simple objects.
Every other simple object of the same class gives the same entry.

## Main results

* `TensorCat.tMatrix_mk_mk`: the T-matrix.
* `TensorCat.UnitFactor.sMatrix_mk_mk`: the S-matrix of a factor.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- **The entry of the T-matrix at the class of a simple object** is the inverse of the twist
scalar of that object, whatever the chosen representative. -/
theorem tMatrix_mk_mk [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C) (X : C) [Simple X] :
    tMatrix k θ (SimpleClass.mk X) (SimpleClass.mk X) = (twistScalar k θ X)⁻¹ := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  rw [tMatrix, Matrix.diagonal_apply_eq, twistScalar_eq_of_iso k θ e]

/-- **The entry of the S-matrix of a factor at the classes of two simple objects** is the scalar
of the trace of their double braiding, whatever the chosen representatives. -/
theorem UnitFactor.sMatrix_mk_mk [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (s : UnitFactor C) (X Y : C) [Simple X] [Simple Y]
    (hX : SimpleClass.mk X ∈ s.simples) (hY : SimpleClass.mk Y ∈ s.simples) :
    s.sMatrix k θ ⟨SimpleClass.mk X, hX⟩ ⟨SimpleClass.mk Y, hY⟩ = s.scalar k (sPairing θ X Y) := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨e'⟩ := SimpleClass.nonempty_out_mk_iso Y
  exact congrArg (s.scalar k) (sPairing_congr θ e e')

end TensorCat
