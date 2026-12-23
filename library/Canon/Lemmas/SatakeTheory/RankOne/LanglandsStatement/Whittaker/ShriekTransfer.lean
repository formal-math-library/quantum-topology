import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DifferentialFrame.TransferKoszul
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.LocalFrame.Dimension
import Canon.Lemmas.SatakeTheory.RankOne.RingTheory.Filtered.ExtTop
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.VectorField.Instances

/-!
# The transfer module of a map of smooth affine schemes

For a map `A → B` of algebras over `k` the differential operators from `A` to `B` are a module
over the operators of `B`, acting after, and over the opposite of the operators of `A`, acting
before. In coordinates on both it is a transfer module in the sense of frames: free over `B` on
the monomials in the derivations of `A` applied to the structure map.

## Main results

* `DerivedGeometry.transferOperators`: the operators from `A` to `B`, with both actions.
-/

noncomputable section

open MulOpposite MvPolynomial

universe u

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

variable (k A B : Type u) [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B]

/-- The differential operators of finite order from `A` to `B`. -/
def transferOperators : Submodule B (A →ₗ[k] B) where
  carrier := {P | ∃ n, IsDifferentialOperatorLE A n P}
  zero_mem' := ⟨0, .zero 0⟩
  add_mem' := by
    rintro P Q ⟨m, hP⟩ ⟨n, hQ⟩
    exact ⟨max m n, (hP.mono (le_max_left m n)).add (hQ.mono (le_max_right m n))⟩
  smul_mem' b P := fun ⟨n, hP⟩ => ⟨0 + n, show IsDifferentialOperatorLE A (0 + n)
    (Algebra.lsmul k k B b ∘ₗ P) from IsDifferentialOperatorLE.comp (fun a x => smul_comm b a x) hP⟩

variable {k A B}

/-- An operator of `B` is one over `A`. -/
theorem IsDifferentialOperatorLE.of_tower {n : ℕ} {P : Module.End k B}
    (hP : IsDifferentialOperatorLE B n P) : IsDifferentialOperatorLE A n P := by
  induction n generalizing P with
  | zero =>
    intro a x
    rw [← algebraMap_smul B a x, hP, algebraMap_smul]
  | succ n ih =>
    intro a
    have h : scalarCommutator P a = scalarCommutator P (algebraMap A B a) :=
      LinearMap.ext fun x => by simp only [scalarCommutator_apply, algebraMap_smul]
    rw [h]
    exact ih (hP _)

/-- Operators of `B` act on the transfer module after. -/
instance : Module (differentialOperators k B) (transferOperators k A B) where
  smul Q P := ⟨Q.1 ∘ₗ P.1, by
    obtain ⟨⟨m, hQ⟩, n, hP⟩ := Q.2, P.2
    exact ⟨m + n, hQ.of_tower.comp hP⟩⟩
  one_smul P := Subtype.ext (LinearMap.ext fun _ => rfl)
  mul_smul Q Q' P := Subtype.ext (LinearMap.ext fun _ => rfl)
  smul_zero Q := Subtype.ext (LinearMap.comp_zero _)
  smul_add Q P P' := Subtype.ext (LinearMap.comp_add _ _ _)
  add_smul Q Q' P := Subtype.ext (LinearMap.add_comp _ _ _)
  zero_smul P := Subtype.ext (LinearMap.zero_comp _)

/-- Operators of `A` act on the transfer module before. -/
instance : Module (differentialOperators k A)ᵐᵒᵖ (transferOperators k A B) where
  smul Q P := ⟨P.1 ∘ₗ Q.unop.1, by
    obtain ⟨⟨m, hQ⟩, n, hP⟩ := Q.unop.2, P.2
    exact ⟨n + m, hP.comp hQ⟩⟩
  one_smul P := Subtype.ext (LinearMap.ext fun _ => rfl)
  mul_smul Q Q' P := Subtype.ext (LinearMap.ext fun _ => rfl)
  smul_zero Q := Subtype.ext (LinearMap.zero_comp _)
  smul_add Q P P' := Subtype.ext (LinearMap.add_comp _ _ _)
  add_smul Q Q' P := Subtype.ext (LinearMap.comp_add _ _ _)
  zero_smul P := Subtype.ext (LinearMap.comp_zero _)

instance : SMulCommClass (differentialOperators k B) (differentialOperators k A)ᵐᵒᵖ
    (transferOperators k A B) :=
  ⟨fun _ _ _ => Subtype.ext (LinearMap.comp_assoc _ _ _).symm⟩

instance : SMulCommClass (differentialOperators k A)ᵐᵒᵖ (differentialOperators k B)
    (transferOperators k A B) :=
  SMulCommClass.symm _ _ _

variable (k A B) in
/-- The structure map, as an element of the transfer module. -/
def transferUnit : transferOperators k A B :=
  ⟨(IsScalarTower.toAlgHom k A B).toLinearMap, 0, fun a x => by simp [Algebra.smul_def]⟩

end SatakeTheory.RankOne.DerivedGeometry

end
