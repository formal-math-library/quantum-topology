import Canon.NumberTheory.GaloisRepresentation.FiniteFlat
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.NumberTheory.Padics.RingHoms


noncomputable section

open CategoryTheory WithConv

namespace FiniteFlatWidening.GroupScheme

variable (p : ℕ) [Fact p.Prime]

def mulReduction (a : ℤ_[p]) : ZMod p →+ ZMod p :=
  AddMonoidHom.mulLeft (PadicInt.toZMod a)

def muP : FiniteFlatGroupSchemeWithAction p ℤ_[p] where
  carrier := AddMonoidAlgebra ℤ_[p] (ZMod p)
  act a := AddMonoidAlgebra.mapDomainBialgHom ℤ_[p] (mulReduction p a)
  act_one := by
    have : mulReduction p 1 = AddMonoidHom.id _ := by ext x; simp [mulReduction]
    rw [this, AddMonoidAlgebra.mapDomainBialgHom_id]
  act_mul a b := by
    have : mulReduction p (a * b) = (mulReduction p b).comp (mulReduction p a) := by
      ext x; simp [mulReduction, mul_comm, mul_left_comm]
    rw [this, AddMonoidAlgebra.mapDomainBialgHom_comp]
  act_add a b := by
    refine ofConv_injective (AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _))
    simp [mulReduction, AddMonoidAlgebra.single_mul_single, add_mul]

def muTwo : FiniteFlatGroupSchemeWithAction 2 ℤ_[2] :=
  muP 2

theorem muTwo_act_zero_ne_act_one : muTwo.act 0 ≠ muTwo.act 1 := fun h => by
  have h1 := congrArg (fun f => f (AddMonoidAlgebra.single (1 : ZMod 2) (1 : ℤ_[2]))) h
  simp only [muTwo, muP, mulReduction] at h1
  change AddMonoidAlgebra.mapDomainBialgHom ℤ_[2] _ _ =
    AddMonoidAlgebra.mapDomainBialgHom ℤ_[2] _ _ at h1
  rw [AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidAlgebra.mapDomainBialgHom_single] at h1
  have h2 := (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℤ_[2]))).1 h1
  revert h2
  simp only [AddMonoidHom.coe_mulLeft, map_zero, map_one, zero_mul, one_mul]
  decide

theorem not_odd_two : ¬ Odd 2 := by
  decide

end FiniteFlatWidening.GroupScheme
