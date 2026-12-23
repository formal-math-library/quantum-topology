import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Order.Interval.Finset.Nat

noncomputable section

open Module

variable {I : Type*}

abbrev DoubleWord (I : Type*) : Type _ := List (ℤˣ × I)

namespace Matrix

structure IsGeneralizedCartan (A : Matrix I I ℤ) : Prop where
  diag : ∀ i, A i i = 2
  nonpos : ∀ i j, i ≠ j → A i j ≤ 0
  eq_zero_iff : ∀ i j, A i j = 0 ↔ A j i = 0

def IsSymmetrizable (A : Matrix I I ℤ) : Prop :=
  ∃ d : I → ℤ, (∀ i, 0 < d i) ∧ ∀ i j, d i * A i j = d j * A j i

variable [Fintype I]

structure Realization (A : Matrix I I ℤ) (K H : Type*) [Field K] [AddCommGroup H]
    [Module K H] where
  simpleRoot : I → Dual K H
  simpleCoroot : I → H
  linearIndependent_simpleRoot : LinearIndependent K simpleRoot
  linearIndependent_simpleCoroot : LinearIndependent K simpleCoroot
  simpleRoot_simpleCoroot : ∀ i j, simpleRoot j (simpleCoroot i) = A i j
  rank_add_rank : Module.rank K H + (A.map (Int.cast : ℤ → K)).rank = 2 * Fintype.card I

namespace Realization

variable {A : Matrix I I ℤ} {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
  (R : A.Realization K H) (hA : A.IsGeneralizedCartan)

def simpleReflection (i : I) : Dual K H ≃ₗ[K] Dual K H :=
  Module.reflection (x := R.simpleRoot i) (f := Dual.eval K H (R.simpleCoroot i))
    (by simp only [Dual.eval_apply, R.simpleRoot_simpleCoroot, hA.diag, Int.cast_ofNat])

def weylGroup [CharZero K] : Subgroup (Dual K H ≃ₗ[K] Dual K H) :=
  Subgroup.closure (Set.range (R.simpleReflection hA))

structure InvariantForm [CharZero K] (d : I → ℤ) where
  form : LinearMap.BilinForm K (Dual K H)
  isSymm : form.IsSymm
  nondegenerate : form.Nondegenerate
  weyl_invariant : ∀ w ∈ R.weylGroup hA, ∀ γ δ, form (w γ) (w δ) = form γ δ
  simpleRoot_left : ∀ i γ, form (R.simpleRoot i) γ = d i * γ (R.simpleCoroot i)

def signedSimpleReflection (k : ℤˣ × I) : Dual K H ≃ₗ[K] Dual K H :=
  if k.1 = 1 then R.simpleReflection hA k.2 else 1

def partialProduct (i : DoubleWord I) (ε : ℤˣ) (a b : ℕ) : Dual K H ≃ₗ[K] Dual K H :=
  (((i.drop (a - 1)).take (b + 1 - a)).map
    fun k => R.signedSimpleReflection hA (ε * k.1, k.2)).prod

def IsReducedWordFor [CharZero K] (u v : R.weylGroup hA) (i : DoubleWord I) : Prop :=
  R.partialProduct hA i (-1) 1 i.length = u ∧ R.partialProduct hA i 1 1 i.length = v ∧
    ∀ j : DoubleWord I, R.partialProduct hA j (-1) 1 j.length = u →
      R.partialProduct hA j 1 1 j.length = v → i.length ≤ j.length

end Realization

end Matrix

namespace DoubleWord

variable [DecidableEq I] (i : DoubleWord I)

def succIdx (k : ℕ) : ℕ :=
  ((List.range' (k + 1) (i.length - k)).find?
    fun l => decide ((i[l - 1]?).map Prod.snd = (i[k - 1]?).map Prod.snd)).getD (i.length + 1)

def predIdx (k : ℕ) : ℕ :=
  ((List.range' 1 i.length).find? fun l => decide (i.succIdx l = k)).getD 0

def exchangeable : Finset ℕ :=
  (Finset.Icc 1 i.length).filter
    fun k => i.predIdx k ∈ Finset.Icc 1 i.length ∧ i.succIdx k ∈ Finset.Icc 1 i.length

end DoubleWord
