import Canon.CategoryTheory.Monoidal.Fusion.Examples
import Canon.Lemmas.LowRank.Fusion
import Canon.Lemmas.PerronFrobenius.ZPlusRing
import Canon.Lemmas.ZPlusRing.Examples

/-!
# Fusion rules and the rings they define

A fusion rule `N x y z` counts how often the label `z` occurs in the product of `x` and `y`.  The
rule of modular data is that of a ring with a basis, and its Frobenius–Perron dimension is the one
of this ring.  The rule of `SU(2)` at a level is written in two ways.

## Main results

* `Published3.Links.FusionRule.exists_basis`: the rule of modular data is that of a ring.
* `Published3.Links.FusionRule.FPdim_basis_eq_fpdim`: the Frobenius–Perron dimensions agree.
* `Published3.Links.FusionRule.su2Rule_eq_fusionCoeff`: the fusion rules of `SU(2)` agree.
-/

open Module

namespace Published3.Links.FusionRule

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- The fusion rule of modular data is that of a ring whose basis elements are the labels and whose
identity is the unit label. -/
theorem exists_basis (h : ModularData.IsCongruenceData N dual one S d θ D γ) :
    ∃ R : StructureConstants I, R.basis one = 1 ∧
      ∀ x y z, R.basis.repr (R.basis x * R.basis y) z = N x y z := by
  let R : StructureConstants I :=
    { c := fun x y z => N x y z
      u := Pi.single one 1
      assoc := fun x y z w => by exact_mod_cast h.pre.hassoc x y z w
      unit_mul := fun y z => by simp [Pi.single_apply, h.N_one_left]
      mul_unit := fun y z => by simp [Pi.single_apply, h.N_one_right] }
  refine ⟨R, StructureConstants.ext R fun k => ?_, R.repr_basis_mul_basis⟩
  rw [R.basis_apply, R.one_apply]
  exact (Pi.single_apply one 1 k).symm

/-- **The Frobenius–Perron dimensions agree**: in every ring with a basis that has the fusion rule
of modular data, the dimension of a basis element is the dimension of its label. -/
theorem FPdim_basis_eq_fpdim (h : ModularData.IsCongruenceData N dual one S d θ D γ) {A : Type*}
    [Ring A] (b : Basis I ℤ A) (hb : ∀ x y z, b.repr (b x * b y) z = N x y z) (x : I) :
    ZPlusRingB.FPdim b (b x) = h.fpdim x := by
  rw [ZPlusRingB.FPdim_basis]
  refine ZPlusRingB.perronEigenvalue_basis_eq_of_pos b (fun x y z => ?_) _ h.fpdim_pos
    (fun x y => ?_) x
  · exact (hb x y z).ge.trans' (Int.natCast_nonneg _)
  · simp only [hb, Int.cast_natCast]
    exact (h.fpdim_mul x y).symm

/-- The two forms of the fusion rule of `SU(2)` at level `k` agree. -/
theorem su2Rule_eq_fusionCoeff (k : ℕ) (a b c : Fin (k + 1)) :
    ModularData.su2Rule k a b c = AffineSl2.fusionCoeff k a b c := by
  refine if_congr ?_ rfl rfl
  rw [Nat.even_iff]
  omega

end Published3.Links.FusionRule
