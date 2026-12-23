/-
Data of the braiding for `PGL₃` and `G₂`.
-/
import Canon.ChainFactorization.RootOfUnityAssumption
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Mathlib.Data.Complex.Basic

/-!
# Data of the braiding for adjoint groups

## Main definitions

* `Supplements.adjointData`: for an adjoint group, the symmetrised Cartan matrix as form on the
  root lattice, with the root `q` of `q`.
* `Supplements.pgl3`, `Supplements.g2`: the root data of `PGL₃` and `G₂`.

## Main result

* `Supplements.isSimpleFactor_adjoint`: adjoint groups of rank two as simple factors.
-/

open QuantumGroup ChainFactorization

namespace Supplements

/-- The data of an adjoint group with the form that the symmetrised Cartan matrix gives on the root
lattice and the root `q` of `q`. -/
def adjointData {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (hC : C.IsFiniteType)
    (hN : C.IsNormalized) (q : ℂˣ) : RibbonDatum (ReductiveDatum.adjoint C hC hN) ℂ q where
  denom := 1
  denom_ne_zero := one_ne_zero
  form := AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => ∑ i, ∑ j, x i * y j * ((C.d i : ℤ) * C.cartan i j))
      (fun y y' => by simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]))
    (fun x x' => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Pi.add_apply, add_mul,
        Finset.sum_add_distrib])
  form_symm x y := by
    simp only [AddMonoidHom.mk'_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [C.symm i j, mul_comm (x j)]
  form_root x i := by
    change ∑ j, ∑ l, x j * (Pi.single i 1 : I → ℤ) l * ((C.d j : ℤ) * C.cartan j l) =
      1 * ((C.d i : ℤ) * ∑ j, C.cartan i j * x j)
    rw [one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [Pi.single_eq_of_ne hl])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, C.symm j i]
    ring
  qRoot := q
  qRoot_zpow := zpow_one q
  parity := 0
  parity_root _ := rfl

/-- The root datum of `PGL₃`, the adjoint group of type `A₂`. -/
abbrev pgl3 : ReductiveDatum (Fin 2) (Fin 2 → ℤ) :=
  ReductiveDatum.adjoint (CartanDatum.typeA 2)
    CartanDatum.typeA2_isFiniteType_and_isIndecomposable.1 (by decide)

/-- The root datum of `G₂`. -/
abbrev g2 : ReductiveDatum (Fin 2) (Fin 2 → ℤ) :=
  ReductiveDatum.adjoint CartanDatum.typeG2
    CartanDatum.typeG2_isFiniteType_and_isIndecomposable.1 (by decide)

/-- An adjoint group of rank two whose roots are not orthogonal is a simple factor. -/
theorem isSimpleFactor_adjoint {C : CartanDatum (Fin 2)} (hC : C.IsFiniteType)
    (hN : C.IsNormalized) (h₀ : C.cartan 0 1 ≠ 0) (h₁ : C.cartan 1 0 ≠ 0) (hd : C.cartan.det ≠ 0)
    {ℓ : ℕ} (hℓ : ℓ.Coprime C.cartan.det.natAbs) {S : Set (Fin 2)} (hS : S = Set.univ) :
    IsSimpleFactor (ReductiveDatum.adjoint C hC hN) ℓ ⊤ S := by
  subst hS
  refine ⟨Set.univ_nonempty, fun A _ hA hA' => ?_, fun x _ hx => ?_, fun T hT' hT => ?_⟩
  · obtain ⟨i, hi⟩ := hA
    obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem A).1 hA'
    refine ⟨i, hi, j, ⟨trivial, hj⟩, ?_⟩
    change C.cartan i j ≠ 0
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h₀, h₁, absurd rfl hij]
  · exact Matrix.eq_zero_of_mulVec_eq_zero hd (funext fun i => hx i trivial)
  · obtain rfl := Subsingleton.elim hT' (instDecidableEqFin 2)
    obtain rfl : T = Finset.univ := Finset.coe_injective (by simpa using hT)
    rw [← Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv Finset.mem_univ)] at hℓ
    exact hℓ

end Supplements
