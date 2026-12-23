/-
The operators of the quantum group on `V(λ)` do not depend on the torus.
-/
import Canon.Lemmas.Crystal.KashiwaraCongr
import Canon.Lemmas.Crystal.UqString
import Canon.Lemmas.QuantumGroup.IntegrableRep
import Canon.Lemmas.QuantumGroup.TypeOne

/-!
# `V(λ)` over the quantum groups of two lattice data

The space `QuantumGroup.IntegrableModule.Carrier C n` of the integrable module `V(λ)`, a quotient
of the negative part `f`, is a module over the quantum group `QuantumGroup.Uq` of every lattice
datum `R` with a weight `wt : μ ↦ (μ | λ)` such that `wt (α_i) = d_i n_i`
(`QuantumGroup.IntegrableModule.uqModule`).  In each of these module structures the generators
`E_i`, `F_i` and `K_i = K (R.root i)` act by the same three operators of the space, which do not
mention `R`; only the operators of the other `K_μ` see the lattice.  Hence everything that is
built from `E_i`, `F_i` and `K_i` alone, such as the Kashiwara operators, is the same for the
quantum group with the small torus of the root lattice and for a quantum group with a larger
torus, and results proved for one pass to the other.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.uqModule_toEnd_E`, `uqModule_toEnd_F`,
  `uqModule_toEnd_K_root`: the operators of the generators `E_i`, `F_i`, `K_i`.
* `QuantumGroup.IntegrableModule.RootForm.kashiwaraF_uqModule_congr`,
  `kashiwaraE_uqModule_congr`: the Kashiwara operators of two of these module structures agree.
* `QuantumGroup.IntegrableModule.RootForm.isTypeOne_uqModule`,
  `exists_E_pow_uqModule_smul_eq_zero`, `exists_F_pow_uqModule_smul_eq_zero`: for every lattice
  datum, `V(λ)` is an integrable module.
-/

noncomputable section

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

variable {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) {wt : Λ →+ ℤ}

/-- In the module structure of `V(λ)` over the quantum group of the lattice datum `R`, the
generator `E_i` acts by the operator `E_i` of the space, which does not depend on `R`. -/
theorem uqModule_toEnd_E (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (i : I) :
    letI := uqModule C n R hwt
    haveI := uqModule_isScalarTower C n R hwt
    Uq.toEnd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R (Carrier C n)
      (Uq.E _ _ R i) = opE C n i := by
  let _ := uqModule C n R hwt
  ext x
  exact DFunLike.congr_fun (rep_E C n R hwt i) x

/-- In the module structure of `V(λ)` over the quantum group of the lattice datum `R`, the
generator `F_i` acts by the operator `F_i` of the space, the multiplication by `θ_i`, which does
not depend on `R`. -/
theorem uqModule_toEnd_F (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (i : I) :
    letI := uqModule C n R hwt
    haveI := uqModule_isScalarTower C n R hwt
    Uq.toEnd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R (Carrier C n)
      (Uq.F _ _ R i) = opF C n i := by
  let _ := uqModule C n R hwt
  ext x
  exact DFunLike.congr_fun (rep_F C n R hwt i) x

/-- In the module structure of `V(λ)` over the quantum group of the lattice datum `R`, the
generator `K_i = K (R.root i)` acts by the operator `K_i` of the space, which does not depend on
`R`. -/
theorem uqModule_toEnd_K_root (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (i : I) :
    letI := uqModule C n R hwt
    haveI := uqModule_isScalarTower C n R hwt
    Uq.toEnd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R (Carrier C n)
      (Uq.K _ _ R (R.root i)) = opK C n i := by
  let _ := uqModule C n R hwt
  ext x
  exact DFunLike.congr_fun (rep_K_root C n R hwt i) x

/-- The weight `λ - ν` is integral for every lattice datum: its value at the simple root `α_i`
is a multiple of `d_i`. -/
theorem dvd_sub_sum_pairing_root (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (ν : I →₀ ℕ)
    (i : I) : (C.d i : ℤ) ∣ (wt - ν.sum fun j k => (k : ℤ) • R.pairing j) (R.root i) := by
  rw [AddMonoidHom.sub_apply, hwt]
  refine dvd_sub (dvd_mul_right _ _) ?_
  rw [Finsupp.sum, AddMonoidHom.finsetSum_apply]
  refine Finset.dvd_sum fun j _ => ?_
  rw [AddMonoidHom.smul_apply, LatticeDatum.pairing_root, smul_eq_mul]
  exact Dvd.dvd.mul_left (dvd_mul_right _ _) _

/-- For every lattice datum, `V(λ)` is a weight module of type one over the quantum group: it is
the sum of its weight spaces at the integral weights. -/
theorem isTypeOne_uqModule (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) :
    letI := uqModule C n R hwt
    haveI := uqModule_isScalarTower C n R hwt
    IsTypeOne (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R (Carrier C n) := by
  let _ := uqModule C n R hwt
  have _ := uqModule_isScalarTower C n R hwt
  refine (isTypeOne_iff_iSup _ _ _).2 ?_
  rw [eq_top_iff, ← iSup_weightSpace C n]
  exact iSup_le fun ν => le_trans (weightSpace_le_uq_weightSpace C n R hwt ν)
    (le_iSup₂_of_le (wt - ν.sum fun j k => (k : ℤ) • R.pairing j)
      (dvd_sub_sum_pairing_root C n R hwt ν) le_rfl)

/-- For every lattice datum, the generator `E_i` of the quantum group acts locally nilpotently
on `V(λ)`. -/
theorem exists_E_pow_uqModule_smul_eq_zero (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (i : I)
    (x : Carrier C n) :
    letI := uqModule C n R hwt
    ∃ N : ℕ, Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i ^ N • x =
      0 := by
  let _ := uqModule C n R hwt
  have _ := uqModule_isScalarTower C n R hwt
  obtain ⟨N, hN⟩ := exists_opE_pow_eq_zero C n i x
  refine ⟨N, ?_⟩
  rwa [← uqModule_toEnd_E C n R hwt, Uq.toEnd_pow_apply] at hN

/-- For every lattice datum, the generator `F_i` of the quantum group acts locally nilpotently
on `V(λ)`. -/
theorem exists_F_pow_uqModule_smul_eq_zero (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (i : I)
    (x : Carrier C n) :
    letI := uqModule C n R hwt
    ∃ N : ℕ, Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i ^ N • x =
      0 := by
  let _ := uqModule C n R hwt
  have _ := uqModule_isScalarTower C n R hwt
  obtain ⟨N, hN⟩ := exists_opF_pow_eq_zero C n i x
  refine ⟨N, ?_⟩
  rwa [← uqModule_toEnd_F C n R hwt, Uq.toEnd_pow_apply] at hN

variable {Λ' : Type*} [AddCommGroup Λ'] (R' : LatticeDatum C Λ') {wt' : Λ' →+ ℤ}

/-- The shifts along the `i`-strings of `V(λ)` are the same for the quantum groups of two lattice
data: they are built from the operators of `E_i`, `F_i` and `K_i`, which do not depend on the
lattice. -/
theorem stringShift_uqModule_congr (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i)
    (hwt' : ∀ i, wt' (R'.root i) = (C.d i : ℤ) * n i) (i : I) (d : ℤ) :
    (letI := uqModule C n R hwt
     haveI := uqModule_isScalarTower C n R hwt
     Uq.stringShift (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R (Carrier C n) i d) =
    (letI := uqModule C n R' hwt'
     haveI := uqModule_isScalarTower C n R' hwt'
     Uq.stringShift (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R' (Carrier C n) i
       d) := by
  let _ := uqModule C n R hwt
  have _ := uqModule_isScalarTower C n R hwt
  let _ := uqModule C n R' hwt'
  have _ := uqModule_isScalarTower C n R' hwt'
  exact Uq.stringShift_congr _ R R' (Carrier C n) i
    ((uqModule_toEnd_E C n R hwt i).trans (uqModule_toEnd_E C n R' hwt' i).symm)
    ((uqModule_toEnd_F C n R hwt i).trans (uqModule_toEnd_F C n R' hwt' i).symm)
    ((uqModule_toEnd_K_root C n R hwt i).trans (uqModule_toEnd_K_root C n R' hwt' i).symm) d

/-- Kashiwara's operator `f̃_i` of `V(λ)` is the same for the quantum groups of two lattice
data. -/
theorem kashiwaraF_uqModule_congr (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i)
    (hwt' : ∀ i, wt' (R'.root i) = (C.d i : ℤ) * n i) (i : I) :
    (letI := uqModule C n R hwt
     haveI := uqModule_isScalarTower C n R hwt
     Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R (Carrier C n) i) =
    (letI := uqModule C n R' hwt'
     haveI := uqModule_isScalarTower C n R' hwt'
     Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R' (Carrier C n) i) :=
  stringShift_uqModule_congr C n R R' hwt hwt' i 1

/-- Kashiwara's operator `ẽ_i` of `V(λ)` is the same for the quantum groups of two lattice
data. -/
theorem kashiwaraE_uqModule_congr (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i)
    (hwt' : ∀ i, wt' (R'.root i) = (C.d i : ℤ) * n i) (i : I) :
    (letI := uqModule C n R hwt
     haveI := uqModule_isScalarTower C n R hwt
     Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R (Carrier C n) i) =
    (letI := uqModule C n R' hwt'
     haveI := uqModule_isScalarTower C n R' hwt'
     Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R' (Carrier C n) i) :=
  stringShift_uqModule_congr C n R R' hwt hwt' i (-1)

end IntegrableModule.RootForm

end QuantumGroup
