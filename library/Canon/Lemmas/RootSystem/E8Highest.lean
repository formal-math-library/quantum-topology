/-
The highest root, the Coxeter numbers and the lacing number of a Cartan datum of type `E₈`.
-/
import Canon.Lemmas.RootSystem.E8Top

/-!
# The highest root of `E₈`

For a Cartan datum whose Cartan matrix is that of `E₈`, along a bijection `e` of its index type
with `Fin 8` (Bourbaki's labels, as in `CartanMatrix.E₈`), this file computes the highest root
`(2, 3, 4, 6, 5, 4, 3, 2)`, which is also the highest short root and whose weight is the last
fundamental weight, the Coxeter number and the dual Coxeter number `30`, and the lacing
number `1`.

## Main statements

* `CartanDatum.highestRoot_eq_of_cartan_eq_E₈`, `CartanDatum.toWeight_highestRoot_of_cartan_eq_E₈`
* `CartanDatum.coxeterNumber_eq_of_cartan_eq_E₈`, `CartanDatum.dualCoxeterNumber_eq_of_cartan_eq_E₈`
* `CartanDatum.lacingNumber_eq_of_cartan_eq_E₈`
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (e : I ≃ Fin 8)

/-- The highest root of `E₈` is `(2, 3, 4, 6, 5, 4, 3, 2)` in Bourbaki's labels. -/
theorem highestRoot_eq_of_cartan_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) :
    C.highestRoot = fun i => ![2, 3, 4, 6, 5, 4, 3, 2] (e i) :=
  C.highestRoot_eq_of_isGreatest (isGreatest_roots_of_cartan_apply_eq_E₈ he)

omit [DecidableEq I] in
/-- In `E₈` the highest short root is the highest root: all roots have the same length. -/
theorem highestShortRoot_eq_highestRoot_of_cartan_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) :
    C.highestShortRoot = C.highestRoot := by
  refine C.highestShortRoot_eq_highestRoot fun β hβ γ hγ => ?_
  obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
  obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots hγ
  rw [hi, hj, d_eq_of_cartan_apply_eq_E₈ he i j]

/-- The weight of the highest root of `E₈` is the last fundamental weight. -/
theorem toWeight_highestRoot_of_cartan_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) :
    C.toWeight C.highestRoot = Pi.single (e.symm 7) 1 := by
  have key : ∀ k : Fin 8, (![2 * 2 - 4, 2 * 3 - 6, 2 * 4 - 2 - 6, 2 * 6 - 3 - 4 - 5,
      2 * 5 - 6 - 4, 2 * 4 - 5 - 3, 2 * 3 - 4 - 2, 2 * 2 - 3] : Fin 8 → ℤ) k =
      if k = 7 then 1 else 0 := by decide
  rw [C.highestRoot_eq_of_cartan_eq_E₈ e he, toWeight_of_cartan_apply_eq_E₈ he]
  funext i
  simp only [Equiv.apply_symm_apply, Pi.single_apply, Equiv.eq_symm_apply]
  exact key (e i)

/-- The pairing of the Weyl vector with the coroot of the highest root of `E₈` is `29`, the
height of the highest root. -/
private theorem corootPairing_highestRoot_rho_of_cartan_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) :
    C.corootPairing C.highestRoot C.rho = 29 := by
  rw [C.highestRoot_eq_of_cartan_eq_E₈ e he,
    corootPairing_of_cartan_apply_eq_E₈ he (isGreatest_roots_of_cartan_apply_eq_E₈ he).1,
    sum_eq_of_equiv_fin_eight e]
  simp only [Equiv.apply_symm_apply, rho]
  decide

/-- The dual Coxeter number of `E₈` is `30`. -/
theorem dualCoxeterNumber_eq_of_cartan_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) :
    C.dualCoxeterNumber = 30 := by
  rw [dualCoxeterNumber, C.corootPairing_highestRoot_rho_of_cartan_eq_E₈ e he]
  rfl

/-- The Coxeter number of `E₈` is `30`. -/
theorem coxeterNumber_eq_of_cartan_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) : C.coxeterNumber = 30 := by
  rw [coxeterNumber, C.highestShortRoot_eq_highestRoot_of_cartan_eq_E₈ e he,
    C.corootPairing_highestRoot_rho_of_cartan_eq_E₈ e he]
  rfl

omit [DecidableEq I] in
/-- The lacing number of `E₈` is `1`. -/
theorem lacingNumber_eq_of_cartan_eq_E₈
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) : C.lacingNumber = 1 := by
  have hind : C.IsIndecomposable := isIndecomposable_of_cartan_apply_eq_E₈ he
  have hsymm : C.cartan.IsSymm :=
    Matrix.IsSymm.ext fun i j => by rw [he, he, CartanMatrix.E₈_isSymm.apply]
  rw [lacingNumber, if_pos hind, hind.sSup_div_sInf_rootNorm_roots_of_isSymm hsymm]

end CartanDatum

end QuantumGroup
