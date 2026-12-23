/-
A dominant weight on the upper wall of the alcove, or `E₈` at level `30`.
-/
import Canon.Lemmas.RootSystem.E8Highest
import Canon.Lemmas.RootSystem.ExceptionE8
import Canon.Lemmas.RootSystem.WallWeights

/-!
# The upper wall of the alcove has a dominant weight, except for `E₈` at level `30`

Let `C` be a simple Cartan datum.  For `ℓ` at least the Coxeter number and prime to the lacing
number, the upper wall `⟨x + ρ, φ^∨⟩ = ℓ` of the alcove bounded by the highest short root `φ`
has a dominant weight, unless `C` is of type `E₈` and `ℓ = 30`; for `m` at least the dual
Coxeter number, the upper wall `⟨x + ρ, θ^∨⟩ = m` of the alcove bounded by the highest root `θ`
has a dominant weight, unless `C` is of type `E₈` and `m = 30`.

The two theorems put together the case split of `Canon.Lemmas.RootSystem.WallCaseSplit`, the
weights on the wall (`Canon.Lemmas.RootSystem.WallWeights`), the identification of the data all
of whose marks are at least `2` (`Canon.Lemmas.RootSystem.ExceptionE8`) and the Coxeter numbers
of `E₈` (`Canon.Lemmas.RootSystem.E8Highest`).
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- For a simple datum and `ℓ` at least the Coxeter number and prime to the lacing number:
either the upper wall of the alcove bounded by the highest short root has a dominant weight, or
the datum is of type `E₈` and `ℓ = 30`. -/
theorem exists_isDominant_corootPairing_highestShortRoot_add_rho_eq_or_E₈ (hC : C.IsSimple)
    {ℓ : ℕ} (hℓ : C.coxeterNumber ≤ ℓ) (hd : ℓ.Coprime C.lacingNumber) :
    (∃ x : I → ℤ, C.IsDominant x ∧
        C.corootPairing C.highestShortRoot (x + C.rho) = ℓ) ∨
      ((∃ e : I ≃ Fin 8, ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) ∧ ℓ = 30) :=
  C.exists_isDominant_corootPairing_highestShortRoot_add_rho_eq_or_E₈_of hC
    (fun _ hℓ h => C.exists_isDominant_corootPairing_highestShortRoot_add_rho_eq hC.1 hC.2.1 hℓ h)
    (C.exists_equiv_cartan_eq_E₈_of_forall_two_le_corootPairing_highestShortRoot hC.1 hC.2.1)
    (fun e he => C.coxeterNumber_eq_of_cartan_eq_E₈ e he) hℓ hd

/-- For a simple datum and `m` at least the dual Coxeter number: either the upper wall of the
alcove bounded by the highest root has a dominant weight, or the datum is of type `E₈` and
`m = 30`. -/
theorem exists_isDominant_corootPairing_highestRoot_add_rho_eq_or_E₈ (hC : C.IsSimple)
    {m : ℕ} (hm : C.dualCoxeterNumber ≤ m) :
    (∃ x : I → ℤ, C.IsDominant x ∧ C.corootPairing C.highestRoot (x + C.rho) = m) ∨
      ((∃ e : I ≃ Fin 8, ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) ∧ m = 30) :=
  C.exists_isDominant_corootPairing_highestRoot_add_rho_eq_or_E₈_of hC
    (fun _ hm h => C.exists_isDominant_corootPairing_highestRoot_add_rho_eq hC.1 hC.2.1 hm h)
    (C.exists_equiv_cartan_eq_E₈_of_forall_two_le_comark hC.1 hC.2.1)
    (fun e he => C.dualCoxeterNumber_eq_of_cartan_eq_E₈ e he) hm

end CartanDatum

end QuantumGroup
