/-
Sums of tensors of divided powers on tensors of basis vectors of the Weyl modules of rank one.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.WeylBasis
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.RestrictedRelations

/-!
# Sums `∑ c_r F^(r) ⊗ E^(r)` on the Weyl modules of rank one

Let `G` be the root datum of a connected reductive group of rank one and `c` a family of
scalars.  On tensors of basis vectors of two Weyl modules of `Rep_q(G)` the operator
`∑_r c r • F^(r) ⊗ E^(r)` has the values

* `LusztigRep.endTensorEnd_finsum_smul_F_tmul_E_weyl_zero_one`:
  `e_0 ⊗ e_1 ↦ c 0 • e_0 ⊗ e_1 + (c 1 * [m + 1]) • e_1 ⊗ e_0`;
* `LusztigRep.endTensorEnd_finsum_smul_F_tmul_E_weyl_zero_two`: on the tensor square of the
  Weyl module of highest weight `2`,
  `e_0 ⊗ e_2 ↦ c 0 • e_0 ⊗ e_2 + c 1 • e_1 ⊗ e_1 + c 2 • e_2 ⊗ e_0`;

and the operator `∑_r c r • E^(r) ⊗ F^(r)`, with the two families exchanged, has the value

* `LusztigRep.endTensorEnd_finsum_smul_E_tmul_F_weyl_zero`: `e_0 ⊗ w ↦ c 0 • e_0 ⊗ w`.

`LusztigRep.endTensorEnd_one_apply`: the unit of `End V ⊗ End W` acts as the identity.
-/

universe u

open TensorProduct

namespace QuantumGroup

namespace LusztigRep

/-- The unit of `End V ⊗ End W` acts on `V ⊗ W` as the identity. -/
theorem endTensorEnd_one_apply {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] (x : V ⊗[k] W) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := V) (N := W) 1 x = x := by
  rw [map_one, Module.End.one_apply]

variable {I : Type*} [Fintype I] [Unique I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type u) [CommRing k] (q : kˣ) (lam lam' : Λ)

/-- On the Weyl modules of rank one with highest weights `n + 1` and `m + 1` on the coroot,
`∑_r c r • F^(r) ⊗ E^(r)` sends `e_0 ⊗ e_1` to
`c 0 • e_0 ⊗ e_1 + (c 1 * [m + 1]) • e_1 ⊗ e_0`. -/
theorem endTensorEnd_finsum_smul_F_tmul_E_weyl_zero_one (c : ℕ → k) (n m : ℕ)
    (hn : G.coroot default lam = ((n + 1 : ℕ) : ℤ))
    (hm : G.coroot default lam' = ((m + 1 : ℕ) : ℤ)) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (M := (weyl G k q lam (n + 1) hn).V) (N := (weyl G k q lam' (m + 1) hm).V)
        (∑ᶠ r : ℕ, c r •
          ((weyl G k q lam (n + 1) hn).ρ (RestrictedUq.F G.latticeDatum k q default r) ⊗ₜ[k]
            (weyl G k q lam' (m + 1) hm).ρ (RestrictedUq.E G.latticeDatum k q default r)))
        ((Pi.single 0 1 : Fin (n + 2) → k) ⊗ₜ[k] (Pi.single 1 1 : Fin (m + 2) → k)) =
      c 0 • ((Pi.single 0 1 : Fin (n + 2) → k) ⊗ₜ[k] (Pi.single 1 1 : Fin (m + 2) → k)) +
        (c 1 * qInt (q ^ G.cartan.d default) ((m + 1 : ℕ) : ℤ)) •
          ((Pi.single 1 1 : Fin (n + 2) → k) ⊗ₜ[k] (Pi.single 0 1 : Fin (m + 2) → k)) := by
  have : Module.Finite k (weyl G k q lam (n + 1) hn).V :=
    inferInstanceAs (Module.Finite k (Fin (n + 2) → k))
  rw [endTensorEnd_finsum_smul_tmul_apply _ _ _
      ((weyl G k q lam (n + 1) hn).finite_rho_F default),
    WeightData.finsum_nat_eq_sum_range _ 2 fun r hr => by
      rw [weyl_E_single_eq_zero G k q lam' (m + 1) hm default r 1 (by rw [Fin.val_one]; omega),
        TensorProduct.tmul_zero, smul_zero],
    Finset.sum_range_succ, Finset.sum_range_one,
    weyl_F_single G k q lam (n + 1) hn default 1 1 0 rfl,
    weyl_E_single G k q lam' (m + 1) hm default 1 0 1 rfl]
  simp only [RestrictedUq.E_zero, RestrictedUq.F_zero, map_one, Module.End.one_apply,
    Fin.val_one, Fin.val_zero, qBinomial_self, Nat.sub_zero, qBinomial_one_right, one_smul,
    TensorProduct.tmul_smul, smul_smul]

/-- On the tensor square of the Weyl module of rank one with highest weight `2` on the coroot,
`∑_r c r • F^(r) ⊗ E^(r)` sends `e_0 ⊗ e_2` to
`c 0 • e_0 ⊗ e_2 + c 1 • e_1 ⊗ e_1 + c 2 • e_2 ⊗ e_0`. -/
theorem endTensorEnd_finsum_smul_F_tmul_E_weyl_zero_two (c : ℕ → k)
    (hn : G.coroot default lam = ((2 : ℕ) : ℤ)) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (M := (weyl G k q lam 2 hn).V) (N := (weyl G k q lam 2 hn).V)
        (∑ᶠ r : ℕ, c r •
          ((weyl G k q lam 2 hn).ρ (RestrictedUq.F G.latticeDatum k q default r) ⊗ₜ[k]
            (weyl G k q lam 2 hn).ρ (RestrictedUq.E G.latticeDatum k q default r)))
        ((Pi.single 0 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single 2 1 : Fin 3 → k)) =
      c 0 • ((Pi.single 0 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single 2 1 : Fin 3 → k)) +
        c 1 • ((Pi.single 1 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 3 → k)) +
        c 2 • ((Pi.single 2 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 3 → k)) := by
  have : Module.Finite k (weyl G k q lam 2 hn).V :=
    inferInstanceAs (Module.Finite k (Fin 3 → k))
  rw [endTensorEnd_finsum_smul_tmul_apply _ _ _ ((weyl G k q lam 2 hn).finite_rho_F default),
    WeightData.finsum_nat_eq_sum_range _ 3 fun r hr => by
      rw [weyl_E_single_eq_zero G k q lam 2 hn default r 2 (by rw [Fin.val_two]; omega),
        TensorProduct.tmul_zero, smul_zero],
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    weyl_F_single G k q lam 2 hn default 1 1 0 rfl,
    weyl_E_single G k q lam 2 hn default 1 1 2 rfl,
    weyl_F_single G k q lam 2 hn default 2 2 0 rfl,
    weyl_E_single G k q lam 2 hn default 2 0 2 rfl]
  simp only [RestrictedUq.E_zero, RestrictedUq.F_zero, map_one, Module.End.one_apply,
    Fin.val_one, Fin.val_zero, Fin.val_two, qBinomial_self, Nat.sub_zero, one_smul]

/-- On the Weyl modules of rank one, `∑_r c r • E^(r) ⊗ F^(r)` sends `e_0 ⊗ w` to
`c 0 • e_0 ⊗ w`: the divided powers `E^(r)` with `r ≥ 1` kill the highest weight vector. -/
theorem endTensorEnd_finsum_smul_E_tmul_F_weyl_zero (c : ℕ → k) (n m : ℕ)
    (hn : G.coroot default lam = (n : ℤ)) (hm : G.coroot default lam' = (m : ℤ))
    (w : Fin (m + 1) → k) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (M := (weyl G k q lam n hn).V) (N := (weyl G k q lam' m hm).V)
        (∑ᶠ r : ℕ, c r •
          ((weyl G k q lam n hn).ρ (RestrictedUq.E G.latticeDatum k q default r) ⊗ₜ[k]
            (weyl G k q lam' m hm).ρ (RestrictedUq.F G.latticeDatum k q default r)))
        ((Pi.single 0 1 : Fin (n + 1) → k) ⊗ₜ[k] w) =
      c 0 • ((Pi.single 0 1 : Fin (n + 1) → k) ⊗ₜ[k] w) := by
  have : Module.Finite k (weyl G k q lam n hn).V :=
    inferInstanceAs (Module.Finite k (Fin (n + 1) → k))
  rw [endTensorEnd_finsum_smul_tmul_apply _ _ _ ((weyl G k q lam n hn).finite_rho_E default),
    WeightData.finsum_nat_eq_sum_range _ 1 fun r hr => by
      rw [weyl_E_single_eq_zero G k q lam n hn default r 0 (by rw [Fin.val_zero]; omega),
        TensorProduct.zero_tmul, smul_zero],
    Finset.sum_range_one]
  simp only [RestrictedUq.E_zero, RestrictedUq.F_zero, map_one, Module.End.one_apply]

end LusztigRep

end QuantumGroup
