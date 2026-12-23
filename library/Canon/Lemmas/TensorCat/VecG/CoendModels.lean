import Canon.Lemmas.TensorCat.VecG.CoendPairingForm
import Canon.Lemmas.TensorCat.VecG.SuperModels

/-!
# The pairing of the coend for the toric code and for super vector spaces

* `TensorCat.VecG.pairingScalar_toricCocycle`: the pairing of the coend of the toric code is
  `e_g ⊗ e_h ↦ (-1)^(g₁ h₂ + h₁ g₂)`.
* `TensorCat.VecG.eq_zero_of_sum_mul_pairingScalar_toricCocycle`: its matrix has trivial
  kernel when `2 ≠ 0`.
* `TensorCat.VecG.pairingScalar_sVecCocycle`: all the values of the pairing of the coend of
  super vector spaces are `1`.
-/

universe u

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k]

/-- The values of the pairing of the coend of the toric code. -/
theorem pairingScalar_toricCocycle (g h : Multiplicative (ZMod 2 × ZMod 2)) :
    pairingScalar (toricCocycle k) g h =
      zsign k (g.toAdd.1 * h.toAdd.2 + h.toAdd.1 * g.toAdd.2) := by
  have hg : ∀ g : Multiplicative (ZMod 2 × ZMod 2), g⁻¹ = g := by decide
  rw [pairingScalar_eq_of_assoc _ (fun _ _ _ => rfl), hg, toricCocycle_pairing]

/-- All the values of the pairing of the coend of super vector spaces are `1`. -/
theorem pairingScalar_sVecCocycle (g h : Multiplicative (ZMod 2)) :
    pairingScalar (sVecCocycle k) g h = 1 := by
  rw [pairingScalar_eq_of_assoc _ (fun _ _ _ => rfl), sVecCocycle_pairing]

private theorem sum_toric (f : Multiplicative (ZMod 2 × ZMod 2) → k) :
    ∑ g, f g = f (Multiplicative.ofAdd (0, 0)) + f (Multiplicative.ofAdd (0, 1)) +
      (f (Multiplicative.ofAdd (1, 0)) + f (Multiplicative.ofAdd (1, 1))) := by
  rw [Fintype.sum_equiv Multiplicative.toAdd f (fun x => f (Multiplicative.ofAdd x))
    (fun _ => rfl), Fintype.sum_prod_type]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), Finset.sum_pair (by decide)]

/-- The matrix of the pairing of the coend of the toric code has trivial kernel when
`2 ≠ 0`. -/
theorem eq_zero_of_sum_mul_pairingScalar_toricCocycle [IsDomain k] (h2 : (2 : k) ≠ 0)
    (v : Multiplicative (ZMod 2 × ZMod 2) → k)
    (hv : ∀ h, ∑ g, v g * (pairingScalar (toricCocycle k) g h : k) = 0) : v = 0 := by
  have e : (1 : ZMod 2) + 1 = 0 := by decide
  have h00 := hv (Multiplicative.ofAdd (0, 0))
  have h01 := hv (Multiplicative.ofAdd (0, 1))
  have h10 := hv (Multiplicative.ofAdd (1, 0))
  have h11 := hv (Multiplicative.ofAdd (1, 1))
  simp only [sum_toric, pairingScalar_toricCocycle, toAdd_ofAdd, mul_zero, zero_mul, add_zero,
    mul_one, zero_add, e, zsign_zero, zsign_one, Units.val_one, Units.val_neg] at h00 h01 h10 h11
  have h4 : (4 : k) ≠ 0 := by
    have : (4 : k) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have k00 : v (Multiplicative.ofAdd (0, 0)) = 0 := by
    have : (4 : k) * v (Multiplicative.ofAdd (0, 0)) = 0 := by
      linear_combination h00 + h01 + h10 + h11
    exact (mul_eq_zero.1 this).resolve_left h4
  have k01 : v (Multiplicative.ofAdd (0, 1)) = 0 := by
    have : (4 : k) * v (Multiplicative.ofAdd (0, 1)) = 0 := by
      linear_combination h00 + h01 - h10 - h11
    exact (mul_eq_zero.1 this).resolve_left h4
  have k10 : v (Multiplicative.ofAdd (1, 0)) = 0 := by
    have : (4 : k) * v (Multiplicative.ofAdd (1, 0)) = 0 := by
      linear_combination h00 - h01 + h10 - h11
    exact (mul_eq_zero.1 this).resolve_left h4
  have k11 : v (Multiplicative.ofAdd (1, 1)) = 0 := by
    have : (4 : k) * v (Multiplicative.ofAdd (1, 1)) = 0 := by
      linear_combination h00 - h01 - h10 + h11
    exact (mul_eq_zero.1 this).resolve_left h4
  funext g
  have hall : ∀ x : ZMod 2 × ZMod 2, v (Multiplicative.ofAdd x) = 0 := by
    rintro ⟨a, b⟩
    revert a b
    exact (Fin.forall_fin_two (p := fun a : ZMod 2 =>
      ∀ b : ZMod 2, v (Multiplicative.ofAdd (a, b)) = 0)).2
      ⟨(Fin.forall_fin_two (p := fun b : ZMod 2 => v (Multiplicative.ofAdd (0, b)) = 0)).2
        ⟨k00, k01⟩,
      (Fin.forall_fin_two (p := fun b : ZMod 2 => v (Multiplicative.ofAdd (1, b)) = 0)).2
        ⟨k10, k11⟩⟩
  exact hall g.toAdd

end VecG

end TensorCat
