import Canon.Other.Proofs.Category.TambaraYamagami.Category
import Canon.Other.Proofs.Lemmas.Category.FusionSymbols.Braiding
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Braidings of the Ising categories

Every Tambara–Yamagami category over `ℂ` of the group of order two is braided: for a square root
`j` of `-1` and a root `r` of `r ^ 2 = (1 + j) τ` the scalars `-1` on `ψ ⊗ ψ`, `-j` on `ψ ⊗ σ` and
`σ ⊗ ψ`, and `r⁻¹`, `r ^ 3` on the two summands of `σ ⊗ σ` solve both hexagons.
-/

open CategoryTheory MonoidalCategory

namespace Canon.Test.Ising

variable (D : TambaraYamagamiDatum ℂ (Multiplicative (ZMod 2)))

/-- The generator of the group of order two. -/
abbrev psi : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd 1

theorem eq_one_or_psi (a : Multiplicative (ZMod 2)) : a = 1 ∨ a = psi := by
  revert a
  decide

theorem psi_ne_one : (psi : Multiplicative (ZMod 2)) ≠ 1 := by decide

theorem psi_mul_psi : (psi : Multiplicative (ZMod 2)) * psi = 1 := by decide

theorem univ_two : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, psi} := by decide

theorem sum_two (f : Multiplicative (ZMod 2) → ℂ) : ∑ a, f a = f 1 + f psi := by
  rw [univ_two, Finset.sum_pair psi_ne_one.symm]

theorem chi_psi : (D.chi psi psi : ℂ) = -1 := by
  have h2 : (D.chi psi psi : ℂ) * (D.chi psi psi : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, psi_mul_psi, map_one, Units.val_one]
  refine (mul_self_eq_one_iff.1 h2).resolve_left fun h1 => psi_ne_one (D.chi_nondegenerate ?_)
  refine MonoidHom.ext fun b => Units.ext ?_
  rcases eq_one_or_psi b with rfl | rfl <;> simp [h1]

theorem tau_mul_tau : D.tau * D.tau = 1 / 2 := by
  have h := D.tau_sq
  rw [Fintype.card_multiplicative, ZMod.card] at h
  push_cast at h
  linear_combination h / 2

/-- The braiding scalars of `j` and `r`. -/
noncomputable def braidingScalar (j r : ℂˣ) : Option (Multiplicative (ZMod 2)) →
    Option (Multiplicative (ZMod 2)) → Option (Multiplicative (ZMod 2)) → ℂˣ
  | some a, some b, _ => D.chi a b
  | some a, none, _ => if a = 1 then 1 else -j
  | none, some a, _ => if a = 1 then 1 else -j
  | none, none, some c => if c = 1 then r⁻¹ else r ^ 3
  | none, none, none => 1

theorem hexagon {j r : ℂˣ} (hj : (j : ℂ) ^ 2 = -1) (hr : (r : ℂ) ^ 2 = (1 + j) * D.tau) :
    D.fusionSymbols.Hexagon (braidingScalar D j r) := by
  intro x y z w p q' hp hw hq hw'
  have hτ := tau_mul_tau D
  have hinv : ((r : ℂ))⁻¹ = r * (1 - j) * D.tau := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination ((1 - (j : ℂ)) * D.tau) * hr - D.tau * D.tau * hj + 2 * hτ
  have h3 : (r : ℂ) ^ 3 = r * (1 + j) * D.tau := by rw [pow_succ, hr]; ring
  rcases x with _ | x <;> rcases y with _ | y <;> rcases z with _ | z <;>
    rcases w with _ | w <;> rcases p with _ | p <;> rcases q' with _ | q' <;>
    (try simp [TambaraYamagamiDatum.fusionSymbols, TambaraYamagamiDatum.fusion] at hp hw hq hw') <;>
    (try rcases eq_one_or_psi x with rfl | rfl) <;> (try rcases eq_one_or_psi y with rfl | rfl) <;>
    (try rcases eq_one_or_psi z with rfl | rfl) <;> (try rcases eq_one_or_psi w with rfl | rfl) <;>
    (try rcases eq_one_or_psi p with rfl | rfl) <;>
    (try rcases eq_one_or_psi q' with rfl | rfl) <;>
    (try simp [psi_ne_one.symm, psi_mul_psi] at hp hw hq hw') <;>
    simp [TambaraYamagamiDatum.fusionSymbols, TambaraYamagamiDatum.fusion,
      TambaraYamagamiDatum.symbols, braidingScalar, sum_two, chi_psi, psi_ne_one.symm,
      psi_mul_psi, hinv, h3] <;>
    first
      | ring1
      | linear_combination hj
      | linear_combination -hj
      | grind

theorem exists_root : ∃ r : ℂˣ, (r : ℂ) ^ 2 = (1 + Complex.I) * D.tau := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((1 + Complex.I) * D.tau) two_pos
  refine ⟨Units.mk0 r fun h0 => ?_, hr⟩
  rw [h0] at hr
  simp [Complex.ext_iff, D.tau_ne_zero] at hr

theorem braidingScalar_inv (j r : ℂˣ) (hj : (j : ℂ) ^ 2 = -1) :
    (fun x y z => (braidingScalar D j r y x z)⁻¹) = braidingScalar D (-j) r⁻¹ := by
  have hj' : j⁻¹ = -j := inv_eq_of_mul_eq_one_right (Units.ext (by
    rw [Units.val_mul, Units.val_neg, Units.val_one]; linear_combination -hj))
  funext x y z
  rcases x with _ | a <;> rcases y with _ | b <;> rcases z with _ | c <;>
    simp [braidingScalar, apply_ite Inv.inv, hj']
  all_goals
    rcases eq_one_or_psi a with rfl | rfl <;> rcases eq_one_or_psi b with rfl | rfl <;>
      simp [Units.ext_iff, chi_psi]

theorem inv_root {j r : ℂˣ} (hj : (j : ℂ) ^ 2 = -1) (hr : (r : ℂ) ^ 2 = (1 + j) * D.tau) :
    ((r⁻¹ : ℂˣ) : ℂ) ^ 2 = (1 + (-j : ℂˣ)) * D.tau := by
  rw [Units.val_inv_eq_inv_val, Units.val_neg, inv_pow, hr]
  refine inv_eq_of_mul_eq_one_right ?_
  linear_combination (1 - (j : ℂ) ^ 2) * tau_mul_tau D - hj / 2

/-- A braiding on an Ising category. -/
@[instance_reducible]
noncomputable def braidedCategory : BraidedCategory (TambaraYamagami D) :=
  have hj : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ^ 2 = -1 := Complex.I_sq
  FusionSymbols.braidedCategory (S := D.fusionSymbols)
    (fun x y => by
      rcases x with _ | a <;> rcases y with _ | b <;>
        simp [TambaraYamagamiDatum.fusionSymbols, TambaraYamagamiDatum.fusion, mul_comm])
    (braidingScalar D (Units.mk0 Complex.I Complex.I_ne_zero) (exists_root D).choose)
    (hexagon D hj (exists_root D).choose_spec)
    (by
      rw [braidingScalar_inv D _ _ hj]
      exact hexagon D (by simp) (inv_root D hj (exists_root D).choose_spec))

end Canon.Test.Ising
