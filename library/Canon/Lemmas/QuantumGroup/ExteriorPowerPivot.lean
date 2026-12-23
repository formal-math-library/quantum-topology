/-
The element `K_{2ρ}` on the quantum exterior powers.
-/
import Canon.Lemmas.QuantumGroup.ExteriorPowerHom
import Canon.Lemmas.RootSystem.TypeAForm
import Canon.QuantumInvariant.WeightForm

/-!
# `K_{2ρ}` on the quantum exterior powers

* `QuantumGroup.exteriorPower.rep_K_single_apply`: `K_μ` scales `x_S` by `q` to the power
  `∑ i, μ i * ([i ∈ S] - [i + 1 ∈ S])`.
* `QuantumGroup.exteriorPower.rep_K_twoRho`: `K_{2ρ}` scales `x_S` by `pivotValue q k S`.
-/

namespace QuantumGroup.exteriorPower

open Finset

variable {K : Type} [Field K] {n : ℕ} (k : ℕ) (q : Kˣ)
  [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The value of `K_μ` on a basis vector. -/
theorem rep_K_single_apply (μ : Fin (n - 1) →₀ ℤ) (S : Subsets n k) :
    rep n k q hq.out (Uq.K K q (RootDatum.rootLattice (glCartan n)) μ) (Finsupp.single S 1) =
      Finsupp.single S ((q ^ μ.sum fun i m => m * torusExponent i S.1 : Kˣ) : K) := by
  induction μ using Finsupp.induction_linear generalizing S with
  | zero => simp [Uq.K_zero]
  | add x y hx hy =>
    rw [← Uq.K_mul_K, map_mul, Module.End.mul_apply, hy, ← Finsupp.smul_single_one,
      map_smul, hx, Finsupp.smul_single, smul_eq_mul, Finsupp.sum_add_index' (by simp)
      (fun _ _ _ => add_mul _ _ _), zpow_add, Units.val_mul, mul_comm]
  | single i m =>
    induction m using Int.induction_on generalizing S with
    | zero => simp [Uq.K_zero]
    | succ m hm =>
      rw [Finsupp.single_add, ← Uq.K_mul_K, map_mul, Module.End.mul_apply, rep_K_single,
        diagonal_single, one_mul, ← Finsupp.smul_single_one S, map_smul, hm, Finsupp.smul_single]
      rw [smul_eq_mul, ← Units.val_mul, ← zpow_add, ← Finsupp.single_add,
        Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _), add_mul,
        one_mul, add_comm]
    | pred m hm =>
      have h := hm S
      rw [show (-(m : ℤ)) = (-(m : ℤ) - 1) + 1 by ring, Finsupp.single_add, add_comm,
        ← Uq.K_mul_K, map_mul, Module.End.mul_apply, rep_K_single] at h
      apply_fun diagonal k q fun S => -torusExponent i S.1 at h
      rw [diagonal_single] at h
      have hd : ∀ v, diagonal k q (fun S => -torusExponent i S.1)
          (diagonal k q (fun S => torusExponent i S.1) v) = v := fun v => by
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add f g hf hg => simp only [map_add, hf, hg]
        | single T c =>
          rw [diagonal_single, diagonal_single, mul_assoc, ← Units.val_mul, ← zpow_add,
            add_neg_cancel, zpow_zero, Units.val_one, mul_one]
      rw [hd] at h
      rw [h, ← Finsupp.single_add, Finsupp.sum_single_index (zero_mul _),
        Finsupp.sum_single_index (zero_mul _), ← Units.val_mul, ← zpow_add]
      congr 4
      ring

/-- The exponent of `K_{2ρ}` on a wedge is that of the pivot. -/
theorem twoRho_sum_torusExponent (S : Finset (Fin n)) :
    ((glCartan n).twoRho.sum fun i m => m * torusExponent i S) = ExteriorWebs.pivotExp S := by
  induction S using Finset.induction_on with
  | empty => simp [torusExponent, ExteriorWebs.pivotExp]
  | insert a S ha ih =>
    have hd : Disjoint {a} S := disjoint_singleton_left.2 ha
    have he : ∀ i, torusExponent i (insert a S) = torusExponent i {a} + torusExponent i S :=
      fun i => by
        simp only [torusExponent, mem_insert, mem_singleton]
        split_ifs <;> simp_all
    rw [insert_eq, ExteriorWebs.pivotExp_union hd, ← ih]
    simp only [← insert_eq, he, mul_add]
    rw [Finsupp.sum_add, add_left_inj]
    match n, a with
    | m + 1, a =>
      have h1 : ExteriorWebs.pivotExp ({a} : Finset (Fin (m + 1))) = (m : ℤ) - 2 * a := by
        have e1 : ExteriorWebs.cross {a} ({a}ᶜ : Finset (Fin (m + 1))) = m - a := by
          rw [ExteriorWebs.cross, show ({p ∈ ({a} : Finset (Fin (m + 1))) ×ˢ {a}ᶜ | p.1 < p.2}
            : Finset _) = {a} ×ˢ Ioi a by ext ⟨x, y⟩; simp; grind]
          simp
        have e2 : ExteriorWebs.cross ({a}ᶜ : Finset (Fin (m + 1))) {a} = a := by
          rw [ExteriorWebs.cross, show ({p ∈ ({a}ᶜ : Finset (Fin (m + 1))) ×ˢ {a} | p.1 < p.2}
            : Finset _) = Iio a ×ˢ {a} by ext ⟨x, y⟩; simp; grind]
          simp
        rw [ExteriorWebs.pivotExp, e1, e2]
        have := a.isLt
        omega
      rw [h1, ← CartanDatum.form_twoRho_typeAWeight_single a, CartanDatum.form,
        Finsupp.sum_fintype _ _ (by simp)]
      refine sum_congr rfl fun i _ => ?_
      rw [CartanDatum.typeAWeight_apply]
      simp only [torusExponent, mem_singleton, lower, upper, Pi.single_apply, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ]
      simp [CartanDatum.typeA, CartanDatum.ofSymm, glCartan]

/-- `K_{2ρ}` scales `x_S` by the value of the pivot. -/
theorem rep_K_twoRho (S : Subsets n k) :
    rep n k q hq.out (Uq.K K q (RootDatum.rootLattice (glCartan n)) (glCartan n).twoRho)
        (Finsupp.single S 1) = Finsupp.single S (pivotValue q k S : K) := by
  rw [rep_K_single_apply, twoRho_sum_torusExponent, pivotValue_eq]

end QuantumGroup.exteriorPower
