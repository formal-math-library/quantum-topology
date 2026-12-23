import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Comultiplication
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.PBWSimple
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Parameter
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.PBW

/-!
# The elements `K γ` of `U_ℏ`

The elements `K γ = exp (ℏ H_γ / 2)` of the root lattice multiply by adding the `γ`, and moving
`K γ` past a generator gives a power of `v = exp (ℏ / 2)`, at the symmetrisers the exponent being
the invariant form.

## Main statements

* `Canon.FormalQuantumGroup.K_mul_K`, `K_single_one`, `K_pow`.
* `Canon.FormalQuantumGroup.K_mul_E`, `K_mul_F`: conjugation of the generators.
-/

open PowerSeries
open Finsupp (single)

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

/-- Series whose coefficients have the same classes have the same class. -/
theorem mk_congr_coeff {x y : PowerSeries (Free I k)}
    (h : ∀ N, mk a d (PowerSeries.C (coeff N x)) = mk a d (PowerSeries.C (coeff N y))) :
    mk a d x = mk a d y := by
  refine mk_eq_mk_iff.2 (HAdic.mem_closedSpan_of_coeff fun N => ?_)
  rw [map_sub, map_sub]
  exact mk_eq_mk_iff.1 (h N)

/-- The class of a constant series, as an algebra map. -/
def constClass (a : I → I → ℤ) (d : I → kˣ) : Free I k →ₐ[k] FormalQuantumGroup a d :=
  (mk a d).comp (constSeries k (Free I k))

/-- Series have the same class when their images coefficient by coefficient agree. -/
theorem mk_congr {x y : PowerSeries (Free I k)}
    (h : mapAlgHom (constClass a d) x = mapAlgHom (constClass a d) y) : mk a d x = mk a d y :=
  mk_congr_coeff fun N => by
    have e := congrArg (coeff N) h
    simpa [mapAlgHom_apply, constClass, constSeries] using e

variable [Fintype I]

/-- The exponent `∑ γ_i (d_i / 2) H_i` of `K γ`. -/
def cartanSymbol (d : I → kˣ) (γ : I →₀ ℤ) : Free I k :=
  ∑ i, ((γ i : k) * half d i) • freeH i

/-- `K γ` is the exponential of its exponent. -/
theorem K_eq_mk (γ : I →₀ ℤ) : K a d γ = mk a d (expSeries (k := k) (cartanSymbol d γ)) := by
  simp [K, cartanSymbol, eq_intCast]

/-- `K α_i` is the series `K_i`. -/
theorem K_single_one [DecidableEq I] (i : I) :
    K a d (single i (1 : ℤ)) = mk a d (kSeries d i (freeH i)) := by
  rw [K_eq_mk, cartanSymbol, kSeries, Finset.sum_eq_single i] <;>
    simp +contextual [eq_comm]

/-- `K (-α_i)` is the series `(K_i)⁻¹`. -/
theorem K_single_neg_one [DecidableEq I] (i : I) :
    K a d (single i (-1 : ℤ)) = mk a d (kSeries d i (-freeH i)) := by
  rw [K_eq_mk, cartanSymbol, kSeries, Finset.sum_eq_single i] <;>
    simp +contextual [eq_comm]

omit [Fintype I] in
/-- The classes of the `H i` commute. -/
theorem commute_constClass_H (i j : I) :
    Commute (constClass a d (freeH i)) (constClass a d (freeH j)) := by
  have : mk a d (PowerSeries.C (freeH i * freeH j - freeH j * freeH i)) = mk a d 0 :=
    mk_eq_mk_iff.2 (by rw [sub_zero]; exact HAdic.subset_closedSpan _ (Rel.H_H i j))
  simpa [Commute, SemiconjBy, constClass, constSeries, sub_eq_zero] using this

/-- The `K γ` multiply by adding the `γ`. -/
theorem K_mul_K (γ δ : I →₀ ℤ) : K a d γ * K a d δ = K a d (γ + δ) := by
  rw [K_eq_mk, K_eq_mk, K_eq_mk, ← map_mul]
  refine mk_congr ?_
  have hc : Commute (constClass a d (cartanSymbol d γ)) (constClass a d (cartanSymbol d δ)) := by
    simp only [cartanSymbol, map_sum, map_smul]
    exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
      ((commute_constClass_H i j).smul_left _).smul_right _
  rw [map_mul, mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply,
    ← expSeries_add_of_commute hc, ← map_add]
  congr 2
  simp [cartanSymbol, ← Finset.sum_add_distrib, add_mul, add_smul]

/-- The powers of `K γ`. -/
theorem K_pow [DecidableEq I] (γ : I →₀ ℤ) (n : ℕ) : K a d γ ^ n = K a d ((n : ℤ) • γ) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_smul, K_zero_eq_one]
  | succ n ih => rw [pow_succ, ih, K_mul_K, Nat.cast_succ, add_smul, one_smul]

variable {D : CartanDatum I} {e : I → ℤ}

omit [Fintype I] in
/-- The relation `[H i, E j] = a_ij E j` for the classes of constants. -/
theorem constClass_H_mul_E (i j : I) :
    constClass a d (freeH i) * constClass a d (freeE j) =
      constClass a d (freeE j) * constClass a d (freeH i) +
        (a i j : k) • constClass a d (freeE j) := by
  have h : constClass a d (freeH i * freeE j - freeE j * freeH i - (a i j : k) • freeE j) = 0 :=
    (mk_eq_mk_iff.2 (by rw [sub_zero]; exact HAdic.subset_closedSpan _ (Rel.H_E i j))).trans
      (map_zero _)
  rw [map_sub, map_sub, map_mul, map_mul, map_smul, sub_eq_zero, sub_eq_iff_eq_add] at h
  rw [h, add_comm]

omit [Fintype I] in
/-- The relation `[H i, F j] = -a_ij F j` for the classes of constants. -/
theorem constClass_H_mul_F (i j : I) :
    constClass a d (freeH i) * constClass a d (freeF j) =
      constClass a d (freeF j) * constClass a d (freeH i) +
        (-a i j : k) • constClass a d (freeF j) := by
  have h : constClass a d (freeH i * freeF j - freeF j * freeH i + (a i j : k) • freeF j) = 0 :=
    (mk_eq_mk_iff.2 (by rw [sub_zero]; exact HAdic.subset_closedSpan _ (Rel.H_F i j))).trans
      (map_zero _)
  rw [map_add, map_sub, map_mul, map_mul, map_smul] at h
  rw [neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq, ← sub_eq_zero, ← h]
  abel

/-- An exponential of Cartan elements moved past a constant of weight `e`. -/
theorem K_mul_of_weight {x : Free I k} (γ : I →₀ ℤ)
    (h : ∀ i, constClass a d (freeH i) * constClass a d x =
      constClass a d x * constClass a d (freeH i) + (e i : k) • constClass a d x) :
    K a d γ * mk a d (PowerSeries.C x) =
      ((QuantumGroup.formalExp (∑ i, (γ i : k) * half d i * (e i : k)) : (PowerSeries k)ˣ) :
          PowerSeries k) • (mk a d (PowerSeries.C x) * K a d γ) := by
  have hc : constClass a d (cartanSymbol d γ) * constClass a d x =
      constClass a d x * constClass a d (cartanSymbol d γ) +
        (∑ i, (γ i : k) * half d i * (e i : k)) • constClass a d x := by
    simp only [cartanSymbol, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, Finset.sum_smul,
      smul_mul_assoc, mul_smul_comm, h, smul_add, smul_smul, Finset.sum_add_distrib]
  rw [K_eq_mk, Algebra.smul_def, show algebraMap (PowerSeries k) (FormalQuantumGroup a d) _ =
      mk a d (scalarSeries _) from rfl, ← map_mul, ← map_mul, ← map_mul]
  refine mk_congr ?_
  have hC : mapAlgHom (constClass a d) (PowerSeries.C x) = PowerSeries.C (constClass a d x) := by
    simp [mapAlgHom_apply]
  rw [map_mul, map_mul, map_mul, mapAlgHom_scalarSeries, mapAlgHom_expSeries_apply, hC]
  exact expSeries_mul_C hc

omit [Algebra ℚ k] in
/-- The invariant form on `γ` and a simple root, summed over the coordinates of `γ`. -/
theorem form_single_eq_sum [DecidableEq I] (D : CartanDatum I) (γ : I →₀ ℤ) (j : I) :
    D.form γ (single j 1) = ∑ i, γ i * ((D.d i : ℤ) * D.a i j) := by
  conv_lhs => rw [← Finsupp.univ_sum_single γ]
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [CartanDatum.form_single, CartanDatum.dot, one_mul]

/-- At the symmetrisers `K γ E_j = v ^ (γ, α_j) E_j K γ`. -/
theorem K_mul_E [DecidableEq I] {d : I → kˣ} (hd : ∀ i, (d i : k) = D.d i) (γ : I →₀ ℤ) (j : I) :
    K D.a d γ * E D.a d j =
      ((QuantumGroup.formalExp (algebraMap ℚ k (1 / 2)) ^ D.form γ (single j 1) :
          (PowerSeries k)ˣ) : PowerSeries k) • (E D.a d j * K D.a d γ) := by
  rw [E, K_mul_of_weight γ fun i => constClass_H_mul_E i j,
    ← QuantumGroup.formalExp_intCast_mul, form_single_eq_sum, Int.cast_sum, Finset.sum_mul]
  congr 4
  refine funext fun i => ?_
  rw [half, hd]
  push_cast
  ring

/-- At the symmetrisers `K γ F_j = v ^ (-(γ, α_j)) F_j K γ`. -/
theorem K_mul_F [DecidableEq I] {d : I → kˣ} (hd : ∀ i, (d i : k) = D.d i) (γ : I →₀ ℤ) (j : I) :
    K D.a d γ * F D.a d j =
      ((QuantumGroup.formalExp (algebraMap ℚ k (1 / 2)) ^ (-D.form γ (single j 1)) :
          (PowerSeries k)ˣ) : PowerSeries k) • (F D.a d j * K D.a d γ) := by
  rw [F, K_mul_of_weight (e := fun i => -D.a i j) γ fun i => by
      rw [Int.cast_neg]; exact constClass_H_mul_F i j,
    ← QuantumGroup.formalExp_intCast_mul, form_single_eq_sum, ← Finset.sum_neg_distrib,
    Int.cast_sum, Finset.sum_mul]
  congr 4
  refine funext fun i => ?_
  rw [half, hd]
  push_cast
  ring

end Canon.FormalQuantumGroup

end
