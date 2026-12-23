/-
The relations of the elements `F_i - c_i E_i K_i⁻¹` of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.SerreTwo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The generators of a split quantum symmetric pair

The elements `B_i = F_i - c_i E_i K_i⁻¹` of a quantum group generate the coideal subalgebra of the
Chevalley involution. For `a_ij = -1` they satisfy the quantum Serre relation up to a term in `B_j`.

## Main results

* `Published3.splitPair_serre`: the relation.
-/

noncomputable section

namespace Published3

open QuantumGroup

section Algebra

variable {k B : Type*} [Field k] [Ring B] [Algebra k B] {q p κ : k} {f₁ g₁ g₂ h : B}

/-- The part of the relation that is linear in `g₁`, for an element `u` that `g₁` passes. -/
theorem splitPair_linear {u : B} (hq : q * p = 1) (hκ : κ * (1 - p ^ 2) = q)
    (r : g₁ * f₁ = q ^ 2 • (f₁ * g₁) + κ • (1 - h)) (hu : g₁ * u = p • (u * g₁))
    (hh : h * u = p ^ 2 • (u * h)) :
    f₁ * g₁ * u + g₁ * f₁ * u - (q + p) • (f₁ * u * g₁ + g₁ * u * f₁) +
      (u * f₁ * g₁ + u * g₁ * f₁) = q • u := by
  have e1 : f₁ * g₁ * u = p • (f₁ * u * g₁) := by
    rw [mul_assoc, hu, mul_smul_comm, mul_assoc]
  have e2 : g₁ * f₁ * u = q • (f₁ * u * g₁) + κ • u - (κ * p ^ 2) • (u * h) := by
    rw [r, add_mul, smul_mul_assoc, e1, smul_mul_assoc, sub_mul, one_mul, hh]
    linear_combination (norm := module) (q * hq) • (f₁ * u * g₁)
  have e3 : g₁ * u * f₁ = q • (u * f₁ * g₁) + (p * κ) • u - (p * κ) • (u * h) := by
    rw [hu, smul_mul_assoc, mul_assoc, r, mul_add, mul_smul_comm, mul_smul_comm, mul_sub, mul_one,
      ← mul_assoc]
    linear_combination (norm := module) (q * hq) • (u * f₁ * g₁)
  have e4 : u * g₁ * f₁ = q ^ 2 • (u * f₁ * g₁) + κ • u - κ • (u * h) := by
    rw [mul_assoc, r, mul_add, mul_smul_comm, mul_smul_comm, mul_sub, mul_one, ← mul_assoc]
    module
  rw [smul_add, e1, e2, e3, e4]
  linear_combination (norm := module) hκ • u + (κ * hq) • (u * h - u) - hq • (u * f₁ * g₁)

/-- The part of the relation that is linear in `g₁`, for an element `v` that passes `f₁`. -/
theorem splitPair_linear' {v : B} (hq : q * p = 1) (hκ : κ * (1 - p ^ 2) = q)
    (r : g₁ * f₁ = q ^ 2 • (f₁ * g₁) + κ • (1 - h)) (hv : v * f₁ = p • (f₁ * v))
    (hh : v * h = p ^ 2 • (h * v)) :
    f₁ * g₁ * v + g₁ * f₁ * v - (q + p) • (f₁ * v * g₁ + g₁ * v * f₁) +
      (v * f₁ * g₁ + v * g₁ * f₁) = q • v := by
  have e1 : g₁ * f₁ * v = q ^ 2 • (f₁ * g₁ * v) + κ • v - κ • (h * v) := by
    rw [r, add_mul, smul_mul_assoc, smul_mul_assoc, sub_mul, one_mul]
    module
  have e2 : g₁ * v * f₁ = q • (f₁ * g₁ * v) + (p * κ) • v - (p * κ) • (h * v) := by
    rw [mul_assoc, hv, mul_smul_comm, ← mul_assoc, e1]
    linear_combination (norm := module) (q * hq) • (f₁ * g₁ * v)
  have e3 : v * f₁ * g₁ = p • (f₁ * v * g₁) := by
    rw [hv, smul_mul_assoc]
  have e4 : v * g₁ * f₁ = q • (f₁ * v * g₁) + κ • v - (κ * p ^ 2) • (h * v) := by
    rw [mul_assoc, r, mul_add, mul_smul_comm, mul_smul_comm, mul_sub, mul_one, ← mul_assoc, e3, hh]
    linear_combination (norm := module) (q * hq) • (f₁ * v * g₁)
  rw [smul_add, e1, e2, e3, e4]
  linear_combination (norm := module) hκ • v + (κ * hq) • (h * v - v) - hq • (f₁ * g₁ * v)

/-- The relation of `f₁ - c g₁` and `f₂ - d g₂`, from the relations of the four elements. -/
theorem splitPair_relation {f₂ : B} (c d : k) (hq : q * p = 1) (hκ : κ * (1 - p ^ 2) = q)
    (h₁₁ : g₁ * f₁ = q ^ 2 • (f₁ * g₁) + κ • (1 - h)) (h₁₂ : g₁ * f₂ = p • (f₂ * g₁))
    (h₂₁ : g₂ * f₁ = p • (f₁ * g₂)) (hf : h * f₂ = p ^ 2 • (f₂ * h))
    (hg : g₂ * h = p ^ 2 • (h * g₂))
    (sf : f₁ ^ 2 * f₂ - (q + p) • (f₁ * f₂ * f₁) + f₂ * f₁ ^ 2 = 0)
    (sg : g₁ ^ 2 * g₂ - (q + p) • (g₁ * g₂ * g₁) + g₂ * g₁ ^ 2 = 0) :
    (f₁ - c • g₁) ^ 2 * (f₂ - d • g₂) -
        (q + p) • ((f₁ - c • g₁) * (f₂ - d • g₂) * (f₁ - c • g₁)) +
      (f₂ - d • g₂) * (f₁ - c • g₁) ^ 2 = -(q * c) • (f₂ - d • g₂) := by
  have t1 := splitPair_linear hq hκ h₁₁ h₁₂ hf
  have t2 := splitPair_linear' hq hκ h₁₁ h₂₁ hg
  have t3 : g₁ * g₁ * f₂ - (q + p) • (g₁ * f₂ * g₁) + f₂ * g₁ * g₁ = 0 := by
    rw [mul_assoc, h₁₂, mul_smul_comm, ← mul_assoc, h₁₂, smul_mul_assoc]
    linear_combination (norm := module) -hq • (f₂ * g₁ * g₁)
  have t4 : f₁ * f₁ * g₂ - (q + p) • (f₁ * g₂ * f₁) + g₂ * f₁ * f₁ = 0 := by
    rw [mul_assoc f₁ g₂, h₂₁, mul_smul_comm, smul_mul_assoc, mul_assoc f₁ g₂, h₂₁, mul_smul_comm,
      ← mul_assoc]
    linear_combination (norm := module) -hq • (f₁ * f₁ * g₂)
  simp only [pow_two, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc] at sf sg ⊢
  linear_combination (norm := module) sf - c • t1 + (c * d) • t2 + c ^ 2 • t3 - d • t4 -
    (c ^ 2 * d) • sg

/-- The quantum Serre relation passes from `e₁`, `e₂` to `e₁ t₁`, `e₂ t₂`, for `t₁`, `t₂` that
commute with each other and commute with `e₁`, `e₂` up to powers of `q`. -/
theorem splitPair_twist {e₁ e₂ t₁ t₂ : B} (ht : t₂ * t₁ = t₁ * t₂)
    (h₁₁ : t₁ * e₁ = p ^ 2 • (e₁ * t₁)) (h₁₂ : t₁ * e₂ = q • (e₂ * t₁))
    (h₂₁ : t₂ * e₁ = q • (e₁ * t₂))
    (se : e₁ ^ 2 * e₂ - (q + p) • (e₁ * e₂ * e₁) + e₂ * e₁ ^ 2 = 0) :
    (e₁ * t₁) ^ 2 * (e₂ * t₂) - (q + p) • (e₁ * t₁ * (e₂ * t₂) * (e₁ * t₁)) +
      e₂ * t₂ * (e₁ * t₁) ^ 2 = 0 := by
  have k₁₁ : ∀ x, t₁ * (e₁ * x) = p ^ 2 • (e₁ * (t₁ * x)) := fun x => by
    rw [← mul_assoc, h₁₁, smul_mul_assoc, mul_assoc]
  have k₁₂ : ∀ x, t₁ * (e₂ * x) = q • (e₂ * (t₁ * x)) := fun x => by
    rw [← mul_assoc, h₁₂, smul_mul_assoc, mul_assoc]
  have k₂₁ : ∀ x, t₂ * (e₁ * x) = q • (e₁ * (t₂ * x)) := fun x => by
    rw [← mul_assoc, h₂₁, smul_mul_assoc, mul_assoc]
  have kt : ∀ x, t₂ * (t₁ * x) = t₁ * (t₂ * x) := fun x => by
    rw [← mul_assoc, ht, mul_assoc]
  have h := congrArg (· * (t₁ * (t₁ * t₂))) se
  simp only [pow_two, add_mul, sub_mul, smul_mul_assoc, mul_assoc, zero_mul] at h
  simp only [pow_two, mul_assoc, k₁₁, k₁₂, k₂₁, kt, ht, mul_smul_comm, smul_mul_assoc, smul_smul]
  linear_combination (norm := module) (p ^ 2 * q ^ 2) • h

end Algebra

section Uq

variable (k : Type*) [Field k] (q : kˣ) {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  (R : LatticeDatum C Λ)

/-- **The relation of a split quantum symmetric pair** for `a_ij = -1`. -/
theorem splitPair_serre {i j : I} (ha : C.cartan i j = -1)
    (hq : ((q ^ C.d i : kˣ) : k) ^ 2 ≠ 1) (c : I → k) :
    (Uq.F k q R i - c i • (Uq.E k q R i * Uq.K k q R (-R.root i))) ^ 2 *
          (Uq.F k q R j - c j • (Uq.E k q R j * Uq.K k q R (-R.root j))) -
        (((q ^ C.d i : kˣ) : k) + (((q ^ C.d i)⁻¹ : kˣ) : k)) •
          ((Uq.F k q R i - c i • (Uq.E k q R i * Uq.K k q R (-R.root i))) *
            (Uq.F k q R j - c j • (Uq.E k q R j * Uq.K k q R (-R.root j))) *
            (Uq.F k q R i - c i • (Uq.E k q R i * Uq.K k q R (-R.root i)))) +
      (Uq.F k q R j - c j • (Uq.E k q R j * Uq.K k q R (-R.root j))) *
        (Uq.F k q R i - c i • (Uq.E k q R i * Uq.K k q R (-R.root i))) ^ 2 =
      -(((q ^ C.d i : kˣ) : k) * c i) •
        (Uq.F k q R j - c j • (Uq.E k q R j * Uq.K k q R (-R.root j))) := by
  have hij : i ≠ j := by
    rintro rfl
    rw [C.cartan_diag] at ha
    norm_num at ha
  set Q : k := ((q ^ C.d i : kˣ) : k) with hQ
  set P : k := (((q ^ C.d i)⁻¹ : kˣ) : k) with hP
  have hQP : Q * P = 1 := Units.mul_inv _
  have hne : Q - P ≠ 0 := fun h => hq <| by
    linear_combination Q * h + hQP
  have hsym := C.symm i j
  have hexp : C.serreExp i j = 2 := by simp [CartanDatum.serreExp, ha]
  have sF := Uq.qSerre_F (k := k) (q := q) (R := R) hij
  have sE := Uq.qSerre_E (k := k) (q := q) (R := R) hij
  rw [hexp, qSerre_exp_two] at sF sE
  have pii : R.pairing i (-R.root i) = -(2 * C.d i : ℕ) := by
    rw [map_neg, R.pairing_root, C.cartan_diag]; push_cast; ring
  have pij : R.pairing j (-R.root i) = (C.d i : ℕ) := by
    rw [map_neg, R.pairing_root, ha]; ring
  have pji : R.pairing i (-R.root j) = (C.d i : ℕ) := by
    rw [map_neg, R.pairing_root, ← hsym, ha]; ring
  have eii := Uq.K_mul_E (k := k) (q := q) (R := R) (-R.root i) i
  have fii := Uq.K_mul_F (k := k) (q := q) (R := R) (-R.root i) i
  have eij := Uq.K_mul_E (k := k) (q := q) (R := R) (-R.root i) j
  have fij := Uq.K_mul_F (k := k) (q := q) (R := R) (-R.root i) j
  have eji := Uq.K_mul_E (k := k) (q := q) (R := R) (-R.root j) i
  have fji := Uq.K_mul_F (k := k) (q := q) (R := R) (-R.root j) i
  rw [pii] at eii fii
  rw [pij] at eij fij
  rw [pji] at eji fji
  have c1 : ((q ^ (-(2 * C.d i : ℕ) : ℤ) : kˣ) : k) = P ^ 2 := by
    rw [hP, ← Units.val_pow_eq_pow_val, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm]
  have c2 : ((q ^ (-(-(2 * C.d i : ℕ) : ℤ)) : kˣ) : k) = Q ^ 2 := by
    rw [hQ, ← Units.val_pow_eq_pow_val, neg_neg, zpow_natCast, ← pow_mul, mul_comm]
  have c3 : ((q ^ ((C.d i : ℕ) : ℤ) : kˣ) : k) = Q := by rw [hQ, zpow_natCast]
  have c4 : ((q ^ (-((C.d i : ℕ) : ℤ)) : kˣ) : k) = P := by rw [hP, zpow_neg, zpow_natCast]
  rw [c1] at eii
  rw [c2] at fii
  rw [c3] at eij eji
  rw [c4] at fij fji
  have hKK : Uq.K k q R (R.root i) * Uq.K k q R (-R.root i) = 1 := Uq.K_mul_K_neg _
  have hc := Uq.E_mul_F_sub (k := k) (q := q) (R := R) i
  refine splitPair_relation (κ := Q ^ 2 * (Q - P)⁻¹) (h := Uq.K k q R (-R.root i) *
    Uq.K k q R (-R.root i)) (c i) (c j) hQP ?_ ?_ ?_ ?_ ?_ ?_ sF
    (splitPair_twist (Uq.K_comm _ _) eii eij eji sE)
  · field_simp
    linear_combination -(Q * P) * hQP
  · have h1 : Uq.E k q R i * Uq.F k q R i = Uq.F k q R i * Uq.E k q R i +
        (Q - P)⁻¹ • (Uq.K k q R (R.root i) - Uq.K k q R (-R.root i)) := by
      rw [← hc]; abel
    rw [mul_assoc, fii, mul_smul_comm, ← mul_assoc, h1, add_mul, smul_mul_assoc, sub_mul, hKK,
      mul_assoc, smul_add, smul_smul]
  · rw [mul_assoc, fij, mul_smul_comm, ← mul_assoc, Uq.E_mul_F_comm hij, mul_assoc]
  · rw [mul_assoc, fji, mul_smul_comm, ← mul_assoc, Uq.E_mul_F_comm hij.symm, mul_assoc]
  · rw [mul_assoc, fij, mul_smul_comm, ← mul_assoc, fij, smul_mul_assoc, smul_smul, mul_assoc, sq]
  · have h1 : Uq.K k q R (-R.root i) * Uq.K k q R (-R.root i) *
        (Uq.E k q R j * Uq.K k q R (-R.root j)) = Q ^ 2 • (Uq.E k q R j * Uq.K k q R (-R.root j) *
          (Uq.K k q R (-R.root i) * Uq.K k q R (-R.root i))) := by
      rw [← mul_assoc, mul_assoc _ _ (Uq.E k q R j), eij, mul_smul_comm, ← mul_assoc, eij,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_smul, ← sq]
      simp only [mul_assoc, Uq.K_mul_K, add_comm, add_left_comm]
    rw [h1, smul_smul, ← mul_pow, mul_comm P, hQP, one_pow, one_smul]

end Uq

end Published3
