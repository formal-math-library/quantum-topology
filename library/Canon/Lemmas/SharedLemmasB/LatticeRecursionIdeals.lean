/-
The recurrence ideal and the recursion ideal of a function on the integers.
-/
import Canon.Lemmas.QHolonomic.RecurrenceGenerators
import Canon.Lemmas.QHolonomic.Relations
import Canon.QHolonomic.LatticeRecursionIdeal

/-!
# Recurrence ideals and recursion ideals of functions on the integers

The operators that kill a function on the integers form a left ideal of the quantum torus, the
recurrence ideal, and a left ideal of the `q`-Weyl algebra, the recursion ideal.  For `q = t ^ 2`
the `q`-Weyl algebra maps to the quantum torus, and every element of the quantum torus is the image
of an operator up to a monomial.  The recursion ideal is the preimage of the recurrence ideal, and
its image generates the recurrence ideal.

## Main results

* `SharedLemmasB.LatticeRecursionIdeals.mem_latticeRecursionIdeal_iff`
* `SharedLemmasB.LatticeRecursionIdeals.recurrenceIdeal_eq_span`
-/

open Multiplicative QHolonomic QHolonomic.QWeylAlgebra Skein Skein.QuantumTorus

noncomputable section

namespace SharedLemmasB.LatticeRecursionIdeals

variable {R : Type*} [CommRing R] (t : Rˣ)

/-- The map of the `q`-Weyl algebra in one variable to the quantum torus, for `q = t ^ 2`: it sends
`Q` to `M = e (0, 1)` and `E` to `L = e (1, 0)`. -/
def toTorus : QWeylAlgebra R ((t ^ 2 : Rˣ) : R) Unit →ₐ[R] QuantumTorus R t detForm :=
  lift (Sum.elim (fun _ => e t detForm (0, 1)) fun _ => e t detForm (1, 0))
    (lift_eq_of_rel _ _ (fun _ => by
      have h₁ : detForm (1, 0) (0, 1) = 1 := by simp [detForm]
      have h₂ : detForm (0, 1) (1, 0) = -1 := by simp [detForm]
      rw [e_mul_e, e_mul_e, smul_smul, h₁, h₂, ← Units.val_mul]
      congr 2
      group) (fun i j hij => absurd rfl hij) (fun _ _ => rfl) fun _ _ => rfl)

/-- The generator `Q` goes to `M`. -/
theorem toTorus_Q : toTorus t (Q _ ()) = e t detForm (0, 1) := lift_Q _ _ ()

/-- The generator `E` goes to `L`. -/
theorem toTorus_E : toTorus t (E _ ()) = e t detForm (1, 0) := lift_E _ _ ()

variable {t} {χ : Multiplicative ℤ →* Rˣ} (hχ : χ (ofAdd 1) = t ^ 2)

/-- The map is compatible with the actions on functions. -/
theorem torusAction_toTorus (P : QWeylAlgebra R ((t ^ 2 : Rˣ) : R) Unit) (f : ℤ → R) (n : ℤ) :
    torusAction t (toTorus t P) f n =
      latticeToEnd R (t ^ 2) χ hχ P (fun k : Unit → ℤ => f (k ())) fun _ => n := by
  induction P using QWeylAlgebra.induction generalizing f n with
  | h_alg r => simp [Algebra.algebraMap_eq_smul_one]
  | hQ i =>
    have h : χ (ofAdd n) = t ^ (2 * n) := by
      rw [zpow_mul, zpow_ofNat, ← hχ, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rw [toTorus_Q, torusAction_M, latticeToEnd, lift_Q, ← h]
    rfl
  | hE i =>
    rw [toTorus_E, torusAction_L, latticeToEnd, lift_E]
    exact congrArg f (by simp)
  | h_add x y hx hy => simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy]
  | h_mul x y hx hy =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hx]
    exact congrArg (fun g => latticeToEnd R (t ^ 2) χ hχ x g fun _ => n)
      (funext fun k => hy f (k ()))

/-- **The recursion ideal is the preimage of the recurrence ideal.** -/
theorem mem_latticeRecursionIdeal_iff {f : ℤ → R} {P : QWeylAlgebra R ((t ^ 2 : Rˣ) : R) Unit} :
    P ∈ latticeRecursionIdeal (t ^ 2) χ hχ (fun k : Unit → ℤ => f (k ())) ↔
      toTorus t P ∈ recurrenceIdeal t f := by
  refine ⟨fun h => funext fun n => ?_, fun h => funext fun k => ?_⟩
  · exact (torusAction_toTorus hχ P f n).trans (congrFun h _)
  · exact (torusAction_toTorus hχ P f (k ())).symm.trans (congrFun h _)

variable (t)

/-- The monomials without negative exponents are images of operators. -/
theorem exists_toTorus_eq_e (a b : ℕ) : ∃ P, toTorus t P = e t detForm ((a : ℤ), (b : ℤ)) := by
  have hpow (p : ℤ × ℤ) (hp : detForm p p = 0) (n : ℕ) :
      e t detForm p ^ n = e t detForm ((n : ℤ) • p) := by
    have h := congrArg Units.val (eUnit_zpow (R := R) (q := t) p hp n)
    rwa [zpow_natCast, Units.val_pow_eq_pow_val] at h
  refine ⟨((t ^ (-(a * b : ℤ)) : Rˣ) : R) • (E _ () ^ a * Q _ () ^ b), ?_⟩
  have h : -(a * b : ℤ) + detForm ((a : ℤ) • (1, 0)) ((b : ℤ) • (0, 1)) = 0 := by simp [detForm]
  rw [map_smul, map_mul, map_pow, map_pow, toTorus_E, toTorus_Q, hpow _ (by simp [detForm]),
    hpow _ (by simp [detForm]), e_mul_e, smul_smul, ← Units.val_mul, ← zpow_add, h, zpow_zero,
    Units.val_one, one_smul]
  simp

/-- Every element of the quantum torus is an operator of the `q`-Weyl algebra up to a monomial. -/
theorem exists_toTorus_eq (x : QuantumTorus R t detForm) :
    ∃ p P, toTorus t P = e t detForm p * x := by
  suffices h : ∃ N : ℕ, ∀ a b : ℕ, N ≤ a → N ≤ b →
      ∃ P, toTorus t P = e t detForm ((a : ℤ), (b : ℤ)) * x by
    obtain ⟨N, hN⟩ := h
    exact ⟨_, hN N N le_rfl le_rfl⟩
  have hx : x ∈ Submodule.span R (Set.range (e t detForm)) := by rw [span_e]; trivial
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0, fun a b _ _ => ⟨0, by simp⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hy
    refine ⟨max N N', fun a b ha hb => ?_⟩
    obtain ⟨P, hP⟩ := hN a b (le_of_max_le_left ha) (le_of_max_le_left hb)
    obtain ⟨P', hP'⟩ := hN' a b (le_of_max_le_right ha) (le_of_max_le_right hb)
    exact ⟨P + P', by rw [map_add, hP, hP', mul_add]⟩
  | smul r x _ hx =>
    obtain ⟨N, hN⟩ := hx
    refine ⟨N, fun a b ha hb => ?_⟩
    obtain ⟨P, hP⟩ := hN a b ha hb
    exact ⟨r • P, by rw [map_smul, hP, mul_smul_comm]⟩
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    refine ⟨max p.1.natAbs p.2.natAbs, fun a b ha hb => ?_⟩
    obtain ⟨P, hP⟩ := exists_toTorus_eq_e t (a + p.1).toNat (b + p.2).toNat
    refine ⟨((t ^ detForm ((a : ℤ), (b : ℤ)) p : Rˣ) : R) • P, ?_⟩
    rw [map_smul, hP, e_mul_e, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    rfl

variable {t}

/-- **The recursion ideal generates the recurrence ideal.** -/
theorem recurrenceIdeal_eq_span (f : ℤ → R) : recurrenceIdeal t f = Ideal.span
    (toTorus t '' latticeRecursionIdeal (t ^ 2) χ hχ fun k : Unit → ℤ => f (k ())) := by
  refine le_antisymm (fun x hx => ?_) (Ideal.span_le.2 ?_)
  · obtain ⟨p, P, hP⟩ := exists_toTorus_eq t x
    have h : x = ((eUnit t detForm p)⁻¹ : (QuantumTorus R t detForm)ˣ) * toTorus t P := by
      rw [hP, ← coe_eUnit, Units.inv_mul_cancel_left]
    rw [h]
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨P, ?_, rfl⟩)
    exact (mem_latticeRecursionIdeal_iff hχ).2 (hP ▸ Ideal.mul_mem_left _ _ hx)
  · rintro _ ⟨P, hP, rfl⟩
    exact (mem_latticeRecursionIdeal_iff hχ).1 hP

end SharedLemmasB.LatticeRecursionIdeals
