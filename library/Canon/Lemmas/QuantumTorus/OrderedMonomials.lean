import Canon.Lemmas.QuantumTorus.FractionField
import Canon.Lemmas.Skein.QuantumTorus

/-!
# Ordered Laurent monomials in the skew field of fractions of a quantum torus

In the skew field of fractions of a quantum torus, an ordered product of integer powers of
generators is a unit multiple of a single generator. For the quantum torus of the lattice
`κ → ℤ` this makes the ordered Laurent monomials in the generators of the coordinate vectors
linearly independent: the generators satisfy no relations beyond the commutation relations.

## Main results

* `Skein.QuantumTorus.FractionField.toFractionField_e_zpow`: powers of a generator.
* `Skein.QuantumTorus.FractionField.exists_prod_zpow_eq_smul`: an ordered product of powers of
  generators is a unit multiple of a generator.
* `Skein.QuantumTorus.FractionField.linearIndependent_prod_zpow`: the ordered Laurent monomials
  in the generators of the coordinate vectors of `κ → ℤ` are linearly independent.
-/

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ]
  [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}

namespace FractionField

/-- For `a` with `ω a a = 0`, the powers of the generator `e a` in the skew field of fractions
are the generators `e (n • a)`. -/
theorem toFractionField_e_zpow (a : Λ) (h : ω a a = 0) (n : ℤ) :
    toFractionField q ω (e q ω a) ^ n = toFractionField q ω (e q ω (n • a)) := by
  have h1 : ∀ b : Λ, toFractionField q ω (e q ω b) =
      ((Units.map (toFractionField q ω : QuantumTorus R q ω →* FractionField R q ω)
        (eUnit q ω b) : (FractionField R q ω)ˣ) : FractionField R q ω) := fun b => rfl
  rw [h1, h1, ← Units.val_zpow_eq_zpow_val, ← map_zpow, eUnit_zpow a h]

/-- An ordered product of powers of generators of the skew field of fractions of a quantum torus
is a unit multiple of one generator. -/
theorem exists_prod_zpow_eq_smul {κ : Type*} (v : κ → Λ) (hv : ∀ i, ω (v i) (v i) = 0)
    (l : List κ) (a : κ → ℤ) :
    ∃ c : Rˣ, (l.map fun i => toFractionField q ω (e q ω (v i)) ^ a i).prod =
      (c : R) • toFractionField q ω (e q ω (l.map fun i => a i • v i).sum) := by
  induction l with
  | nil => exact ⟨1, by simp [e_zero]⟩
  | cons i l ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * q ^ ω (a i • v i) (l.map fun i => a i • v i).sum, ?_⟩
    rw [List.map_cons, List.prod_cons, hc, toFractionField_e_zpow _ (hv i), mul_smul_comm,
      toFractionField_e_mul, smul_smul, List.map_cons, List.sum_cons, Units.val_mul]

/-- The ordered Laurent monomials in the generators of the skew field of fractions of the
quantum torus of a lattice `κ → ℤ`, for any enumeration of `κ`, are linearly independent. -/
theorem linearIndependent_prod_zpow {κ : Type*} [DecidableEq κ] [UniqueSums (κ → ℤ)]
    {ω : (κ → ℤ) →+ (κ → ℤ) →+ ℤ} (hω : ∀ i, ω (Pi.single i 1) (Pi.single i 1) = 0)
    (l : List κ) (hl : l.Nodup) (hmem : ∀ i, i ∈ l) :
    LinearIndependent R fun a : κ → ℤ =>
      (l.map fun i => toFractionField q ω (e q ω (Pi.single i 1)) ^ a i).prod := by
  have hsum : ∀ a : κ → ℤ, (l.map fun i => a i • (Pi.single i 1 : κ → ℤ)).sum = a := by
    intro a
    rw [← List.sum_toFinset _ hl]
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · intro hj
      exact absurd (List.mem_toFinset.2 (hmem j)) hj
  choose c hc using fun a : κ → ℤ =>
    exists_prod_zpow_eq_smul (q := q) (ω := ω) (fun i => (Pi.single i 1 : κ → ℤ)) hω l a
  have h1 : LinearIndependent R (fun a : κ → ℤ => toFractionField q ω (e q ω a)) :=
    (linearIndependent_e (q := q) (ω := ω)).map' (toFractionField q ω).toLinearMap
      (LinearMap.ker_eq_bot.2 toFractionField_injective)
  convert h1.units_smul c using 1
  funext a
  rw [hc a, hsum a]
  rfl

end FractionField

end QuantumTorus

end Skein
