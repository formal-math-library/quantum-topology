/-
Divided powers do not vanish in the restricted quantum group of a reductive group of rank one.
-/
import Canon.Lemmas.QuantumGroup.ReductiveModels

/-!
# Nonvanishing of divided powers in rank one

Let `G` be the root datum of a connected reductive group with one simple root, `k` a nontrivial
commutative ring and `q` a unit of `k`.  If some weight pairs to `r` with the simple coroot,
then the divided powers `E^(r)` and `F^(r)` of the restricted quantum group of `G` at `q` are
not zero: on the Weyl module of that highest weight, `E^(r)` sends the lowest basis vector to
the highest and `F^(r)` the highest to the lowest.  This holds at every `q`, roots of unity
included.  Over a field it follows that the relation `K_μ E = q ^ ⟨α, μ⟩ E K_μ` determines its
scalar.
-/

namespace QuantumGroup

namespace ReductiveDatum

variable {I : Type*} [Fintype I] [Unique I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type*) [CommRing k] [Nontrivial k] (q : kˣ)

/-- In rank one the divided power `E^(r)` is not zero, if a weight `lam` pairs to `r` with the
simple coroot. -/
theorem restrictedUq_E_ne_zero (lam : Λ) (r : ℕ) (hr : G.coroot default lam = (r : ℤ)) (i : I) :
    RestrictedUq.E G.latticeDatum k q i r ≠ 0 := by
  intro h
  have h1 := G.weylRep_E_single k q lam r hr i r 0 (Fin.last r)
  rw [h, map_zero, LinearMap.zero_apply, Pi.zero_apply, if_pos (by simp), Fin.val_zero,
    Nat.sub_zero, qBinomial_self] at h1
  exact zero_ne_one h1

/-- In rank one the divided power `F^(r)` is not zero, if a weight `lam` pairs to `r` with the
simple coroot. -/
theorem restrictedUq_F_ne_zero (lam : Λ) (r : ℕ) (hr : G.coroot default lam = (r : ℤ)) (i : I) :
    RestrictedUq.F G.latticeDatum k q i r ≠ 0 := by
  intro h
  have h1 := G.weylRep_F_single k q lam r hr i r (Fin.last r) 0
  rw [h, map_zero, LinearMap.zero_apply, Pi.zero_apply, if_pos (by simp), Fin.val_last,
    qBinomial_self] at h1
  exact zero_ne_one h1

/-- In rank one the product `E^(r) K_μ` is not zero, if a weight `lam` pairs to `r` with the
simple coroot. -/
theorem restrictedUq_E_mul_K_ne_zero (lam : Λ) (r : ℕ) (hr : G.coroot default lam = (r : ℤ))
    (i : I) (μ : Λ →+ ℤ) :
    RestrictedUq.E G.latticeDatum k q i r * RestrictedUq.K G.latticeDatum k q μ ≠ 0 := by
  intro h
  refine G.restrictedUq_E_ne_zero k q lam r hr i ?_
  have h1 := congrArg (· * RestrictedUq.K G.latticeDatum k q (-μ)) h
  simp only [mul_assoc, RestrictedUq.K_mul_K, add_neg_cancel, RestrictedUq.K_zero, mul_one,
    zero_mul] at h1
  exact h1

/-- In rank one, over a field, the relation between `K_μ` and `E` determines its scalar: if
`K_μ E = c E K_μ` then `c = q ^ ⟨α, μ⟩`, provided a weight `lam` pairs to `1` with the simple
coroot. -/
theorem restrictedUq_eq_of_K_mul_E_eq_smul {F : Type*} [Field F] (ζ : Fˣ) (lam : Λ)
    (hr : G.coroot default lam = ((1 : ℕ) : ℤ)) (i : I) (μ : Λ →+ ℤ) (c : F)
    (h : RestrictedUq.K G.latticeDatum F ζ μ * RestrictedUq.E G.latticeDatum F ζ i 1 =
      c • (RestrictedUq.E G.latticeDatum F ζ i 1 * RestrictedUq.K G.latticeDatum F ζ μ)) :
    c = ((ζ ^ μ (G.root i) : Fˣ) : F) := by
  rw [RestrictedUq.K_mul_E, pow_one] at h
  have h1 : algebraMap F (RestrictedUq G.latticeDatum F ζ)
      (((ζ ^ G.latticeDatum.pairing i μ : Fˣ) : F) - c) *
        (RestrictedUq.E G.latticeDatum F ζ i 1 * RestrictedUq.K G.latticeDatum F ζ μ) = 0 := by
    rw [map_sub, sub_mul, ← Algebra.smul_def, ← Algebra.smul_def, h, sub_self]
  by_contra hne
  have hne' : ((ζ ^ G.latticeDatum.pairing i μ : Fˣ) : F) - c ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hne)
  have h2 := congrArg (algebraMap F (RestrictedUq G.latticeDatum F ζ)
    (((ζ ^ G.latticeDatum.pairing i μ : Fˣ) : F) - c)⁻¹ * ·) h1
  simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne', map_one, one_mul, mul_zero] at h2
  exact G.restrictedUq_E_mul_K_ne_zero F ζ lam 1 hr i μ h2

/-- In rank one, over a field, the power `E ^ r` is not zero where the quantum factorial `[r]!`
at `ζ ^ d` is not zero, if a weight `lam` pairs to `r` with the simple coroot. -/
theorem restrictedUq_E_one_pow_ne_zero {F : Type*} [Field F] (ζ : Fˣ) (lam : Λ) (r : ℕ)
    (hr : G.coroot default lam = (r : ℤ)) (i : I) (h : qFactorial (ζ ^ G.cartan.d i) r ≠ 0) :
    RestrictedUq.E G.latticeDatum F ζ i 1 ^ r ≠ 0 := by
  rw [RestrictedUq.E_one_pow, Algebra.smul_def]
  intro h0
  have h2 := congrArg (algebraMap F (RestrictedUq G.latticeDatum F ζ)
    (qFactorial (ζ ^ G.cartan.d i) r)⁻¹ * ·) h0
  simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ h, map_one, one_mul, mul_zero] at h2
  exact G.restrictedUq_E_ne_zero F ζ lam r hr i h2

end ReductiveDatum

end QuantumGroup
