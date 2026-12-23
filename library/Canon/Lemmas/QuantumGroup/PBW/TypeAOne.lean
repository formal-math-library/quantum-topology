/-
Monomials `F^a K_μ E^b` of the quantum group of type `A₁`.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.CartanProduct
import Canon.Lemmas.QuantumGroup.PBW
import Canon.Lemmas.QuantumGroup.PBW.BraidImages
import Canon.Lemmas.QuantumGroup.PBW.Theorem
import Canon.Lemmas.RootSystem.LongestWords
import Canon.QuantumGroup.PBWCartan

/-!
# The monomials `F^a K_μ E^b` in type `A₁`

For the Cartan datum of type `A₁` and `q` not a root of unity the monomials `F^a K_μ E^b` are the
members of the Poincaré–Birkhoff–Witt basis of the one-letter word: they are pairwise different
and not zero.
-/

namespace QuantumGroup

namespace Uq

variable {k : Type*} [Field k] {q : kˣ}

/-- In type `A₁`, for `q` not a root of unity, there is a basis of the quantum group whose
members are the monomials `F^a K_μ E^b`. -/
theorem exists_basis_typeA_one (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    ∃ b : Module.Basis ((Fin 1 → ℕ) × (Fin 1 →₀ ℤ) × (Fin 1 → ℕ)) k
        (Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1))),
      ∀ (n : Fin 1 → ℕ) (μ : Fin 1 →₀ ℤ) (m : Fin 1 → ℕ), b (n, μ, m) =
        F k q (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ^ n 0 *
            K k q (RootDatum.rootLattice (CartanDatum.typeA 1)) μ *
          E k q (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ^ m 0 := by
  obtain ⟨-, -, -, b, hb⟩ := pbw_basis_of_isLongestWord (k := k) (q := q)
    (CartanDatum.IsLongestWord.isFiniteType _ CartanDatum.isLongestWord_typeA_one) hq
    CartanDatum.isLongestWord_typeA_one
  refine ⟨b, fun n μ m => ?_⟩
  rw [hb, pbwMonomialF_singleton, pbwMonomialE_singleton]

/-- In type `A₁`, for `q` not a root of unity, the monomials `F^a K_μ E^b` are pairwise
different. -/
theorem typeA_one_monomial_injective (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {a a' b b' : ℕ}
    {μ μ' : Fin 1 →₀ ℤ}
    (h : F k q (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ^ a *
          K k q (RootDatum.rootLattice (CartanDatum.typeA 1)) μ *
        E k q (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ^ b =
      F k q (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ^ a' *
          K k q (RootDatum.rootLattice (CartanDatum.typeA 1)) μ' *
        E k q (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ^ b') :
    a = a' ∧ μ = μ' ∧ b = b' := by
  obtain ⟨bs, hbs⟩ := exists_basis_typeA_one (k := k) hq
  have h1 : bs (fun _ => a, μ, fun _ => b) = bs (fun _ => a', μ', fun _ => b') := by
    rw [hbs, hbs]
    exact h
  have h2 := bs.injective h1
  rw [Prod.mk.injEq, Prod.mk.injEq] at h2
  exact ⟨congrFun h2.1 0, h2.2.1, congrFun h2.2.2 0⟩

/-- In type `A₁`, for `q` not a root of unity, the monomials `F^a K_μ E^b` are not zero. -/
theorem typeA_one_monomial_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (a b : ℕ)
    (μ : Fin 1 →₀ ℤ) :
    F k q (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ^ a *
        K k q (RootDatum.rootLattice (CartanDatum.typeA 1)) μ *
      E k q (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ^ b ≠ 0 := by
  obtain ⟨bs, hbs⟩ := exists_basis_typeA_one (k := k) hq
  have h := bs.ne_zero (fun _ => a, μ, fun _ => b)
  rwa [hbs] at h

/-- For the one-letter word of type `A₁` the combination `∑ n_r γ_r` of the roots of the word
is `n_0 α`. -/
theorem typeA_one_sum_wordRoot (n : Fin 1 → ℕ) :
    ∑ r : Fin [(0 : Fin 1)].length, n r • (CartanDatum.typeA 1).wordRoot [0] r =
      n 0 • Finsupp.single 0 1 := by
  refine (Fin.sum_univ_one _).trans ?_
  congr 1

/-- For the one-letter word of type `A₁` the Cartan element `K_n` is `K` at `n_0 α`. -/
theorem typeA_one_pbwCartan (n : Fin 1 → ℕ) :
    pbwCartan k q (CartanDatum.typeA 1) [0] n =
      K k q (RootDatum.rootLattice (CartanDatum.typeA 1)) (n 0 • Finsupp.single 0 1) :=
  (prod_ofFn_K_pow _ _).trans (congrArg _ (typeA_one_sum_wordRoot n))

/-- For the empty word the Cartan element `K_n` is `1`. -/
theorem pbwCartan_nil {I : Type*} (C : CartanDatum I) (n : Fin 0 → ℕ) :
    pbwCartan k q C [] n = 1 := by
  simp [pbwCartan]

/-- For the one-letter word of type `A₁` the monomials in divided powers are the divided powers
of the generators, taken at `q`. -/
theorem typeA_one_dividedMonomial (n : Fin 1 → ℕ) :
    negDividedMonomial k q (CartanDatum.typeA 1) [0] n =
        dividedPowerB q (F k q (RootDatum.rootLattice (CartanDatum.typeA 1)) 0) (n 0) ∧
      posDividedMonomial k q (CartanDatum.typeA 1) [0] n =
        dividedPowerB q (E k q (RootDatum.rootLattice (CartanDatum.typeA 1)) 0) (n 0) := by
  have hd : q ^ (CartanDatum.typeA 1).d 0 = q := pow_one q
  refine ⟨(pbwDividedF_singleton q _ _ _ _ _ 0 n).trans ?_,
    (pbwDividedE_singleton q _ _ _ _ _ 0 n).trans ?_⟩ <;> rw [hd]

/-- In type `A₁`, for `q` not a root of unity, `q ^ 2` and `q ^ (-2)` are not `1` as elements of
the field. -/
theorem typeA_one_scalar_ne_one (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (n : ℤ) (hn : n ≠ 0) :
    (((q ^ (CartanDatum.typeA 1).d 0) ^ n : kˣ) : k) ≠ 1 := by
  have hd : q ^ (CartanDatum.typeA 1).d 0 = q := pow_one q
  rw [hd]
  intro h
  have h1 : q ^ n = 1 := Units.ext h
  have h2 : q ^ n.natAbs = 1 := by
    rcases Int.natAbs_eq n with hn' | hn'
    · rw [← zpow_natCast, ← hn', h1]
    · rw [← zpow_natCast, ← inv_inj, ← zpow_neg, ← hn', h1, inv_one]
  exact hq n.natAbs (Int.natAbs_ne_zero.mpr hn) h2

/-- In type `A₁`, for `q` not a root of unity, `K_α F ≠ F K_α`. -/
theorem typeA_one_K_mul_F_ne (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    K k q (RootDatum.rootLattice (CartanDatum.typeA 1)) (Finsupp.single 0 1) *
        F k q (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ≠
      F k q (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 *
        K k q (RootDatum.rootLattice (CartanDatum.typeA 1)) (Finsupp.single 0 1) := by
  intro h
  rw [K_single_mul_F] at h
  have h0 := typeA_one_monomial_ne_zero (k := k) hq 1 0 (Finsupp.single 0 1)
  rw [pow_one, pow_zero, mul_one] at h0
  have h1 : ((((q ^ (CartanDatum.typeA 1).d 0) ^ (-(1 * (CartanDatum.typeA 1).cartan 0 0)) : kˣ) : k)
      - 1) • (F k q (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 *
        K k q (RootDatum.rootLattice (CartanDatum.typeA 1)) (Finsupp.single 0 1)) = 0 := by
    rw [sub_smul, one_smul, h, sub_self]
  refine typeA_one_scalar_ne_one hq (-(1 * (CartanDatum.typeA 1).cartan 0 0)) ?_
    (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right h0))
  rw [(CartanDatum.typeA 1).cartan_diag]
  norm_num

/-- In type `A₁`, for `q` not a root of unity, `K_α E ≠ E K_α`. -/
theorem typeA_one_K_mul_E_ne (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    K k q (RootDatum.rootLattice (CartanDatum.typeA 1)) (Finsupp.single 0 1) *
        E k q (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ≠
      E k q (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 *
        K k q (RootDatum.rootLattice (CartanDatum.typeA 1)) (Finsupp.single 0 1) := by
  intro h
  have h0 := typeA_one_monomial_ne_zero (k := k) hq 0 1 (Finsupp.single 0 1)
  rw [pow_one, pow_zero, one_mul, h] at h0
  rw [K_single_mul_E] at h
  have h1 : ((((q ^ (CartanDatum.typeA 1).d 0) ^ (1 * (CartanDatum.typeA 1).cartan 0 0) : kˣ) : k)
      - 1) • (E k q (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 *
        K k q (RootDatum.rootLattice (CartanDatum.typeA 1)) (Finsupp.single 0 1)) = 0 := by
    rw [sub_smul, one_smul, h, sub_self]
  refine typeA_one_scalar_ne_one hq (1 * (CartanDatum.typeA 1).cartan 0 0) ?_
    (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right h0))
  rw [(CartanDatum.typeA 1).cartan_diag]
  norm_num

/-- For `q` not a root of unity the quantum integer `[2] = q + q⁻¹` is not `1`: otherwise
`q ^ 6 = 1`. -/
theorem add_inv_ne_one (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    (q : k) + ((q⁻¹ : kˣ) : k) ≠ 1 := by
  intro h
  have hq0 : (q : k) ≠ 0 := q.ne_zero
  rw [Units.val_inv_eq_inv_val] at h
  have h1 : (q : k) ^ 2 + 1 - q = 0 := by
    have h2 := congrArg (fun x => x * (q : k)) h
    simp only [add_mul, inv_mul_cancel₀ hq0, one_mul] at h2
    linear_combination h2
  have h6 : (q : k) ^ 6 = 1 := by
    linear_combination ((q : k) ^ 4 + (q : k) ^ 3 - q - 1) * h1
  exact hq 6 (by norm_num) (Units.ext (by rw [Units.val_pow_eq_pow_val, h6, Units.val_one]))

end Uq

end QuantumGroup
