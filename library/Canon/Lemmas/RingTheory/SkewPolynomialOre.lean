/-
Common multiples in rings of skew polynomials over a field.
-/
import Mathlib.Algebra.SkewPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod

/-!
# Common multiples in a ring of skew polynomials

Let `K` be a field with an endomorphism `σ`, and `K[X; σ]` the ring of skew polynomials, in which
`X * a = σ a * X`.  In Mathlib this is `SkewPolynomial K` for an action of `Multiplicative ℕ` on
`K` in which `ofAdd n` acts as `σ ^ n`.

* `SkewPolynomial.noZeroDivisors`: `K[X; σ]` has no zero divisors.
* `SkewPolynomial.exists_left_common_multiple`: any two nonzero elements have a nonzero common
  left multiple.
* `SkewPolynomial.eq_zero_of_X_mul_eq_monomial_mul`: if `t` is not a value of `σ`, then `X` and
  `t X` have no nonzero common right multiple.

So for `σ` not surjective, `K[X; σ]` is a domain with common left multiples but without common
right multiples.  The case used in tests is `K = RatFunc (ZMod 2)` with the Frobenius
endomorphism, `SkewPolynomial.frobeniusAction`, where `t` is the indeterminate.
-/

open Multiplicative Finset

namespace SkewPolynomial

variable {K : Type*} [Field K] [MulSemiringAction (Multiplicative ℕ) K]

/-- The coefficients of a product of skew polynomials: the coefficient of `X ^ n` in `f * g` is
the sum of `f_i * σ^i (g_j)` over `i + j = n`. -/
theorem coeff_mul_eq_sum_antidiagonal (f g : SkewPolynomial K) (n : ℕ) :
    (f * g).coeff n = ∑ p ∈ antidiagonal n, f.coeff p.1 * (ofAdd p.1 • g.coeff p.2) := by
  have h := SkewMonoidAlgebra.coeff_mul_antidiagonal_of_finset f g (ofAdd n)
    ((antidiagonal n).map ⟨fun p : ℕ × ℕ => (ofAdd p.1, ofAdd p.2), fun p q h => by
      simpa [Prod.ext_iff] using h⟩) (by
      rintro ⟨a, b⟩
      simp only [mem_map, mem_antidiagonal, Prod.exists]
      constructor
      · rintro ⟨i, j, hij, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [← ofAdd_add, hij]
      · intro hab
        exact ⟨a.toAdd, b.toAdd, by simpa using congrArg toAdd hab, rfl⟩)
  rw [Finset.sum_map] at h
  exact h

/-- The coefficients of a product vanish above the sum of the degree bounds of the factors. -/
theorem coeff_mul_eq_zero_of_lt {f g : SkewPolynomial K} {M N : ℕ}
    (hf : ∀ i, M < i → f.coeff i = 0) (hg : ∀ i, N < i → g.coeff i = 0) {n : ℕ}
    (hn : M + N < n) : (f * g).coeff n = 0 := by
  rw [coeff_mul_eq_sum_antidiagonal]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [mem_antidiagonal] at hp
  by_cases h : M < p.1
  · rw [hf _ h, zero_mul]
  · rw [hg p.2 (by omega), smul_zero, mul_zero]

/-- The top coefficient of a product is `f_M * σ^M (g_N)`. -/
theorem coeff_mul_add {f g : SkewPolynomial K} {M N : ℕ}
    (hf : ∀ i, M < i → f.coeff i = 0) (hg : ∀ i, N < i → g.coeff i = 0) :
    (f * g).coeff (M + N) = f.coeff M * (ofAdd M • g.coeff N) := by
  rw [coeff_mul_eq_sum_antidiagonal, Finset.sum_eq_single (M, N)]
  · rintro ⟨i, j⟩ hp hne
    rw [mem_antidiagonal] at hp
    by_cases h : M < i
    · rw [hf _ h, zero_mul]
    · have hj : N < j := by
        by_contra hj
        exact hne (Prod.ext (by simp only at hp ⊢; omega) (by simp only at hp ⊢; omega))
      rw [hg j hj, smul_zero, mul_zero]
  · intro h
    exact absurd (mem_antidiagonal.2 (rfl : (M, N).1 + (M, N).2 = M + N)) h

omit [MulSemiringAction (Multiplicative ℕ) K] in
/-- A nonzero skew polynomial has a last nonzero coefficient. -/
theorem exists_coeff_ne_zero_of_ne_zero {f : SkewPolynomial K} (hf : f ≠ 0) :
    ∃ M, f.coeff M ≠ 0 ∧ ∀ i, M < i → f.coeff i = 0 := by
  have hs : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    simpa using hf
  refine ⟨f.support.max' hs, mem_support_iff.1 (Finset.max'_mem _ hs), fun i hi => ?_⟩
  by_contra h
  exact absurd (Finset.le_max' _ i (mem_support_iff.2 h)) (not_le.2 hi)

/-- The twisting endomorphisms of a field are injective. -/
theorem ofAdd_smul_ne_zero (n : ℕ) {a : K} (ha : a ≠ 0) : (ofAdd n • a : K) ≠ 0 := by
  have hinj := (MulSemiringAction.toRingHom (Multiplicative ℕ) K (ofAdd n)).injective
  intro h
  exact ha (hinj (by simpa using h))

/-- A skew polynomial ring over a field has no zero divisors. -/
theorem noZeroDivisors : NoZeroDivisors (SkewPolynomial K) := by
  refine ⟨fun {f g} hfg => ?_⟩
  by_contra hne
  obtain ⟨hf, hg⟩ := not_or.1 hne
  obtain ⟨M, hM, hfM⟩ := exists_coeff_ne_zero_of_ne_zero hf
  obtain ⟨N, hN, hgN⟩ := exists_coeff_ne_zero_of_ne_zero hg
  have h := coeff_mul_add hfM hgN
  rw [hfg, coeff_zero] at h
  exact mul_ne_zero hM (ofAdd_smul_ne_zero M hN) h.symm

/-- The coefficients of a monomial times a skew polynomial. -/
theorem coeff_monomial_mul (n : ℕ) (a : K) (g : SkewPolynomial K) (j : ℕ) :
    (monomial n a * g).coeff (n + j) = a * (ofAdd n • g.coeff j) :=
  SkewMonoidAlgebra.coeff_single_mul_aux g (r := a) (x := ofAdd n) (y := ofAdd (n + j))
    (z := ofAdd j) fun b => by
      rw [ofAdd_add]
      exact mul_right_inj (ofAdd n)

/-- If `t` is not a value of the twisting endomorphism `σ`, then `X` and `t X` have no nonzero
common right multiple in the skew polynomial ring: `X * c = (t X) * d` forces `c = d = 0`. -/
theorem eq_zero_of_X_mul_eq_monomial_mul {t : K} (ht : ∀ a : K, (ofAdd 1 • a : K) ≠ t)
    {c d : SkewPolynomial K} (h : X * c = monomial 1 t * d) : c = 0 ∧ d = 0 := by
  have key : ∀ j, (ofAdd 1 • c.coeff j : K) = t * (ofAdd 1 • d.coeff j) := by
    intro j
    have h1 := congrArg (fun p : SkewPolynomial K => p.coeff (1 + j)) h
    simp only [X, coeff_monomial_mul, one_mul] at h1
    exact h1
  have hd : d = 0 := by
    refine ext_iff.2 fun j => ?_
    by_contra hj
    have hj' : (ofAdd 1 • d.coeff j : K) ≠ 0 := ofAdd_smul_ne_zero 1 hj
    refine ht (c.coeff j * (d.coeff j)⁻¹) ?_
    rw [smul_mul', smul_inv'', key j, mul_assoc, mul_inv_cancel₀ hj', mul_one]
  refine ⟨ext_iff.2 fun j => ?_, hd⟩
  by_contra hj
  refine ofAdd_smul_ne_zero 1 hj ?_
  rw [key j, hd, coeff_zero, smul_zero, mul_zero]

/-- Any two nonzero skew polynomials over a field have a nonzero common left multiple: for a
bound `N` on both degrees, the map `(c, d) ↦ c * a - d * b` on pairs of skew polynomials of
degree at most `N` is linear for the left action of the field, from a space of dimension
`2 N + 2` to one of dimension `2 N + 1`, so it has a kernel. -/
theorem exists_left_common_multiple {a b : SkewPolynomial K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ c d : SkewPolynomial K, c * a = d * b ∧ c * a ≠ 0 := by
  classical
  obtain ⟨Ma, -, hMa⟩ := exists_coeff_ne_zero_of_ne_zero ha
  obtain ⟨Mb, -, hMb⟩ := exists_coeff_ne_zero_of_ne_zero hb
  obtain ⟨N, hN⟩ : ∃ N, N = max Ma Mb := ⟨_, rfl⟩
  have hNa : ∀ i, N < i → a.coeff i = 0 := fun i hi =>
    hMa i (lt_of_le_of_lt (hN ▸ le_max_left _ _) hi)
  have hNb : ∀ i, N < i → b.coeff i = 0 := fun i hi =>
    hMb i (lt_of_le_of_lt (hN ▸ le_max_right _ _) hi)
  let P : (Fin (N + 1) → K) →ₗ[K] SkewPolynomial K :=
    ∑ i : Fin (N + 1), (monomial (i : ℕ)).comp (LinearMap.proj i)
  let cf : ℕ → SkewPolynomial K →ₗ[K] K := fun j =>
    (Finsupp.lapply (ofAdd j)).comp (SkewMonoidAlgebra.coeffLinearEquiv (S := K)).toLinearMap
  have hPc : ∀ (u : Fin (N + 1) → K) (j : ℕ),
      (P u).coeff j = if h : j < N + 1 then u ⟨j, h⟩ else 0 := by
    intro u j
    have h1 : P u = ∑ i : Fin (N + 1), monomial (i : ℕ) (u i) := by
      simp [P, LinearMap.sum_apply]
    have h2 : (P u).coeff j = ∑ i : Fin (N + 1), (monomial (i : ℕ) (u i)).coeff j := by
      rw [h1]
      exact map_sum (cf j) _ _
    rw [h2]
    simp only [coeff_monomial]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨j, h⟩]
      · simp
      · intro i _ hi
        rw [if_neg fun hij => hi (Fin.ext hij)]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · exact Finset.sum_eq_zero fun i _ => if_neg fun (hij : (i : ℕ) = j) => h (hij ▸ i.2)
  have hP : ∀ (u : Fin (N + 1) → K) (i : ℕ), N < i → (P u).coeff i = 0 := by
    intro u i hi
    rw [hPc, dif_neg (by omega)]
  let Ψ : ((Fin (N + 1) → K) × (Fin (N + 1) → K)) →ₗ[K] (Fin (2 * N + 1) → K) :=
    LinearMap.pi fun j => (cf j).comp
      ((LinearMap.mulRight K a).comp (P.comp (LinearMap.fst K _ _)) -
        (LinearMap.mulRight K b).comp (P.comp (LinearMap.snd K _ _)))
  have hΨ : ∀ u v (j : Fin (2 * N + 1)), Ψ (u, v) j = (P u * a - P v * b).coeff j :=
    fun u v j => rfl
  have hker : LinearMap.ker Ψ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
    omega)
  obtain ⟨⟨u, v⟩, huv, hne⟩ := (Submodule.ne_bot_iff _).1 hker
  have heq : P u * a = P v * b := by
    refine ext_iff.2 fun j => ?_
    by_cases hj : j < 2 * N + 1
    · have h0 : Ψ (u, v) ⟨j, hj⟩ = 0 := by
        rw [LinearMap.mem_ker.1 huv]
        rfl
      rw [hΨ, coeff_sub] at h0
      exact sub_eq_zero.1 h0
    · rw [coeff_mul_eq_zero_of_lt (hP u) hNa (by omega),
        coeff_mul_eq_zero_of_lt (hP v) hNb (by omega)]
  have hnzd := noZeroDivisors (K := K)
  have hPz : ∀ w : Fin (N + 1) → K, P w = 0 → w = 0 := by
    intro w hw
    funext i
    have := hPc w i
    rw [hw, coeff_zero, dif_pos i.2] at this
    exact this.symm
  refine ⟨P u, P v, heq, fun h0 => hne ?_⟩
  have hu : u = 0 := hPz u ((mul_eq_zero.1 h0).resolve_right ha)
  have hv : v = 0 := hPz v ((mul_eq_zero.1 (heq ▸ h0)).resolve_right hb)
  rw [hu, hv]
  rfl

end SkewPolynomial

/-- The indeterminate is not a square in a field of rational functions: a square has even
degree. -/
theorem RatFunc.sq_ne_X {k : Type*} [Field k] (a : RatFunc k) : a ^ 2 ≠ RatFunc.X := by
  intro h
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at h
    exact RatFunc.X_ne_zero h.symm
  have hd := congrArg RatFunc.intDegree h
  rw [pow_two, RatFunc.intDegree_mul ha ha, RatFunc.intDegree_X] at hd
  omega

namespace SkewPolynomial

/-- The action of `Multiplicative ℕ` on the field `RatFunc (ZMod 2)` of rational functions over
the field with two elements in which `ofAdd n` acts as the `n`-th power of the Frobenius
endomorphism `a ↦ a ^ 2`.  With it, `SkewPolynomial (RatFunc (ZMod 2))` is the ring of skew
polynomials with `X * a = a ^ 2 * X`.  This is a definition, not an instance. -/
noncomputable abbrev frobeniusAction : MulSemiringAction (Multiplicative ℕ) (RatFunc (ZMod 2)) :=
  MulSemiringAction.compHom (RatFunc (ZMod 2))
    (powersHom (RatFunc (ZMod 2) →+* RatFunc (ZMod 2)) (frobenius (RatFunc (ZMod 2)) 2))

section Frobenius

attribute [local instance] frobeniusAction

/-- For the Frobenius action, `ofAdd 1` acts by squaring. -/
theorem frobeniusAction_ofAdd_one_smul (a : RatFunc (ZMod 2)) :
    (ofAdd 1 • a : RatFunc (ZMod 2)) = a ^ 2 := by
  show (powersHom (RatFunc (ZMod 2) →+* RatFunc (ZMod 2)) (frobenius (RatFunc (ZMod 2)) 2)
    (ofAdd 1)) a = a ^ 2
  simp [powersHom, frobenius_def]

end Frobenius

end SkewPolynomial
