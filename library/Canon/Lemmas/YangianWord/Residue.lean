/-
Residues at infinity in one of several variables.
-/
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Residues at infinity and the transfer factors of the Yangian

A power series `S` in `t = u⁻¹` gives the functional `u ^ a ↦ coeff (a + 1) S`, the residue at
infinity of `u ^ a * S du`.  On polynomials in several variables, one of which is read as `u`, it
is linear over the polynomials in the other variables.

## Main declarations

* `YangianWord.geom c`: the series `1 / (1 - c t)`.
* `YangianWord.transfer b z`: the series of `(u - z - b) / (u - z + b)`.
* `YangianWord.res k S`: the residue in the variable `k`.
* `YangianWord.res_X_mul_series`: a factor `u - c` of the argument cancels against the series.
-/

noncomputable section

open PowerSeries (coeff)

namespace YangianWord

variable {R : Type*} [CommRing R]

/-- The series `1 / (1 - c t) = ∑ c ^ n t ^ n`. -/
def geom (c : R) : PowerSeries R := PowerSeries.mk (c ^ ·)

@[simp] theorem coeff_geom (c : R) (n : ℕ) : coeff n (geom c) = c ^ n := by
  simp [geom]

theorem geom_mul (c : R) : geom c * (1 - PowerSeries.C c * PowerSeries.X) = 1 := by
  ext n
  cases n with
  | zero => simp [geom]
  | succ n =>
    rw [mul_sub, mul_one, map_sub, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mul_C]
    simp [pow_succ]

/-- The series in `t = u⁻¹` of `(u - z - b) / (u - z + b)`: the factor by which a Cartan series of
the Yangian changes on passing a lowering mode with spectral variable `z`. -/
def transfer (b z : R) : PowerSeries R :=
  (1 - PowerSeries.C (z + b) * PowerSeries.X) * geom (z - b)

theorem transfer_mul (b z : R) :
    transfer b z * (1 - PowerSeries.C (z - b) * PowerSeries.X)
      = 1 - PowerSeries.C (z + b) * PowerSeries.X := by
  rw [transfer, mul_assoc, geom_mul, mul_one]

@[simp] theorem coeff_zero_transfer (b z : R) : coeff 0 (transfer b z) = 1 := by
  simp [transfer, geom]

/-- The recursion of the coefficients of the transfer factor. -/
theorem coeff_succ_transfer (b z : R) (n : ℕ) :
    coeff (n + 1) (transfer b z) - (z - b) * coeff n (transfer b z)
      = if n = 0 then -(z + b) else 0 := by
  have h := congrArg (coeff (n + 1)) (transfer_mul b z)
  rw [mul_sub, mul_one, map_sub, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_mul_C, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C] at h
  rw [mul_comm (z - b), h]
  split <;> simp_all

/-- A ring homomorphism carries geometric series to geometric series. -/
theorem map_geom {S : Type*} [CommRing S] (f : R →+* S) (c : R) :
    PowerSeries.map f (geom c) = geom (f c) := by
  ext n; simp

/-- A ring homomorphism carries transfer factors to transfer factors. -/
theorem map_transfer {S : Type*} [CommRing S] (f : R →+* S) (b z : R) :
    PowerSeries.map f (transfer b z) = transfer (f b) (f z) := by
  simp [transfer, map_geom]

variable {σ : Type*}

open MvPolynomial

/-- The residue at infinity in the variable `k` of a polynomial times the series `S`: the monomial
`X k ^ a * m`, with `m` free of `k`, goes to `coeff (a + 1) S * m`. -/
def res (k : σ) (S : PowerSeries (MvPolynomial σ R)) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (MvPolynomial.basisMonomials σ R).constr R fun e => coeff (e k + 1) S * monomial (e.erase k) 1

theorem res_monomial (k : σ) (S : PowerSeries (MvPolynomial σ R)) (e : σ →₀ ℕ) (c : R) :
    res k S (monomial e c) = coeff (e k + 1) S * monomial (e.erase k) c := by
  have h : (monomial e c : MvPolynomial σ R) = c • monomial e 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul]
  have := (basisMonomials σ R).constr_basis R
    (fun e => coeff (e k + 1) S * monomial (e.erase k) (1 : R)) e
  rw [MvPolynomial.coe_basisMonomials] at this
  rw [res, this, ← mul_smul_comm]
  congr 1
  rw [smul_monomial, smul_eq_mul, mul_one]

/-- A polynomial free of `k` passes through the residue in `k`. -/
theorem res_mul_of_free {k : σ} {S : PowerSeries (MvPolynomial σ R)} {a : MvPolynomial σ R}
    (ha : a ∈ supported R ({k}ᶜ : Set σ)) (g : MvPolynomial σ R) :
    res k S (a * g) = a * res k S g := by
  induction ha using Algebra.adjoin_induction generalizing g with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    have hl : l ≠ k := by simpa using hl
    induction g using MvPolynomial.induction_on' with
    | monomial e c =>
      rw [X, monomial_mul, one_mul, res_monomial, res_monomial, mul_left_comm, monomial_mul,
        one_mul, Finsupp.erase_add, Finsupp.erase_single_ne hl.symm]
      simp [Finsupp.single_eq_of_ne hl.symm]
    | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
  | algebraMap r =>
    rw [MvPolynomial.algebraMap_eq, ← MvPolynomial.smul_eq_C_mul, map_smul,
      ← MvPolynomial.smul_eq_C_mul]
  | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, add_mul]
  | mul x y _ _ hx hy => rw [mul_assoc, hx, hy, mul_assoc]

/-- The residue of a power of the variable. -/
theorem res_X_pow (k : σ) (S : PowerSeries (MvPolynomial σ R)) (a : ℕ) :
    res k S (X k ^ a) = coeff (a + 1) S := by
  rw [X_pow_eq_monomial, res_monomial]
  simp [Finsupp.erase_single]

/-- The residue of a power of the variable times a polynomial free of it. -/
theorem res_X_pow_mul {k : σ} (S : PowerSeries (MvPolynomial σ R)) (a : ℕ)
    {g : MvPolynomial σ R} (hg : g ∈ supported R ({k}ᶜ : Set σ)) :
    res k S (X k ^ a * g) = coeff (a + 1) S * g := by
  rw [mul_comm, res_mul_of_free hg, res_X_pow, mul_comm]

theorem monomial_erase_mem_supported (k : σ) (e : σ →₀ ℕ) (c : R) :
    monomial (e.erase k) c ∈ supported R ({k}ᶜ : Set σ) := by
  classical
  rw [mem_supported]
  intro x hx
  rw [Finset.mem_coe, MvPolynomial.mem_vars_iff_mem_support] at hx
  obtain ⟨d, hd, hxd⟩ := hx
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), Finsupp.support_erase] at hxd
  simp only [Finset.mem_erase] at hxd
  simpa using hxd.1

theorem monomial_eq_X_pow_mul_erase (k : σ) (e : σ →₀ ℕ) (c : R) :
    monomial e c = X k ^ e k * monomial (e.erase k) c := by
  rw [X_pow_eq_monomial, monomial_mul, one_mul, Finsupp.single_add_erase]

/-- Induction on a polynomial by powers of one variable times polynomials free of it. -/
theorem induction_on_var {motive : MvPolynomial σ R → Prop} (k : σ) (g : MvPolynomial σ R)
    (add : ∀ p q, motive p → motive q → motive (p + q))
    (pow : ∀ (a : ℕ) (m : MvPolynomial σ R), m ∈ supported R ({k}ᶜ : Set σ) →
      motive (X k ^ a * m)) : motive g := by
  induction g using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [monomial_eq_X_pow_mul_erase k e c]
    exact pow _ _ (monomial_erase_mem_supported k e c)
  | add p q hp hq => exact add p q hp hq

/-- A residue involves no variables beyond those of its series and of its argument. -/
theorem res_mem_supported_of_mem {k : σ} {t : Set σ} {S : PowerSeries (MvPolynomial σ R)}
    (hS : ∀ n, coeff n S ∈ supported R t) {g : MvPolynomial σ R} (hg : g ∈ supported R t) :
    res k S g ∈ supported R t := by
  classical
  rw [g.as_sum, map_sum]
  refine sum_mem fun e he => ?_
  rw [res_monomial]
  refine mul_mem (hS _) (mem_supported.2 fun x hx => mem_supported.1 hg ?_)
  rw [Finset.mem_coe, MvPolynomial.mem_vars_iff_mem_support] at hx ⊢
  obtain ⟨d, hd, hxd⟩ := hx
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), Finsupp.support_erase] at hxd
  exact ⟨e, he, Finset.mem_of_mem_erase hxd⟩

/-- A factor `X k - c` of the argument cancels one factor `t / (1 - c t)` of the series. -/
theorem res_X_mul_series {k : σ} {c : MvPolynomial σ R}
    (hc : c ∈ supported R ({k}ᶜ : Set σ)) (U : PowerSeries (MvPolynomial σ R))
    (g : MvPolynomial σ R) :
    res k (PowerSeries.X * U) ((X k - c) * g)
      = res k ((1 - PowerSeries.C c * PowerSeries.X) * U) g := by
  induction g using induction_on_var k with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq]
  | pow a m hm =>
    rw [sub_mul, map_sub, res_mul_of_free hc, res_X_pow_mul _ _ hm,
      ← mul_assoc, ← pow_succ', res_X_pow_mul _ _ hm, res_X_pow_mul _ _ hm,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, sub_mul, one_mul, map_sub,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    ring

/-- Residues are natural in ring homomorphisms fixing the variable. -/
theorem res_map {R' : Type*} [CommRing R'] {k : σ}
    (F : MvPolynomial σ R →+* MvPolynomial σ R') (hk : F (X k) = X k)
    (hfree : ∀ m ∈ supported R ({k}ᶜ : Set σ), F m ∈ supported R' ({k}ᶜ : Set σ))
    (S : PowerSeries (MvPolynomial σ R)) (g : MvPolynomial σ R) :
    F (res k S g) = res k (PowerSeries.map F S) (F g) := by
  induction g using induction_on_var k with
  | add p q hp hq => simp only [map_add, hp, hq]
  | pow a m hm =>
    rw [res_X_pow_mul S a hm, map_mul, map_mul, map_pow, hk, res_X_pow_mul _ _ (hfree m hm),
      PowerSeries.coeff_map]

end YangianWord
