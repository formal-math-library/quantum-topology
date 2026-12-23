/-
Unitriangular change of basis, and its use for products of Chebyshev polynomials evaluated at
elements of an algebra.
-/
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Algebra.Operations

/-!
# From a basis of monomials to a basis of threaded elements

This file holds the algebra behind the passage from a basis of a skein algebra made of products
of powers of curves to the basis made of products of Chebyshev polynomials of those curves.

## Main results

* `Module.Basis.exists_coe_eq_of_sub_mem_span_lt`: a family `t` with `t i - b i` in the span of
  the basis vectors `b j` of smaller degree is again a basis (unitriangular change of basis).
* `Polynomial.Chebyshev.C_sub_X_pow_mem_degreeLT`: for `n ≥ 1` the polynomial `C_n` (the
  Chebyshev polynomial with `C_0 = 2`, `C_1 = X`) is `X ^ n` plus terms of degree less than `n`.
* `Skein.ThreadedBasis.prod_aeval_sub_prod_pow_mem_span`: an ordered product of polynomials with
  leading terms `X ^ k i` at elements `x i` is the monomial `∏ x i ^ k i` plus lower monomials.
* `Skein.ThreadedBasis.exists_basis_prod_aeval_C`: if the monomials form a basis closed under
  lowering exponents, the products of Chebyshev polynomials form a basis.
* `Polynomial.Chebyshev.exists_basis_one_C`, `Polynomial.Chebyshev.exists_basis_C`: the
  polynomials `1, C_1, C_2, …` form a basis of `R[X]`; so do `C_0, C_1, C_2, …` when `2` is a
  unit.
-/

open Polynomial

namespace Module.Basis

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Unitriangular change of basis: let `b` be a basis of `M`, `d` a degree function on its index
set with values in `ℕ`, and `t` a family of vectors such that every `t i - b i` is a linear
combination of basis vectors `b j` with `d j < d i`. Then `t` is a basis of `M`. -/
theorem exists_coe_eq_of_sub_mem_span_lt (b : Module.Basis ι R M) (d : ι → ℕ) (t : ι → M)
    (h : ∀ i, t i - b i ∈ Submodule.span R (b '' {j | d j < d i})) :
    ∃ b' : Module.Basis ι R M, ⇑b' = t := by
  classical
  -- the linear map sending `b i` to `t i`
  set φ : M →ₗ[R] M := b.constr R t with hφ
  have hφb : ∀ i, φ (b i) = t i := fun i => b.constr_basis R t i
  -- the filtration by degree
  set F : ℕ → Submodule R M := fun n => Submodule.span R (b '' {j | d j < n}) with hF
  have hF0 : F 0 = ⊥ := by simp [hF]
  have hFmono : Monotone F := by
    intro m n hmn
    apply Submodule.span_mono
    apply Set.image_mono
    intro j hj
    exact lt_of_lt_of_le hj hmn
  have hFtop : ∀ x : M, ∃ n, x ∈ F n := by
    intro x
    have hx : x ∈ Submodule.span R (Set.range b) := by simp [b.span_eq]
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨d i + 1, Submodule.subset_span ⟨i, Nat.lt_succ_self _, rfl⟩⟩
    | zero => exact ⟨0, Submodule.zero_mem _⟩
    | add y z _ _ hy hz =>
      obtain ⟨m, hm⟩ := hy
      obtain ⟨n, hn⟩ := hz
      exact ⟨max m n, Submodule.add_mem _ (hFmono (le_max_left m n) hm)
        (hFmono (le_max_right m n) hn)⟩
    | smul c y _ hy =>
      obtain ⟨m, hm⟩ := hy
      exact ⟨m, Submodule.smul_mem _ c hm⟩
  -- `φ - id` lowers the filtration
  have hlower : ∀ n, ∀ x ∈ F (n + 1), φ x - x ∈ F n := by
    intro n x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      rw [hφb]
      have hi' : d i ≤ n := Nat.lt_succ_iff.mp hi
      exact hFmono hi' (h i)
    | zero => simp
    | add y z _ _ hy hz =>
      have : φ (y + z) - (y + z) = (φ y - y) + (φ z - z) := by rw [map_add]; abel
      rw [this]
      exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      have : φ (c • y) - c • y = c • (φ y - y) := by rw [map_smul, smul_sub]
      rw [this]
      exact Submodule.smul_mem _ c hy
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have key : ∀ n, ∀ y ∈ F n, φ y = 0 → y = 0 := by
      intro n
      induction n with
      | zero =>
        intro y hy _
        rw [hF0] at hy
        simpa using hy
      | succ n ih =>
        intro y hy hy0
        have h1 := hlower n y hy
        rw [hy0, zero_sub] at h1
        have h2 : y ∈ F n := by simpa using Submodule.neg_mem _ h1
        exact ih y h2 hy0
    obtain ⟨n, hn⟩ := hFtop x
    exact key n x hn hx
  have hsurj : Function.Surjective φ := by
    have key : ∀ n, F n ≤ LinearMap.range φ := by
      intro n
      induction n with
      | zero => rw [hF0]; exact bot_le
      | succ n ih =>
        intro y hy
        have h1 := ih (hlower n y hy)
        have h2 : φ y ∈ LinearMap.range φ := LinearMap.mem_range_self φ y
        have : y = φ y - (φ y - y) := by abel
        rw [this]
        exact Submodule.sub_mem _ h2 h1
    intro y
    obtain ⟨n, hn⟩ := hFtop y
    exact key n hn
  have hbij : Function.Bijective φ := ⟨hinj, hsurj⟩
  refine ⟨b.map (LinearEquiv.ofBijective φ hbij), ?_⟩
  funext i
  rw [Module.Basis.map_apply]
  exact hφb i

end Module.Basis

namespace Polynomial.Chebyshev

variable (R : Type*) [CommRing R]

/-- The Chebyshev polynomial `C_n` (with `C_0 = 2`, `C_1 = X`) has degree at most `n`, and
`C_(n+1)` differs from `X ^ (n+1)` by a polynomial of degree less than `n + 1`. -/
theorem C_mem_degreeLE_and_sub_X_pow_mem_degreeLT (n : ℕ) :
    C R n ∈ degreeLE R n ∧ C R (n + 1 : ℕ) - X ^ (n + 1) ∈ degreeLT R (n + 1) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [mem_degreeLE]
      simp only [Nat.cast_zero, C_zero]
      exact (degree_C_le (a := (2 : R)))
    · simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : C R (n + 1 : ℕ) ∈ degreeLE R (n + 1 : ℕ) := by
      have : C R (n + 1 : ℕ) = (C R (n + 1 : ℕ) - X ^ (n + 1)) + X ^ (n + 1) := by ring
      rw [this, mem_degreeLE]
      rw [mem_degreeLT] at h2
      refine (degree_add_le _ _).trans (max_le h2.le ?_)
      exact (degree_X_pow_le (n + 1))
    refine ⟨h3, ?_⟩
    have hrec : C R ((n + 1 + 1 : ℕ) : ℤ) = X * C R ((n + 1 : ℕ) : ℤ) - C R (n : ℤ) := by
      have := C_add_two R (n : ℤ)
      push_cast
      rw [← this]
      congr 1
    have : C R ((n + 1 + 1 : ℕ) : ℤ) - X ^ (n + 1 + 1) =
        X * (C R ((n + 1 : ℕ) : ℤ) - X ^ (n + 1)) - C R (n : ℤ) := by
      rw [hrec]; ring
    rw [this, mem_degreeLT]
    rw [mem_degreeLT] at h2
    rw [mem_degreeLE] at h1
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_mul_le _ _).trans_lt ?_
      have hX : degree (X : R[X]) ≤ 1 := degree_X_le
      calc degree (X : R[X]) + degree (C R ((n + 1 : ℕ) : ℤ) - X ^ (n + 1))
          ≤ 1 + degree (C R ((n + 1 : ℕ) : ℤ) - X ^ (n + 1)) := by gcongr
        _ < 1 + ((n + 1 : ℕ) : WithBot ℕ) := by
          exact WithBot.add_lt_add_left (by simp) h2
        _ = ((n + 1 + 1 : ℕ) : WithBot ℕ) := by push_cast; ring
    · refine h1.trans_lt ?_
      exact_mod_cast (by omega : n < n + 1 + 1)

/-- For `n ≥ 1` the Chebyshev polynomial `C_n` is `X ^ n` plus terms of degree less than `n`. -/
theorem C_sub_X_pow_mem_degreeLT (n : ℕ) (hn : 1 ≤ n) :
    C R n - X ^ n ∈ degreeLT R n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (C_mem_degreeLE_and_sub_X_pow_mem_degreeLT R m).2

end Polynomial.Chebyshev

namespace Skein.ThreadedBasis

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- If `p - X ^ k` has degree less than `k`, then `p(x) - x ^ k` is a linear combination of the
powers `x ^ m` with `m < k`. -/
theorem aeval_sub_pow_mem_span (x : A) (p : R[X]) (k : ℕ) (hp : p - X ^ k ∈ degreeLT R k) :
    aeval x p - x ^ k ∈ Submodule.span R {y | ∃ m < k, y = x ^ m} := by
  classical
  rw [degreeLT_eq_span_X_pow] at hp
  have h1 : aeval x p - x ^ k = (aeval x).toLinearMap (p - X ^ k) := by simp
  rw [h1]
  have h2 := Submodule.mem_map_of_mem (f := (aeval x).toLinearMap) hp
  rw [Submodule.map_span] at h2
  refine Submodule.span_mono ?_ h2
  rintro y ⟨q, hq, rfl⟩
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hq
  obtain ⟨m, hm, rfl⟩ := hq
  exact ⟨m, hm, by simp⟩

/-- The ordered monomials `∏ x i ^ j i` over a list `l` of indices whose exponents satisfy
`j i ≤ k i` on `l`, with strict inequality for at least one index of `l`. -/
def lowerMonomials (x : ι → A) (k : ι → ℕ) (l : List ι) : Set A :=
  {y | ∃ j : ι → ℕ, (∀ i ∈ l, j i ≤ k i) ∧ (∃ i ∈ l, j i < k i) ∧
    y = (l.map fun i => x i ^ j i).prod}

/-- The ordered monomials `∏ x i ^ j i` over a list `l` of indices whose exponents satisfy
`j i ≤ k i` on `l`. -/
def boxMonomials (x : ι → A) (k : ι → ℕ) (l : List ι) : Set A :=
  {y | ∃ j : ι → ℕ, (∀ i ∈ l, j i ≤ k i) ∧ y = (l.map fun i => x i ^ j i).prod}

/-- Every lower monomial is a monomial with exponents bounded by `k`. -/
theorem lowerMonomials_subset_boxMonomials (x : ι → A) (k : ι → ℕ) (l : List ι) :
    lowerMonomials x k l ⊆ boxMonomials x k l := by
  rintro y ⟨j, hj, -, rfl⟩
  exact ⟨j, hj, rfl⟩

/-- An ordered product of polynomials `p i` with leading term `X ^ k i`, evaluated at elements
`x i` of an algebra, differs from the monomial `∏ x i ^ k i` by a linear combination of lower
monomials. Nothing is assumed to commute: all products are taken in the order of the list. -/
theorem prod_aeval_sub_prod_pow_mem_span (x : ι → A) (p : ι → R[X]) (k : ι → ℕ) (l : List ι)
    (hl : l.Nodup) (hp : ∀ i ∈ l, p i - X ^ k i ∈ degreeLT R (k i)) :
    (l.map fun i => aeval (x i) (p i)).prod - (l.map fun i => x i ^ k i).prod ∈
      Submodule.span R (lowerMonomials x k l) := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have ih' := ih hl' (fun i hi => hp i (List.mem_cons_of_mem a hi))
    simp only [List.map_cons, List.prod_cons]
    set Pa := aeval (x a) (p a) with hPa
    set Ma := x a ^ k a with hMa
    set Pl := (l.map fun i => aeval (x i) (p i)).prod with hPl
    set Ml := (l.map fun i => x i ^ k i).prod with hMl
    have hsplit : Pa * Pl - Ma * Ml = (Pa - Ma) * Pl + Ma * (Pl - Ml) := by
      rw [sub_mul, mul_sub]; abel
    rw [hsplit]
    have h1 : Pa - Ma ∈ Submodule.span R {y | ∃ m < k a, y = x a ^ m} :=
      aeval_sub_pow_mem_span (x a) (p a) (k a) (hp a List.mem_cons_self)
    have h2 : Pl ∈ Submodule.span R (boxMonomials x k l) := by
      have : Pl = (Pl - Ml) + Ml := by abel
      rw [this]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.span_mono (lowerMonomials_subset_boxMonomials x k l) ih'
      · exact Submodule.subset_span ⟨k, fun i _ => le_rfl, rfl⟩
    have h3 : (Pa - Ma) * Pl ∈ Submodule.span R (lowerMonomials x k (a :: l)) := by
      have := Submodule.mul_mem_mul h1 h2
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro y ⟨u, ⟨m, hm, rfl⟩, v, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨Function.update j a m, ?_, ⟨a, List.mem_cons_self, by simpa using hm⟩, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · simpa using hm.le
        · have hia : i ≠ a := fun h => ha (h ▸ hi)
          simpa [Function.update_of_ne hia] using hj i hi
      · simp only [List.map_cons, List.prod_cons, Function.update_self]
        congr 2
        apply List.map_congr_left
        intro i hi
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp [Function.update_of_ne hia]
    have h4 : Ma * (Pl - Ml) ∈ Submodule.span R (lowerMonomials x k (a :: l)) := by
      have hMa' : Ma ∈ Submodule.span R ({Ma} : Set A) := Submodule.subset_span rfl
      have := Submodule.mul_mem_mul hMa' ih'
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro y ⟨u, hu, v, ⟨j, hj, ⟨i₀, hi₀, hlt⟩, rfl⟩, rfl⟩
      rw [Set.mem_singleton_iff] at hu
      subst hu
      have hi₀a : i₀ ≠ a := fun h => ha (h ▸ hi₀)
      refine ⟨Function.update j a (k a), ?_, ⟨i₀, List.mem_cons_of_mem a hi₀, ?_⟩, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · simp
        · have hia : i ≠ a := fun h => ha (h ▸ hi)
          simpa [Function.update_of_ne hia] using hj i hi
      · simpa [Function.update_of_ne hi₀a] using hlt
      · simp only [List.map_cons, List.prod_cons, Function.update_self]
        congr 2
        apply List.map_congr_left
        intro i hi
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp [Function.update_of_ne hia]
    exact Submodule.add_mem _ h3 h4

/-- From a basis of monomials to the basis of Chebyshev-threaded products. Let `b` be a basis of
an algebra `A` with a degree function `d`. Suppose every basis vector `b i` is an ordered monomial
`∏ x i c ^ k i c` over a list `l i` without repetition, with all exponents at least `1`, and that
lowering the exponents of `b i` (some of them possibly to `0`) always gives a basis vector of
smaller degree. Then the products `∏ C_(k i c)(x i c)` of Chebyshev polynomials (`C_0 = 2`,
`C_1 = X`), in the same order, form a basis of `A`. -/
theorem exists_basis_prod_aeval_C {ι κ : Type*} (b : Module.Basis ι R A) (d : ι → ℕ)
    (l : ι → List κ) (x : ι → κ → A) (k : ι → κ → ℕ)
    (hl : ∀ i, (l i).Nodup) (hk : ∀ i, ∀ c ∈ l i, 1 ≤ k i c)
    (hb : ∀ i, b i = ((l i).map fun c => x i c ^ k i c).prod)
    (hlow : ∀ i, ∀ j : κ → ℕ, (∀ c ∈ l i, j c ≤ k i c) → (∃ c ∈ l i, j c < k i c) →
      ∃ i', d i' < d i ∧ b i' = ((l i).map fun c => x i c ^ j c).prod) :
    ∃ b' : Module.Basis ι R A, ∀ i,
      b' i = ((l i).map fun c => aeval (x i c) (Chebyshev.C R (k i c))).prod := by
  obtain ⟨b', hb'⟩ := b.exists_coe_eq_of_sub_mem_span_lt d
    (fun i => ((l i).map fun c => aeval (x i c) (Chebyshev.C R (k i c))).prod) (by
      intro i
      rw [hb i]
      have key := prod_aeval_sub_prod_pow_mem_span (x i) (fun c => Chebyshev.C R (k i c)) (k i)
        (l i) (hl i) (fun c hc => Chebyshev.C_sub_X_pow_mem_degreeLT R (k i c) (hk i c hc))
      refine Submodule.span_mono ?_ key
      rintro y ⟨j, hj, hlt, rfl⟩
      obtain ⟨i', hi', hbi'⟩ := hlow i j hj hlt
      exact ⟨i', hi', hbi'⟩)
  exact ⟨b', fun i => by rw [hb']⟩

end Skein.ThreadedBasis

namespace Polynomial.Chebyshev

variable (R : Type*) [CommRing R]

/-- The polynomials `1, C_1, C_2, …` form a basis of `R[X]` over any commutative ring `R`: there
is a basis indexed by `ℕ` whose `0`-th vector is `1` and whose `n`-th vector is the Chebyshev
polynomial `C_n` for `n ≥ 1`. -/
theorem exists_basis_one_C :
    ∃ b : Module.Basis ℕ R R[X], b 0 = 1 ∧ ∀ n : ℕ, 1 ≤ n → b n = C R n := by
  classical
  obtain ⟨b, hb⟩ := (Polynomial.basisMonomials R).exists_coe_eq_of_sub_mem_span_lt id
    (fun n => if n = 0 then 1 else C R n) (by
      intro n
      by_cases hn : n = 0
      · subst hn
        simp [Polynomial.coe_basisMonomials]
      · simp only [hn, if_false, Polynomial.coe_basisMonomials, id]
        have h := C_sub_X_pow_mem_degreeLT R n (Nat.one_le_iff_ne_zero.mpr hn)
        rw [degreeLT_eq_span_X_pow] at h
        rw [← X_pow_eq_monomial]
        refine Submodule.span_mono ?_ h
        rintro y hy
        simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hy
        obtain ⟨m, hm, rfl⟩ := hy
        exact ⟨m, hm, (X_pow_eq_monomial m).symm⟩)
  refine ⟨b, by simp [hb], fun n hn => ?_⟩
  have : n ≠ 0 := by omega
  simp [hb, this]

/-- If `2` is a unit of `R`, the Chebyshev polynomials `C_0 = 2, C_1 = X, C_2, …` form a basis
of `R[X]`. -/
theorem exists_basis_C (h2 : IsUnit (2 : R)) :
    ∃ b : Module.Basis ℕ R R[X], ∀ n : ℕ, b n = C R n := by
  classical
  obtain ⟨b, hb0, hb⟩ := exists_basis_one_C R
  have hw : ∀ n : ℕ, IsUnit (if n = 0 then (2 : R) else 1) := by
    intro n
    by_cases hn : n = 0
    · simpa [hn] using h2
    · simp [hn]
  refine ⟨b.isUnitSMul hw, fun n => ?_⟩
  rw [Module.Basis.isUnitSMul_apply]
  by_cases hn : n = 0
  · subst hn
    simp only [if_true, hb0, Algebra.smul_def, mul_one, Nat.cast_zero, C_zero]
    exact map_ofNat (algebraMap R R[X]) 2
  · simp [hn, hb n (Nat.one_le_iff_ne_zero.mpr hn)]

end Polynomial.Chebyshev
