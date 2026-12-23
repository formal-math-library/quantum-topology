import Canon.Lemmas.ModularData.Vafa
import Canon.Lemmas.ModularData.Integrality
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp

/-!
# Orders of twists

Let `k` be a field of characteristic zero, `N` the structure constants of a fusion rule on a
finite label set `I`, and `T : I → kˣ` a family of units satisfying the Anderson–Moore–Vafa
equations (Etingof–Gelaki–Nikshych–Ostrik, Theorem 8.18.1).  If `d : I → k` is multiplicative for
`N`, invariant under the duality, and takes values integral over `ℤ`, then every `T m` has finite
order, and that order divides the algebraic integer `(∑ x, d x ^ 2) ^ 2 * d m` (Vafa's theorem in
the form of Corollary 8.18.2 (i); the proof is the book's computation in `ℤ[d] ⊗ kˣ`).
-/

namespace ModularData

open Finset TensorProduct

variable {I k : Type*} [Fintype I] [Field k] [CharZero k]
variable {N : I → I → I → ℕ} {dual : I → I} {d : I → k} {T : I → kˣ}

/-- Vafa's theorem with the bound of Etingof–Gelaki–Nikshych–Ostrik, Corollary 8.18.2 (i):
units `T x` of a field of characteristic zero that satisfy the Anderson–Moore–Vafa equations
have finite order, and the order of `T m` divides `(∑ x, d x ^ 2) ^ 2 * d m` in the ring of
algebraic integers, provided that number is nonzero. -/
theorem orderOf_pos_and_isIntegral_div_of_amv
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hd : ∀ x y, d x * d y = ∑ z, (N x y z : k) * d z)
    (hddual : ∀ x, d (dual x) = d x)
    (hint : ∀ x, IsIntegral ℤ (d x))
    (hamv : ∀ i j m r, (T i * T j * T m * T r) ^ (∑ p, N i j p * N p m r)
      = ∏ p, T p ^ (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r))
    (m : I) (hne : (∑ x, d x ^ 2) ^ 2 * d m ≠ 0) :
    0 < orderOf (T m) ∧ IsIntegral ℤ ((∑ x, d x ^ 2) ^ 2 * d m / (orderOf (T m) : k)) := by
  classical
  -- the ring `ℤ[d]`, a free `ℤ`-module of finite rank
  let R : Subalgebra ℤ k := Algebra.adjoin ℤ (Set.range d)
  have hfg : (Subalgebra.toSubmodule R).FG :=
    fg_adjoin_of_finite (Set.finite_range d) (by rintro _ ⟨x, rfl⟩; exact hint x)
  have : Module.Finite ℤ R := .of_fg hfg
  have : Module.Free ℤ R := Module.free_of_finite_type_torsion_free'
  let dR : I → R := fun x => ⟨d x, Algebra.subset_adjoin (Set.mem_range_self x)⟩
  let τ : I → R ⊗[ℤ] Additive kˣ := fun x => (1 : R) ⊗ₜ[ℤ] Additive.ofMul (T x)
  have hdR : ∀ x y, dR x * dR y = ∑ z, (N x y z : R) * dR z := by
    intro x y
    apply Subtype.ext
    simpa [dR] using hd x y
  have hdRdual : ∀ x, dR (dual x) = dR x := fun x => Subtype.ext (hddual x)
  have hamv' : ∀ i j m r, (∑ p, N i j p * N p m r) • (τ i + τ j + τ m + τ r)
      = ∑ p, (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r) • τ p := by
    intro i j m r
    have h := congrArg (fun u => (1 : R) ⊗ₜ[ℤ] Additive.ofMul u) (hamv i j m r)
    simp only [ofMul_pow, ofMul_mul, ofMul_prod, tmul_add, tmul_sum, tmul_smul] at h
    simpa [τ] using h
  have key := sq_dim_mul_smul_eq_zero_of_amv hfrob hdR hdRdual hamv' m
  set a : R := (∑ x, dR x ^ 2) ^ 2 * dR m with ha
  have hak : (a : k) = (∑ x, d x ^ 2) ^ 2 * d m := by
    simp [a, dR]
  have hat : a ⊗ₜ[ℤ] Additive.ofMul (T m) = 0 := by
    rw [← key, smul_tmul', smul_eq_mul, mul_one]
  have hφ : ∀ φ : R →ₗ[ℤ] ℤ, T m ^ φ a = 1 := by
    intro φ
    have h := congrArg (TensorProduct.lift ((LinearMap.lsmul ℤ (Additive kˣ)).comp φ)) hat
    rw [TensorProduct.lift.tmul, map_zero] at h
    simpa [← ofMul_zpow] using h
  let b := Module.Free.chooseBasis ℤ R
  have hcoord : ∀ i, T m ^ b.repr a i = 1 := fun i => hφ (b.coord i)
  have ha0 : a ≠ 0 := by
    intro h
    apply hne
    rw [← hak, h]
    rfl
  obtain ⟨i0, hi0⟩ : ∃ i, b.repr a i ≠ 0 := by
    by_contra hall
    refine ha0 (b.repr.injective ?_)
    ext i
    by_contra hi
    exact hall ⟨i, by simpa using hi⟩
  have hfin : IsOfFinOrder (T m) := isOfFinOrder_iff_zpow_eq_one.mpr ⟨_, hi0, hcoord i0⟩
  refine ⟨hfin.orderOf_pos, ?_⟩
  have hdvd : ∀ i, (orderOf (T m) : ℤ) ∣ b.repr a i := fun i =>
    orderOf_dvd_iff_zpow_eq_one.mpr (hcoord i)
  choose c hc using hdvd
  have haa' : a = (orderOf (T m) : ℤ) • ∑ i, c i • b i := by
    rw [← b.sum_repr a, smul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_smul, ← hc i]
  have hn0 : ((orderOf (T m) : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr hfin.orderOf_pos.ne'
  have hquot : (∑ x, d x ^ 2) ^ 2 * d m / (orderOf (T m) : k) = ((∑ i, c i • b i : R) : k) := by
    have hcast : (((orderOf (T m) : ℤ) • ∑ i, c i • b i : R) : k)
        = (orderOf (T m) : k) * ((∑ i, c i • b i : R) : k) := by
      simp
    rw [← hak, haa', hcast, mul_div_cancel_left₀ _ hn0]
  rw [hquot]
  exact IsIntegral.of_mem_of_fg R hfg _ (∑ i, c i • b i : R).2

/-- Corollary 8.18.2 (i) of Etingof–Gelaki–Nikshych–Ostrik for an invertible `S`-matrix: the
order of each `T m` divides `δ ^ 5` in the ring of algebraic integers, where `δ` is a square
root of the global dimension `∑ x, d x ^ 2`. -/
theorem orderOf_pos_and_isIntegral_pow_five_div_of_amv [DecidableEq I] {one : I}
    {S : Matrix I I k} (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    (hamv : ∀ i j m r, (T i * T j * T m * T r) ^ (∑ p, N i j p * N p m r)
      = ∏ p, T p ^ (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r))
    {δ : k} (hδ : δ ^ 2 = ∑ x, d x ^ 2) (m : I) :
    0 < orderOf (T m) ∧ IsIntegral ℤ (δ ^ 5 / (orderOf (T m) : k)) := by
  have hD := sum_dim_sq_ne_zero hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1
  have hne : (∑ x, d x ^ 2) ^ 2 * d m ≠ 0 := mul_ne_zero (pow_ne_zero 2 hD) (hd m)
  obtain ⟨hpos, hint⟩ := orderOf_pos_and_isIntegral_div_of_amv hfrob
    (dim_mul_dim_eq_sum hS hsymm hone hd1) hddual (isIntegral_dim hS hsymm hone hd1) hamv m hne
  refine ⟨hpos, ?_⟩
  have h1 : IsIntegral ℤ (δ / d m) := by
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    rw [div_pow, hδ]
    exact isIntegral_sum_dim_sq_div_sq hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual
      hd1 m
  have h2 : δ ^ 5 / (orderOf (T m) : k)
      = (∑ x, d x ^ 2) ^ 2 * d m / (orderOf (T m) : k) * (δ / d m) := by
    have hm := hd m
    rw [← hδ]
    field_simp
  rw [h2]
  exact hint.mul h1

end ModularData
