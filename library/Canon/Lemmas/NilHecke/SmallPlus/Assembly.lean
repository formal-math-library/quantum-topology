import Canon.Lemmas.NilHecke.SmallPlus.DividedPower
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Assembling the divided powers

Modules `K n`, free on `P n` for `n < p` and zero afterwards, add up to `R[X] / (X ^ p)` with
`P n` going to the divided powers of the root. The coproduct
`x ↦ x ⊗ 1 + 1 ⊗ x` respects the products of divided powers for the product on tensors twisted by
`q ^ (-2 |x₂| |y₁|)`.
-/

namespace NilHecke.SmallPlus

open Finset DirectSum TensorProduct

variable {R : Type*} [CommRing R] {q : Rˣ} {p : ℕ} (hp : p.Prime)
  (hq : ∑ i ∈ range p, ((q : R) ^ 2) ^ i = 0)

section Twisted

variable {A : Type*} [Ring A] [Algebra R A]

include hp hq in
/-- The twisted product of the convolutions of `a` and of `b` is a multiple of the convolution of
`a + b`. -/
theorem convolution_mul {x y : A} (hx : x ^ p = 0) (hy : y ^ p = 0)
    (h : y * x = ((q⁻¹ ^ 2 : Rˣ) : R) • (x * y)) {a b : ℕ} (ha : a < p) (hb : b < p) {c : R}
    (hc : c * symFact q a * symFact q b = symFact q (a + b)) :
    convolution q x y a * convolution q x y b = c • convolution q x y (a + b) := by
  rw [← dividedPower_add hp hq hx hy h ha, ← dividedPower_add hp hq hx hy h hb]
  have hs := add_pow_eq_zero hp hq hx hy h
  rcases Nat.lt_or_ge (a + b) p with hab | hab
  · rw [← dividedPower_add hp hq hx hy h hab, dividedPower_mul hp hq hs hc]
  · rw [dividedPower_mul_eq_zero hs hab, eq_zero_of_mul_symFact hp hq ha hb hab hc, zero_smul]

include hp hq in
/-- The sums `∑ q ^ (-i j) x^(i) ⊗ x^(j)` multiply like divided powers for the product on tensors
twisted by `q ^ (-2 |x₂| |y₁|)`. -/
theorem sum_twisted_mul {x : A} (hx : x ^ p = 0) {a b : ℕ} (ha : a < p) (hb : b < p) {c : R}
    (hc : c * symFact q a * symFact q b = symFact q (a + b)) :
    ∑ i ∈ antidiagonal a, ∑ j ∈ antidiagonal b,
      (((q ^ (-((i.1 : ℤ) * i.2)) : Rˣ) : R) * ((q ^ (-((j.1 : ℤ) * j.2)) : Rˣ) : R) *
        ((q ^ (-2 * (i.2 : ℤ) * j.1) : Rˣ) : R)) •
        ((dividedPower q x i.1 * dividedPower q x j.1) ⊗ₜ[R]
          (dividedPower q x i.2 * dividedPower q x j.2)) =
      c • ∑ n ∈ antidiagonal (a + b), ((q ^ (-((n.1 : ℤ) * n.2)) : Rˣ) : R) •
        (dividedPower q x n.1 ⊗ₜ[R] dividedPower q x n.2) := by
  set z : R := ((q⁻¹ ^ 2 : Rˣ) : R) with hz
  let X : Module.End R (ℕ →₀ A ⊗[R] A) := Finsupp.lsum R fun m =>
    (Finsupp.lsingle (R := R) (M := A ⊗[R] A) (m + 1)).comp (LinearMap.mulLeft R (x ⊗ₜ[R] 1))
  let Y : Module.End R (ℕ →₀ A ⊗[R] A) := Finsupp.lsum R fun m =>
    z ^ m • (Finsupp.lsingle (R := R) (M := A ⊗[R] A) m).comp
      (LinearMap.mulLeft R ((1 : A) ⊗ₜ[R] x))
  have hX : ∀ m t, X (Finsupp.single m t) = Finsupp.single (m + 1) (x ⊗ₜ[R] 1 * t) := by
    intro m t
    simp [X]
  have hY : ∀ m t, Y (Finsupp.single m t) =
      z ^ m • Finsupp.single m ((1 : A) ⊗ₜ[R] x * t) := by
    intro m t
    simp [Y]
  have hXpow : ∀ i m t, (X ^ i) (Finsupp.single m t) =
      Finsupp.single (m + i) ((x ^ i) ⊗ₜ[R] 1 * t) := by
    intro i
    induction i with
    | zero => simp [← Algebra.TensorProduct.one_def]
    | succ i ih =>
      intro m t
      rw [pow_succ', Module.End.mul_apply, ih, hX, ← mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← pow_succ', add_assoc]
  have hYpow : ∀ j m t, (Y ^ j) (Finsupp.single m t) =
      (z ^ m) ^ j • Finsupp.single m ((1 : A) ⊗ₜ[R] (x ^ j) * t) := by
    intro j
    induction j with
    | zero => simp [← Algebra.TensorProduct.one_def]
    | succ j ih =>
      intro m t
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hY, ← mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← pow_succ', smul_smul, ← pow_succ]
  have hXp : X ^ p = 0 := Finsupp.lhom_ext fun m t => by simp [hXpow, hx]
  have hYp : Y ^ p = 0 := Finsupp.lhom_ext fun m t => by simp [hYpow, hx]
  have hYX : Y * X = z • (X * Y) := Finsupp.lhom_ext fun m t => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, hX, hY, map_smul, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, smul_smul, ← pow_succ']
  have hconv : ∀ n m t, convolution q X Y n (Finsupp.single m t) = ∑ ij ∈ antidiagonal n,
      (((q ^ (-((ij.1 : ℤ) * ij.2)) : Rˣ) : R) * (z ^ m) ^ ij.2) • Finsupp.single (m + ij.1)
        (dividedPower q x ij.1 ⊗ₜ[R] dividedPower q x ij.2 * t) := by
    intro n m t
    simp only [convolution, dividedPower, LinearMap.sum_apply, LinearMap.smul_apply,
      Module.End.mul_apply, hXpow, hYpow, map_smul, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← smul_tmul', tmul_smul,
      smul_mul_assoc, ← Finsupp.smul_single, smul_smul]
    refine sum_congr rfl fun ij _ => ?_
    congr 1
    ring
  have h := congrArg (fun f : Module.End R (ℕ →₀ A ⊗[R] A) =>
      Finsupp.lsum R (fun _ => (LinearMap.id : A ⊗[R] A →ₗ[R] A ⊗[R] A)) (f (Finsupp.single 0 1)))
    (convolution_mul hp hq hXp hYp hYX ha hb hc)
  simp only [Module.End.mul_apply, LinearMap.smul_apply, hconv, map_sum, map_smul,
    Finsupp.lsum_single, LinearMap.id_apply, pow_zero, one_pow, mul_one, zero_add, smul_sum,
    smul_smul, Algebra.TensorProduct.tmul_mul_tmul] at h
  rw [sum_comm] at h
  simp only [smul_sum, smul_smul]
  refine Eq.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_) h
  congr 1
  rw [hz, ← pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul,
    ← Units.val_mul, ← Units.val_mul]
  congr 1
  rw [← pow_mul, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add, ← zpow_add,
    ← zpow_add]
  congr 1
  push_cast
  ring

end Twisted

section Family

variable {K : ℕ → Type*} [∀ n, AddCommGroup (K n)] [∀ n, Module R (K n)] (P : ∀ n, K n)
  (hfree : ∀ n < p, Function.Bijective fun c : R => c • P n)
  (hzero : ∀ n, p ≤ n → Subsingleton (K n))

open Polynomial in
include hp hq hfree hzero in
/-- Modules free on `P n` for `n < p` and zero afterwards add up to `R[X] / (X ^ p)`, with `P n`
going to the divided powers of the root. -/
theorem exists_linearEquiv_family [Nontrivial R] :
    ∃ e : (⨁ n, K n) ≃ₗ[R] AdjoinRoot (X ^ p : R[X]),
      ∀ n < p, e (lof R ℕ K n (P n)) = dividedPower q (AdjoinRoot.root (X ^ p : R[X])) n := by
  obtain ⟨b, hb⟩ := exists_basis_dividedPower (R := R) hp hq
  let f : ∀ n, K n →ₗ[R] AdjoinRoot (X ^ p : R[X]) := fun n =>
    if h : n < p then (LinearMap.toSpanSingleton R _ (b ⟨n, h⟩)).comp
      (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ (P n))
        (hfree n h)).symm.toLinearMap
    else 0
  let φ := DirectSum.toModule R ℕ _ f
  let ψ : AdjoinRoot (X ^ p : R[X]) →ₗ[R] ⨁ n, K n :=
    b.constr R fun i => lof R ℕ K i (P i)
  have hφ : ∀ n (h : n < p), φ (lof R ℕ K n (P n)) = b ⟨n, h⟩ := by
    intro n h
    have h1 : (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ (P n))
        (hfree n h)).symm (P n) = 1 :=
      (LinearEquiv.symm_apply_eq _).2 (one_smul R (P n)).symm
    simp [φ, f, h, h1]
  have h₁ : φ.comp ψ = LinearMap.id := b.ext fun i => by simp [ψ, hφ i i.isLt]
  have h₂ : ψ.comp φ = LinearMap.id := by
    refine DirectSum.linearMap_ext R fun n => LinearMap.ext fun v => ?_
    rcases Nat.lt_or_ge n p with h | h
    · obtain ⟨r, rfl⟩ := (hfree n h).2 v
      simp [ψ, hφ n h]
    · have := hzero n h
      simp [Subsingleton.elim v 0]
  exact ⟨LinearEquiv.ofLinearMap φ ψ h₁ h₂, fun n h => (hφ n h).trans (hb _)⟩

variable {P} (mul : ∀ a b, K a →ₗ[R] K b →ₗ[R] K (a + b))
  (hmul : ∀ a b, a + b < p →
    (symFact q a * symFact q b) • mul a b (P a) (P b) = symFact q (a + b) • P (a + b))

variable {A : Type*} [Ring A] [Algebra R A] {x : A} (hx : x ^ p = 0)
  (φ : (⨁ n, K n) →ₗ[R] A)
  (hφ : ∀ n < p, φ (lof R ℕ K n (P n)) = dividedPower q x n)

end Family

end NilHecke.SmallPlus
