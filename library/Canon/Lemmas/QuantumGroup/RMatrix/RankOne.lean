/-
The rank-one computations behind the quasi-R-matrix: a quantum `sl₂`-triple in two commuting
copies of an algebra.
-/
import Canon.Lemmas.QuantumGroup.PBW.Strings

/-!
# Rank-one computations for the quasi-R-matrix

Let `x`, `f`, `K`, `K'` be a quantum `sl₂`-triple in an algebra `A` (`x f - f x = c (K - K')`,
`K f = p' f K`, `K' f = p f K'`, `p p' = 1`), and let `ι₁`, `ι₂` be two algebra maps from `A`
to an algebra `B` whose images commute, for instance the two inclusions of `A` in `A ⊗ A`, in
either order.  For scalars `a n` with `a n = a (n + 1) c (1 + p' + ⋯ + p' ^ n)` the elements
`t n = a n • ι₁ (x ^ n) * ι₂ (f ^ n)`, the terms of the `q`-exponential of `ι₁ x * ι₂ f`,
satisfy

`ι₂ x * t (n + 1) + ι₁ x * ι₂ K' * t n = t (n + 1) * ι₂ x + t n * (ι₁ x * ι₂ K)`

(`rankOne_intertwine`): this is the relation `Δ̄(x) Θ = Θ Δ(x)` for the rank-one
quasi-R-matrix `Θ = ∑ t n`, coefficient by coefficient.  The same statement for the triple
`f`, `x`, `K'`, `K` and the maps in the other order is the relation for `f`.

The remaining lemmas transport strings through such relations: the string of `ι₂ z` under
`ι₁ x * ι₂ K + ι₂ x` is the image of the string of `z` (`IsString.qString_add_map`), the
string of `ι₁ z * ι₂ L` under `ι₁ x * ι₂ K' + ι₂ x` is `ι₁ s_m * ι₂ (K' ^ m L)`
(`IsString.qString_add_mul`), and strings are intertwined by an element that intertwines
their generators (`qString_mul_eq_mul_qString`).
-/

namespace QuantumGroup

open Finset

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- The commutator of `x` with `f ^ (n + 1)` in a quantum `sl₂`-triple, weighted by the
coefficients of the `q`-exponential: `a (n + 1) • [x, f ^ (n + 1)] = a n • (f ^ n K - K' f ^ n)`
when `a n = a (n + 1) c (1 + p' + ⋯ + p' ^ n)`. -/
theorem smul_mul_pow_succ_sub {x f K K' : A} {p p' c : k} (hp : p * p' = 1)
    (hxf : x * f = f * x + c • (K - K')) (hKf : K * f = p' • (f * K))
    (hK'f : K' * f = p • (f * K')) {a : ℕ → k}
    (ha : ∀ n, a n = a (n + 1) * (c * ∑ l ∈ range (n + 1), p' ^ l)) (n : ℕ) :
    a (n + 1) • (x * f ^ (n + 1) - f ^ (n + 1) * x) = a n • (f ^ n * K - K' * f ^ n) := by
  have h1 := mul_pow_succ_of_commutator hxf hKf hK'f n
  have h2 := mul_pow_of_mul_eq_smul hK'f n
  have h3 : p ^ n * ∑ l ∈ range (n + 1), p' ^ l = ∑ l ∈ range (n + 1), p ^ l := by
    rw [sum_pow_eq_pow_mul_sum hp n, ← mul_assoc, ← mul_pow, hp, one_pow, one_mul]
  rw [h1, add_sub_cancel_left, h2, ha n, ← h3]
  simp only [mul_sub, mul_smul_comm, smul_sub, smul_smul]
  rw [mul_right_comm (a (n + 1)) _ (p ^ n), mul_assoc (a (n + 1)) (p ^ n), mul_left_comm (p ^ n)]

variable {B : Type*} [Ring B] [Algebra k B]

/-- **The rank-one intertwining relation, coefficient by coefficient.**  For a quantum
`sl₂`-triple `x`, `f`, `K`, `K'` in `A` and two algebra maps `ι₁`, `ι₂ : A → B` with commuting
images, the terms `t n = a n • ι₁ (x ^ n) * ι₂ (f ^ n)` of the `q`-exponential of
`ι₁ x * ι₂ f` satisfy
`ι₂ x * t (n + 1) + ι₁ x * ι₂ K' * t n = t (n + 1) * ι₂ x + t n * (ι₁ x * ι₂ K)`. -/
theorem rankOne_intertwine (ι₁ ι₂ : A →ₐ[k] B) (hc : ∀ a b, ι₁ a * ι₂ b = ι₂ b * ι₁ a)
    {x f K K' : A} {p p' c : k} (hp : p * p' = 1)
    (hxf : x * f = f * x + c • (K - K')) (hKf : K * f = p' • (f * K))
    (hK'f : K' * f = p • (f * K')) {a : ℕ → k}
    (ha : ∀ n, a n = a (n + 1) * (c * ∑ l ∈ range (n + 1), p' ^ l)) (n : ℕ) :
    ι₂ x * (a (n + 1) • (ι₁ (x ^ (n + 1)) * ι₂ (f ^ (n + 1)))) +
        ι₁ x * ι₂ K' * (a n • (ι₁ (x ^ n) * ι₂ (f ^ n))) =
      a (n + 1) • (ι₁ (x ^ (n + 1)) * ι₂ (f ^ (n + 1))) * ι₂ x +
        a n • (ι₁ (x ^ n) * ι₂ (f ^ n)) * (ι₁ x * ι₂ K) := by
  have key := congrArg (fun y => ι₁ (x ^ (n + 1)) * ι₂ y)
    (smul_mul_pow_succ_sub hp hxf hKf hK'f ha n)
  simp only [map_smul, map_sub, mul_sub, mul_smul_comm, smul_sub] at key
  have e1 : ι₂ x * (a (n + 1) • (ι₁ (x ^ (n + 1)) * ι₂ (f ^ (n + 1)))) =
      a (n + 1) • (ι₁ (x ^ (n + 1)) * ι₂ (x * f ^ (n + 1))) := by
    rw [mul_smul_comm, ← mul_assoc, ← hc, mul_assoc, ← map_mul]
  have e2 : ι₁ x * ι₂ K' * (a n • (ι₁ (x ^ n) * ι₂ (f ^ n))) =
      a n • (ι₁ (x ^ (n + 1)) * ι₂ (K' * f ^ n)) := by
    rw [mul_smul_comm, mul_assoc, ← mul_assoc (ι₂ K'), ← hc, mul_assoc, ← map_mul,
      ← mul_assoc, ← map_mul, ← pow_succ']
  have e3 : a (n + 1) • (ι₁ (x ^ (n + 1)) * ι₂ (f ^ (n + 1))) * ι₂ x =
      a (n + 1) • (ι₁ (x ^ (n + 1)) * ι₂ (f ^ (n + 1) * x)) := by
    rw [smul_mul_assoc, mul_assoc, ← map_mul]
  have e4 : a n • (ι₁ (x ^ n) * ι₂ (f ^ n)) * (ι₁ x * ι₂ K) =
      a n • (ι₁ (x ^ (n + 1)) * ι₂ (f ^ n * K)) := by
    rw [smul_mul_assoc, mul_assoc, ← mul_assoc (ι₂ (f ^ n)), ← hc, mul_assoc, ← map_mul,
      ← mul_assoc, ← map_mul, ← pow_succ]
  rw [e1, e2, e3, e4]
  rw [sub_eq_sub_iff_add_eq_add] at key
  rw [key, add_comm]

/-- Strings are intertwined by an element that intertwines their generators: if
`X Ψ = Ψ X'` and `Z Ψ = Ψ Z'` then `s_m(X, Z) Ψ = Ψ s_m(X', Z')`. -/
theorem qString_mul_eq_mul_qString {X X' Z Z' Ψ : B} (hX : X * Ψ = Ψ * X')
    (hZ : Z * Ψ = Ψ * Z') (ρ p : k) (m : ℕ) :
    qString ρ p X Z m * Ψ = Ψ * qString ρ p X' Z' m := by
  induction m with
  | zero => exact hZ
  | succ m ih =>
    have h1 : X * qString ρ p X Z m * Ψ = Ψ * (X' * qString ρ p X' Z' m) := by
      rw [mul_assoc, ih, ← mul_assoc, hX, mul_assoc]
    have h2 : qString ρ p X Z m * X * Ψ = Ψ * (qString ρ p X' Z' m * X') := by
      rw [mul_assoc, hX, ← mul_assoc, ih, mul_assoc]
    rw [qString_succ, qString_succ, sub_mul, smul_mul_assoc, h1, h2, mul_sub, mul_smul_comm]

namespace IsString

variable {p p' ρ ρ' c : k} {x f K K' z : A}

/-- The string of `ι₂ z` under `ι₁ x * ι₂ K + ι₂ x` is the image under `ι₂` of the string of
`z` under `x`, for two algebra maps `ι₁`, `ι₂` with commuting images. -/
theorem qString_add_map (h : IsString p p' ρ ρ' c x f K K' z) (ι₁ ι₂ : A →ₐ[k] B)
    (hc : ∀ a b, ι₁ a * ι₂ b = ι₂ b * ι₁ a) (m : ℕ) :
    qString ρ p (ι₁ x * ι₂ K + ι₂ x) (ι₂ z) m = ι₂ (qString ρ p x z m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : ι₁ x * ι₂ K * ι₂ (qString ρ p x z m) =
        (ρ * p ^ m) • (ι₂ (qString ρ p x z m) * (ι₁ x * ι₂ K)) := by
      rw [mul_assoc, ← map_mul, h.K_mul_qString m, map_smul, mul_smul_comm, map_mul,
        ← mul_assoc, hc, mul_assoc]
    rw [qString_succ, ih, qString_succ, map_sub, map_smul, map_mul, map_mul, add_mul, mul_add,
      e, smul_add]
    abel

/-- The string of `ι₁ z * ι₂ L` under `ι₁ x * ι₂ K' + ι₂ x` is `ι₁ s_m * ι₂ (K' ^ m L)`, where
`s_m` is the string of `z` under `x`, when `L x = ρ' x L` and `L` commutes with `K'`. -/
theorem qString_add_mul (h : IsString p p' ρ ρ' c x f K K' z) (ι₁ ι₂ : A →ₐ[k] B)
    (hc : ∀ a b, ι₁ a * ι₂ b = ι₂ b * ι₁ a) {L : A} (hLx : L * x = ρ' • (x * L))
    (hK'L : K' * L = L * K') (m : ℕ) :
    qString ρ p (ι₁ x * ι₂ K' + ι₂ x) (ι₁ z * ι₂ L) m =
      ι₁ (qString ρ p x z m) * ι₂ (K' ^ m * L) := by
  induction m with
  | zero => rw [qString_zero, qString_zero, pow_zero, one_mul]
  | succ m ih =>
    have hLK : ∀ n : ℕ, L * K' ^ n = K' ^ n * L := fun n => by
      induction n with
      | zero => rw [pow_zero, mul_one, one_mul]
      | succ n ihn => rw [pow_succ, ← mul_assoc, ihn, mul_assoc, ← hK'L, ← mul_assoc]
    have e1 : K' ^ m * L * x = (ρ' * p' ^ m) • (x * (K' ^ m * L)) := by
      rw [mul_assoc, hLx, mul_smul_comm, ← mul_assoc, pow_mul_of_mul_eq_smulB h.K'_x m,
        smul_mul_assoc, smul_smul, mul_assoc]
    have e2 : K' ^ m * L * K' = K' ^ (m + 1) * L := by
      rw [mul_assoc, ← hK'L, ← mul_assoc, ← pow_succ]
    have e3 : K' * (K' ^ m * L) = K' ^ (m + 1) * L := by rw [← mul_assoc, ← pow_succ']
    have e4 : (ρ * p ^ m) * (ρ' * p' ^ m) = 1 := by
      rw [mul_mul_mul_comm, h.ρ_mul, ← mul_pow, h.p_mul, one_pow, one_mul]
    have t1 : ι₁ x * ι₂ K' * (ι₁ (qString ρ p x z m) * ι₂ (K' ^ m * L)) =
        ι₁ (x * qString ρ p x z m) * ι₂ (K' ^ (m + 1) * L) := by
      rw [mul_assoc, ← mul_assoc (ι₂ K'), ← hc, mul_assoc, ← map_mul, ← mul_assoc, ← map_mul,
        e3]
    have t2 : ι₂ x * (ι₁ (qString ρ p x z m) * ι₂ (K' ^ m * L)) =
        ι₁ (qString ρ p x z m) * ι₂ (x * (K' ^ m * L)) := by
      rw [← mul_assoc, ← hc, mul_assoc, ← map_mul]
    have t3 : ι₁ (qString ρ p x z m) * ι₂ (K' ^ m * L) * (ι₁ x * ι₂ K') =
        ι₁ (qString ρ p x z m * x) * ι₂ (K' ^ (m + 1) * L) := by
      rw [mul_assoc, ← mul_assoc (ι₂ (K' ^ m * L)), ← hc, mul_assoc, ← map_mul, ← mul_assoc,
        ← map_mul, e2]
    have t4 : ι₁ (qString ρ p x z m) * ι₂ (K' ^ m * L) * ι₂ x =
        (ρ' * p' ^ m) • (ι₁ (qString ρ p x z m) * ι₂ (x * (K' ^ m * L))) := by
      rw [mul_assoc, ← map_mul, e1, map_smul, mul_smul_comm]
    rw [qString_succ, ih, add_mul, mul_add, t1, t2, t3, t4, smul_add, smul_smul, e4, one_smul,
      qString_succ, map_sub, map_smul, sub_mul, smul_mul_assoc]
    abel

/-- If the string of `z` under `x` stops after `r` steps, its last element commutes with `x` up
to the scalar `ρ' p' ^ r`. -/
theorem qString_mul_of_succ_eq_zero (h : IsString p p' ρ ρ' c x f K K' z) {r : ℕ}
    (hr : qString ρ p x z (r + 1) = 0) :
    qString ρ p x z r * x = (ρ' * p' ^ r) • (x * qString ρ p x z r) := by
  rw [qString_succ, sub_eq_zero] at hr
  rw [hr, smul_smul, mul_mul_mul_comm, mul_comm ρ' ρ, h.ρ_mul, ← mul_pow, mul_comm p' p,
    h.p_mul, one_pow, one_mul, one_smul]

end IsString

/-- If `κ` commutes with `f` up to `p` and `L` commutes with `f` up to `ρ`, then `κ ^ m * L`
commutes with `f` up to `ρ p ^ m`. -/
theorem pow_mul_mul_of_mul_eq_smul {κ L f : A} {p ρ : k} (hκ : κ * f = p • (f * κ))
    (hL : L * f = ρ • (f * L)) (m : ℕ) :
    κ ^ m * L * f = (ρ * p ^ m) • (f * (κ ^ m * L)) := by
  rw [mul_assoc, hL, mul_smul_comm, ← mul_assoc, pow_mul_of_mul_eq_smulB hκ m, smul_mul_assoc,
    smul_smul, mul_assoc]

end QuantumGroup
