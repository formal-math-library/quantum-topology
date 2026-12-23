/-
Primitive and decomposable elements of a commutative cocommutative graded bialgebra.
-/
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Primitive and decomposable elements in each degree

Let `A` be a commutative cocommutative bialgebra over a field of characteristic zero with a
family `𝒜` of submodules that is closed under products by adding degrees, and suppose that for
`n ≥ 1` the coproduct of an element `x` of degree `n` is `x ⊗ 1 + 1 ⊗ x` plus tensors of elements
of positive degrees with sum `n`. Then every such `x` is, in exactly one way, the sum of a
primitive element and a decomposable one.

The proof uses the endomorphism `Ψ = μ ∘ Δ`, a morphism of algebras and of coalgebras. On a
product of `a` elements of positive degree it is multiplication by `2 ^ a` up to products of
more factors, so its eigenvectors of eigenvalue `2` in positive degree are the primitive
elements, and they form a complement of the products of at least two factors.

## Main results

* `Bialgebra.primitive_sup_posPower_two`: primitive and decomposable elements of degree `n`
  span the part of degree `n`.
* `Bialgebra.disjoint_primitive_posPower_two`: no non-zero decomposable element is primitive.
-/

noncomputable section

open scoped TensorProduct
open Coalgebra

namespace Bialgebra

variable {K A : Type*} [Field K] [CommRing A] [Bialgebra K A] (𝒜 : ℕ → Submodule K A)

/-- The span of the products of `a` elements of positive degrees with sum `n`. -/
def posPower : ℕ → ℕ → Submodule K A
  | 0, n => if n = 0 then 1 else ⊥
  | a + 1, n => ⨆ i ∈ Finset.Icc 1 n, 𝒜 i * posPower a (n - i)

/-- The span of the tensors `y ⊗ z` of a product of `p ≥ 1` factors and a product of `q ≥ 1`
factors of positive degrees, `a ≤ p + q`, with total degree `n`. -/
def posTensor (a n : ℕ) : Submodule K (A ⊗[K] A) :=
  Submodule.span K {t | ∃ p q i j y z, 1 ≤ p ∧ 1 ≤ q ∧ a ≤ p + q ∧ i + j = n ∧
    y ∈ posPower 𝒜 p i ∧ z ∈ posPower 𝒜 q j ∧ y ⊗ₜ[K] z = t}

variable (K A) in
/-- The endomorphism `μ ∘ Δ` of a commutative bialgebra. -/
def doubling : A →ₐ[K] A :=
  (Algebra.TensorProduct.lmul' K).comp (Bialgebra.comulAlgHom K A)

/-- A product of more factors than the degree is zero. -/
theorem posPower_eq_bot : ∀ {a n : ℕ}, n < a → posPower 𝒜 a n = ⊥
  | 0, n, h => absurd h (Nat.not_lt_zero n)
  | a + 1, n, h => by
    refine iSup₂_eq_bot.2 fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [posPower_eq_bot (a := a) (by omega), Submodule.mul_bot]

/-- A product of an element of positive degree and a product of `a` factors has `a + 1`
factors. -/
theorem mul_mem_posPower_succ {a i j : ℕ} (hi : 1 ≤ i) {y z : A} (hy : y ∈ 𝒜 i)
    (hz : z ∈ posPower 𝒜 a j) : y * z ∈ posPower 𝒜 (a + 1) (i + j) := by
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem
    (Finset.mem_Icc.2 ⟨hi, Nat.le_add_right i j⟩) ?_)
  rw [Nat.add_sub_cancel_left]
  exact Submodule.mul_mem_mul hy hz

/-- To prove a linear property of the products of `a + 1` factors it is enough to prove it for
an element of positive degree times a product of `a` factors. -/
theorem posPower_succ_le {a n : ℕ} {S : Submodule K A}
    (h : ∀ i j y z, 1 ≤ i → i + j = n → y ∈ 𝒜 i → z ∈ posPower 𝒜 a j → y * z ∈ S) :
    posPower 𝒜 (a + 1) n ≤ S := by
  refine iSup₂_le fun i hi => Submodule.mul_le.2 fun y hy z hz => ?_
  rw [Finset.mem_Icc] at hi
  exact h i (n - i) y z hi.1 (by omega) hy hz

/-- In positive degree the products of one factor are the whole part of that degree. -/
theorem posPower_one {n : ℕ} (hn : 1 ≤ n) : posPower 𝒜 1 n = 𝒜 n := by
  refine le_antisymm (posPower_succ_le 𝒜 fun i j y z _ hij hy hz => ?_) fun y hy => ?_
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [posPower, if_pos] at hz
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hz
      rw [add_zero] at hij
      subst hij
      rw [mul_comm, ← Algebra.smul_def]
      exact (𝒜 i).smul_mem c hy
    · simp only [posPower, if_neg hj.ne', Submodule.mem_bot] at hz
      simp [hz]
  · have h := mul_mem_posPower_succ 𝒜 hn hy (j := 0) (z := (1 : A)) (a := 0)
      (by simp only [posPower, if_pos]; exact Submodule.one_le.1 le_rfl)
    rwa [mul_one, add_zero] at h

/-- Products of products have the sum of the numbers of factors. -/
theorem posPower_mul_le : ∀ {a b i j : ℕ},
    posPower 𝒜 a i * posPower 𝒜 b j ≤ posPower 𝒜 (a + b) (i + j)
  | 0, b, i, j => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [posPower]
    · simp [posPower, hi.ne']
  | a + 1, b, i, j => by
    refine Submodule.mul_le.2 fun x hx z hz => ?_
    refine (posPower_succ_le 𝒜 (S := (posPower 𝒜 (a + 1 + b) (i + j)).comap
      (LinearMap.mulRight K z)) fun k l y w hk hkl hy hw => ?_) hx
    rw [Submodule.mem_comap, LinearMap.mulRight_apply, mul_assoc, Nat.succ_add a b, ← hkl,
      add_assoc]
    exact mul_mem_posPower_succ 𝒜 hk hy (posPower_mul_le (Submodule.mul_mem_mul hw hz))

/-- A tensor of more factors than the degree is zero. -/
theorem posTensor_eq_bot {a n : ℕ} (h : n < a) : posTensor 𝒜 a n = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨p, q, i, j, y, z, -, -, ha, hij, hy, hz, rfl⟩
  rcases Nat.lt_or_ge i p with hp | hp
  · rw [posPower_eq_bot 𝒜 hp, Submodule.mem_bot] at hy
    simp [hy]
  · rw [posPower_eq_bot 𝒜 (show j < q by omega), Submodule.mem_bot] at hz
    simp [hz]

/-- `2 ^ a` differs from two for `a ≥ 2`. -/
theorem two_pow_sub_two_ne_zero [CharZero K] {a : ℕ} (ha : 2 ≤ a) : (2 : K) ^ a - 2 ≠ 0 := by
  have h1 : 2 < 2 ^ a :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (n := 2) (by norm_num) ha)
  rw [sub_ne_zero]
  exact_mod_cast h1.ne'

section Graded

variable [SetLike.GradedMonoid 𝒜]

/-- Products of more factors are products of fewer factors. -/
theorem posPower_succ_le_posPower : ∀ {a n : ℕ}, 1 ≤ a → posPower 𝒜 (a + 1) n ≤ posPower 𝒜 a n
  | 0, _, h => absurd h (by omega)
  | 1, n, _ => by
    refine posPower_succ_le 𝒜 fun i j y z hi hij hy hz => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [posPower_eq_bot 𝒜 Nat.zero_lt_one, Submodule.mem_bot] at hz
      simp [hz]
    · rw [posPower_one 𝒜 hj] at hz
      rw [posPower_one 𝒜 (by omega), ← hij]
      exact SetLike.GradedMul.mul_mem hy hz
  | a + 2, n, _ => posPower_succ_le 𝒜 fun i j y z hi hij hy hz => hij ▸
      mul_mem_posPower_succ 𝒜 hi hy (posPower_succ_le_posPower (a := a + 1) (by omega) hz)

/-- The products of `b` factors are among those of `a` factors for `1 ≤ a ≤ b`. -/
theorem posPower_anti {a b n : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    posPower 𝒜 b n ≤ posPower 𝒜 a n := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => exact (posPower_succ_le_posPower 𝒜 (by omega)).trans ih

variable (hΔ : ∀ n, 1 ≤ n → ∀ x ∈ 𝒜 n,
  comul (R := K) x - x ⊗ₜ[K] 1 - 1 ⊗ₜ[K] x ∈ posTensor 𝒜 2 n)
include hΔ

/-- On a product of `a` factors `μ ∘ Δ` is multiplication by `2 ^ a` up to products of more
factors. -/
theorem doubling_sub_mem_posPower : ∀ {a n : ℕ} {x : A}, 1 ≤ a → x ∈ posPower 𝒜 a n →
    doubling K A x - (2 : K) ^ a • x ∈ posPower 𝒜 (a + 1) n
  | 0, _, _, h, _ => absurd h (by omega)
  | 1, n, x, _, hx => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [posPower_eq_bot 𝒜 Nat.zero_lt_one, Submodule.mem_bot] at hx
      simp [hx]
    · rw [posPower_one 𝒜 hn] at hx
      have h : ∀ t ∈ posTensor 𝒜 2 n, LinearMap.mul' K A t ∈ posPower 𝒜 2 n := by
        refine fun t ht => (Submodule.span_le (p := (posPower 𝒜 2 n).comap _)).2 ?_ ht
        rintro _ ⟨p, q, i, j, y, z, hp, hq, hpq, hij, hy, hz, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mul'_apply, ← hij]
        exact posPower_anti 𝒜 (by omega) hpq
          (posPower_mul_le 𝒜 (Submodule.mul_mem_mul hy hz))
      have h1 := h _ (hΔ n hn x hx)
      rw [map_sub, map_sub, LinearMap.mul'_apply, LinearMap.mul'_apply, mul_one, one_mul,
        sub_sub, ← two_smul K x, pow_one] at *
      exact h1
  | a + 2, n, x, _, hx => by
    refine (posPower_succ_le 𝒜 (S := (posPower 𝒜 (a + 3) n).comap
      ((doubling K A).toLinearMap - (2 : K) ^ (a + 2) • LinearMap.id))
      fun i j y z hi hij hy hz => ?_) hx
    show doubling K A (y * z) - (2 : K) ^ (a + 2) • (y * z) ∈ posPower 𝒜 (a + 3) n
    have hy' := doubling_sub_mem_posPower (a := 1) le_rfl (by rwa [posPower_one 𝒜 hi])
    have hz' := doubling_sub_mem_posPower (a := a + 1) (by omega) hz
    have e : doubling K A (y * z) - (2 : K) ^ (a + 2) • (y * z)
        = (doubling K A y - (2 : K) ^ 1 • y) * doubling K A z
          + ((2 : K) ^ 1 • y) * (doubling K A z - (2 : K) ^ (a + 1) • z) := by
      simp only [map_mul, pow_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
      match_scalars <;> ring1
    have hzd : doubling K A z ∈ posPower 𝒜 (a + 1) j := by
      have := add_mem (posPower_succ_le_posPower 𝒜 (by omega) hz')
        ((posPower 𝒜 (a + 1) j).smul_mem ((2 : K) ^ (a + 1)) hz)
      rwa [sub_add_cancel] at this
    rw [e, ← hij]
    refine add_mem ?_ (mul_mem_posPower_succ 𝒜 hi ((𝒜 i).smul_mem _ hy) hz')
    have := posPower_mul_le 𝒜 (Submodule.mul_mem_mul hy' hzd)
    rwa [show 1 + 1 + (a + 1) = a + 3 by omega] at this

/-- `μ ∘ Δ` preserves the products of `a` factors. -/
theorem doubling_mem_posPower {a n : ℕ} {x : A} (ha : 1 ≤ a) (hx : x ∈ posPower 𝒜 a n) :
    doubling K A x ∈ posPower 𝒜 a n := by
  have := add_mem (posPower_succ_le_posPower 𝒜 ha (doubling_sub_mem_posPower 𝒜 hΔ ha hx))
    ((posPower 𝒜 a n).smul_mem ((2 : K) ^ a) hx)
  rwa [sub_add_cancel] at this

/-- `Ψ ⊗ Ψ` is multiplication by `2 ^ a` on the tensors of `a` factors up to tensors of more
factors. -/
theorem map_doubling_sub_mem_posTensor {a n : ℕ} {t : A ⊗[K] A} (ht : t ∈ posTensor 𝒜 a n) :
    _root_.TensorProduct.map (doubling K A).toLinearMap (doubling K A).toLinearMap t - (2 : K) ^ a • t
      ∈ posTensor 𝒜 (a + 1) n := by
  refine (Submodule.span_le (p := (posTensor 𝒜 (a + 1) n).comap
    (_root_.TensorProduct.map (doubling K A).toLinearMap (doubling K A).toLinearMap
      - (2 : K) ^ a • LinearMap.id))).2 ?_ ht
  rintro _ ⟨p, q, i, j, y, z, hp, hq, ha, hij, hy, hz, rfl⟩
  show doubling K A y ⊗ₜ[K] doubling K A z - (2 : K) ^ a • (y ⊗ₜ[K] z) ∈ posTensor 𝒜 (a + 1) n
  rcases lt_or_eq_of_le ha with h | h
  · refine sub_mem (Submodule.subset_span ⟨p, q, i, j, _, _, hp, hq, h, hij,
      doubling_mem_posPower 𝒜 hΔ hp hy, doubling_mem_posPower 𝒜 hΔ hq hz, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, q, i, j, y, z, hp, hq, h, hij, hy, hz,
        rfl⟩))
  · have hy' := doubling_sub_mem_posPower 𝒜 hΔ hp hy
    have hz' := doubling_sub_mem_posPower 𝒜 hΔ hq hz
    have e : doubling K A y ⊗ₜ[K] doubling K A z - (2 : K) ^ a • (y ⊗ₜ[K] z)
        = (doubling K A y - (2 : K) ^ p • y) ⊗ₜ[K] doubling K A z
          + ((2 : K) ^ p • y) ⊗ₜ[K] (doubling K A z - (2 : K) ^ q • z) := by
      simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_smul]
      rw [← pow_add, h]
      module
    rw [e]
    exact add_mem
      (Submodule.subset_span ⟨p + 1, q, i, j, _, _, by omega, hq, by omega, hij, hy',
        doubling_mem_posPower 𝒜 hΔ hq hz, rfl⟩)
      (Submodule.subset_span ⟨p, q + 1, i, j, _, _, hp, by omega, by omega, hij,
        (posPower 𝒜 p i).smul_mem _ hy, hz', rfl⟩)

variable [CharZero K]

/-- A product of at least two factors that `μ ∘ Δ` multiplies by two is zero. -/
theorem eq_zero_of_doubling_eq {a n : ℕ} {x : A} (ha : 2 ≤ a) (hx : x ∈ posPower 𝒜 a n)
    (h2 : doubling K A x = (2 : K) • x) : x = 0 := by
  have key : ∀ k, x ∈ posPower 𝒜 (a + k) n := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      have h := doubling_sub_mem_posPower 𝒜 hΔ (by omega) ih
      rw [h2, ← sub_smul, ← neg_sub, neg_smul, neg_mem_iff] at h
      have h' := (posPower 𝒜 (a + k + 1) n).smul_mem ((2 : K) ^ (a + k) - 2)⁻¹ h
      rw [inv_smul_smul₀ (two_pow_sub_two_ne_zero (by omega))] at h'
      exact h'
  have h := key (n + 1)
  rwa [posPower_eq_bot 𝒜 (show n < a + (n + 1) by omega), Submodule.mem_bot] at h

/-- A tensor of at least two factors that `Ψ ⊗ Ψ` multiplies by two is zero. -/
theorem eq_zero_of_map_doubling_eq {a n : ℕ} {t : A ⊗[K] A} (ha : 2 ≤ a)
    (ht : t ∈ posTensor 𝒜 a n)
    (h2 : _root_.TensorProduct.map (doubling K A).toLinearMap (doubling K A).toLinearMap t
      = (2 : K) • t) : t = 0 := by
  have key : ∀ k, t ∈ posTensor 𝒜 (a + k) n := by
    intro k
    induction k with
    | zero => simpa using ht
    | succ k ih =>
      have h := map_doubling_sub_mem_posTensor 𝒜 hΔ ih
      rw [h2, ← sub_smul, ← neg_sub, neg_smul, neg_mem_iff] at h
      have h' := (posTensor 𝒜 (a + k + 1) n).smul_mem ((2 : K) ^ (a + k) - 2)⁻¹ h
      rw [inv_smul_smul₀ (two_pow_sub_two_ne_zero (by omega))] at h'
      exact h'
  have h := key (n + 1)
  rwa [posTensor_eq_bot 𝒜 (show n < a + (n + 1) by omega), Submodule.mem_bot] at h

/-- Every element of positive degree differs by a decomposable element from one that `μ ∘ Δ`
multiplies by two. -/
theorem exists_doubling_eq {n : ℕ} (hn : 1 ≤ n) {x : A} (hx : x ∈ 𝒜 n) :
    ∃ y ∈ 𝒜 n, x - y ∈ posPower 𝒜 2 n ∧ doubling K A y = (2 : K) • y := by
  have hle : posPower 𝒜 2 n ≤ 𝒜 n :=
    (posPower_succ_le_posPower 𝒜 le_rfl).trans (posPower_one 𝒜 hn).le
  have key : ∀ k, ∃ y, x - y ∈ posPower 𝒜 2 n ∧
      doubling K A y - (2 : K) • y ∈ posPower 𝒜 (2 + k) n := by
    intro k
    induction k with
    | zero =>
      refine ⟨x, by rw [sub_self]; exact zero_mem _, ?_⟩
      simpa using doubling_sub_mem_posPower 𝒜 hΔ le_rfl
        (by rwa [posPower_one 𝒜 hn] : x ∈ posPower 𝒜 1 n)
    | succ k ih =>
      obtain ⟨y, hy, he⟩ := ih
      set e := doubling K A y - (2 : K) • y with hedef
      set c : K := ((2 : K) ^ (2 + k) - 2)⁻¹ with hcdef
      have hc : c * ((2 : K) ^ (2 + k) - 2) = 1 :=
        inv_mul_cancel₀ (two_pow_sub_two_ne_zero (by omega))
      refine ⟨y - c • e, ?_, ?_⟩
      · rw [sub_sub_eq_add_sub, add_sub_right_comm]
        exact add_mem hy (Submodule.smul_mem _ c (posPower_anti 𝒜 (by omega) (by omega) he))
      · have hid : doubling K A (y - c • e) - (2 : K) • (y - c • e)
            = -(c • (doubling K A e - (2 : K) ^ (2 + k) • e)) := by
          have hy2 : doubling K A y = e + (2 : K) • y := by rw [hedef, sub_add_cancel]
          rw [map_sub, map_smul, hy2]
          clear_value e c
          match_scalars <;> first | ring1 | linear_combination hc | linear_combination -hc
        rw [hid]
        exact neg_mem (Submodule.smul_mem _ c
          (doubling_sub_mem_posPower 𝒜 hΔ (a := 2 + k) (by omega) he))
  obtain ⟨y, hy, he⟩ := key n
  rw [posPower_eq_bot 𝒜 (Nat.lt_add_of_pos_left Nat.two_pos : n < 2 + n), Submodule.mem_bot,
    sub_eq_zero] at he
  exact ⟨y, by simpa using sub_mem hx (hle hy), hy, he⟩

variable [Coalgebra.IsCocomm K A]

/-- In positive degree the elements that `μ ∘ Δ` multiplies by two are the primitive ones. -/
theorem comul_eq_iff_doubling_eq {n : ℕ} (hn : 1 ≤ n) {x : A} (hx : x ∈ 𝒜 n) :
    comul (R := K) x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x ↔ doubling K A x = (2 : K) • x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · show Algebra.TensorProduct.lmul' K (comul (R := K) x) = _
    rw [h, map_add, Algebra.TensorProduct.lmul'_apply_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul, two_smul]
  · have hΨ : comul (R := K) (doubling K A x) = _root_.TensorProduct.map (doubling K A).toLinearMap
        (doubling K A).toLinearMap (comul (R := K) x) := by
      have he : (doubling K A).toLinearMap
          = ((mulCoalgHom K A).comp (comulCoalgHom K A)).toLinearMap := by
        ext z
        rfl
      have hx' := LinearMap.congr_fun
        ((mulCoalgHom K A).comp (comulCoalgHom K A)).map_comp_comul x
      rw [← he] at hx'
      exact hx'.symm
    have h1 : doubling K A 1 = 1 := map_one _
    have hz := eq_zero_of_map_doubling_eq 𝒜 hΔ le_rfl (hΔ n hn x hx) (by
      rw [map_sub, map_sub, ← hΨ, h, _root_.TensorProduct.map_tmul, _root_.TensorProduct.map_tmul]
      simp only [AlgHom.toLinearMap_apply, h1, h, map_smul, smul_sub,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul])
    rwa [sub_sub, sub_eq_zero] at hz

/-- The primitive and the decomposable elements of degree `n` span the part of degree `n`. -/
theorem primitive_sup_posPower_two {n : ℕ} (hn : 1 ≤ n) (P : Submodule K A)
    (hP : ∀ x, x ∈ P ↔ x ∈ 𝒜 n ∧ comul (R := K) x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x) :
    P ⊔ posPower 𝒜 2 n = 𝒜 n := by
  refine le_antisymm (sup_le (fun x hx => ((hP x).1 hx).1)
    ((posPower_succ_le_posPower 𝒜 le_rfl).trans (posPower_one 𝒜 hn).le)) fun x hx => ?_
  obtain ⟨y, hy, hxy, h2⟩ := exists_doubling_eq 𝒜 hΔ hn hx
  exact Submodule.mem_sup.2 ⟨y, (hP y).2 ⟨hy, (comul_eq_iff_doubling_eq 𝒜 hΔ hn hy).2 h2⟩,
    x - y, hxy, add_sub_cancel _ _⟩

/-- No non-zero decomposable element is primitive. -/
theorem disjoint_primitive_posPower_two {n : ℕ} (hn : 1 ≤ n) (P : Submodule K A)
    (hP : ∀ x, x ∈ P ↔ x ∈ 𝒜 n ∧ comul (R := K) x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x) :
    Disjoint P (posPower 𝒜 2 n) :=
  Submodule.disjoint_def.2 fun x hxP hx => eq_zero_of_doubling_eq 𝒜 hΔ le_rfl hx
    ((comul_eq_iff_doubling_eq 𝒜 hΔ hn ((hP x).1 hxP).1).1 ((hP x).1 hxP).2)

end Graded

end Bialgebra

end
