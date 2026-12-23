/-
The skew derivations of the positive part of a quantum group, as operators on the quantum group.
-/
import Canon.Lemmas.QuantumGroup.PBW.Stable

/-!
# Skew derivations of the positive part

Let `U = U_q(𝔤)` for a root datum `R`, and assume that the kernel of `x ↦ x⁺ = Words.eval E x`
is the radical of the form on words (hypothesis `hker`).  The skew derivations `derL i`, `derR i`
of the space of words then descend to the positive part `U⁺`, the image of `x ↦ x⁺`.  To avoid
subtypes they are extended to linear endomorphisms `Uq.derLU i`, `Uq.derRU i` of `U` through a
linear section of `x ↦ x⁺`; only their values on `U⁺` matter.

## Main results

* `Uq.derRU_eval`, `Uq.derLU_eval`: the values on `U⁺`.
* `Uq.mul_F_sub`: `u F_j - F_j u = c_j (derR j u · K_j - K_j⁻¹ · derL j u)` for `u` in `U⁺`.
* `Uq.derRU_E_mul`, `Uq.derRU_mul_E`, `Uq.derLU_E_mul`, `Uq.derLU_mul_E`: the skew derivation
  rules for products with a generator.
-/

namespace QuantumGroup

namespace Uq

open Words

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  (q : kˣ) (R : LatticeDatum C Λ)

/-- The positive part `U⁺`, as a subspace: the image of `x ↦ x⁺`. -/
noncomputable def posSub : Submodule k (Uq k q R) :=
  LinearMap.range (Words.eval (k := k) (E k q R))

/-- There is a linear map from `U` to the space of words that is a section of `x ↦ x⁺` on the
positive part. -/
theorem exists_posSection :
    ∃ σ : Uq k q R →ₗ[k] (List I →₀ k), ∀ x : List I →₀ k,
      Words.eval (k := k) (E k q R) (σ (Words.eval (k := k) (E k q R) x)) =
        Words.eval (k := k) (E k q R) x := by
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective
    (Words.eval (k := k) (E k q R)).rangeRestrict (LinearMap.range_rangeRestrict _)
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.range (Words.eval (k := k) (E k q R))).subtype (Submodule.ker_subtype _)
  refine ⟨g ∘ₗ p, fun x => ?_⟩
  have h1 : p (Words.eval (k := k) (E k q R) x) =
      ⟨Words.eval (k := k) (E k q R) x, LinearMap.mem_range_self _ x⟩ :=
    LinearMap.congr_fun hp ⟨Words.eval (k := k) (E k q R) x, LinearMap.mem_range_self _ x⟩
  have h2 := LinearMap.congr_fun hg ⟨Words.eval (k := k) (E k q R) x, LinearMap.mem_range_self _ x⟩
  rw [LinearMap.comp_apply, h1]
  exact congrArg Subtype.val h2

/-- A linear section of `x ↦ x⁺` on the positive part, extended to `U`. -/
noncomputable def posSection : Uq k q R →ₗ[k] (List I →₀ k) :=
  Classical.choose (exists_posSection q R)

/-- The section is a section on the positive part. -/
theorem eval_posSection (x : List I →₀ k) :
    Words.eval (k := k) (E k q R) (posSection q R (Words.eval (k := k) (E k q R) x)) =
      Words.eval (k := k) (E k q R) x :=
  Classical.choose_spec (exists_posSection q R) x

section conj

/-- Conjugation by the group-like element `K μ`, as an algebra endomorphism of `U`. -/
noncomputable def conjK (μ : Λ) : Uq k q R →ₐ[k] Uq k q R where
  toFun x := K k q R μ * x * K k q R (-μ)
  map_one' := by rw [mul_one, K_mul_K, add_neg_cancel, K_zero]
  map_mul' x y := by
    have h : K k q R (-μ) * K k q R μ = 1 := by rw [K_mul_K, neg_add_cancel, K_zero]
    calc K k q R μ * (x * y) * K k q R (-μ)
        = K k q R μ * x * 1 * y * K k q R (-μ) := by simp only [mul_one, mul_assoc]
      _ = K k q R μ * x * K k q R (-μ) * (K k q R μ * y * K k q R (-μ)) := by
          rw [← h]
          simp only [mul_assoc]
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' x y := by rw [mul_add, add_mul]
  commutes' r := by
    rw [← Algebra.commutes r (K k q R μ), mul_assoc, K_mul_K, add_neg_cancel, K_zero, mul_one]

variable {q R}

/-- The value of the conjugation by `K μ`. -/
theorem conjK_apply (μ : Λ) (x : Uq k q R) :
    conjK q R μ x = K k q R μ * x * K k q R (-μ) :=
  rfl

/-- Conjugation by `K 0` is the identity. -/
theorem conjK_zero (x : Uq k q R) : conjK q R 0 x = x := by
  rw [conjK_apply, neg_zero, K_zero, one_mul, mul_one]

/-- Conjugation by `K (-μ)` undoes conjugation by `K μ`. -/
theorem conjK_neg_conjK (μ : Λ) (x : Uq k q R) : conjK q R (-μ) (conjK q R μ x) = x := by
  have h : K k q R (-μ) * K k q R μ = 1 := by rw [K_mul_K, neg_add_cancel, K_zero]
  rw [conjK_apply, conjK_apply, neg_neg, ← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h,
    mul_one]

/-- Conjugation by `K μ` undoes conjugation by `K (-μ)`. -/
theorem conjK_conjK_neg (μ : Λ) (x : Uq k q R) : conjK q R μ (conjK q R (-μ) x) = x := by
  have h := conjK_neg_conjK (q := q) (R := R) (-μ) x
  rwa [neg_neg] at h

/-- Multiplying by `K μ` on the left is multiplying the conjugate by `K μ` on the right. -/
theorem K_mul_eq_conjK_mul (μ : Λ) (x : Uq k q R) :
    K k q R μ * x = conjK q R μ x * K k q R μ := by
  rw [conjK_apply, mul_assoc, K_mul_K, neg_add_cancel, K_zero, mul_one]

/-- Multiplying by `K μ` on the right is multiplying the conjugate by `K (-μ)` on the left. -/
theorem mul_K_eq_K_mul_conjK (μ : Λ) (x : Uq k q R) :
    x * K k q R μ = K k q R μ * conjK q R (-μ) x := by
  rw [conjK_apply, neg_neg, ← mul_assoc, ← mul_assoc, K_mul_K, add_neg_cancel, K_zero, one_mul]

/-- Conjugation by `K μ` multiplies `E i` by a power of `q`. -/
theorem conjK_E (μ : Λ) (i : I) :
    conjK q R μ (E k q R i) = ((q ^ R.pairing i μ : kˣ) : k) • E k q R i := by
  rw [conjK_apply, K_mul_E, smul_mul_assoc, mul_assoc, K_mul_K, add_neg_cancel, K_zero, mul_one]

/-- Conjugation by `K μ` multiplies `F i` by a power of `q`. -/
theorem conjK_F (μ : Λ) (i : I) :
    conjK q R μ (F k q R i) = ((q ^ (-R.pairing i μ) : kˣ) : k) • F k q R i := by
  rw [conjK_apply, K_mul_F, smul_mul_assoc, mul_assoc, K_mul_K, add_neg_cancel, K_zero, mul_one]

/-- Conjugation by `K μ` fixes the group-like elements. -/
theorem conjK_K (μ ν : Λ) : conjK q R μ (K k q R ν) = K k q R ν := by
  rw [conjK_apply, K_mul_K, K_mul_K, add_comm μ ν, add_assoc, add_neg_cancel, add_zero]

/-- Conjugation by `K_i` is the twist `τ_i` on the positive part. -/
theorem conjK_root_eval (i : I) (x : List I →₀ k) :
    conjK q R (R.root i) (Words.eval (k := k) (E k q R) x) =
      Words.eval (k := k) (E k q R) (Words.twist q C i x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single w c =>
    rw [conjK_apply, Words.g_root_mul_eval_e isPreRep_generators, smul_mul_assoc, mul_assoc,
      K_mul_K, add_neg_cancel, K_zero, mul_one, Words.twist_single, map_smul]

/-- Conjugation by a group-like element preserves the positive part. -/
theorem conjK_mem_posSub (μ : Λ) {u : Uq k q R} (hu : u ∈ posSub q R) :
    conjK q R μ u ∈ posSub q R := by
  obtain ⟨x, rfl⟩ := hu
  induction x using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  | add x y hx hy =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy
  | single w c =>
    have h : conjK q R μ (Words.eval (k := k) (E k q R) (Finsupp.single w c)) =
        ((q ^ (w.map fun j => R.pairing j μ).sum : kˣ) : k) •
          Words.eval (k := k) (E k q R) (Finsupp.single w c) := by
      rw [conjK_apply, Words.eval_single, mul_smul_comm, Words.g_mul_prod_e isPreRep_generators,
        smul_mul_assoc, smul_mul_assoc, mul_assoc, K_mul_K, add_neg_cancel, K_zero, mul_one,
        smul_comm]
    rw [h]
    exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)

end conj

variable [DecidableEq I]

/-- The skew derivation `derR j` of the positive part, extended to a linear endomorphism of
`U`. -/
noncomputable def derRU (j : I) : Uq k q R →ₗ[k] Uq k q R :=
  Words.eval (k := k) (E k q R) ∘ₗ Words.derR q C j ∘ₗ posSection q R

/-- The skew derivation `derL j` of the positive part, extended to a linear endomorphism of
`U`. -/
noncomputable def derLU (j : I) : Uq k q R →ₗ[k] Uq k q R :=
  Words.eval (k := k) (E k q R) ∘ₗ Words.derL q C j ∘ₗ posSection q R

variable {q R}

/-- The values of the skew derivations lie in the positive part. -/
theorem derRU_mem_posSub (j : I) (u : Uq k q R) : derRU q R j u ∈ posSub q R :=
  LinearMap.mem_range_self _ _

/-- The values of the skew derivations lie in the positive part. -/
theorem derLU_mem_posSub (j : I) (u : Uq k q R) : derLU q R j u ∈ posSub q R :=
  LinearMap.mem_range_self _ _

section ker

variable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hker : ∀ x : List I →₀ k, Words.eval (k := k) (E k q R) x = 0 ↔ x ∈ Words.radical q C)
include hq hker

/-- The skew derivation `derR j` on the positive part. -/
theorem derRU_eval (j : I) (x : List I →₀ k) :
    derRU q R j (Words.eval (k := k) (E k q R) x) =
      Words.eval (k := k) (E k q R) (Words.derR q C j x) := by
  have h1 : posSection q R (Words.eval (k := k) (E k q R) x) - x ∈ Words.radical q C := by
    rw [← hker, map_sub, eval_posSection, sub_self]
  have h2 := (hker _).mpr (Words.derR_mem_radical q C (Words.cst_ne_zero hq j) h1)
  rw [map_sub, map_sub, sub_eq_zero] at h2
  exact h2

/-- The skew derivation `derL j` on the positive part. -/
theorem derLU_eval (j : I) (x : List I →₀ k) :
    derLU q R j (Words.eval (k := k) (E k q R) x) =
      Words.eval (k := k) (E k q R) (Words.derL q C j x) := by
  have h1 : posSection q R (Words.eval (k := k) (E k q R) x) - x ∈ Words.radical q C := by
    rw [← hker, map_sub, eval_posSection, sub_self]
  have h2 := (hker _).mpr (Words.derL_mem_radical q C (Words.cst_ne_zero hq j) h1)
  rw [map_sub, map_sub, sub_eq_zero] at h2
  exact h2

/-- Commutation of an element `u` of the positive part with `F j`:
`u F_j - F_j u = c_j (derR j u · K_j - K_j⁻¹ · derL j u)`. -/
theorem mul_F_sub (j : I) {u : Uq k q R} (hu : u ∈ posSub q R) :
    u * F k q R j - F k q R j * u =
      Words.cst q C j • (derRU q R j u * K k q R (R.root j) -
        K k q R (-R.root j) * derLU q R j u) := by
  obtain ⟨x, rfl⟩ := hu
  rw [derRU_eval hq hker, derLU_eval hq hker]
  exact Words.eval_e_mul_f isPreRep_generators j x

/-- The rule `derR j (E_i u) = δ_ij K_j u K_j⁻¹ + E_i (derR j u)` on the positive part. -/
theorem derRU_E_mul (j i : I) {u : Uq k q R} (hu : u ∈ posSub q R) :
    derRU q R j (E k q R i * u) =
      (if i = j then conjK q R (R.root j) u else 0) + E k q R i * derRU q R j u := by
  obtain ⟨x, rfl⟩ := hu
  rw [← Words.eval_consL, derRU_eval hq hker, derRU_eval hq hker, Words.derR_consL, map_add,
    Words.eval_consL, conjK_root_eval]
  split_ifs <;> simp

/-- The rule `derR j (u E_i) = δ_ij u + q ^ (j · i) (derR j u) E_i` on the positive part. -/
theorem derRU_mul_E (j i : I) {u : Uq k q R} (hu : u ∈ posSub q R) :
    derRU q R j (u * E k q R i) =
      (if i = j then u else 0) + ((q ^ C.pairing j i : kˣ) : k) • (derRU q R j u * E k q R i) := by
  obtain ⟨x, rfl⟩ := hu
  rw [← Words.eval_snocR, derRU_eval hq hker, derRU_eval hq hker, Words.derR_snocR, map_add,
    map_smul, Words.eval_snocR]
  split_ifs <;> simp

/-- The rule `derL j (E_i u) = δ_ij u + q ^ (j · i) E_i (derL j u)` on the positive part. -/
theorem derLU_E_mul (j i : I) {u : Uq k q R} (hu : u ∈ posSub q R) :
    derLU q R j (E k q R i * u) =
      (if i = j then u else 0) + ((q ^ C.pairing j i : kˣ) : k) • (E k q R i * derLU q R j u) := by
  obtain ⟨x, rfl⟩ := hu
  rw [← Words.eval_consL, derLU_eval hq hker, derLU_eval hq hker, Words.derL_consL, map_add,
    map_smul, Words.eval_consL]
  split_ifs <;> simp

/-- The rule `derL j (u E_i) = δ_ij K_j u K_j⁻¹ + (derL j u) E_i` on the positive part. -/
theorem derLU_mul_E (j i : I) {u : Uq k q R} (hu : u ∈ posSub q R) :
    derLU q R j (u * E k q R i) =
      (if i = j then conjK q R (R.root j) u else 0) + derLU q R j u * E k q R i := by
  obtain ⟨x, rfl⟩ := hu
  rw [← Words.eval_snocR, derLU_eval hq hker, derLU_eval hq hker, Words.derL_snocR, map_add,
    Words.eval_snocR, conjK_root_eval]
  split_ifs <;> simp

/-- The skew derivations `derL i` and `derR j` of the positive part commute. -/
theorem derLU_derRU_comm (i j : I) {u : Uq k q R} (hu : u ∈ posSub q R) :
    derLU q R i (derRU q R j u) = derRU q R j (derLU q R i u) := by
  obtain ⟨x, rfl⟩ := hu
  rw [derRU_eval hq hker, derLU_eval hq hker, derLU_eval hq hker, derRU_eval hq hker,
    Words.derL_derR_comm]

/-- The skew derivation `derR i` commutes with the conjugation by `K_j` up to a power of `q`. -/
theorem derRU_conjK_root (i j : I) {u : Uq k q R} (hu : u ∈ posSub q R) :
    derRU q R i (conjK q R (R.root j) u) =
      ((q ^ C.pairing j i : kˣ) : k) • conjK q R (R.root j) (derRU q R i u) := by
  obtain ⟨x, rfl⟩ := hu
  rw [conjK_root_eval, derRU_eval hq hker, derRU_eval hq hker, Words.derR_twist, map_smul,
    conjK_root_eval]

/-- The skew derivation `derL i` commutes with the conjugation by `K_j` up to a power of `q`. -/
theorem derLU_conjK_root (i j : I) {u : Uq k q R} (hu : u ∈ posSub q R) :
    derLU q R i (conjK q R (R.root j) u) =
      ((q ^ C.pairing j i : kˣ) : k) • conjK q R (R.root j) (derLU q R i u) := by
  obtain ⟨x, rfl⟩ := hu
  rw [conjK_root_eval, derLU_eval hq hker, derLU_eval hq hker, Words.derL_twist, map_smul,
    conjK_root_eval]

/-- The skew derivation `derL i` commutes with the conjugation by `K_j⁻¹` up to a power of
`q`. -/
theorem derLU_conjK_neg_root (i j : I) {u : Uq k q R} (hu : u ∈ posSub q R) :
    derLU q R i (conjK q R (-R.root j) u) =
      ((q ^ (-C.pairing j i) : kˣ) : k) • conjK q R (-R.root j) (derLU q R i u) := by
  have h := derLU_conjK_root hq hker i j (conjK_mem_posSub (-R.root j) hu)
  rw [conjK_conjK_neg] at h
  rw [h, map_smul, conjK_neg_conjK, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel,
    zpow_zero, Units.val_one, one_smul]

end ker

section kernels

variable (q R)

/-- The kernel of the skew derivation `derL i` in the positive part. -/
noncomputable def kerL (i : I) : Submodule k (Uq k q R) :=
  posSub q R ⊓ LinearMap.ker (derLU q R i)

/-- The kernel of the skew derivation `derR i` in the positive part. -/
noncomputable def kerR (i : I) : Submodule k (Uq k q R) :=
  posSub q R ⊓ LinearMap.ker (derRU q R i)

variable {q R}

omit [DecidableEq I] in
/-- The image in `U⁺` of a right multiple by a power of a letter. -/
theorem eval_E_snocR_pow (i : I) (n : ℕ) (x : List I →₀ k) :
    Words.eval (k := k) (E k q R) ((Words.snocR i ^ n) x) =
      Words.eval (k := k) (E k q R) x * E k q R i ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, Words.eval_snocR, ih, pow_succ, mul_assoc]

omit [DecidableEq I] in
/-- The image in `U⁺` of a left multiple by a power of a letter. -/
theorem eval_E_consL_pow (i : I) (n : ℕ) (x : List I →₀ k) :
    Words.eval (k := k) (E k q R) ((Words.consL i ^ n) x) =
      E k q R i ^ n * Words.eval (k := k) (E k q R) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, Words.eval_consL, ih, pow_succ', mul_assoc]

variable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hker : ∀ x : List I →₀ k, Words.eval (k := k) (E k q R) x = 0 ↔ x ∈ Words.radical q C)
include hq hker

/-- An element of the kernel of `derR i` has a lift whose image under `derR i` lies in the
radical. -/
theorem exists_lift_of_mem_kerR {i : I} {u : Uq k q R} (hu : u ∈ kerR q R i) :
    ∃ x : List I →₀ k, Words.eval (k := k) (E k q R) x = u ∧
      Words.derR q C i x ∈ Words.radical q C := by
  obtain ⟨⟨x, rfl⟩, h2⟩ := hu
  refine ⟨x, rfl, ?_⟩
  rw [← hker, ← derRU_eval hq hker]
  exact h2

/-- The sum of the spaces `(ker derR i) E_i ^ n` is direct. -/
theorem eq_zero_of_sum_mul_E_pow (i : I) (N : ℕ) (y : ℕ → Uq k q R)
    (hy : ∀ n, y n ∈ kerR q R i) (h : ∑ n ∈ Finset.range N, y n * E k q R i ^ n = 0) :
    ∀ n, n < N → y n = 0 := by
  choose x hx hx' using fun n => exists_lift_of_mem_kerR hq hker (hy n)
  have h1 : ∑ n ∈ Finset.range N, (Words.snocR i ^ n) (x n) ∈ Words.radical q C := by
    rw [← hker, map_sum, ← h]
    exact Finset.sum_congr rfl fun n _ => by rw [eval_E_snocR_pow, hx]
  intro n hn
  rw [← hx n, hker]
  exact Words.mem_radical_of_sum_snocR_pow q C i (Words.cst_ne_zero hq i)
    (Words.sum_zpow_pairing_ne_zero hq i) N x hx' h1 n hn

/-- The sum of the spaces `E_i ^ n (ker derR i)` is direct. -/
theorem eq_zero_of_sum_E_pow_mul (i : I) (N : ℕ) (y : ℕ → Uq k q R)
    (hy : ∀ n, y n ∈ kerR q R i) (h : ∑ n ∈ Finset.range N, E k q R i ^ n * y n = 0) :
    ∀ n, n < N → y n = 0 := by
  choose x hx hx' using fun n => exists_lift_of_mem_kerR hq hker (hy n)
  have h1 : ∑ n ∈ Finset.range N, (Words.consL i ^ n) (x n) ∈ Words.radical q C := by
    rw [← hker, map_sum, ← h]
    exact Finset.sum_congr rfl fun n _ => by rw [eval_E_consL_pow, hx]
  intro n hn
  rw [← hx n, hker]
  exact Words.mem_radical_of_sum_consL_pow q C i (Words.cst_ne_zero hq i)
    (Words.sum_zpow_pairing_ne_zero hq i) N x hx' h1 n hn

end kernels

end Uq

end QuantumGroup
