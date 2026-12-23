/-
The braid operators and the form on the positive part of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.PBW.PosForm
import Canon.Lemmas.QuantumGroup.PBW.Theorem

/-!
# The braid operators and the form on the positive part

Let `U` be the quantized enveloping algebra of the root lattice datum of a Cartan datum, `q` not
a root of unity, and `( , )` the form `Uq.posForm` on the positive part `U⁺`, for which right
multiplication by `E i` is adjoint to `c_i derR i` with `c_i = (q_i - q_i⁻¹)⁻¹`.

* `Uq.posForm_mul_E_pow_mul_E_pow`: the decomposition of `U⁺` along the powers of `E i` is
  orthogonal, `(u E_i ^ a, v E_i ^ b) = 0` for `a ≠ b` and `u`, `v` in the kernel of `derR i`,
  with an explicit factor for `a = b`.
* `Uq.IsBraidOp.posForm_map_map`: a braid operator `T` with the values of Lusztig's `T_i` on
  the generators `E j` is an isometry from the kernel of `derL i` onto the kernel of `derR i` up
  to the conjugation by `K_i`: `(T x, T y) = (x, K_i y K_i⁻¹)`.  For `y`
  homogeneous of degree `ν` the right side is `q ^ (α_i | ν) (x, y)`; the factor is absent in
  Lusztig's normalisation `(E_i, E_i) = (1 - q_i⁻²)⁻¹` of the form.
* `Uq.posForm_braid_braid`: the same for Lusztig's braid automorphism `Uq.braid` in finite type.

The proof follows the kernel of `derL i` along its generation from `1` by the conjugation by
`K_i`, the right multiplications by the `E j` with `j ≠ i`, and the twisted commutator
`a ↦ E_i a - (K_i⁻¹ a K_i) E_i` (`Uq.kerL_le_of_closed`), and computes the adjoints of the three
operations on both sides.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

section twisted

variable {Λ : Type*} [AddCommGroup Λ] (q) (R : LatticeDatum C Λ)

/-- The twisted commutator with `E i`: `a ↦ E_i a - (K_μ a K_μ⁻¹) E_i`. -/
noncomputable def twComE (μ : Λ) (i : I) : Uq k q R →ₗ[k] Uq k q R :=
  LinearMap.mulLeft k (E k q R i) -
    LinearMap.mulRight k (E k q R i) ∘ₗ (conjK q R μ).toLinearMap

variable {q R}

/-- The value of the twisted commutator with `E i`. -/
theorem twComE_apply (μ : Λ) (i : I) (a : Uq k q R) :
    twComE q R μ i a = E k q R i * a - conjK q R μ a * E k q R i :=
  rfl

/-- The twisted commutator with `E i` kills the unit. -/
theorem twComE_one (μ : Λ) (i : I) : twComE q R μ i (1 : Uq k q R) = 0 := by
  rw [twComE_apply, map_one, mul_one, one_mul, sub_self]

/-- The twisted commutator with `E i` is a twisted derivation. -/
theorem twComE_mul (μ : Λ) (i : I) (a b : Uq k q R) :
    twComE q R μ i (a * b) = twComE q R μ i a * b + conjK q R μ a * twComE q R μ i b := by
  rw [twComE_apply, twComE_apply, twComE_apply, map_mul]
  noncomm_ring

/-- The twisted commutator with `E i` preserves the positive part. -/
theorem twComE_mem_posSub (μ : Λ) (i : I) {a : Uq k q R} (ha : a ∈ posSub q R) :
    twComE q R μ i a ∈ posSub q R :=
  Submodule.sub_mem _ (E_mul_mem_posSub i ha)
    (mul_mem_posSub (conjK_mem_posSub μ ha) (E_mem_posSub i))

variable [DecidableEq I] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hker : ∀ x : List I →₀ k, Words.eval (k := k) (E k q R) x = 0 ↔ x ∈ Words.radical q C)
include hq hker

/-- Conjugation by `K_j` preserves the kernel of `derR i`. -/
theorem conjK_root_mem_kerR (i j : I) {u : Uq k q R} (hu : u ∈ kerR q R i) :
    conjK q R (R.root j) u ∈ kerR q R i := by
  refine ⟨conjK_mem_posSub _ hu.1, LinearMap.mem_ker.mpr ?_⟩
  rw [derRU_conjK_root hq hker i j hu.1, LinearMap.mem_ker.mp hu.2, map_zero, smul_zero]

/-- The twisted commutator `a ↦ E_i a - (K_i⁻¹ a K_i) E_i` preserves the kernel of `derL i`. -/
theorem twComE_neg_root_mem_kerL (i : I) {a : Uq k q R} (ha : a ∈ kerL q R i) :
    twComE q R (-R.root i) i a ∈ kerL q R i := by
  refine ⟨twComE_mem_posSub _ i ha.1, LinearMap.mem_ker.mpr ?_⟩
  have h0 := LinearMap.mem_ker.mp ha.2
  rw [twComE_apply, map_sub, derLU_E_mul hq hker i i ha.1, if_pos rfl, h0, mul_zero, smul_zero,
    add_zero, derLU_mul_E hq hker i i (conjK_mem_posSub _ ha.1), if_pos rfl, conjK_conjK_neg,
    derLU_conjK_neg_root hq hker i i ha.1, h0, map_zero, smul_zero, zero_mul, add_zero, sub_self]

/-- On the kernel of `derL i` the twisted commutator `a ↦ E_i a - (K_i⁻¹ a K_i) E_i` is adjoint
to `-c_i derR i`, up to the conjugation by `K_i⁻¹`. -/
theorem posForm_twComE_neg_root (i : I) {a b : Uq k q R} (ha : a ∈ posSub q R)
    (hb : b ∈ kerL q R i) :
    posForm q R (twComE q R (-R.root i) i a) b =
      -(Words.cst q C i * posForm q R (conjK q R (-R.root i) a) (derRU q R i b)) := by
  rw [twComE_apply, map_sub, LinearMap.sub_apply, posForm_E_mul hker hq i ha hb.1,
    LinearMap.mem_ker.mp hb.2, map_zero, mul_zero, zero_sub,
    posForm_mul_E hker hq i (conjK_mem_posSub _ ha) hb.1]

/-- On the kernel of `derR i` the twisted commutator `a ↦ E_i a - (K_i a K_i⁻¹) E_i` is adjoint
to `c_i derL i`. -/
theorem posForm_twComE_root (i : I) {a b : Uq k q R} (ha : a ∈ posSub q R)
    (hb : b ∈ kerR q R i) :
    posForm q R (twComE q R (R.root i) i a) b =
      Words.cst q C i * posForm q R a (derLU q R i b) := by
  rw [twComE_apply, map_sub, LinearMap.sub_apply, posForm_E_mul hker hq i ha hb.1,
    posForm_mul_E hker hq i (conjK_mem_posSub _ ha) hb.1, LinearMap.mem_ker.mp hb.2, map_zero,
    mul_zero, sub_zero]

/-- The iterates of `derR i` commute with left multiplication by the kernel of `derR i`. -/
theorem derRU_pow_mul_of_mem_kerR (i : I) (n : ℕ) {a z : Uq k q R} (ha : a ∈ kerR q R i)
    (hz : z ∈ posSub q R) :
    (derRU q R i ^ n) (a * z) = a * (derRU q R i ^ n) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, derRU_mul hq hker i ha.1 hz,
      LinearMap.mem_ker.mp ha.2, zero_mul, add_zero, ih (derRU_mem_posSub i z)]

/-- The iterates of `derR i` on a right multiple by an element of the kernel of `derR i`. -/
theorem derRU_pow_mul_mem_kerR (i : I) (n : ℕ) {z b : Uq k q R} (hz : z ∈ posSub q R)
    (hb : b ∈ kerR q R i) :
    (derRU q R i ^ n) (z * b) = (derRU q R i ^ n) z * conjK q R (n • R.root i) b := by
  induction n generalizing z b with
  | zero => rw [pow_zero, Module.End.one_apply, Module.End.one_apply, zero_smul, conjK_zero]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, derRU_mul hq hker i hz hb.1,
      LinearMap.mem_ker.mp hb.2, mul_zero, zero_add,
      ih (derRU_mem_posSub i z) (conjK_root_mem_kerR hq hker i i hb), succ_nsmul, conjK_add]

end twisted

section scalars

/-- One factor of the scalar of the braid operator on the form. -/
theorem one_sub_mul_geom_sum_eq (v : kˣ) (hv : (v : k) - ((v⁻¹ : kˣ) : k) ≠ 0) (n : ℕ) :
    (1 - (((v⁻¹ : kˣ) : k) ^ 2) ^ (n + 1)) * ∑ s ∈ Finset.range (n + 1), ((v : k) ^ 2) ^ s =
      ((v⁻¹ : kˣ) : k) * ((v : k) - ((v⁻¹ : kˣ) : k)) * qInt v ((n : ℤ) + 1) ^ 2 := by
  have hx : (v : k) * ((v⁻¹ : kˣ) : k) = 1 := Units.mul_inv v
  have h1 : (v : k) ^ 2 - 1 ≠ 0 := by
    have h : (v : k) ^ 2 - 1 = (v : k) * ((v : k) - ((v⁻¹ : kˣ) : k)) := by
      linear_combination hx
    rw [h]
    exact mul_ne_zero v.ne_zero hv
  have h2 := sub_inv_mul_qInt v ((n : ℤ) + 1)
  have h3 : ((v ^ ((n : ℤ) + 1) : kˣ) : k) = (v : k) ^ (n + 1) := by
    rw [← Nat.cast_succ, zpow_natCast, Units.val_pow_eq_pow_val]
  have h4 : ((v ^ (-((n : ℤ) + 1)) : kˣ) : k) = ((v⁻¹ : kˣ) : k) ^ (n + 1) := by
    rw [← Nat.cast_succ, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  rw [h3, h4] at h2
  have h5 := geom_sum_mul ((v : k) ^ 2) (n + 1)
  have h6 : (v : k) ^ (n + 1) * ((v⁻¹ : kˣ) : k) ^ (n + 1) = 1 := by
    rw [← mul_pow, hx, one_pow]
  apply mul_right_cancel₀ h1
  rw [mul_assoc, h5, pow_right_comm _ 2 (n + 1), pow_right_comm _ 2 (n + 1)]
  linear_combination (-((v : k) ^ (n + 1) * ((v⁻¹ : kˣ) : k) ^ (n + 1) - 1)) * h6 -
    (((v : k) ^ (n + 1) - ((v⁻¹ : kˣ) : k) ^ (n + 1)) +
      ((v : k) - ((v⁻¹ : kˣ) : k)) * qInt v ((n : ℤ) + 1)) * h2 -
    (((v : k) - ((v⁻¹ : kˣ) : k)) * qInt v ((n : ℤ) + 1) ^ 2 * (v : k)) * hx

/-- The scalar of the braid operator on the form. -/
theorem prod_one_sub_mul_prod_geom_sum (v : kˣ) (hv : (v : k) - ((v⁻¹ : kˣ) : k) ≠ 0) (r : ℕ) :
    (∏ t ∈ Finset.range r,
        (1 - ((v⁻¹ : kˣ) : k) ^ r * ((v : k) ^ 2) ^ t * ((v⁻¹ : kˣ) : k) ^ r)) *
      ∏ m ∈ Finset.range r, ∑ s ∈ Finset.range (m + 1), ((v : k) ^ 2) ^ s =
      ((v⁻¹ : kˣ) : k) ^ r * qFactorial v r ^ 2 * ((v : k) - ((v⁻¹ : kˣ) : k)) ^ r := by
  have hx : (v : k) * ((v⁻¹ : kˣ) : k) = 1 := Units.mul_inv v
  have h1 : ∏ t ∈ Finset.range r,
      (1 - ((v⁻¹ : kˣ) : k) ^ r * ((v : k) ^ 2) ^ t * ((v⁻¹ : kˣ) : k) ^ r) =
        ∏ t ∈ Finset.range r, (1 - (((v⁻¹ : kˣ) : k) ^ 2) ^ (t + 1)) := by
    rw [← Finset.prod_range_reflect (fun t => 1 - (((v⁻¹ : kˣ) : k) ^ 2) ^ (t + 1)) r]
    refine Finset.prod_congr rfl fun t ht => ?_
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.mp ht)
    have h2 : t + d + 1 - 1 - t + 1 = d + 1 := by omega
    have h3 : ((v : k) ^ 2) ^ t * (((v⁻¹ : kˣ) : k) ^ 2) ^ t = 1 := by
      rw [← mul_pow, ← mul_pow, hx, one_pow, one_pow]
    rw [h2]
    congr 1
    calc ((v⁻¹ : kˣ) : k) ^ (t + d + 1) * ((v : k) ^ 2) ^ t * ((v⁻¹ : kˣ) : k) ^ (t + d + 1)
        = (((v : k) ^ 2) ^ t * (((v⁻¹ : kˣ) : k) ^ 2) ^ t) * (((v⁻¹ : kˣ) : k) ^ 2) ^ (d + 1) := by
          ring
      _ = _ := by rw [h3, one_mul]
  rw [h1, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun n _ => one_sub_mul_geom_sum_eq v hv n, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, Finset.prod_pow, qFactorial, mul_pow]
  ring

end scalars

section strings

/-- The string of `E_j` under `E_i` with the inverse twists is obtained by iterating the twisted
commutator `a ↦ E_i a - (K_i⁻¹ a K_i) E_i`. -/
theorem stringY_succ_eq_twComE (i j : I) (s : ℕ) :
    stringY k q C i j (s + 1) =
      twComE q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) i
        (stringY k q C i j s) := by
  have h : conjK q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)
      (stringY k q C i j s) =
        ((((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) * (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k) ^ s) •
          stringY k q C i j s := by
    have h1 := conjK_root_qString (q := q) (C := C) (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k)
      (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k) i j s
    have h2 := congrArg (conjK q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) h1
    rw [conjK_neg_conjK, map_smul] at h2
    unfold stringY
    conv_rhs => rw [h2]
    rw [smul_smul, val_zpow_neg_mul_val_zpow, one_smul]
  rw [twComE_apply, stringY_succ, h, smul_mul_assoc]

variable [DecidableEq I] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hrad : ∀ x ∈ Words.radical q C,
    Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0)
include hq hrad

/-- The kernel of `derL i` is the smallest subspace that contains `1` and is stable under the
conjugation by `K_i`, under right multiplication by the `E j`, `j ≠ i`, and under the twisted
commutator `a ↦ E_i a - (K_i⁻¹ a K_i) E_i`. -/
theorem kerL_le_of_closed (i : I) (S : Submodule k (Uq k q (RootDatum.rootLattice C)))
    (h1 : (1 : Uq k q (RootDatum.rootLattice C)) ∈ S)
    (hK : ∀ a ∈ S, a ∈ kerL q (RootDatum.rootLattice C) i →
      conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) a ∈ S)
    (hE : ∀ j, j ≠ i → ∀ a ∈ S, a ∈ kerL q (RootDatum.rootLattice C) i →
      a * E k q (RootDatum.rootLattice C) j ∈ S)
    (had : ∀ a ∈ S, a ∈ kerL q (RootDatum.rootLattice C) i →
      twComE q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) i a ∈ S) :
    kerL q (RootDatum.rootLattice C) i ≤ S := by
  have hker := eval_E_eq_zero_iff hq hrad
  have key : ∀ x ∈ Algebra.adjoin k {y | ∃ j, j ≠ i ∧ ∃ s : ℕ, y = stringY k q C i j s},
      ∀ a ∈ S ⊓ kerL q (RootDatum.rootLattice C) i,
        a * x ∈ S ⊓ kerL q (RootDatum.rootLattice C) i := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, hj, s, rfl⟩ := hx
      induction s with
      | zero =>
        intro a ha
        exact ⟨hE j hj a ha.1 ha.2,
          mul_mem_kerL hq hker i ha.2 (stringY_mem_kerL hq hrad hj.symm 0)⟩
      | succ s ih =>
        intro a ha
        have ha' : conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) a ∈
            S ⊓ kerL q (RootDatum.rootLattice C) i :=
          ⟨hK a ha.1 ha.2, conjK_root_mem_kerL hq hrad i ha.2⟩
        have h2 := twComE_mul (q := q) (-(RootDatum.rootLattice C).root i) i
          (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) a)
          (stringY k q C i j s)
        rw [conjK_neg_conjK, ← stringY_succ_eq_twComE] at h2
        have h3 := ih _ ha'
        have h4 := ih _ ⟨had _ ha'.1 ha'.2, twComE_neg_root_mem_kerL hq hker i ha'.2⟩
        have h5 : a * stringY k q C i j (s + 1) =
            twComE q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) i
              (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) a *
                stringY k q C i j s) -
            twComE q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) i
              (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) a) *
                stringY k q C i j s := by
          rw [h2, add_sub_cancel_left]
        rw [h5]
        exact Submodule.sub_mem _
          ⟨had _ h3.1 h3.2, twComE_neg_root_mem_kerL hq hker i h3.2⟩ h4
    | algebraMap r =>
      intro a ha
      rw [← Algebra.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ _ ha
    | add x y _ _ hx hy =>
      intro a ha
      rw [mul_add]
      exact Submodule.add_mem _ (hx a ha) (hy a ha)
    | mul x y _ _ hx hy =>
      intro a ha
      rw [← mul_assoc]
      exact hy _ (hx a ha)
  intro x hx
  have hx' := hx
  rw [kerL_eq_adjoin hq hrad i] at hx'
  have h := key x hx' 1 ⟨h1, one_mem_kerL hq hker i⟩
  rw [one_mul] at h
  exact h.1

/-- The skew derivation `derR l` kills the strings of `E_j` under `E_i` when `l` is neither `i`
nor `j`. -/
theorem derRU_qString_of_ne (ρ p : k) {i j l : I} (hli : l ≠ i) (hlj : l ≠ j) (m : ℕ) :
    derRU q (RootDatum.rootLattice C) l
      (qString ρ p (E k q (RootDatum.rootLattice C) i) (E k q (RootDatum.rootLattice C) j) m) =
        0 := by
  have hker := eval_E_eq_zero_iff hq hrad
  induction m with
  | zero =>
    have h := derRU_E_mul hq hker l j (one_mem_posSub (k := k) (q := q)
      (R := RootDatum.rootLattice C))
    rw [mul_one, if_neg (Ne.symm hlj), derRU_one hq hrad, mul_zero, add_zero] at h
    exact h
  | succ m ih =>
    have hpos := qString_E_mem_posSub (q := q) (C := C) ρ p i j m
    rw [qString_succ, map_sub, map_smul, derRU_E_mul hq hker l i hpos, if_neg (Ne.symm hli), ih,
      mul_zero, add_zero, derRU_mul_E hq hker l i hpos, if_neg (Ne.symm hli), ih, zero_mul,
      smul_zero, add_zero, smul_zero, sub_zero]

/-- The skew derivation `derR j` on the strings of `E_j` under `E_i`: a multiple of a power of
`E i`. -/
theorem derRU_qString_self (ρ p : k) {i j : I} (hji : j ≠ i) (m : ℕ) :
    derRU q (RootDatum.rootLattice C) j
      (qString ρ p (E k q (RootDatum.rootLattice C) i) (E k q (RootDatum.rootLattice C) j) m) =
        (∏ t ∈ Finset.range m, (1 - ρ * p ^ t * ((q ^ C.pairing j i : kˣ) : k))) •
          E k q (RootDatum.rootLattice C) i ^ m := by
  have hker := eval_E_eq_zero_iff hq hrad
  induction m with
  | zero =>
    have h := derRU_E_mul hq hker j j (one_mem_posSub (k := k) (q := q)
      (R := RootDatum.rootLattice C))
    rw [mul_one, if_pos rfl, map_one, derRU_one hq hrad, mul_zero, add_zero] at h
    rw [qString_zero, h, Finset.prod_range_zero, pow_zero, one_smul]
  | succ m ih =>
    have hpos := qString_E_mem_posSub (q := q) (C := C) ρ p i j m
    rw [qString_succ, map_sub, map_smul, derRU_E_mul hq hker j i hpos, if_neg (Ne.symm hji), ih,
      zero_add, derRU_mul_E hq hker j i hpos, if_neg (Ne.symm hji), zero_add, ih,
      Finset.prod_range_succ, mul_smul_comm, smul_mul_assoc, ← pow_succ', ← pow_succ, smul_smul,
      smul_smul, ← sub_smul]
    congr 1
    ring

/-- The iterates of `derR i` kill the smaller powers of `E i`. -/
theorem derRU_pow_E_pow_of_lt (i : I) {m n : ℕ} (h : m < n) :
    (derRU q (RootDatum.rootLattice C) i ^ n) (E k q (RootDatum.rootLattice C) i ^ m) = 0 := by
  induction m generalizing n with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h)
    rw [pow_succ, Module.End.mul_apply, pow_zero, derRU_one hq hrad, map_zero]
  | succ m ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt h))
    rw [pow_succ, Module.End.mul_apply, derRU_E_pow_succ hq hrad, map_smul,
      ih (Nat.lt_of_succ_lt_succ h), smul_zero]

/-- The `n`-th iterate of `derR i` on the `n`-th power of `E i` is a scalar. -/
theorem derRU_pow_E_pow (i : I) (n : ℕ) :
    (derRU q (RootDatum.rootLattice C) i ^ n) (E k q (RootDatum.rootLattice C) i ^ n) =
      (∏ m ∈ Finset.range n, ∑ s ∈ Finset.range (m + 1),
        ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k)) • 1 := by
  induction n with
  | zero => rw [pow_zero, Module.End.one_apply, pow_zero, Finset.prod_range_zero, one_smul]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, derRU_E_pow_succ hq hrad, map_smul, ih, smul_smul,
      Finset.prod_range_succ, mul_comm]

/-- Right multiplication by `E i ^ n` is adjoint to `c_i ^ n derR i ^ n`. -/
theorem posForm_mul_E_pow (i : I) (n : ℕ) {a b : Uq k q (RootDatum.rootLattice C)}
    (ha : a ∈ posSub q (RootDatum.rootLattice C)) (hb : b ∈ posSub q (RootDatum.rootLattice C)) :
    posForm q (RootDatum.rootLattice C) (a * E k q (RootDatum.rootLattice C) i ^ n) b =
      Words.cst q C i ^ n * posForm q (RootDatum.rootLattice C) a
        ((derRU q (RootDatum.rootLattice C) i ^ n) b) := by
  have hker := eval_E_eq_zero_iff hq hrad
  induction n generalizing b with
  | zero => rw [pow_zero, mul_one, pow_zero, one_mul, pow_zero, Module.End.one_apply]
  | succ n ih =>
    have hpow : E k q (RootDatum.rootLattice C) i ^ n ∈ posSub q (RootDatum.rootLattice C) :=
      mem_posSub_of_mem_adjoin_E
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) n)
    rw [pow_succ, ← mul_assoc, posForm_mul_E hker hq i (mul_mem_posSub ha hpow) hb,
      ih (derRU_mem_posSub i b), pow_succ (Words.cst q C i),
      pow_succ (derRU q (RootDatum.rootLattice C) i), Module.End.mul_apply]
    ring

/-- **Orthogonality along the powers of `E i`.**  For `u`, `v` in the kernel of `derR i`,
`(u E_i ^ a, v E_i ^ b) = δ_ab c_i ^ a (∏_(m < a) ∑_(s ≤ m) q ^ ((i · i) s)) (u, v)`. -/
theorem posForm_mul_E_pow_mul_E_pow (i : I) (a b : ℕ) {u v : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ kerR q (RootDatum.rootLattice C) i) (hv : v ∈ kerR q (RootDatum.rootLattice C) i) :
    posForm q (RootDatum.rootLattice C) (u * E k q (RootDatum.rootLattice C) i ^ a)
        (v * E k q (RootDatum.rootLattice C) i ^ b) =
      if a = b then Words.cst q C i ^ a * (∏ m ∈ Finset.range a, ∑ s ∈ Finset.range (m + 1),
        ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k)) * posForm q (RootDatum.rootLattice C) u v
      else 0 := by
  have hker := eval_E_eq_zero_iff hq hrad
  have hpow : ∀ n : ℕ, E k q (RootDatum.rootLattice C) i ^ n ∈
      posSub q (RootDatum.rootLattice C) := fun n =>
    mem_posSub_of_mem_adjoin_E
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) n)
  have key : ∀ (a b : ℕ) {u v : Uq k q (RootDatum.rootLattice C)},
      u ∈ kerR q (RootDatum.rootLattice C) i → v ∈ kerR q (RootDatum.rootLattice C) i → b < a →
      posForm q (RootDatum.rootLattice C) (u * E k q (RootDatum.rootLattice C) i ^ a)
        (v * E k q (RootDatum.rootLattice C) i ^ b) = 0 := by
    intro a b u v hu hv hab
    rw [posForm_mul_E_pow hq hrad i a hu.1 (mul_mem_posSub hv.1 (hpow b)),
      derRU_pow_mul_of_mem_kerR hq hker i a hv (hpow b), derRU_pow_E_pow_of_lt hq hrad i hab,
      mul_zero, map_zero, mul_zero]
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [if_neg hab.ne, posForm_symm]
    exact key b a hv hu hab
  · rw [if_pos rfl, posForm_mul_E_pow hq hrad i a hu.1 (mul_mem_posSub hv.1 (hpow a)),
      derRU_pow_mul_of_mem_kerR hq hker i a hv (hpow a), derRU_pow_E_pow hq hrad, mul_smul_comm,
      mul_one, map_smul, smul_eq_mul, mul_assoc]
  · rw [if_neg hab.ne']
    exact key a b hu hv hab

/-- Right multiplication by the string of `E_j` under `E_i` is adjoint, against the kernel of
`derR i`, to `c_i ^ m c_j derR i ^ m derR j`: only the word `E_i ^ m E_j` contributes. -/
theorem posForm_mul_stringE (i j : I) (m : ℕ) {a b : Uq k q (RootDatum.rootLattice C)}
    (ha : a ∈ posSub q (RootDatum.rootLattice C)) (hb : b ∈ kerR q (RootDatum.rootLattice C) i) :
    posForm q (RootDatum.rootLattice C) (a * stringE k q C i j m) b =
      Words.cst q C i ^ m * Words.cst q C j *
        posForm q (RootDatum.rootLattice C) a
          ((derRU q (RootDatum.rootLattice C) i ^ m) (derRU q (RootDatum.rootLattice C) j b)) := by
  have hker := eval_E_eq_zero_iff hq hrad
  have hz : ∀ (n : ℕ) (z : Uq k q (RootDatum.rootLattice C)),
      z ∈ posSub q (RootDatum.rootLattice C) →
        (derRU q (RootDatum.rootLattice C) i ^ n) z ∈ posSub q (RootDatum.rootLattice C) := by
    intro n
    induction n with
    | zero => exact fun z hz => hz
    | succ n ih =>
      intro z hz
      rw [pow_succ', Module.End.mul_apply]
      exact derRU_mem_posSub _ _
  induction m generalizing a with
  | zero =>
    have h := posForm_mul_E hker hq j ha hb.1
    rw [pow_zero, pow_zero, one_mul, Module.End.one_apply]
    exact h
  | succ m ih =>
    have hpos : stringE k q C i j m ∈ posSub q (RootDatum.rootLattice C) :=
      qString_E_mem_posSub _ _ i j m
    rw [stringE_succ, mul_sub, mul_smul_comm, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, ← mul_assoc, ← mul_assoc,
      posForm_mul_E hker hq i (mul_mem_posSub ha hpos) hb.1, LinearMap.mem_ker.mp hb.2, map_zero,
      mul_zero, smul_zero, sub_zero, ih (mul_mem_posSub ha (E_mem_posSub i)),
      posForm_mul_E hker hq i ha (hz m _ (derRU_mem_posSub _ _)), pow_succ (Words.cst q C i),
      pow_succ' (derRU q (RootDatum.rootLattice C) i), Module.End.mul_apply]
    ring

/-- The iterated skew derivations `derR i ^ r derR j`, `r = -a_ij`, on the top of the string of
`E_j` under `E_i`: the scalar `q ^ (i · j) ([r]_i!) ^ 2 (q_i - q_i⁻¹) ^ r`. -/
theorem derRU_pow_derRU_stringE {i j : I} (hji : j ≠ i) :
    (derRU q (RootDatum.rootLattice C) i ^ (-C.cartan i j).toNat)
        (derRU q (RootDatum.rootLattice C) j (stringE k q C i j (-C.cartan i j).toNat)) =
      (((q ^ C.pairing i j : kˣ) : k) * qFactorial (q ^ C.d i) (-C.cartan i j).toNat ^ 2 *
        (((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k)) ^ (-C.cartan i j).toNat) • 1 := by
  have hv : ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0 := fun h =>
    Words.cst_ne_zero hq i (by rw [Words.cst, h, inv_zero])
  have har : C.cartan i j = -(((-C.cartan i j).toNat : ℕ) : ℤ) := by
    have := C.cartan_nonpos i j (Ne.symm hji)
    omega
  generalize (-C.cartan i j).toNat = r at har ⊢
  have hρ : (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) = (((q ^ C.d i)⁻¹ : kˣ) : k) ^ r := by
    rw [har, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  have hp : (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) = ((q ^ C.d i : kˣ) : k) ^ 2 := by
    rw [zpow_ofNat, Units.val_pow_eq_pow_val]
  have hij : ((q ^ C.pairing i j : kˣ) : k) = (((q ^ C.d i)⁻¹ : kˣ) : k) ^ r := by
    rw [← hρ, CartanDatum.pairing, zpow_mul, zpow_natCast]
  have hji' : ((q ^ C.pairing j i : kˣ) : k) = (((q ^ C.d i)⁻¹ : kˣ) : k) ^ r := by
    rw [← hρ, CartanDatum.pairing, C.symm j i, zpow_mul, zpow_natCast]
  have hii : ∀ s : ℕ, ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k) =
      (((q ^ C.d i : kˣ) : k) ^ 2) ^ s := by
    intro s
    rw [CartanDatum.pairing, C.cartan_diag, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
      zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  rw [stringE, derRU_qString_self hq hrad _ _ hji, map_smul, derRU_pow_E_pow hq hrad, smul_smul,
    hρ, hp, hij, hji']
  simp only [hii]
  rw [prod_one_sub_mul_prod_geom_sum (q ^ C.d i) hv r]

end strings

section stringY

variable [DecidableEq I]

/-- An algebra endomorphism `T` with the values of `T_i` on the `E`s takes the `s`-th element of
the string of `E_j` under `E_i` with the inverse twists to a multiple of the element of index
`-a_ij - s` of the string of `E_j` under `E_i`. -/
theorem exists_map_stringY_eq_smul {i j : I} (hij : i ≠ j)
    (T : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))
    (hE : ∀ l, T (E k q (RootDatum.rootLattice C) l) = braidE k q C i l) {s : ℕ}
    (hs : s ≤ (-C.cartan i j).toNat) :
    ∃ c : k, T (stringY k q C i j s) = c • stringE k q C i j ((-C.cartan i j).toNat - s) := by
  refine Exists.intro ?c ?heq
  case heq =>
    rw [stringE, stringY, qString, map_twAd, hE, hE, braidE, if_pos rfl, braidE,
      if_neg (Ne.symm hij), ← neg_one_smul k (F k q _ i * K k q _ _), twAd_smul_smul,
      length_serreTwists, stringE,
      (isString_E hij).twAd_mul_qString (zpow_cartan_mul_self hij) hs, smul_smul]

end stringY

namespace IsBraidOp

variable [DecidableEq I]
  {T : Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C)} {i : I}
  (hT : IsBraidOp q C T i) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hrad : ∀ x ∈ Words.radical q C,
    Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0)
include hT hq hrad

/-- For `u` in the kernel of `derL i`, a braid operator `T` with `T (E i) = -F_i K_i` carries
the twisted commutator `E_i u - (K_i⁻¹ u K_i) E_i` to
`-c_i K_i⁻¹ derL i (K_i T(u) K_i⁻¹) K_i`. -/
theorem map_twComE_neg_root
    (hEi : T (E k q (RootDatum.rootLattice C) i) = braidE k q C i i)
    {u : Uq k q (RootDatum.rootLattice C)} (hu : u ∈ kerL q (RootDatum.rootLattice C) i) :
    T (twComE q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) i u) =
      -(Words.cst q C i • conjK q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)
        (derLU q (RootDatum.rootLattice C) i
          (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) (T u)))) := by
  have hker := eval_E_eq_zero_iff hq hrad
  have hw := conjK_root_mem_kerR hq hker i i (hT.map_mem_kerR hu)
  have h := mul_F_sub hq hker i hw.1
  rw [LinearMap.mem_ker.mp hw.2, zero_mul, zero_sub] at h
  have hK := K_mul_eq_conjK_mul (k := k) (q := q) (R := RootDatum.rootLattice C)
    ((RootDatum.rootLattice C).root i) (T u)
  rw [twComE_apply, map_sub, map_mul, map_mul, hT.map_conjK, map_neg, reflection_root_self,
    neg_neg, hEi, braidE, if_pos rfl, ← LatticeDatum.rootLattice_root]
  calc -(F k q (RootDatum.rootLattice C) i *
          K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) * T u -
        conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) (T u) *
          -(F k q (RootDatum.rootLattice C) i *
            K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))
      = (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) (T u) *
            F k q (RootDatum.rootLattice C) i -
          F k q (RootDatum.rootLattice C) i *
            conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) (T u)) *
          K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) := by
        rw [neg_mul, mul_assoc, hK]
        noncomm_ring
    _ = _ := by
        have hc : ∀ x : Uq k q (RootDatum.rootLattice C),
            conjK q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) x =
              K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) * x *
                K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) := by
          intro x
          rw [conjK_apply, neg_neg]
        rw [h, hc, smul_neg, neg_mul, smul_mul_assoc]

/-- For `b` in the kernel of `derL i` and `j ≠ i`, with `r = -a_ij`: a braid operator `T` with
the values of `T_i` on the `E`s satisfies
`derR i ^ r (derR j (T b)) = q ^ (i · j) [r]_i! (q_i - q_i⁻¹) ^ r T (derR j b)`. -/
theorem derRU_pow_derRU_map
    (hE : ∀ j, T (E k q (RootDatum.rootLattice C) j) = braidE k q C i j)
    {j : I} (hji : j ≠ i) {b : Uq k q (RootDatum.rootLattice C)}
    (hb : b ∈ kerL q (RootDatum.rootLattice C) i) :
    (derRU q (RootDatum.rootLattice C) i ^ (-C.cartan i j).toNat)
        (derRU q (RootDatum.rootLattice C) j (T b)) =
      (((q ^ C.pairing i j : kˣ) : k) * qFactorial (q ^ C.d i) (-C.cartan i j).toNat *
        (((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k)) ^ (-C.cartan i j).toNat) •
        T (derRU q (RootDatum.rootLattice C) j b) := by
  have hker := eval_E_eq_zero_iff hq hrad
  have hmem : ∀ x, x ∈ Algebra.adjoin k {y | ∃ j, j ≠ i ∧ ∃ s : ℕ, y = stringY k q C i j s} →
      x ∈ kerL q (RootDatum.rootLattice C) i := fun x hx => by
    rw [kerL_eq_adjoin hq hrad i]
    exact hx
  have hb' : b ∈ Algebra.adjoin k {y | ∃ j, j ≠ i ∧ ∃ s : ℕ, y = stringY k q C i j s} := by
    rw [kerL_eq_adjoin hq hrad i] at hb
    exact hb
  have hone : derRU q (RootDatum.rootLattice C) j (E k q (RootDatum.rootLattice C) j) = 1 := by
    have h := derRU_E_mul hq hker j j (one_mem_posSub (k := k) (q := q)
      (R := RootDatum.rootLattice C))
    rw [mul_one, if_pos rfl, map_one, derRU_one hq hrad, mul_zero, add_zero] at h
    exact h
  clear hb
  induction hb' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, hl, s, rfl⟩ := hx
    by_cases hlj : l = j
    · subst hlj
      cases s with
      | zero =>
        have h0 : stringY k q C i l 0 = E k q (RootDatum.rootLattice C) l := rfl
        rw [h0, hE, braidE, if_neg hji, map_smul, map_smul, derRU_pow_derRU_stringE hq hrad hji,
          hone, map_one, smul_smul]
        congr 1
        have hf := KBinomial.qFactorial_ne_zero (pow_d_ne_one (C := C) hq i)
          (-C.cartan i l).toNat
        field_simp
      | succ s =>
        have h0 : derRU q (RootDatum.rootLattice C) l (stringY k q C i l (s + 1)) = 0 := by
          rw [stringY, derRU_qString_self hq hrad _ _ hji,
            Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos s)), zero_smul]
          rw [pow_zero, mul_one, CartanDatum.pairing, C.symm l i, zpow_mul, zpow_natCast,
            ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, sub_self]
        rw [h0, map_zero, smul_zero]
        by_cases hs : s + 1 ≤ (-C.cartan i l).toNat
        · obtain ⟨c, hc⟩ := exists_map_stringY_eq_smul (Ne.symm hji)
            (T : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)) hE hs
          rw [AlgEquiv.coe_toAlgHom] at hc
          rw [hc, map_smul, map_smul, stringE, derRU_qString_self hq hrad _ _ hji, map_smul,
            derRU_pow_E_pow_of_lt hq hrad i (by omega), smul_zero, smul_zero]
        · rw [stringY_eq_zero_of_lt (Ne.symm hji) (not_le.mp hs), map_zero, map_zero, map_zero]
    · have h0 : derRU q (RootDatum.rootLattice C) j (stringY k q C i l s) = 0 :=
        derRU_qString_of_ne hq hrad _ _ hji (fun h => hlj h.symm) s
      rw [h0, map_zero, smul_zero]
      by_cases hs : s ≤ (-C.cartan i l).toNat
      · obtain ⟨c, hc⟩ := exists_map_stringY_eq_smul (Ne.symm hl)
          (T : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)) hE hs
        rw [AlgEquiv.coe_toAlgHom] at hc
        rw [hc, map_smul, map_smul, stringE,
          derRU_qString_of_ne hq hrad _ _ hji (fun h => hlj h.symm), map_zero, smul_zero]
      · rw [stringY_eq_zero_of_lt (Ne.symm hl) (not_le.mp hs), map_zero, map_zero, map_zero]
  | algebraMap c =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, derRU_one hq hrad, smul_zero,
      map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add, smul_add]
  | mul x y hx' hy' hx hy =>
    have hxk := hmem x hx'
    have hyk := hmem y hy'
    have hTx := hT.map_mem_kerR hxk
    have hTy := hT.map_mem_kerR hyk
    have hconj : conjK q (RootDatum.rootLattice C)
        ((-C.cartan i j).toNat • (RootDatum.rootLattice C).root i)
        (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root j) (T y)) =
          conjK q (RootDatum.rootLattice C)
            (C.rootLatticeReflection i ((RootDatum.rootLattice C).root j)) (T y) := by
      rw [LatticeDatum.rootLattice_root, LatticeDatum.rootLattice_root,
        rootLatticeReflection_single_one hji, add_comm, conjK_add]
    rw [map_mul, derRU_mul hq hker j hTx.1 hTy.1, map_add,
      derRU_pow_mul_of_mem_kerR hq hker i _ hTx (derRU_mem_posSub j _), hy,
      derRU_pow_mul_mem_kerR hq hker i _ (derRU_mem_posSub j _)
        (conjK_root_mem_kerR hq hker i j hTy), hx, hconj,
      derRU_mul hq hker j hxk.1 hyk.1, map_add, map_mul, map_mul, hT.map_conjK, smul_add,
      mul_smul_comm, smul_mul_assoc]

/-- A braid operator `T` with the values of `T_i` on the `E`s pairs `1` with `T b`, for `b` in
the kernel of `derL i`, as `1` pairs with `K_i b K_i⁻¹`. -/
theorem posForm_one_map
    (hE : ∀ j, T (E k q (RootDatum.rootLattice C) j) = braidE k q C i j)
    {b : Uq k q (RootDatum.rootLattice C)} (hb : b ∈ kerL q (RootDatum.rootLattice C) i) :
    posForm q (RootDatum.rootLattice C) 1 (T b) =
      posForm q (RootDatum.rootLattice C) 1
        (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) b) := by
  have hker := eval_E_eq_zero_iff hq hrad
  have h1 : (1 : Uq k q (RootDatum.rootLattice C)) ∈ posSub q (RootDatum.rootLattice C) :=
    one_mem_posSub
  have hc : conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) 1 = 1 :=
    map_one _
  have hc' : conjK q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) 1 = 1 :=
    map_one _
  have hS : kerL q (RootDatum.rootLattice C) i ≤ LinearMap.ker
      (posForm q (RootDatum.rootLattice C) 1 ∘ₗ T.toLinearMap -
        posForm q (RootDatum.rootLattice C) 1 ∘ₗ
          (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)).toLinearMap) := by
    have hmem : ∀ a : Uq k q (RootDatum.rootLattice C), a ∈ LinearMap.ker
        (posForm q (RootDatum.rootLattice C) 1 ∘ₗ T.toLinearMap -
          posForm q (RootDatum.rootLattice C) 1 ∘ₗ (conjK q (RootDatum.rootLattice C)
            ((RootDatum.rootLattice C).root i)).toLinearMap) ↔
        posForm q (RootDatum.rootLattice C) 1 (T a) = posForm q (RootDatum.rootLattice C) 1
          (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) a) := fun a => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      rfl
    refine kerL_le_of_closed hq hrad i _ ?_ ?_ ?_ ?_
    · rw [hmem, map_one T, hc]
    · intro a ha hak
      rw [hmem] at ha ⊢
      rw [hT.map_conjK, reflection_root_self,
        ← posForm_conjK_neg_root hker i h1 (hT.map_mem_kerR hak).1, hc', ha,
        ← posForm_conjK_root hker i h1 (conjK_mem_posSub _ hak.1), hc]
    · intro j hj a _ hak
      rw [hmem, map_mul, hE, braidE, if_neg hj, mul_smul_comm, map_smul, posForm_symm,
        posForm_mul_stringE hq hrad i j _ (hT.map_mem_kerR hak).1 (one_mem_kerR hq hker i),
        derRU_one hq hrad, map_zero, map_zero, mul_zero, smul_zero,
        ← posForm_conjK_root hker i h1 (mul_mem_posSub hak.1 (E_mem_posSub j)), hc,
        posForm_symm, posForm_mul_E hker hq j hak.1 h1, derRU_one hq hrad, map_zero, mul_zero]
    · intro a _ hak
      have hw := conjK_root_mem_kerR hq hker i i (hT.map_mem_kerR hak)
      have h2 := posForm_twComE_root hq hker i h1 hw
      rw [twComE_one, LinearMap.map_zero, LinearMap.zero_apply] at h2
      have h3 := posForm_twComE_neg_root hq hker i hak.1 (one_mem_kerL hq hker i)
      rw [derRU_one hq hrad, map_zero, mul_zero, neg_zero] at h3
      rw [hmem, hT.map_twComE_neg_root hq hrad (hE i) hak, map_neg, map_smul,
        ← posForm_conjK_neg_root hker i h1 (derLU_mem_posSub _ _), hc', smul_eq_mul, ← h2,
        neg_zero, ← posForm_conjK_root hker i h1 (twComE_mem_posSub _ i hak.1), hc,
        posForm_symm, h3]
  have h := hS hb
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h
  exact h

/-- **The braid operator and the form.**  A braid operator `T` with the values of `T_i` on the
`E`s is an isometry from the kernel of `derL i` onto the kernel of `derR i`, up to the
conjugation by `K_i`: `(T x, T y) = (x, K_i y K_i⁻¹)` for `x`, `y` in the kernel of `derL i`. -/
theorem posForm_map_map
    (hE : ∀ j, T (E k q (RootDatum.rootLattice C) j) = braidE k q C i j)
    {x y : Uq k q (RootDatum.rootLattice C)} (hx : x ∈ kerL q (RootDatum.rootLattice C) i)
    (hy : y ∈ kerL q (RootDatum.rootLattice C) i) :
    posForm q (RootDatum.rootLattice C) (T x) (T y) =
      posForm q (RootDatum.rootLattice C) x
        (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) y) := by
  have hker := eval_E_eq_zero_iff hq hrad
  have hTc : ∀ z : Uq k q (RootDatum.rootLattice C),
      T (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) z) =
        conjK q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) (T z) := fun z => by
    rw [hT.map_conjK, reflection_root_self]
  have hTc' : ∀ z : Uq k q (RootDatum.rootLattice C),
      T (conjK q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) z) =
        conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) (T z) := fun z => by
    rw [hT.map_conjK, map_neg, reflection_root_self, neg_neg]
  have hpos : ∀ z ∈ kerL q (RootDatum.rootLattice C) i,
      T z ∈ posSub q (RootDatum.rootLattice C) := fun z hz => (hT.map_mem_kerR hz).1
  have hS : kerL q (RootDatum.rootLattice C) i ≤
      ({ carrier := {a | ∀ b ∈ kerL q (RootDatum.rootLattice C) i,
            posForm q (RootDatum.rootLattice C) (T a) (T b) =
              posForm q (RootDatum.rootLattice C) a
                (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) b)}
         add_mem' := fun {a a'} ha ha' b hb => by
          rw [map_add, LinearMap.map_add, LinearMap.add_apply, ha b hb, ha' b hb,
            LinearMap.map_add, LinearMap.add_apply]
         zero_mem' := fun b _ => by
          rw [map_zero, LinearMap.map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
         smul_mem' := fun c a ha b hb => by
          rw [map_smul, LinearMap.map_smul, LinearMap.smul_apply, ha b hb, LinearMap.map_smul,
            LinearMap.smul_apply] } :
        Submodule k (Uq k q (RootDatum.rootLattice C))) := by
    refine kerL_le_of_closed hq hrad i _ ?_ ?_ ?_ ?_
    · intro b hb
      rw [map_one T]
      exact hT.posForm_one_map hq hrad hE hb
    · intro a ha hak b hb
      rw [hTc, posForm_conjK_neg_root hker i (hpos a hak) (hpos b hb), ← hTc,
        ha _ (conjK_root_mem_kerL hq hrad i hb),
        posForm_conjK_root hker i hak.1 (conjK_mem_posSub _ hb.1)]
    · intro j hj a ha hak b hb
      have hv : ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0 := fun h =>
        Words.cst_ne_zero hq i (by rw [Words.cst, h, inv_zero])
      have hcr : Words.cst q C i ^ (-C.cartan i j).toNat *
          (((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k)) ^ (-C.cartan i j).toNat = 1 := by
        rw [← mul_pow, Words.cst, inv_mul_cancel₀ hv, one_pow]
      have hff : (qFactorial (q ^ C.d i) (-C.cartan i j).toNat)⁻¹ *
          qFactorial (q ^ C.d i) (-C.cartan i j).toNat = 1 :=
        inv_mul_cancel₀ (KBinomial.qFactorial_ne_zero (pow_d_ne_one (C := C) hq i) _)
      rw [map_mul, hE, braidE, if_neg hj, mul_smul_comm, LinearMap.map_smul,
        LinearMap.smul_apply, posForm_mul_stringE hq hrad i j _ (hpos a hak) (hT.map_mem_kerR hb),
        hT.derRU_pow_derRU_map hq hrad hE hj hb, map_smul,
        ha _ (derRU_mem_kerL hq hrad i j hb),
        posForm_mul_E hker hq j hak.1 (conjK_mem_posSub _ hb.1),
        derRU_conjK_root hq hker j i hb.1, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      linear_combination
        (Words.cst q C j * ((q ^ C.pairing i j : kˣ) : k) *
          posForm q (RootDatum.rootLattice C) a
            (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)
              (derRU q (RootDatum.rootLattice C) j b)) *
          (Words.cst q C i ^ (-C.cartan i j).toNat *
            (((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k)) ^ (-C.cartan i j).toNat)) * hff +
        (Words.cst q C j * ((q ^ C.pairing i j : kˣ) : k) *
          posForm q (RootDatum.rootLattice C) a
            (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)
              (derRU q (RootDatum.rootLattice C) j b))) * hcr
    · intro a ha hak b hb
      have hw := conjK_root_mem_kerR hq hker i i (hT.map_mem_kerR hak)
      have hb' := conjK_root_mem_kerL hq hrad i hb
      have he := derRU_mem_kerL hq hrad i i hb
      have h2 : twComE q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) i
          (T (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) b)) =
            Words.cst q C i • conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)
              (T (derRU q (RootDatum.rootLattice C) i
                (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) b))) := by
        rw [twComE_apply, hT.E_mul_map hq hrad hb', add_sub_cancel_left]
      have h3 : posForm q (RootDatum.rootLattice C) (T a)
          (T (conjK q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)
            (derRU q (RootDatum.rootLattice C) i b))) =
          posForm q (RootDatum.rootLattice C) a (derRU q (RootDatum.rootLattice C) i b) := by
        rw [ha _ (conjK_neg_root_mem_kerL hq hrad i he), conjK_conjK_neg]
      rw [hT.map_twComE_neg_root hq hrad (hE i) hak, LinearMap.map_neg, LinearMap.neg_apply,
        LinearMap.map_smul, LinearMap.smul_apply,
        posForm_conjK_neg_root hker i (derLU_mem_posSub _ _) (hpos b hb), ← hTc, posForm_symm,
        smul_eq_mul, ← posForm_twComE_root hq hker i (hpos _ hb') hw, h2, LinearMap.map_smul,
        LinearMap.smul_apply, posForm_symm,
        posForm_conjK_root hker i (hpos a hak) (conjK_mem_posSub _ (hpos _ (derRU_mem_kerL hq hrad
          i i hb'))), ← hTc', ← hTc', derRU_conjK_root hq hker i i hb.1, map_smul, map_smul,
        conjK_neg_conjK, map_smul, map_smul, h3,
        posForm_twComE_neg_root hq hker i hak.1 hb', derRU_conjK_root hq hker i i hb.1, map_smul,
        posForm_conjK_neg_root hker i hak.1 (conjK_mem_posSub _ he.1), conjK_neg_conjK,
        smul_eq_mul]
  exact hS hx y hy

end IsBraidOp

section braid

variable [Fintype I] [DecidableEq I]

/-- **Lusztig's braid automorphism and the form.**  In finite type and for `q` not a root of
unity, `T_i` is an isometry from the kernel of `derL i` onto the kernel of `derR i` up to the
conjugation by `K_i`: `(T_i x, T_i y) = (x, K_i y K_i⁻¹)` for `x`, `y` in the kernel of
`derL i`. -/
theorem posForm_braid_braid (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    {x y : Uq k q (RootDatum.rootLattice C)} (hx : x ∈ kerL q (RootDatum.rootLattice C) i)
    (hy : y ∈ kerL q (RootDatum.rootLattice C) i) :
    posForm q (RootDatum.rootLattice C) (braid k q hC hq i x) (braid k q hC hq i y) =
      posForm q (RootDatum.rootLattice C) x
        (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) y) :=
  (isBraidOp_braid hC hq i).posForm_map_map hq
    (fun _ hx => eval_E_eq_zero_of_mem_radical hC hq hx) (braid_E hC hq i) hx hy

end braid

end Uq

end QuantumGroup
