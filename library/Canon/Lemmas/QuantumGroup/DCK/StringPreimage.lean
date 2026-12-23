/-
The string algebra of a simple root as image of the braid operator on U⁺.
-/
import Canon.Lemmas.QuantumGroup.DCK.PosBasis
import Canon.Lemmas.QuantumGroup.MonomialSpan
import Canon.Lemmas.QuantumGroup.RootPowerKernel
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# Preimages of strings under a braid operator

* `CartanDatum.IsFiniteType.exists_simpleCoroot_pos`: a nonzero combination of simple roots has
  a positive pairing with some simple coroot, in finite type.
* `Uq.exists_preimage_of_mem_closure`: if an algebra map `T` takes the `E_j` to the values of `T_i`
  under an algebra map `θ` and the quantum numbers `[t]`, `t ≤ -a_ij`, at `q_i` are not zero, every
  monomial in the strings of the `E_j` under `E_i` of degree `μ` has the image under `θ` of an
  element of `U⁺` of degree `s_i μ` under `T`.  The parameter may be a root of unity.
-/

noncomputable section

open Finsupp

namespace QuantumGroup

variable {I : Type*}

/-- **A nonzero combination of simple roots with coefficients `≥ 0` pairs positively with some
simple coroot**, in finite type. -/
theorem CartanDatum.IsFiniteType.exists_simpleCoroot_pos [Fintype I] {C : CartanDatum I}
    (hC : C.IsFiniteType) {ν : I →₀ ℤ} (hν : 0 ≤ ν) (h0 : ν ≠ 0) :
    ∃ i, 0 < C.simpleCoroot i ν := by
  by_contra hcon
  push Not at hcon
  have hne : (ν : I → ℤ) ≠ 0 := fun h => h0 (Finsupp.ext fun i => congrFun h i)
  have hpos := hC ν hne
  have h1 : C.rootNorm ν = ∑ i, ν i * ((C.d i : ℤ) * C.simpleCoroot i ν) := by
    rw [CartanDatum.rootNorm, CartanDatum.form]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [CartanDatum.toWeight, C.simpleCoroot_eq_sum]
    simp [Finset.sum_apply, CartanDatum.simpleRoot]
  rw [h1] at hpos
  refine absurd hpos (not_lt.mpr (Finset.sum_nonpos fun i _ => ?_))
  exact mul_nonpos_of_nonneg_of_nonpos (hν i)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hcon i))

namespace Uq

variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- Products of monomials of given degrees. -/
theorem mul_mem_monomialSpan_add {x : I → Uq k q (RootDatum.rootLattice C)} {μ ν : I →₀ ℤ}
    {a b : Uq k q (RootDatum.rootLattice C)} (ha : a ∈ monomialSpan k q C x μ)
    (hb : b ∈ monomialSpan k q C x ν) : a * b ∈ monomialSpan k q C x (μ + ν) := by
  have h := Submodule.mul_mem_mul ha hb
  rw [monomialSpan, monomialSpan, Submodule.span_mul_span] at h
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨l', hl', rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨l ++ l', by rw [List.map_append, List.sum_append, hl, hl'],
    by rw [List.map_append, List.prod_append]⟩

/-- Strings longer than `-a_ij` vanish. -/
theorem stringE_eq_zero_of_toNat_lt {i j : I} (hij : i ≠ j) {m : ℕ}
    (hm : (-C.cartan i j).toNat < m) : stringE k q C i j m = 0 := by
  induction m, hm using Nat.le_induction with
  | base => exact stringE_succ_eq_zero hij
  | succ n _ ih =>
    rw [stringE, qString_succ, ← stringE, ih]
    simp

variable [DecidableEq I] (i : I) {A : Type*} [Ring A] [Algebra k A]
  {T θ : Uq k q (RootDatum.rootLattice C) →ₐ[k] A}
  (hTE : ∀ j, T (E k q (RootDatum.rootLattice C) j) = θ (braidE k q C i j))
  (hnum : ∀ j, j ≠ i → ∀ t : ℕ, 0 < t → t ≤ (-C.cartan i j).toNat → (q ^ C.d i) ^ (2 * t) ≠ 1)
include hTE hnum

/-- **The strings are images of elements of `U⁺`.** -/
theorem exists_preimage_stringE {j : I} (hj : j ≠ i) {m : ℕ} (hm : m ≤ (-C.cartan i j).toNat) :
    ∃ y ∈ monomialSpan k q C (E k q (RootDatum.rootLattice C))
        (single j 1 + ((-C.cartan i j).toNat - m) • single i 1),
      T y = θ (stringE k q C i j m) := by
  set r := (-C.cartan i j).toNat with hr
  have hij : i ≠ j := Ne.symm hj
  set v : kˣ := q ^ C.d i with hv
  have hsq : ∀ t : ℕ, 0 < t → t ≤ r → v ^ (2 * t) ≠ 1 := hnum j hj
  have hEi : E k q (RootDatum.rootLattice C) i ∈
      monomialSpan k q C (E k q (RootDatum.rootLattice C)) (single i 1) :=
    Submodule.subset_span ⟨[i], by simp [LatticeDatum.rootLattice_root], by simp⟩
  induction hm using Nat.decreasingInduction with
  | self =>
    have hfac : qFactorial v r ≠ 0 :=
      qFactorial_ne_zero_of_lt v (p := r + 1) (fun t h0 h1 => hsq t h0 (by omega)) (by omega)
    refine ⟨qFactorial v r • E k q (RootDatum.rootLattice C) j, Submodule.smul_mem _ _
      (Submodule.subset_span ⟨[j], by simp [LatticeDatum.rootLattice_root], by simp⟩), ?_⟩
    rw [map_smul, hTE, braidE, if_neg hj, ← hr, ← hv, map_smul, smul_inv_smul₀ hfac]
  | of_succ m hm ih =>
    obtain ⟨y, hy, hTy⟩ := ih
    have h := isString_E (k := k) (q := q) (C := C) hij
    set p := ((v ^ (2 : ℤ) : kˣ) : k) with hp
    set ρ := ((v ^ C.cartan i j : kˣ) : k) with hρ
    set ρ' := ((v ^ (-C.cartan i j) : kˣ) : k) with hρ'
    set p' := ((v ^ (-2 : ℤ) : kˣ) : k) with hp'
    set c := ((v : k) - ((v⁻¹ : kˣ) : k))⁻¹ with hc
    set x := E k q (RootDatum.rootLattice C) i
    set f := F k q (RootDatum.rootLattice C) i
    set K₁ := K k q (RootDatum.rootLattice C) (single i 1)
    set γ := stringCoeff ρ ρ' p p' c (m + 1) with hγ
    have hval : ∀ t : ℕ, ((v : k)) ^ (2 * t) = p ^ t := fun t => by
      simp [hp, pow_mul, zpow_ofNat]
    have hρp : ∀ t : ℕ, ρ * p ^ t * ρ = ((v ^ (2 * ((t : ℤ) - r)) : kˣ) : k) := fun t => by
      rw [hρ, hp, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ← zpow_natCast,
        ← zpow_mul, ← zpow_add, ← zpow_add]
      congr 2
      have := C.cartan_nonpos i j hij
      omega
    have hp1 : p ≠ 1 := fun h1 => hsq 1 one_pos (by omega)
      (Units.ext (by rw [Units.val_pow_eq_pow_val, hval, pow_one, h1, Units.val_one]))
    have hγ0 : γ ≠ 0 := by
      intro h0
      have h2 := stringCoeff_succ_mul (ρ := ρ) (ρ' := ρ') c h.p_mul h.ρ_mul m
      rw [← hγ, h0, zero_mul, eq_comm, mul_eq_zero, neg_eq_zero, mul_eq_zero] at h2
      rcases h2 with (h2 | h2) | h2
      · rw [hc, inv_eq_zero, sub_eq_zero, Units.val_inj] at h2
        refine hsq 1 one_pos (by omega) ?_
        rw [mul_one, sq]
        nth_rewrite 1 [h2]
        rw [inv_mul_cancel]
      · rw [geom_sum_eq hp1, div_eq_zero_iff] at h2
        rcases h2 with h2 | h2
        · exact hsq (m + 1) (Nat.succ_pos m) hm (Units.ext (by
            rw [Units.val_pow_eq_pow_val, hval, sub_eq_zero.mp h2, Units.val_one]))
        · exact hp1 (sub_eq_zero.mp h2)
      · rw [sub_eq_zero, hρp, eq_comm, Units.val_eq_one] at h2
        have e : (2 * ((m : ℤ) - r)) = -((2 * (r - m) : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub hm.le]; push_cast; ring
        rw [e, zpow_neg, inv_eq_one, zpow_natCast] at h2
        exact hsq (r - m) (by omega) (Nat.sub_le _ _) h2
    -- the lowering relation
    set τ : kˣ := v ^ C.cartan i j * (v ^ (2 : ℤ)) ^ (m + 1) with hτ
    have e2 : (τ : k) = ρ * p ^ (m + 1) := by
      rw [hτ, Units.val_mul, Units.val_pow_eq_pow_val]
    have hlow : stringE k q C i j (m + 1) * (f * K₁) =
        ((τ⁻¹ : kˣ) : k) • (f * K₁ * stringE k q C i j (m + 1)) +
          γ • stringE k q C i j m := by
      have h1 := h.qString_succ_mul_f m
      have h2 := h.K_mul_qString (m + 1)
      rw [← mul_assoc]
      change qString ρ p x _ (m + 1) * f * K₁ = _
      rw [h1, add_mul, smul_mul_assoc, mul_assoc (qString ρ p x _ m), h.K'_mul, mul_one,
        mul_assoc f K₁, show stringE k q C i j (m + 1) = qString ρ p x _ (m + 1) from rfl, h2,
        mul_smul_comm, smul_smul, ← e2, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul,
        mul_assoc]
      rfl
    refine ⟨γ⁻¹ • (((τ⁻¹ : kˣ) : k) • (x * y) - y * x), ?_, ?_⟩
    · have e1 : single j (1 : ℤ) + (r - m) • single i 1 =
          single i 1 + (single j 1 + (r - (m + 1)) • single i 1) := by
        rw [show r - m = r - (m + 1) + 1 by omega, succ_nsmul]; abel
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) ?_)
      · rw [e1]; exact mul_mem_monomialSpan_add hEi hy
      · rw [e1, add_comm (single i (1 : ℤ))]; exact mul_mem_monomialSpan_add hy hEi
    · have hTi : T x = θ (-(f * K₁)) := by rw [hTE, braidE, if_pos rfl]
      rw [map_smul, map_sub, map_smul, map_mul, map_mul, hTy, hTi, ← map_mul, ← map_mul, ← map_smul,
        ← map_sub, ← map_smul, neg_mul, mul_neg, smul_neg, sub_neg_eq_add, hlow,
        neg_add_cancel_left, inv_smul_smul₀ hγ0]

/-- **Monomials in the strings are images of elements of `U⁺`**, with the reflected degree. -/
theorem exists_preimage_of_mem_closure {s : Uq k q (RootDatum.rootLattice C)}
    (hs : s ∈ Submonoid.closure {x | ∃ j, j ≠ i ∧ ∃ m : ℕ, x = stringE k q C i j m}) :
    ∃ μ : I →₀ ℤ, s ∈ gradedPart k q (RootDatum.rootLattice C) μ ∧
      ∃ y ∈ monomialSpan k q C (E k q (RootDatum.rootLattice C)) (C.rootLatticeReflection i μ),
        T y = θ s := by
  induction hs using Submonoid.closure_induction with
  | mem s hs =>
    obtain ⟨j, hj, m, rfl⟩ := hs
    refine ⟨single j 1 + m • single i 1, stringE_mem_gradedPart i j m, ?_⟩
    by_cases hm : m ≤ (-C.cartan i j).toNat
    · obtain ⟨y, hy, hTy⟩ := exists_preimage_stringE i hTE hnum hj hm
      refine ⟨y, ?_, hTy⟩
      have e : C.rootLatticeReflection i (single j 1 + m • single i 1) =
          single j 1 + ((-C.cartan i j).toNat - m) • single i (1 : ℤ) := by
        have hnn := C.cartan_nonpos i j (Ne.symm hj)
        rw [map_add, map_nsmul, rootLatticeReflection_single_one hj,
          C.rootLatticeReflection_single_self, smul_single, smul_single, smul_single, add_assoc,
          ← single_add]
        congr 2
        rw [nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hm]
        ring
      rwa [e]
    · exact ⟨0, zero_mem _, by
        rw [map_zero, stringE_eq_zero_of_toNat_lt (Ne.symm hj) (by omega), map_zero]⟩
  | one => exact ⟨0, SetLike.one_mem_graded _, 1,
      Submodule.subset_span ⟨[], by simp, by simp⟩, by rw [map_one, map_one]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨μ, hμ, y, hy, hTy⟩ := ha
    obtain ⟨ν, hν, z, hz, hTz⟩ := hb
    refine ⟨μ + ν, SetLike.mul_mem_graded hμ hν, y * z, ?_, by rw [map_mul, hTy, hTz, map_mul]⟩
    rw [map_add]
    exact mul_mem_monomialSpan_add hy hz

end Uq

end QuantumGroup
