/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.KoszulQuotientTensor
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Monomials of a tensor product

Let the space of the right factor of a tensor product be spanned by monomials `θ^B ⊗ U`, along
which its operators have scalar components and its parity is that of `|B|`.  On the monomials of
the tensor product, twisted by as many powers of the parity of the left factor, those operators
keep their components without a sign, and those of the left factor act diagonally.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.tensorMonomials`: the monomials.

## Main results

* `MatrixFactorization.componentAt_tensorMonomials_rep`,
  `MatrixFactorization.componentAt_tensorMonomials_sign`,
  `MatrixFactorization.componentAt_tensorMonomials_diff`: the operators along them.
-/

noncomputable section

open TensorProduct
open OblomkovRozansky (componentAt monomialAt)

namespace MatrixFactorization

/-- A power of an involution is one. -/
def involutionPower {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : W →ₗ[ℂ] W)
    (hσ : ∀ w, σ (σ w) = w) (k : ℕ) : W ≃ₗ[ℂ] W :=
  LinearEquiv.ofInvolutive (σ ^ k) fun w => by
    have h : σ * σ = 1 := LinearMap.ext hσ
    rw [← Module.End.mul_apply, ← (Commute.refl σ).mul_pow, h, one_pow, Module.End.one_apply]

theorem involutionPower_apply {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : W →ₗ[ℂ] W)
    (hσ : ∀ w, σ (σ w) = w) (k : ℕ) (w : W) : involutionPower σ hσ k w = (σ ^ k) w :=
  rfl

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F₁ F₂ : S.Point → ℂ} (A : MixedFactorization S F₁)
  {B : MixedFactorization S F₂} {ι : Type} [Fintype ι] [LinearOrder ι] {U : Type}
  [AddCommGroup U] [Module ℂ U]

/-- The monomials of a tensor product, with the parity of the left factor. -/
def tensorMonomials (L : B.carrier ≃ₗ[ℂ] (Finset ι → U)) :
    A.carrier ⊗[ℂ] B.carrier ≃ₗ[ℂ] (Finset ι → A.carrier ⊗[ℂ] U) :=
  (TensorProduct.congr (LinearEquiv.refl ℂ A.carrier) L).trans
    ((TensorProduct.piRight ℂ ℂ A.carrier fun _ : Finset ι => U).trans
      (LinearEquiv.piCongrRight fun C : Finset ι =>
        TensorProduct.congr (involutionPower A.sign A.sign_sign C.card) (LinearEquiv.refl ℂ U)))

variable {A} (L : B.carrier ≃ₗ[ℂ] (Finset ι → U))

theorem componentAt_tensorMonomials (C : Finset ι) (a : A.carrier) (b : B.carrier) :
    componentAt (tensorMonomials A L) C (a ⊗ₜ b) =
      (A.sign ^ C.card) a ⊗ₜ componentAt L C b := by
  simp [componentAt, tensorMonomials, involutionPower_apply]

theorem monomialAt_tensorMonomials (C : Finset ι) (a : A.carrier) (u : U) :
    monomialAt (tensorMonomials A L) C (a ⊗ₜ u) = (A.sign ^ C.card) a ⊗ₜ monomialAt L C u := by
  suffices h : ∀ D, componentAt (tensorMonomials A L) D
      (monomialAt (tensorMonomials A L) C (a ⊗ₜ u)) =
        componentAt (tensorMonomials A L) D ((A.sign ^ C.card) a ⊗ₜ monomialAt L C u) from
    (tensorMonomials A L).injective (funext h)
  intro D
  rw [componentAt_tensorMonomials]
  rcases eq_or_ne D C with rfl | h
  · rw [OblomkovRozansky.componentAt_monomialAt_self,
      OblomkovRozansky.componentAt_monomialAt_self, ← involutionPower_apply _ A.sign_sign,
      ← involutionPower_apply _ A.sign_sign]
    exact congrArg (· ⊗ₜ[ℂ] u)
      ((involutionPower A.sign A.sign_sign D.card).symm_apply_apply a).symm
  · rw [OblomkovRozansky.componentAt_monomialAt_of_ne _ h,
      OblomkovRozansky.componentAt_monomialAt_of_ne _ h, tmul_zero]

variable {p : ℕ}
  (hsign : ∀ C C' u, componentAt L C' (B.sign (monomialAt L C u)) =
    if C' = C then (-1 : ℂ) ^ (p + C.card) • u else 0)

include hsign in
/-- The parity of `B` on a component. -/
theorem componentAt_sign_of_diagonal (C : Finset ι) (b : B.carrier) :
    componentAt L C (B.sign b) = (-1 : ℂ) ^ (p + C.card) • componentAt L C b := by
  conv_lhs => rw [← OblomkovRozansky.sum_monomialAt_componentAt L b]
  simp only [map_sum, hsign]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ C)]

omit [Fintype ι] [LinearOrder ι] in
/-- Signs that agree on a vector differ on it by a sign of even parity. -/
theorem eq_neg_one_pow_smul {i j k : ℕ} (hk : Even (i + j + k)) {x : U}
    (h : (-1 : ℂ) ^ i • x = (-1 : ℂ) ^ j • x) : x = (-1 : ℂ) ^ k • x := by
  have h' := congrArg ((-1 : ℂ) ^ i • ·) h
  simp only [smul_smul, ← pow_add] at h'
  rwa [Even.neg_one_pow ⟨i, rfl⟩, one_smul,
    show (-1 : ℂ) ^ (i + j) = (-1) ^ k by
      refine mul_right_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0)) ?_
      rw [← pow_add, ← pow_add, hk.neg_one_pow, Even.neg_one_pow ⟨k, rfl⟩]] at h'

omit [Fintype ι] [LinearOrder ι] in
theorem pow_sign_of_even (a : A.carrier) {k : ℕ} (h : Even k) : (A.sign ^ k) a = a := by
  obtain ⟨m, rfl⟩ := h
  rw [pow_add, Module.End.mul_apply, ← involutionPower_apply _ A.sign_sign,
    ← involutionPower_apply _ A.sign_sign]
  exact (involutionPower A.sign A.sign_sign m).symm_apply_apply a

omit [Fintype ι] [LinearOrder ι] in
/-- A coefficient between parities that do not fit vanishes. -/
theorem smul_tmul_pow_sign (a : A.carrier) (u : U) (c : ℂ) {k : ℕ}
    (h : c • u = (-1 : ℂ) ^ k • (c • u)) :
    (A.sign ^ k) a ⊗ₜ[ℂ] (c • u) = c • (a ⊗ₜ[ℂ] u) := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [pow_sign_of_even a hk, tmul_smul]
  · rw [hk.neg_one_pow, neg_one_smul] at h
    have h2 : c • u = 0 := by
      have : (2 : ℂ) • (c • u) = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    rw [h2, tmul_zero, ← tmul_smul, h2, tmul_zero]

include hsign in
/-- **The group along the monomials.** -/
theorem componentAt_tensorMonomials_rep {h : EquivGroup G n ℓ} {τ : U →ₗ[ℂ] U} {C C' : Finset ι}
    {r : ℂ} (hrep : ∀ u, componentAt L C' (B.rep h (monomialAt L C u)) = r • τ u)
    (m : A.carrier ⊗[ℂ] U) :
    componentAt (tensorMonomials A L) C'
        ((A.rep.tprod B.rep) h
            (monomialAt (tensorMonomials A L) C m)) =
      r • TensorProduct.map (A.rep h) τ m := by
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul a u =>
    rw [monomialAt_tensorMonomials, TensorProduct.map_tmul, Representation.tprod_apply,
      TensorProduct.map_tmul, componentAt_tensorMonomials, hrep,
      show A.rep h ((A.sign ^ C.card) a) = (A.sign ^ C.card) (A.rep h a) by
        rw [pow_comm_of_parity (L := A.rep h) (k := 0) (σ := A.sign)
          (fun w => by simp [A.sign_rep]) C.card a]
        simp,
      ← Module.End.mul_apply, ← pow_add]
    refine smul_tmul_pow_sign _ _ r ?_
    have hp := congrArg (componentAt L C') (B.sign_rep h (monomialAt L C u))
    rw [componentAt_sign_of_diagonal L hsign, hrep,
      show B.sign (monomialAt L C u) = (-1 : ℂ) ^ (p + C.card) • monomialAt L C u from
        IsKoszulQuotient.ext_componentAt (Φ := L) fun D => by
          rw [hsign, map_smul]
          split_ifs with hD
          · subst hD
            rw [OblomkovRozansky.componentAt_monomialAt_self]
          · rw [OblomkovRozansky.componentAt_monomialAt_of_ne _ hD, smul_zero],
      map_smul, map_smul, hrep] at hp
    exact eq_neg_one_pow_smul (i := p + C'.card) (j := p + C.card)
      ⟨p + C.card + C'.card, by ring⟩ hp

include hsign in
/-- **The parity along the monomials.** -/
theorem componentAt_tensorMonomials_sign (C C' : Finset ι) (m : A.carrier ⊗[ℂ] U) :
    componentAt (tensorMonomials A L) C'
        (TensorProduct.map A.sign B.sign
            (monomialAt (tensorMonomials A L) C m)) =
      if C' = C then (-1 : ℂ) ^ (p + C.card) • A.sign.rTensor U m else 0 := by
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero, ite_self]
  | add x y hx hy =>
    simp only [map_add, smul_add, hx, hy]
    split_ifs
    exacts [rfl, add_zero 0]
  | tmul a u =>
    rw [monomialAt_tensorMonomials, TensorProduct.map_tmul, componentAt_tensorMonomials, hsign]
    split_ifs with h
    · subst h
      rw [LinearMap.rTensor_tmul, ← tmul_smul, ← Module.End.mul_apply A.sign, ← pow_succ',
        ← Module.End.mul_apply (A.sign ^ C'.card), ← pow_add,
        show C'.card + (C'.card + 1) = C'.card + C'.card + 1 from (Nat.add_assoc _ _ _).symm,
        pow_succ, Module.End.mul_apply, pow_sign_of_even _ ⟨C'.card, rfl⟩]
    · rw [tmul_zero]

include hsign in
/-- **The operators along the monomials.** -/
theorem componentAt_tensorMonomials_diff {T : Finset (Root n ℓ)} {z : S.Point} {C C' : Finset ι}
    {c : ℂ} (hdiff : ∀ u, componentAt L C' (B.diff T z (monomialAt L C u)) = c • u)
    (m : A.carrier ⊗[ℂ] U) :
    componentAt (tensorMonomials A L) C'
        (EquivariantFactorization.tensorDiff A B T z
            (monomialAt (tensorMonomials A L) C m)) =
      c • m + if C' = C then (-1 : ℂ) ^ ((1 + T.card) * C.card) • (A.diff T z).rTensor U m
        else 0 := by
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero, ite_self, add_zero]
  | add x y hx hy =>
    simp only [map_add, smul_add, hx, hy]
    split_ifs <;> abel
  | tmul a u =>
    have hk : ((1 : ℤ) + T.card).natAbs = 1 + T.card := by omega
    rw [monomialAt_tensorMonomials]
    show componentAt (tensorMonomials A L) C'
      (A.diff T z ((A.sign ^ C.card) a) ⊗ₜ monomialAt L C u +
        (A.sign ^ ((1 : ℤ) + T.card).natAbs) ((A.sign ^ C.card) a) ⊗ₜ
          B.diff T z (monomialAt L C u)) = _
    rw [map_add, componentAt_tensorMonomials, componentAt_tensorMonomials, hdiff, hk,
      show (A.sign ^ C'.card) ((A.sign ^ (1 + T.card)) ((A.sign ^ C.card) a)) =
          (A.sign ^ (C'.card + (1 + T.card) + C.card)) a by
        simp only [← Module.End.mul_apply, ← pow_add, add_assoc], add_comm]
    congr 1
    · refine smul_tmul_pow_sign _ _ c ?_
      have hp := congrArg (componentAt L C') (B.homogeneous.parity T z (monomialAt L C u))
      rw [componentAt_sign_of_diagonal L hsign, hdiff,
        show B.sign (monomialAt L C u) = (-1 : ℂ) ^ (p + C.card) • monomialAt L C u from
          IsKoszulQuotient.ext_componentAt (Φ := L) fun D => by
            rw [hsign, map_smul]
            split_ifs with hD
            · subst hD
              rw [OblomkovRozansky.componentAt_monomialAt_self]
            · rw [OblomkovRozansky.componentAt_monomialAt_of_ne _ hD, smul_zero],
        map_smul, map_smul] at hp
      simp only [map_smul, hdiff] at hp
      rw [smul_smul ((-1 : ℂ) ^ ((1 : ℤ) + T.card)),
        show (1 : ℤ) + T.card = ((1 + T.card : ℕ) : ℤ) by omega, zpow_natCast, ← pow_add] at hp
      exact eq_neg_one_pow_smul (i := p + C'.card) (j := 1 + T.card + (p + C.card))
        ⟨p + C'.card + C.card + (1 + T.card), by ring⟩ hp
    · split_ifs with h
      · subst h
        rw [OblomkovRozansky.componentAt_monomialAt_self, LinearMap.rTensor_tmul, smul_tmul']
        congr 1
        rw [pow_comm_of_parity (L := A.diff T z) (σ := A.sign) (k := 1 + T.card) (fun w => by
          rw [A.homogeneous.parity, show (1 : ℤ) + T.card = ((1 + T.card : ℕ) : ℤ) by omega,
            zpow_natCast]) C'.card,
          show (A.sign ^ C'.card) ((A.sign ^ C'.card) a) = a by
            rw [← Module.End.mul_apply, ← pow_add, pow_sign_of_even _ ⟨C'.card, rfl⟩]]
      · rw [OblomkovRozansky.componentAt_monomialAt_of_ne _ h, tmul_zero]

end MatrixFactorization

end
