/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.KoszulQuotient
import Canon.MatrixFactorization.Equivariant.PotentialEq
import Canon.MatrixFactorization.Equivariant.Tensor
import Canon.OblomkovRozansky.Generators
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# A tensor product with a stabilisation of a Koszul complex

Let `A` have a basis `θ^B` preserved in degree by the group, with the parities, leading part and
vanishing corrections of a stabilisation of the Koszul complex of rows vanishing on the image of
`j`.  Then, if `A ⊗ B` is a factorisation of zero, the coefficient of `θ^∅` makes what `B` is on
that image a quotient of it by a Koszul complex.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `MatrixFactorization.exists_isKoszulQuotient_tensor`.
-/

noncomputable section

open TensorProduct
open OblomkovRozansky (componentAt monomialAt koszulCoeff)

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S S' : BorelSpace G R₀ n ℓ} {F₁ F₂ : S.Point → ℂ} {A : MixedFactorization S F₁}
  {B : MixedFactorization S F₂} {ι : Type} [Fintype ι] [LinearOrder ι]

/-- A tensor product split along a basis of the left factor. -/
def basisSplit (e : Module.Basis (Finset ι) ℂ A.carrier) (V : Type*) [AddCommGroup V]
    [Module ℂ V] : A.carrier ⊗[ℂ] V ≃ₗ[ℂ] (Finset ι → V) :=
  (TensorProduct.equivFinsuppOfBasisLeft e).trans
    (Finsupp.linearEquivFunOnFinite ℂ V (Finset ι))

theorem componentAt_basisSplit (e : Module.Basis (Finset ι) ℂ A.carrier) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (C : Finset ι) (u : A.carrier) (v : V) :
    componentAt (basisSplit e V) C (u ⊗ₜ v) = e.repr u C • v := by
  simp [componentAt, basisSplit]

theorem monomialAt_basisSplit (e : Module.Basis (Finset ι) ℂ A.carrier) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (C : Finset ι) (v : V) :
    monomialAt (basisSplit e V) C v = e C ⊗ₜ v := by
  refine (basisSplit e V).injective (funext fun D => ?_)
  rw [show basisSplit e V (e C ⊗ₜ v) D = e.repr (e C) D • v from componentAt_basisSplit e D _ v,
    show basisSplit e V (monomialAt (basisSplit e V) C v) D =
      componentAt (basisSplit e V) D (monomialAt (basisSplit e V) C v) from rfl]
  by_cases h : D = C
  · subst h
    simp [OblomkovRozansky.componentAt_monomialAt_self]
  · simp [OblomkovRozansky.componentAt_monomialAt_of_ne _ h, Finsupp.single_eq_of_ne h]

omit [Fintype ι] [LinearOrder ι] in
/-- The powers of an involution diagonal in a basis. -/
theorem sign_pow_basis {p : ℕ} {e : Module.Basis (Finset ι) ℂ A.carrier}
    (hsign : ∀ C, A.sign (e C) = (-1 : ℂ) ^ (p + C.card) • e C) (k : ℕ) (C : Finset ι) :
    (A.sign ^ k) (e C) = (-1 : ℂ) ^ (k * (p + C.card)) • e C := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hsign, smul_smul, ← pow_add,
      Nat.succ_mul]

omit [Fintype ι] [LinearOrder ι] in
/-- An operator of parity `k` passes an involution. -/
theorem pow_comm_of_parity {W : Type*} [AddCommGroup W] [Module ℂ W] {σ L : W →ₗ[ℂ] W} {k : ℕ}
    (h : ∀ w, σ (L w) = (-1 : ℂ) ^ k • L (σ w)) (p : ℕ) (w : W) :
    (σ ^ p) (L w) = (-1 : ℂ) ^ (k * p) • L ((σ ^ p) w) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ' σ p, Module.End.mul_apply, ih, map_smul, h, smul_smul, ← pow_add,
      Module.End.mul_apply, Nat.mul_succ]

/-- **The quotient of a tensor product with a stabilisation.** -/
theorem exists_isKoszulQuotient_tensor (hF : ∀ z, (F₁ + F₂) z = (0 : S.Point → ℂ) z)
    {Q : MixedFactorization S' (0 : S'.Point → ℂ)} {j : S'.Point → S.Point}
    (hj : ∀ (h : EquivGroup G n ℓ) z, j (h • z) = h • j z)
    (hreg : ∀ a ∈ S.ring, (fun z => a (j z)) ∈ S'.ring)
    (hlift : ∀ a ∈ S'.ring, ∃ b ∈ S.ring, ∀ z, b (j z) = a z)
    {row : ι → S.leftInvariants} {p : ℕ} (e : Module.Basis (Finset ι) ℂ A.carrier)
    (hrow : ∀ a z, (row a : S.Point → ℂ) (j z) = 0)
    (hgraded : ∀ h C C', C.card ≠ C'.card → e.repr (A.rep h (e C)) C' = 0)
    (hleft : ∀ g, A.rep ((g, 1, 1) : EquivGroup G n ℓ) (e ∅) = e ∅)
    (hsign : ∀ C, A.sign (e C) = (-1 : ℂ) ^ (p + C.card) • e C)
    (hlow : ∀ z C C', C'.card < C.card →
      e.repr (A.diff ∅ z (e C)) C' = koszulCoeff (fun a => (row a : S.Point → ℂ)) z C C')
    (hzero : ∀ T, T ≠ ∅ → ∀ z C C', C'.card < C.card ∨ C' = ∅ → e.repr (A.diff T z (e C)) C' = 0)
    (L : B.carrier ≃ₗ[ℂ] Q.carrier) (hQrep : ∀ h v, Q.rep h (L v) = L (B.rep h v))
    (hQsign : ∀ v, Q.sign (L v) = L (B.sign v))
    (hQdiff : ∀ T z v, Q.diff T z (L v) = L (B.diff T (j z) v)) :
    ∃ (π : A.carrier ⊗[ℂ] B.carrier →ₗ[ℂ] Q.carrier) (c : EquivGroup G n ℓ →* ℂˣ),
      (∀ h, A.rep h (e ∅) = ((c h)⁻¹ : ℂˣ).val • e ∅) ∧
      IsKoszulQuotient (P := EquivariantFactorization.ofPotentialEqObj hF
        (EquivariantFactorization.tensorObj A B)) j (basisSplit e B.carrier) row π c p := by
  have hbottom : ∀ h, A.rep h (e ∅) = e.repr (A.rep h (e ∅)) ∅ • e ∅ := fun h => e.ext_elem
    fun C => by
      by_cases hC : C = ∅
      · simp [hC]
      · rw [hgraded h ∅ C (by simpa [eq_comm] using hC), map_smul]
        simp [Finsupp.single_eq_of_ne hC]
  let χ : EquivGroup G n ℓ →* ℂ :=
    { toFun := fun h => e.repr (A.rep h (e ∅)) ∅
      map_one' := by simp
      map_mul' := fun g h => by
        rw [map_mul, Module.End.mul_apply, hbottom h, map_smul, map_smul]
        simp [mul_comm] }
  have hcoord : ∀ h u, e.repr (A.rep h u) ∅ = χ h * e.repr u ∅ := fun h u => by
    refine LinearMap.congr_fun (f := e.coord ∅ ∘ₗ A.rep h) (g := χ h • e.coord ∅)
      (e.ext fun C => ?_) u
    by_cases hC : C = ∅
    · simp [hC, χ]
    · simp [hgraded h C ∅ (by simpa using hC), Finsupp.single_eq_of_ne (Ne.symm hC)]
  have hcoordσ : ∀ (k : ℕ) u, e.repr ((A.sign ^ k) u) ∅ = (-1 : ℂ) ^ (k * p) * e.repr u ∅ :=
    fun k u => by
      refine LinearMap.congr_fun (f := e.coord ∅ ∘ₗ (A.sign ^ k))
        (g := ((-1 : ℂ) ^ (k * p)) • e.coord ∅) (e.ext fun C => ?_) u
      by_cases hC : C = ∅
      · simp [hC, sign_pow_basis hsign]
      · simp [sign_pow_basis hsign, Finsupp.single_eq_of_ne (Ne.symm hC)]
  have hdiag : ∀ z, e.repr (A.diff ∅ z (e ∅)) ∅ = 0 := fun z => by
    have h := congrArg (fun w => e.repr w ∅) (A.homogeneous.parity ∅ z (e ∅))
    have h1 := hcoordσ 1 (A.diff ∅ z (e ∅))
    simp only [pow_one, one_mul] at h1
    simp only [h1, hsign, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    simp only [Finset.card_empty, Nat.cast_zero, add_zero, zpow_one] at h
    refine (mul_eq_zero.1 (show (-1 : ℂ) ^ p * 2 * e.repr (A.diff ∅ z (e ∅)) ∅ = 0 by
      linear_combination h)).resolve_left ?_
    simp
  have hdiff : ∀ T z u, e.repr (A.diff T (j z) u) ∅ = 0 := fun T z u => by
    refine LinearMap.congr_fun (f := e.coord ∅ ∘ₗ A.diff T (j z)) (g := 0) (e.ext fun C => ?_) u
    show e.repr (A.diff T (j z) (e C)) ∅ = 0
    by_cases hT : T = ∅
    · subst hT
      by_cases hC : C = ∅
      · subst hC
        exact hdiag _
      · rw [hlow _ C ∅ (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hC))]
        exact Finset.sum_eq_zero fun a _ => by simp [hrow]
    · exact hzero T hT _ _ _ (Or.inr rfl)
  let π : A.carrier ⊗[ℂ] B.carrier →ₗ[ℂ] Q.carrier :=
    L.toLinearMap ∘ₗ (B.sign ^ p) ∘ₗ componentAt (basisSplit e B.carrier) ∅
  have hπ : ∀ u v, π (u ⊗ₜ v) = e.repr u ∅ • L ((B.sign ^ p) v) := fun u v => by
    simp [π, componentAt_basisSplit]
  have hχ : ∀ h, χ h * χ h⁻¹ = 1 := fun h => by rw [← map_mul, mul_inv_cancel, map_one]
  have hgradedT : ∀ h (C C' : Finset ι), C.card ≠ C'.card → ∀ v : B.carrier,
      componentAt (basisSplit e B.carrier) C' (TensorProduct.map (A.rep h) (B.rep h)
        (monomialAt (basisSplit e B.carrier) C v)) = 0 := fun h C C' hC v => by
    rw [monomialAt_basisSplit, map_tmul, componentAt_basisSplit, hgraded h C C' hC, zero_smul]
  have hsignT : ∀ (C C' : Finset ι), C.card ≠ C'.card → ∀ v : B.carrier,
      componentAt (basisSplit e B.carrier) C' (TensorProduct.map A.sign B.sign
        (monomialAt (basisSplit e B.carrier) C v)) = 0 := fun C C' hC v => by
    rw [monomialAt_basisSplit, map_tmul, componentAt_basisSplit, hsign, map_smul]
    simp [Finsupp.single_eq_of_ne (fun e' : C' = C => hC (e' ▸ rfl))]
  have hD : ∀ T z (u : A.carrier) (v : B.carrier),
      EquivariantFactorization.tensorDiff A B T z (u ⊗ₜ v) =
        A.diff T z u ⊗ₜ v + (A.sign ^ ((1 : ℤ) + T.card).natAbs) u ⊗ₜ B.diff T z v :=
    fun T z u v => rfl
  have hlowT : ∀ T z (C C' : Finset ι), C'.card < C.card → (T ≠ ∅ ∨ C'.card + 1 < C.card) →
      ∀ v : B.carrier, componentAt (basisSplit e B.carrier) C'
        (EquivariantFactorization.tensorDiff A B T z
          (monomialAt (basisSplit e B.carrier) C v)) = 0 := fun T z C C' hC hor v => by
    rw [monomialAt_basisSplit, hD, map_add, componentAt_basisSplit, componentAt_basisSplit,
      sign_pow_basis hsign, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (fun h : C' = C => hC.ne (h ▸ rfl)), smul_zero, zero_smul, add_zero]
    rcases eq_or_ne T ∅ with rfl | hT
    · rw [hlow z C C' hC, koszulCoeff, Finset.sum_eq_zero fun a ha => if_neg fun h => ?_,
        zero_smul]
      rcases hor with h' | h'
      · exact h' rfl
      · rw [h, Finset.card_erase_of_mem ha] at h'
        omega
    · rw [hzero T hT z C C' (Or.inl hC), zero_smul]
  have hleadT : ∀ z (C C' : Finset ι), C'.card + 1 = C.card →
      ∀ v : B.carrier, componentAt (basisSplit e B.carrier) C'
        (EquivariantFactorization.tensorDiff A B ∅ z (monomialAt (basisSplit e B.carrier) C v)) =
        koszulCoeff (fun a => (row a : S.Point → ℂ)) z C C' • v := fun z C C' hC v => by
    rw [monomialAt_basisSplit, hD, map_add, componentAt_basisSplit, componentAt_basisSplit,
      sign_pow_basis hsign, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (fun h : C' = C => by subst h; omega), smul_zero, zero_smul,
      add_zero, hlow z C C' (by omega)]
  have hinv : ∀ v, (B.sign ^ p) ((B.sign ^ p) v) = v := fun v => by
    rw [← Module.End.mul_apply, ← pow_add, ← two_mul, pow_mul,
      show B.sign ^ 2 = 1 from LinearMap.ext fun v => by simp [pow_two, B.sign_sign], one_pow,
      Module.End.one_apply]
  have hker : ∀ w, π w = 0 ↔ componentAt (basisSplit e B.carrier) ∅ w = 0 := fun w =>
    ⟨fun h => Function.LeftInverse.injective hinv (L.injective (h.trans (by simp))),
      fun h => by simp [π, h]⟩
  refine ⟨π, χ.toHomUnits⁻¹, fun h => ?_,
    { equivariant := hj
      regular := hreg
      lift := hlift
      graded := fun h C C' hC v => ?_
      graded_sign := fun C C' hC v => ?_
      low := fun T z C C' hC hor v => ?_
      lead := fun z C C' hC v => ?_
      surjective := fun q => ⟨e ∅ ⊗ₜ (B.sign ^ p) (L.symm q), ?_⟩
      ker := fun w => ?_
      left := fun g => ?_
      rep := fun h w => ?_
      sign := fun w => ?_
      diff := fun T z w => ?_ }⟩
  · rw [MonoidHom.inv_apply, inv_inv]
    exact hbottom h
  · exact hgradedT h C C' hC v
  · exact hsignT C C' hC v
  · exact hlowT T z C C' hC hor v
  · exact hleadT z C C' hC v
  · exact (hπ _ _).trans (by simp [hinv])
  · exact hker w
  · refine Units.ext ?_
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, Units.val_one,
      show ((χ.toHomUnits ((g, 1, 1) : EquivGroup G n ℓ) : ℂˣ) : ℂ) = χ (g, 1, 1) from rfl,
      show χ ((g, 1, 1) : EquivGroup G n ℓ) = e.repr (A.rep (g, 1, 1) (e ∅)) ∅ from rfl, hleft]
    simp
  · show Q.rep h (π w) = _ • π (TensorProduct.map (A.rep h) (B.rep h) w)
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, smul_add, ha, hb]
    | tmul u v =>
      rw [map_tmul]
      rw [hπ, hπ, map_smul, hQrep, hcoord, smul_smul, MonoidHom.inv_apply,
        Units.val_inv_eq_inv_val, show ((χ.toHomUnits h : ℂˣ) : ℂ) = χ h from rfl, ← mul_assoc,
        inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one (hχ h)), one_mul,
        pow_comm_of_parity (σ := B.sign) (L := B.rep h) (k := 0)
          (fun v => by simpa using B.sign_rep h v)]
      simp
  · show Q.sign (π w) = _ • π (TensorProduct.map A.sign B.sign w)
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, smul_add, ha, hb]
    | tmul u v =>
      rw [map_tmul]
      rw [hπ, hπ, map_smul, hQsign, smul_smul, ← Module.End.mul_apply B.sign, ← pow_succ',
        ← pow_one A.sign, hcoordσ, one_mul, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
        neg_one_sq, one_pow, one_mul, pow_succ, Module.End.mul_apply]
  · show π (EquivariantFactorization.tensorDiff A B T (j z) w) = Q.diff T z (π w)
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul u v =>
      rw [hD, map_add, hπ, hπ, hπ, hdiff, zero_smul, zero_add, map_smul, hQdiff, hcoordσ,
        pow_comm_of_parity (σ := B.sign) (L := B.diff T (j z)) (k := 1 + T.card)
          (fun v => by rw [B.homogeneous.parity, ← zpow_natCast]; norm_cast),
        map_smul, smul_smul, show ((1 : ℤ) + T.card).natAbs = 1 + T.card by omega,
        mul_right_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

end MatrixFactorization
