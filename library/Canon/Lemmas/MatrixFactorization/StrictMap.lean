/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MatrixFactorization.Equivariant.Strict
import Canon.MatrixFactorization.Equivariant.Tensor

/-!
# Linear maps commuting with the total operators, and constant factorizations

A linear map of the underlying spaces of two equivariant factorizations that commutes with the root
subgroups, the parities and the fields carries forms to forms and commutes with the total
operators.  A rational representation is a factorization of zero with no differential.

## Main definitions

* `MatrixFactorization.EquivariantFactorization.IsStrictMap`: such a linear map.
* `MatrixFactorization.EquivariantFactorization.constantObj`: a representation as a factorization.

## Main results

* `MatrixFactorization.EquivariantFactorization.IsStrictMap.mapValues_total`.
* `MatrixFactorization.EquivariantFactorization.IsStrictMap.tensor`: tensor products.
-/

noncomputable section

open TensorProduct

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace Forms

variable {I : Type*} {Z : Type*} {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
  [Module ℂ V']

/-- A linear map of the values of forms. -/
def mapValues (L : V →ₗ[ℂ] V') : (Finset I → Z → V) →ₗ[ℂ] Finset I → Z → V' where
  toFun m T z := L (m T z)
  map_add' _ _ := funext fun _ => funext fun _ => map_add L _ _
  map_smul' c _ := funext fun _ => funext fun _ => map_smul L c _

@[simp]
theorem mapValues_apply (L : V →ₗ[ℂ] V') (m : Finset I → Z → V) (T : Finset I) (z : Z) :
    mapValues L m T z = L (m T z) :=
  rfl

end Forms

namespace EquivariantFactorization

open BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {F F' F₁ F₁' : S.Point → ℂ}

/-- A linear map commuting with the root subgroups, the parities and the fields. -/
structure IsStrictMap (X : MixedFactorization S F) (Y : MixedFactorization S F')
    (L : X.carrier →ₗ[ℂ] Y.carrier) : Prop where
  rep_root : ∀ (a : Root n ℓ) (t : ℂ) w,
    L (X.rep (rootSubgroup a t) w) = Y.rep (rootSubgroup a t) (L w)
  sign : ∀ w, L (X.sign w) = Y.sign (L w)
  diff : ∀ T z w, L (X.diff T z w) = Y.diff T z (L w)

variable {X : MixedFactorization S F} {Y : MixedFactorization S F'}
  {L : X.carrier →ₗ[ℂ] Y.carrier}

/-- Such a map commutes with the total operators. -/
theorem IsStrictMap.mapValues_total (hL : IsStrictMap X Y L)
    {m : Finset (Root n ℓ) → S.Point → X.carrier} (hm : m ∈ S.cochains X.carrier) :
    Forms.mapValues L (X.total m) = Y.total (Forms.mapValues L m) := by
  have hlie : ∀ (a : Root n ℓ) T z, S.lie Y.rep a (Forms.mapValues L m T) z =
      L (S.lie X.rep a (m T) z) := fun a T z =>
    congrFun (lie_pointwise X.rational (ρ' := Y.rep) (L := fun _ : S.Point => L) a
      (fun t _ w => hL.rep_root a t w) (hm T)) z
  have hcp : ∀ (k : ℕ) U z w, L ((conjParity X.sign X.sign ^ k) (X.diff U z) w) =
      (conjParity Y.sign Y.sign ^ k) (Y.diff U z) (L w) := by
    intro k U z
    induction k with
    | zero => intro w; simp [hL.diff]
    | succ k ih =>
      intro w
      simp only [pow_succ', Module.End.mul_apply]
      show L (X.sign _) = Y.sign _
      rw [hL.sign, LinearMap.comp_apply, ih, hL.sign]
      rfl
  funext T z
  show L (S.ceOn X.rep Finset.univ m T z + S.act X.sign X.sign X.diff m T z) =
    S.ceOn Y.rep Finset.univ (Forms.mapValues L m) T z +
      S.act Y.sign Y.sign Y.diff (Forms.mapValues L m) T z
  rw [map_add]
  congr 1
  · simp only [ceOn, Finset.sum_apply, Pi.sub_apply, map_sum, map_sub, Forms.ext_apply,
      bracketForm, Forms.int, lieForm, hlie, apply_ite (DFunLike.coe L), map_zero, map_smul,
      Forms.mapValues_apply]
  · simp only [act, Forms.mul, map_sum, map_smul, LinearMap.id_apply, hcp, Forms.mapValues_apply]

theorem IsStrictMap.comp {Z : MixedFactorization S F₁}
    {K : Y.carrier →ₗ[ℂ] Z.carrier} (hK : IsStrictMap Y Z K) (hL : IsStrictMap X Y L) :
    IsStrictMap X Z (K ∘ₗ L) where
  rep_root a t w := by simp [hL.rep_root, hK.rep_root]
  sign w := by simp [hL.sign, hK.sign]
  diff T z w := by simp [hL.diff, hK.diff]

/-- Tensor products of such maps. -/
theorem IsStrictMap.tensor {X' : MixedFactorization S F₁}
    {Y' : MixedFactorization S F₁'} {L' : X'.carrier →ₗ[ℂ] Y'.carrier}
    (hL : IsStrictMap X Y L) (hL' : IsStrictMap X' Y' L') :
    IsStrictMap (tensorObj X X') (tensorObj Y Y') (TensorProduct.map L L') where
  rep_root a t := LinearMap.congr_fun (f := TensorProduct.map L L' ∘ₗ
      X.rep.tprod X'.rep (rootSubgroup a t))
    (g := Y.rep.tprod Y'.rep (rootSubgroup a t) ∘ₗ TensorProduct.map L L')
    (TensorProduct.ext' fun w v => by
      simp [Representation.tprod_apply, hL.rep_root, hL'.rep_root])
  sign := LinearMap.congr_fun (f := TensorProduct.map L L' ∘ₗ TensorProduct.map X.sign X'.sign)
    (g := TensorProduct.map Y.sign Y'.sign ∘ₗ TensorProduct.map L L')
    (TensorProduct.ext' fun w v => by simp [hL.sign, hL'.sign])
  diff T z := by
    have hpow : ∀ (k : ℕ) w, L ((X.sign ^ k) w) = (Y.sign ^ k) (L w) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => intro w; simp [pow_succ', hL.sign, ih]
    exact LinearMap.congr_fun (f := TensorProduct.map L L' ∘ₗ tensorDiff X X' T z)
      (g := tensorDiff Y Y' T z ∘ₗ TensorProduct.map L L')
      (TensorProduct.ext' fun w v => by
        simp [tensorDiff, leftField, rightField, hL.diff, hL'.diff, hpow])

/-- A rational representation as a factorization of zero with no differential. -/
def constantObj (S : BorelSpace G R₀ n ℓ) {U : Type} [AddCommGroup U] [Module ℂ U]
    (θ : Representation ℂ (EquivGroup G n ℓ) U) (hθ : IsRationalRep R₀ θ) :
    MixedFactorization S (0 : S.Point → ℂ) where
  carrier := U
  rep := θ
  rational := hθ
  sign := LinearMap.id
  sign_sign _ := rfl
  sign_rep _ _ := rfl
  diff := 0
  homogeneous := isHomogeneous_zero _
  filtered := ⟨1, fun k => if k = 0 then ⊤ else ⊥, if_pos rfl, if_neg one_ne_zero,
    fun i j h => by
      by_cases hi : i = 0
      · simp [hi]
      · simp [hi, show j ≠ 0 by omega],
    fun k h w hw => by
      by_cases hk : k = 0
      · simp [hk]
      · simp_all,
    fun k w hw => hw, fun T _ z k w _ => by simp⟩
  total_total m hm := by
    have h : ∀ x, S.totalOp θ LinearMap.id (0 : S.Field U U) x = S.ce θ x := fun x => by
      simp [totalOp, zero_act]
    rw [h, h, ce, ce, ceOn_ceOn hθ hm]
    funext T z
    simp [potentialMul]

end EquivariantFactorization

end MatrixFactorization
