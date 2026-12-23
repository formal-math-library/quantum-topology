/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CechHomotopyInvariance
import Canon.Lemmas.OblomkovRozansky.CechMap
import Canon.Lemmas.OblomkovRozansky.ConvolutionClosure
import Canon.Lemmas.OblomkovRozansky.FinitenessUnfoldPullback
import Canon.Lemmas.OblomkovRozansky.FrameExterior

/-!
# Moving the exterior power of the tautological bundle

An exterior power of the dual of the standard representation of `GL n × T_sc` is a constant factor,
so it restricts to the exterior power of the dual tautological bundle on the closure and passes
into either factor of a convolution.  In the cyclic product of two factorisations it passes from
one to the other when the two copies and the two factors are exchanged, with the sign of their
parities.

## Main results

* `OblomkovRozansky.nonempty_exteriorDual_twist`: on the closure.
* `OblomkovRozansky.nonempty_projection`: into the first factor of a convolution.
* `OblomkovRozansky.nonempty_cyclicSwap`: the exchange in the cyclic product.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace CategoryTheory
open scoped TensorProduct

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F F' : S.Point → ℂ}

/-- The exchange of two factors with the sign of their parities. -/
def paritySwap {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (σ : A →ₗ[ℂ] A) (τ : B →ₗ[ℂ] B) : A ⊗[ℂ] B →ₗ[ℂ] B ⊗[ℂ] A :=
  (2 : ℂ)⁻¹ • ((LinearMap.id + TensorProduct.map τ LinearMap.id +
    TensorProduct.map LinearMap.id σ - TensorProduct.map τ σ) ∘ₗ
      (TensorProduct.comm ℂ A B).toLinearMap)

section ParitySwap

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {σ : A →ₗ[ℂ] A} {τ : B →ₗ[ℂ] B}

theorem paritySwap_tmul (σ : A →ₗ[ℂ] A) (τ : B →ₗ[ℂ] B) (a : A) (b : B) :
    paritySwap σ τ (a ⊗ₜ b) =
      (2 : ℂ)⁻¹ • (b ⊗ₜ a + τ b ⊗ₜ a + b ⊗ₜ σ a - τ b ⊗ₜ σ a) := by
  simp [paritySwap]

theorem paritySwap_paritySwap (hσ : ∀ a, σ (σ a) = a) (hτ : ∀ b, τ (τ b) = b) (t : A ⊗[ℂ] B) :
    paritySwap τ σ (paritySwap σ τ t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [paritySwap_tmul, map_smul, map_add, map_sub, hσ, hτ, smul_add, smul_sub, smul_smul]
    module
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The exchange as an equivalence. -/
def paritySwapEquiv (hσ : ∀ a, σ (σ a) = a) (hτ : ∀ b, τ (τ b) = b) :
    A ⊗[ℂ] B ≃ₗ[ℂ] B ⊗[ℂ] A :=
  LinearEquiv.ofLinearMap (paritySwap σ τ) (paritySwap τ σ)
    (LinearMap.ext (paritySwap_paritySwap hτ hσ)) (LinearMap.ext (paritySwap_paritySwap hσ hτ))

end ParitySwap

namespace EquivariantFactorization

/-- The exchange of the factors of a tensor product commutes with the fields. -/
theorem isStrictMap_paritySwap (X : MixedFactorization S F)
    (Y : MixedFactorization S F') :
    IsStrictMap (tensorObj X Y) (tensorObj Y X) (paritySwap X.sign Y.sign) where
  rep_root a t := LinearMap.congr_fun (f := paritySwap X.sign Y.sign ∘ₗ
      X.rep.tprod Y.rep (rootSubgroup a t))
    (g := Y.rep.tprod X.rep (rootSubgroup a t) ∘ₗ paritySwap X.sign Y.sign)
    (TensorProduct.ext' fun x y => by
      simp [paritySwap_tmul, Representation.tprod_apply, X.sign_rep, Y.sign_rep])
  sign := LinearMap.congr_fun (f := paritySwap X.sign Y.sign ∘ₗ TensorProduct.map X.sign Y.sign)
    (g := TensorProduct.map Y.sign X.sign ∘ₗ paritySwap X.sign Y.sign)
    (TensorProduct.ext' fun x y => by simp [paritySwap_tmul])
  diff T z := LinearMap.congr_fun (f := paritySwap X.sign Y.sign ∘ₗ tensorDiff X Y T z)
    (g := tensorDiff Y X T z ∘ₗ paritySwap X.sign Y.sign)
    (TensorProduct.ext' fun x y => by
      have ha := fun w => X.homogeneous.parity T z w
      have hb := fun w => Y.homogeneous.parity T z w
      simp only [tensorDiff, leftField, rightField, Pi.add_apply, LinearMap.comp_apply,
        LinearMap.add_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul, map_add,
        paritySwap_tmul, map_smul, map_sub]
      rcases Nat.even_or_odd T.card with hk | hk
      · have h : ((1 : ℤ) + T.card).natAbs % 2 = 1 % 2 := by
          obtain ⟨j, hj⟩ := hk
          omega
        simp only [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, hk.neg_one_pow,
          zpow_one, mul_one, neg_smul, one_smul] at ha hb
        simp only [involution_pow_eq X.sign_sign h, involution_pow_eq Y.sign_sign h, pow_one,
          ha, hb, X.sign_sign, Y.sign_sign, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
        module
      · have h : ((1 : ℤ) + T.card).natAbs % 2 = 0 % 2 := by
          obtain ⟨j, hj⟩ := hk
          omega
        simp only [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, hk.neg_one_pow,
          zpow_one, mul_neg, mul_one, neg_neg, one_smul] at ha hb
        simp only [involution_pow_eq X.sign_sign h, involution_pow_eq Y.sign_sign h, pow_zero,
          Module.End.one_apply, ha, hb]
        module)

/-- The exchange of two factors, as an isomorphism with constant coefficients. -/
def paritySwapIso (X : MixedFactorization S F) (Y : MixedFactorization S F') :
    ConstantIso (tensorObj X Y) (tensorObj Y X) where
  toEquiv := paritySwapEquiv X.sign_sign Y.sign_sign
  isConstant := (isStrictMap_paritySwap X Y).isConstantMap fun h =>
    LinearMap.congr_fun (f := paritySwap X.sign Y.sign ∘ₗ X.rep.tprod Y.rep h)
      (g := Y.rep.tprod X.rep h ∘ₗ paritySwap X.sign Y.sign)
      (TensorProduct.ext' fun x y => by
        simp [paritySwap_tmul, Representation.tprod_apply, X.sign_rep, Y.sign_rep])

end EquivariantFactorization

namespace BorelSpace

variable {ℓ' : ℕ} {S' : BorelSpace G R₀ n ℓ'} {W W' V V' : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

theorem rightField_zero (σ : W →ₗ[ℂ] W) (p : ℤ) :
    S.rightField σ p (0 : S.Field V V') = 0 :=
  funext fun _ => funext fun _ => TensorProduct.map_zero_right _

theorem Morphism.comap_zero (φ : Morphism S' S) :
    φ.comap (0 : S.Field W W') = 0 :=
  map_zero (AddMonoidHom.mk' φ.comap (Forms.comap_add φ.toFun))

namespace CopyMap

variable {G' : Type} [Group G'] {R₀' : Subalgebra ℂ (G' → ℂ)} {T' : BorelSpace G' R₀' n ℓ'}
  (φ : CopyMap T' S)

theorem pull_potentialMul (a : S.Point → ℂ) (m : Finset (Root n ℓ) → S.Point → W) :
    φ.pull (S.potentialMul a m) = T'.potentialMul (fun z => a (φ.toFun z)) (φ.pull m) := by
  funext T z
  simp only [Forms.reindex_apply, potentialMul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun A _ => smul_comm _ _ _

theorem pull_formRep (ρ : Representation ℂ (EquivGroup G n ℓ) W) (s : StrongGroup G' n ℓ')
    (m : Finset (Root n ℓ) → S.Point → W) :
    T'.formRep (φ.pullRep ρ) s (φ.pull m) = φ.pull (S.formRep ρ (φ.strongHom s) m) := by
  funext T z
  simp only [formRep, Pi.smul_apply, mapRep_apply, Forms.reindex_apply, map_sum, Finset.smul_sum,
    φ.toFun_smul, map_inv, φ.groupHom_strongIncl, MonoidHom.coe_comp,
    Function.comp_apply]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : Forms.reindexCoeff φ.rootMap A T = 0
  · simp [h]
  · rw [φ.monomialWeight_rootMap h, LinearMap.map_smul, smul_comm]

end CopyMap

end BorelSpace

theorem map_id_pow_tmul {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (f : A →ₗ[ℂ] A) (k : ℕ) (a : A) (b : B) :
    (TensorProduct.map f (LinearMap.id : B →ₗ[ℂ] B) ^ k) (a ⊗ₜ[ℂ] b) = (f ^ k) a ⊗ₜ[ℂ] b := by
  simp [TensorProduct.map_pow]

namespace EquivariantFactorization

theorem tensorObj_constantObj_diff (X : MixedFactorization S F) {U : Type} [AddCommGroup U]
    [Module ℂ U] (θ : Representation ℂ (EquivGroup G n ℓ) U) (hθ : IsRationalRep R₀ θ) :
    (tensorObj X (constantObj S θ hθ)).diff = S.leftField U X.diff := by
  show S.leftField U X.diff + S.rightField X.sign 1 (0 : S.Field U U) = _
  rw [rightField_zero, add_zero]

variable {F'' : S.Point → ℂ} (A : MixedFactorization S F) (B : MixedFactorization S F')
  (C : MixedFactorization S F'')

/-- A constant factor passes the factor to its left. -/
def rightCommIso (hs : C.sign = LinearMap.id) (hd : C.diff = 0) :
    ConstantIso (tensorObj (tensorObj A B) C) (tensorObj (tensorObj A C) B) where
  toEquiv := TensorProduct.rightComm ℂ A.carrier B.carrier C.carrier
  isConstant := by
    have hrep : ∀ h w, TensorProduct.rightComm ℂ A.carrier B.carrier C.carrier
        (((A.rep.tprod B.rep).tprod C.rep) h w) = ((A.rep.tprod C.rep).tprod B.rep) h
          (TensorProduct.rightComm ℂ A.carrier B.carrier C.carrier w) := fun h =>
      LinearMap.congr_fun (f := (TensorProduct.rightComm ℂ A.carrier B.carrier C.carrier).toLinearMap
          ∘ₗ ((A.rep.tprod B.rep).tprod C.rep) h)
        (g := ((A.rep.tprod C.rep).tprod B.rep) h ∘ₗ
          (TensorProduct.rightComm ℂ A.carrier B.carrier C.carrier).toLinearMap)
        (TensorProduct.ext_threefold fun a b c => by simp [Representation.tprod_apply])
    refine IsStrictMap.isConstantMap ⟨fun a t => hrep _, ?_, fun T z => ?_⟩ hrep
    · exact LinearMap.congr_fun
        (f := (TensorProduct.rightComm ℂ A.carrier B.carrier C.carrier).toLinearMap ∘ₗ
          TensorProduct.map (TensorProduct.map A.sign B.sign) C.sign)
        (g := TensorProduct.map (TensorProduct.map A.sign C.sign) B.sign ∘ₗ
          (TensorProduct.rightComm ℂ A.carrier B.carrier C.carrier).toLinearMap)
        (TensorProduct.ext_threefold fun a b c => by simp)
    · exact LinearMap.congr_fun
        (f := (TensorProduct.rightComm ℂ A.carrier B.carrier C.carrier).toLinearMap ∘ₗ
          tensorDiff (tensorObj A B) C T z)
        (g := tensorDiff (tensorObj A C) B T z ∘ₗ
          (TensorProduct.rightComm ℂ A.carrier B.carrier C.carrier).toLinearMap)
        (TensorProduct.ext_threefold fun a b c => by
          show TensorProduct.rightComm ℂ A.carrier B.carrier C.carrier
              ((A.diff T z a ⊗ₜ[ℂ] b + (A.sign ^ _) a ⊗ₜ[ℂ] B.diff T z b) ⊗ₜ[ℂ] c +
                (TensorProduct.map A.sign B.sign ^ _) (a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] C.diff T z c) =
            (A.diff T z a ⊗ₜ[ℂ] c + (A.sign ^ _) a ⊗ₜ[ℂ] C.diff T z c) ⊗ₜ[ℂ] b +
              (TensorProduct.map A.sign C.sign ^ _) (a ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] B.diff T z b
          simp [hs, hd, TensorProduct.add_tmul]
          exact (congrArg (fun t => t ⊗ₜ[ℂ] B.diff T z b) (map_id_pow_tmul A.sign _ a c)).symm)

/-- A constant factor passes from the right factor to the left one. -/
def leftCommIso (hs : C.sign = LinearMap.id) (hd : C.diff = 0) :
    ConstantIso (tensorObj B (tensorObj A C)) (tensorObj (tensorObj B C) A) where
  toEquiv := (TensorProduct.assoc ℂ B.carrier A.carrier C.carrier).symm.trans
    (TensorProduct.rightComm ℂ B.carrier A.carrier C.carrier)
  isConstant :=
    ((isConstantMap_assoc B A C).symm.comp (rightCommIso B A C hs hd).isConstant)

/-- Constant factorisations of equal representations. -/
def constantIsoOfEq {U : Type} [AddCommGroup U] [Module ℂ U]
    {θ θ' : Representation ℂ (EquivGroup G n ℓ) U} (hθ : IsRationalRep R₀ θ)
    (hθ' : IsRationalRep R₀ θ') (e : θ = θ') :
    ConstantIso (constantObj S θ hθ) (constantObj S θ' hθ') where
  toEquiv := LinearEquiv.refl ℂ U
  isConstant := by
    subst e
    exact IsConstantMap.id _

/-- The pullbacks of a constant factorisation along two maps that pull its representation back
alike. -/
def pullbackConstantIso {ℓ' : ℕ} {S' : BorelSpace G R₀ n ℓ'} (φ ψ : Morphism S' S)
    (hd : C.diff = 0) (e : φ.pullRep C.rep = ψ.pullRep C.rep) :
    ConstantIso (φ.pullbackObj C) (ψ.pullbackObj C) where
  toEquiv := LinearEquiv.refl ℂ C.carrier
  isConstant := by
    have hz : ∀ χ : Morphism S' S, χ.comap C.diff = 0 := fun χ => by
      rw [hd]
      exact χ.comap_zero
    refine IsStrictMap.isConstantMap ⟨fun a t w => ?_, fun w => rfl, fun T z w => ?_⟩ fun h w => ?_
    · show φ.pullRep C.rep _ w = ψ.pullRep C.rep _ w
      rw [e]
    · show φ.comap C.diff T z w = ψ.comap C.diff T z w
      rw [hz, hz]
    · show φ.pullRep C.rep h w = ψ.pullRep C.rep h w
      rw [e]

/-- The pullback of a product with a constant factor along a map with copies. -/
def pullTensorConstantIso {G' : Type} [Group G'] {R₀' : Subalgebra ℂ (G' → ℂ)} {ℓ' : ℕ}
    {T' : BorelSpace G' R₀' n ℓ'} (φ : CopyMap T' S) {U : Type} [AddCommGroup U] [Module ℂ U]
    (θ : Representation ℂ (EquivGroup G n ℓ) U) (hθ : IsRationalRep R₀ θ)
    (h : ∀ z, F z + (0 : S.Point → ℂ) z = F z) (h₁ h₂) :
    ConstantIso (φ.pullbackObj (ofPotentialEqObj h (tensorObj A (constantObj S θ hθ))) h₁)
      (tensorObj (φ.pullbackObj A h₂)
        (constantObj T' (φ.pullRep θ) (φ.isRationalRep_pullRep hθ))) where
  toEquiv := LinearEquiv.refl ℂ _
  isConstant := by
    refine IsStrictMap.isConstantMap ⟨fun a t w => rfl, fun w => rfl, fun V z w => ?_⟩ fun g w => rfl
    show φ.pull (tensorObj A (constantObj S θ hθ)).diff V z w =
      (tensorObj (φ.pullbackObj A h₂) (constantObj T' _ (φ.isRationalRep_pullRep hθ))).diff V z w
    rw [tensorObj_constantObj_diff, tensorObj_constantObj_diff]
    exact LinearMap.congr_fun (congrFun (congrFun (φ.pull_leftField A.diff) V) z) w

/-- The pullback of a tensor product along a map with copies, whatever the form in which the sum
of the potentials is written. -/
def pullTensorIso {G' : Type} [Group G'] {R₀' : Subalgebra ℂ (G' → ℂ)} {ℓ' : ℕ}
    {T' : BorelSpace G' R₀' n ℓ'} (φ : CopyMap T' S) {F₀ : S.Point → ℂ}
    (h : ∀ z, F z + F' z = F₀ z) (h₁ h₂ h₃) :
    ConstantIso (φ.pullbackObj (ofPotentialEqObj h (tensorObj A B)) h₁)
      (tensorObj (φ.pullbackObj A h₂) (φ.pullbackObj B h₃)) where
  toEquiv := LinearEquiv.refl ℂ _
  isConstant :=
    have i := (φ.pullbackTensorIso A B h₂ h₃ h₁).isConstant
    ⟨i.map_rep, i.map_sign, i.map_total⟩

/-- Two pullbacks in succession are one along a map with the same effect. -/
def pullPullIso {G' : Type} [Group G'] {R₀' : Subalgebra ℂ (G' → ℂ)} {ℓ' : ℕ}
    {T' : BorelSpace G' R₀' n ℓ'} {G'' : Type} [Group G''] {R₀'' : Subalgebra ℂ (G'' → ℂ)}
    {ℓ'' : ℕ} {T'' : BorelSpace G'' R₀'' n ℓ''} (ψ : CopyMap T'' T') (φ : CopyMap T' S)
    (χ : CopyMap T'' S) (hg : ∀ g, φ.groupHom (ψ.groupHom g) = χ.groupHom g)
    (hp : ψ.pull (φ.pull A.diff) = χ.pull A.diff) (h₁ h₂ h₃) :
    ConstantIso (ψ.pullbackObj (φ.pullbackObj A h₁) h₂) (χ.pullbackObj A h₃) where
  toEquiv := LinearEquiv.refl ℂ A.carrier
  isConstant := by
    have hrep : ∀ g w, (φ.pullbackObj A h₁).rep (ψ.groupHom g) w = A.rep (χ.groupHom g) w :=
      fun g w => by
        show A.rep (φ.groupHom (ψ.groupHom g)) w = _
        rw [hg]
    refine IsStrictMap.isConstantMap ⟨fun a t => hrep _, fun w => rfl, fun V z w => ?_⟩ hrep
    show ψ.pull (φ.pull A.diff) V z w = χ.pull A.diff V z w
    rw [hp]

end EquivariantFactorization

/-- An involution of a space with copies identifies the Čech homologies of covers it exchanges. -/
theorem nonempty_cechHomology_involution (ψ : CopyMap S S) (P : MixedFactorization S F)
    (hlift) (hr : ∀ r t, ψ.rootPart r t = 1) (hg : ∀ h, ψ.groupHom (ψ.groupHom h) = h)
    (hs : ∀ g : G, ψ.strongHom (g, 1, 1) = (g, 1, 1))
    (hts : ∀ s, ψ.strongHom ((1 : G), s) = ((1 : G), ψ.torusHom s))
    (hθ : ∀ s, ψ.torusHom (ψ.torusHom s) = s)
    (hp : ∀ m : Finset (Root n ℓ) → S.Point → P.carrier, ψ.pull (ψ.pull m) = m) {ι : Type}
    [Fintype ι] [LinearOrder ι] (φ φ' : S.CoverFamily ι)
    (hw : ∀ i s, φ'.weight i s = φ.weight i (ψ.torusHom s))
    (hfn : ∀ i z, (φ'.fn i : S.Point → ℂ) z = (φ.fn i : S.Point → ℂ) (ψ.toFun z))
    (c : ScaledTorus n ℓ × ℤˣ →* ℂˣ) : Nonempty
      ((P.cechModule φ).Homology Finset.univ c ≃ₗ[ℂ] ((ψ.pullbackObj P hlift).cechModule φ').Homology
        Finset.univ (c.comp (signedTorusMap ψ.torusHom) * twistCharacter 1 0)) := by
  let Q := ψ.pullbackObj P hlift
  have hmem : ∀ m ∈ S.fixedCochains P.rep, ψ.pull m ∈ S.fixedCochains Q.rep := fun m hm =>
    ⟨ψ.pull_mem_cochains hm.1, fun g => by
      show S.formRep (ψ.pullRep P.rep) (g, 1, 1) (ψ.pull m) = ψ.pull m
      rw [ψ.pull_formRep, hs, hm.2 g]⟩
  have hinv : ∀ m ∈ S.fixedCochains Q.rep, ψ.pull m ∈ S.fixedCochains P.rep := fun m hm =>
    ⟨ψ.pull_mem_cochains hm.1, fun g => by
      have e : ψ.pullRep Q.rep = P.rep := MonoidHom.ext fun h => congrArg P.rep (hg h)
      have h := ψ.pull_formRep Q.rep (g, 1, 1) m
      rw [hs, hm.2 g, e] at h
      exact h⟩
  have hfix : ∀ m, ψ.IsRootFixed P.rep m := fun m r t T => funext fun z => by
    rw [mapRep_apply, hr, map_one, inv_one, one_smul]
    rfl
  let Φ : S.fixedCochains P.rep →ₗ[ℂ] S.fixedCochains Q.rep := ψ.pull.restrict hmem
  exact P.nonempty_cechHomology_equiv Q φ φ' ψ.torusHom (fun s => ⟨ψ.torusHom s, hθ s⟩)
    (fun s => rfl) hw Φ
    (fun m m' h => Subtype.ext <| (hp m.1).symm.trans
      ((congrArg (fun a => ψ.pull a.1) h).trans (hp m'.1)))
    (fun i m m' h => by
      show ψ.pull m'.1 = S.potentialMul (φ'.fn i : S.Point → ℂ) (ψ.pull m.1)
      rw [h, ψ.pull_potentialMul, funext (hfn i)])
    (fun m m' h => ((congrArg ψ.pull h).trans (ψ.totalOp_pull P
      (ψ.isRationalRep_pullRep P.rational) (fun _ _ _ => rfl) rfl m.2.1 (hfix _)).symm))
    1 0
    (fun s m m' h => by
      show formsAction S (ψ.pullRep P.rep) s (ψ.pull m.1) = ((1 : ℂˣ) : ℂ) • ψ.pull m'.1
      rw [Units.val_one, one_smul, h]
      refine (ψ.pull_formRep P.rep ((1 : G), s) m.1).trans ?_
      rw [hts]
      rfl)
    (fun m m' h => by
      show Forms.totalSign P.sign (ψ.pull m.1) = (-1 : ℂ) ^ 0 • ψ.pull m'.1
      rw [pow_zero, one_smul, h]
      exact (ψ.pull_totalSign P.sign m.1).symm)
    (fun w m' _ => ⟨⟨ψ.pull m'.1, hinv _ m'.2⟩, Subtype.ext (hp _)⟩) c

theorem mergeField_leftField {R₀' : Subalgebra ℂ (G → ℂ)} {G₁ : Type} [Group G₁]
    {R₁ : Subalgebra ℂ (G₁ → ℂ)} {T₂ : BorelSpace G R₀' n 2} {T₁ : BorelSpace G₁ R₁ n 1}
    {W W' V : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup V]
    [Module ℂ V] (π : T₁.Point → T₂.Point) (f : T₂.Field W W') :
    mergeField (S' := T₁) π (T₂.leftField V f) = T₁.leftField V (mergeField (S' := T₁) π f) := by
  funext T z
  refine TensorProduct.ext' fun w v => ?_
  simp [mergeField, mergeForms, leftField, LinearMap.sum_apply, TensorProduct.sum_tmul,
    TensorProduct.smul_tmul']

end MatrixFactorization

namespace OblomkovRozansky

open EquivariantFactorization (tensorObj constantObj ofPotentialEqObj IsStrictMap)
open LinearAlgebraicGroup (regularFunctions)

variable {n : ℕ} (X Y : MixedFactorization (configurationSpace n 2) (potential n))

/-- **The exterior power of the dual tautological bundle on the closure.** -/
theorem nonempty_exteriorDual_twist (k : ℕ) (c : ScaledTorus n 1 × ℤˣ →* ℂˣ) : Nonempty
    (((tensorObj (restrictToClosureObj X) (constantObj (restrictedSpace n) (exteriorDualRep n k)
        (isRationalRep_exteriorDualRep k))).cechModule (closureCover n)).Homology Finset.univ c
      ≃ₗ[ℂ] ((restrictToClosureObj (exteriorTwist k X)).cechModule (closureCover n)).Homology
        Finset.univ c) := by
  let P := tensorObj (restrictToClosureObj X) (constantObj (restrictedSpace n) (exteriorDualRep n k)
    (isRationalRep_exteriorDualRep k))
  let Q := restrictToClosureObj (ofPotentialEqObj (F' := potential n)
    (fun z => add_zero (potential n z)) (tensorObj X (constantObj (configurationSpace n 2)
      (frameExteriorRep n 2 k) (isRationalRep_frameExteriorRep k))))
  have hrep : ∀ h (w : P.carrier), P.rep h w = Q.rep h w := fun h =>
    LinearMap.congr_fun (f := P.rep h) (g := Q.rep h) (TensorProduct.ext' fun x u => by
      show ((closureCharacter n h : ℂ) • X.rep (closureHom n h) x) ⊗ₜ[ℂ] exteriorDualRep n k h u =
        (closureCharacter n h : ℂ) •
          (X.rep (closureHom n h) x ⊗ₜ[ℂ] frameExteriorRep n 2 k (closureHom n h) u)
      rw [frameExteriorRep_closureHom]
      exact (TensorProduct.smul_tmul' _ _ _).symm)
  have hL : IsStrictMap P Q LinearMap.id := by
    refine ⟨fun a t w => hrep _ w,
      LinearMap.congr_fun (f := P.sign) (g := Q.sign) (TensorProduct.ext' fun x u => ?_),
      fun T z w => ?_⟩
    · show ((-1 : ℂ) ^ lowerCount n • X.sign x) ⊗ₜ[ℂ] u =
        (-1 : ℂ) ^ lowerCount n • (X.sign x ⊗ₜ[ℂ] u)
      exact (TensorProduct.smul_tmul' _ _ _).symm
    · have e : Q.diff = P.diff := by
        refine Eq.trans ?_ (EquivariantFactorization.tensorObj_constantObj_diff
          (restrictToClosureObj X) (exteriorDualRep n k) (isRationalRep_exteriorDualRep k)).symm
        refine Eq.trans ?_ (mergeField_leftField (T₂ := configurationSpace n 2) _ X.diff)
        exact congrArg (fun d => mergeField (S' := restrictedSpace n) (closureRestriction n) d)
          (EquivariantFactorization.tensorObj_constantObj_diff X
          (frameExteriorRep n 2 k) (isRationalRep_frameExteriorRep k))
      exact (LinearMap.congr_fun (congrFun (congrFun e T) z) w).symm
  exact ConstantIso.nonempty_cechHomology (P := P) (Q := Q)
    ⟨LinearEquiv.refl ℂ _, hL.isConstantMap hrep⟩ (fun z => add_zero _) _ c

/-- The exterior power passes into the first factor of the kernel of a convolution. -/
def kernelTwistIso (k : ℕ) :
    ConstantIso ((proj13 n).tensorPull (convolutionKernel X Y)
        (constantObj (configurationSpace n 2) (frameExteriorRep n 2 k)
          (isRationalRep_frameExteriorRep k)))
      (convolutionKernel (exteriorTwist k X) Y) :=
  let C := constantObj (configurationSpace n 2) (frameExteriorRep n 2 k)
    (isRationalRep_frameExteriorRep k)
  let K := tensorObj ((proj12 n).pullbackObj X) ((proj23 n).pullbackObj Y)
  (ConstantIso.ofPotentialEq _ _).trans
    (((ConstantIso.ofPotentialEq K (potential_proj_add n)).tensor
        (EquivariantFactorization.pullbackConstantIso C (proj13 n).toMorphism (proj12 n) rfl rfl)).trans
      ((EquivariantFactorization.rightCommIso _ _ _ rfl (proj12 n).comap_zero).trans
        (((ConstantIso.pullbackTensor X C (proj12 n)).symm.trans
            ((ConstantIso.ofPotentialEq (tensorObj X C) fun z => add_zero (potential n z)).symm.pullback
              (proj12 n))).tensor (ConstantIso.refl _) |>.trans
          (ConstantIso.ofPotentialEq _ (potential_proj_add n)).symm)))

/-- **The projection formula for the exterior power.** -/
theorem nonempty_projection (k : ℕ) {ι : Type} [Fintype ι] [LinearOrder ι]
    (φ : (restrictedSpace n).CoverFamily ι) (c : ScaledTorus n 1 × ℤˣ →* ℂˣ) : Nonempty
    (((restrictToClosureObj (exteriorTwist k (convolutionObj X Y))).cechModule φ).Homology
        Finset.univ c
      ≃ₗ[ℂ] ((restrictToClosureObj (convolutionObj (exteriorTwist k X) Y)).cechModule φ).Homology
        Finset.univ c) := by
  let e : ConstantIso (exteriorTwist k (convolutionObj X Y))
      (convolutionObj (exteriorTwist k X) Y) :=
    (ConstantIso.ofPotentialEq _ fun z => add_zero (potential n z)).trans
      (((proj13 n).tensorPushIso (convolutionKernel X Y) (constantObj (configurationSpace n 2)
          (frameExteriorRep n 2 k) (isRationalRep_frameExteriorRep k))).trans
        ((proj13 n).pushConstantIso (kernelTwistIso X Y k)))
  exact EquivariantFactorization.nonempty_cechHomology_of_iso
    ((restrictToClosure n).mapIso ((CategoryTheory.Quotient.functor _).mapIso e.iso)) φ c

/-! ### The exchange -/

theorem framedSwap_groupHom_groupHom (h : EquivGroup (GL (Fin n) ℂ) n 2) :
    (framedSwap n).groupHom ((framedSwap n).groupHom h) = h :=
  Prod.ext rfl (Prod.ext (funext fun k => congrArg h.2.1 (Equiv.swap_apply_self 0 1 k)) rfl)

theorem framedSwap_toFun_toFun (z : FramedPoint n 2) :
    (framedSwap n).toFun ((framedSwap n).toFun z) = z := by
  refine FramedPoint.ext (ConfigPoint.ext rfl (funext fun k => ?_) (funext fun k => ?_)) rfl
  · exact congrArg z.config.g (Equiv.swap_apply_self 0 1 k)
  · exact congrArg z.config.Y (Equiv.swap_apply_self 0 1 k)

theorem pull_framedSwap_pull {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : Finset (Root n 2) → FramedPoint n 2 → W) :
    (framedSwap n).pull ((framedSwap n).pull m) = m := by
  rw [Forms.reindex_reindex,
    show (framedSwap n).rootMap ∘ (framedSwap n).rootMap = id from
      funext fun a => Root.ext' (Equiv.swap_apply_self 0 1 a.copy) rfl rfl,
    show (framedSwap n).toFun ∘ (framedSwap n).toFun = id from funext framedSwap_toFun_toFun]
  exact Forms.reindex_id m

theorem pull_forgetSwap {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : Finset (Root n 2) → (configurationSpace n 2).Point → W) :
    ((forgetVector n 2).comp (framedSwap n)).pull m =
      (framedSwap n).pull ((forgetVector n 2).pull m) := by
  rw [Forms.reindex_reindex]
  unfold CopyMap.pull
  rw [show ((forgetVector n 2).comp (framedSwap n)).rootMap =
      (framedSwap n).rootMap ∘ (forgetVector n 2).rootMap from funext fun _ => rfl,
    show ((forgetVector n 2).comp (framedSwap n)).toFun =
      (forgetVector n 2).toFun ∘ (framedSwap n).toFun from rfl]

theorem framedSwap_rootPart (r : Root n 2) (t : ℂ) : (framedSwap n).rootPart r t = 1 :=
  rfl

/-- The pullback of a factorisation of zero along the exchange of the copies. -/
def swapObj (P : MixedFactorization (framedSpace n 2) (0 : FramedPoint n 2 → ℂ)) :
    MixedFactorization (framedSpace n 2)
      fun z => (0 : FramedPoint n 2 → ℂ) ((framedSwap n).toFun z) :=
  (framedSwap n).pullbackObj P fun w => ⟨fun _ => w, const_mem_regularMaps w,
    fun r t => funext fun z => by
      rw [mapRep_apply, framedSwap_rootPart, map_one]
      rfl,
    fun _ => rfl⟩

/-- The exchange of the copies identifies the Čech homologies in the two frames. -/
theorem nonempty_swapObj (P : MixedFactorization (framedSpace n 2) (0 : FramedPoint n 2 → ℂ))
    (q t : ℤ) (ε : ZMod 2) : Nonempty
    ((P.cechModule (frameCover 1)).Homology Finset.univ (cochainDegree n 2 q t ε) ≃ₗ[ℂ]
      ((swapObj P).cechModule (frameCover 0)).Homology Finset.univ
        (cochainDegree n 2 q t ε)) := by
  obtain ⟨e⟩ := nonempty_cechHomology_involution (framedSwap n) P _ framedSwap_rootPart
    framedSwap_groupHom_groupHom (fun g => Prod.ext rfl rfl) (fun s => rfl)
    (fun s => Prod.ext (funext fun k => congrArg s.1 (Equiv.swap_apply_self 0 1 k)) rfl)
    pull_framedSwap_pull (frameCover 1) (frameCover 0) (fun i s => rfl) (fun i z => rfl)
    (cochainDegree n 2 q t ε)
  rw [cochainDegree_signedTorusMap (fun s => rfl),
    show twistCharacter (1 : ScaledTorus n 2 →* ℂˣ) 0 = 1 from
      MonoidHom.ext fun x => by simp [twistCharacter],
    show cochainDegree n 2 q t ε * 1 = cochainDegree n 2 q t ε from
      MonoidHom.ext fun x => by simp] at e
  exact ⟨e⟩

theorem framedSwap_lift {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) W) (w : W) :
    ∃ f ∈ regularMaps (framedSpace n 2).ring W,
      (∀ (r : Root n 2) t, (framedSpace n 2).mapRep ρ ((framedSwap n).rootPart r t) f = f) ∧
        ∀ z, f ((framedSwap n).toFun z) = w :=
  ⟨fun _ => w, const_mem_regularMaps w, fun r t => funext fun z => by
    rw [mapRep_apply, framedSwap_rootPart, map_one]
    rfl, fun _ => rfl⟩

/-- Exchanging the copies in the cyclic product exchanges its two pullbacks. -/
def swapCyclicIso :
    ConstantIso (swapObj (cyclicObj X Y))
      (tensorObj (frameObj (φ := (forgetVector n 2).comp (framedSwap n)) rfl X)
        (frameObj (φ := forgetVector n 2) rfl Y)) :=
  (EquivariantFactorization.pullTensorIso (frameObj (φ := forgetVector n 2) rfl X)
      (frameObj (φ := (forgetVector n 2).comp (framedSwap n)) rfl Y) (framedSwap n)
      potential_framedSwap _ (framedSwap_lift _) (framedSwap_lift _)).trans
    ((EquivariantFactorization.pullPullIso X (framedSwap n) (forgetVector n 2) _
        (fun g => rfl) (pull_forgetSwap X.diff).symm _ _ _).tensor
      (EquivariantFactorization.pullPullIso Y (framedSwap n)
        ((forgetVector n 2).comp (framedSwap n)) (forgetVector n 2)
        (fun g => congrArg (forgetVector n 2).groupHom (framedSwap_groupHom_groupHom g))
        (by rw [pull_forgetSwap, pull_framedSwap_pull]) _ _ _))

/-- The exterior power passes to the other factor of a cyclic product. -/
def cyclicSwapIso (k : ℕ) :
    ConstantIso (swapObj (cyclicObj (exteriorTwist k X) Y)) (cyclicObj (exteriorTwist k Y) X) :=
  let hθ := isRationalRep_frameExteriorRep (n := n) (ℓ := 2) k
  let fV := forgetVector n 2
  let fσ := (forgetVector n 2).comp (framedSwap n)
  (swapCyclicIso (exteriorTwist k X) Y).trans
    ((EquivariantFactorization.paritySwapIso _ _).trans
      (((ConstantIso.refl _).tensor (EquivariantFactorization.pullTensorConstantIso X fσ
          (frameExteriorRep n 2 k) hθ _ _ _)).trans
        ((EquivariantFactorization.leftCommIso _ _ _ rfl rfl).trans
          ((((ConstantIso.refl _).tensor (EquivariantFactorization.constantIsoOfEq _
                (fV.isRationalRep_pullRep hθ) (MonoidHom.ext fun _ => rfl))).trans
            (EquivariantFactorization.pullTensorConstantIso Y fV (frameExteriorRep n 2 k) hθ
              _ _ _).symm).tensor (ConstantIso.refl _) |>.trans
            (ConstantIso.ofPotentialEq _ potential_framedSwap).symm))))

/-- **The exchange of the two factors of a cyclic product.** -/
theorem nonempty_cyclicSwap (k : ℕ) (q t : ℤ) (ε : ZMod 2) : Nonempty
    (((cyclicObj (exteriorTwist k X) Y).cechModule (frameCover 1)).Homology Finset.univ
        (cochainDegree n 2 q t ε)
      ≃ₗ[ℂ] ((cyclicObj (exteriorTwist k Y) X).cechModule (frameCover 0)).Homology Finset.univ
        (cochainDegree n 2 q t ε)) := by
  obtain ⟨e₁⟩ := nonempty_swapObj (cyclicObj (exteriorTwist k X) Y) q t ε
  obtain ⟨e₂⟩ := (cyclicSwapIso X Y k).nonempty_cechHomology (fun _ => rfl) (frameCover 0)
    (cochainDegree n 2 q t ε)
  exact ⟨e₁.trans e₂⟩

end OblomkovRozansky
