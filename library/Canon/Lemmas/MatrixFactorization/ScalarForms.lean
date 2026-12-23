/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/LinearAlgebra/TensorProduct/Submodule.lean
  Copyright (c) 2024 Jz Pan. Authors: Jz Pan
-/
/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MatrixFactorization.Equivariant.Differential
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The algebra of scalar forms and the cochains as a free module over it

The forms with coefficients in an algebra `R` of functions are an algebra `ScalarForms I R`, and
those with values in regular maps to a vector space `V` are the free module `ScalarForms I R ⊗ V`
over it (`formsInEquiv`).  On a space with an action of `G × B^ℓ × T_sc` the
Chevalley–Eilenberg differential is an odd derivation of the algebra, and the one on the cochains
of a representation is semilinear for it.

## Main definitions

* `MatrixFactorization.ScalarForms`: the algebra; `ScalarForms.parity`, `ScalarForms.ce`.
* `MatrixFactorization.formsIn`: the forms with values in regular maps.
* `MatrixFactorization.regularMapsEquiv`, `MatrixFactorization.formsInEquiv`: the comparisons
  with tensor products.

## Main results

* `MatrixFactorization.mem_regularMaps_of_dual`: a regular map with coefficients in a smaller
  algebra is regular for that algebra.
* `MatrixFactorization.ScalarForms.ceOn_smul_forms`: the semilinearity.
-/

noncomputable section

open TensorProduct

namespace MatrixFactorization

variable {Z : Type*} (I : Type*) [LinearOrder I] [Fintype I] (R : Subalgebra ℂ (Z → ℂ))
  (V : Type*) [AddCommGroup V] [Module ℂ V]

/-! ### Regular maps as a tensor product -/

/-- The map of `a ⊗ v` is `z ↦ a z • v`. -/
def tensorToMaps : R ⊗[ℂ] V →ₗ[ℂ] (Z → V) :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun (a : R) (v : V) z => (a : Z → ℂ) z • v)
    (fun a b v => funext fun z => add_smul _ _ v) (fun c a v => funext fun z => by simp [smul_smul])
    (fun a v w => funext fun z => smul_add _ v w)
    (fun c a v => funext fun z => smul_comm _ c v)

variable {I R V}

@[simp]
theorem tensorToMaps_tmul (a : R) (v : V) (z : Z) :
    tensorToMaps R V (a ⊗ₜ v) z = (a : Z → ℂ) z • v :=
  rfl

set_option synthInstance.maxHeartbeats 80000 in
-- the instances of a tensor product with a subalgebra of functions are slow to find
theorem coord_tensorToMaps {κ : Type*} [DecidableEq κ] (b : Module.Basis κ ℂ V) (x : R ⊗[ℂ] V)
    (i : κ) (z : Z) :
    (TensorProduct.equivFinsuppOfBasisRight b x i : Z → ℂ) z =
      b.coord i (tensorToMaps R V x z) := by
  induction x with
  | zero => simp
  | tmul a v => simp [mul_comm]
  | add x y hx hy => simp [hx, hy]

theorem tensorToMaps_injective : Function.Injective (tensorToMaps R V) := by
  classical
  intro x y h
  refine (TensorProduct.equivFinsuppOfBasisRight (Module.Free.chooseBasis ℂ V)).injective ?_
  ext i z
  simp [coord_tensorToMaps, h]

theorem range_tensorToMaps : LinearMap.range (tensorToMaps R V) = regularMaps R V := by
  refine le_antisymm ?_ fun f hf => ?_
  · rintro _ ⟨x, rfl⟩
    induction x with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul a v => exact smul_vec_mem_regularMaps a.2 v
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · exact regularMaps_induction (P := fun f => f ∈ LinearMap.range (tensorToMaps R V)) hf
      (fun a ha v => ⟨(⟨a, ha⟩ : R) ⊗ₜ v, rfl⟩) fun _ _ hx hy => add_mem hx hy

variable (R V) in
/-- The regular maps to `V` are `R ⊗ V`. -/
def regularMapsEquiv : R ⊗[ℂ] V ≃ₗ[ℂ] regularMaps R V :=
  (LinearEquiv.ofInjective _ tensorToMaps_injective).trans
    (LinearEquiv.ofEq _ _ range_tensorToMaps)

@[simp]
theorem coe_regularMapsEquiv (x : R ⊗[ℂ] V) :
    (regularMapsEquiv R V x : Z → V) = tensorToMaps R V x :=
  rfl

/-- A regular map all whose composites with linear forms lie in a second algebra is regular for
that algebra. -/
theorem mem_regularMaps_of_dual {R' : Subalgebra ℂ (Z → ℂ)} {f : Z → V}
    (hf : f ∈ regularMaps R V) (h : ∀ φ : Module.Dual ℂ V, (fun z => φ (f z)) ∈ R') :
    f ∈ regularMaps R' V := by
  classical
  obtain ⟨x, hx⟩ : f ∈ LinearMap.range (tensorToMaps R V) := by
    rwa [range_tensorToMaps]
  let b := Module.Free.chooseBasis ℂ V
  let c := TensorProduct.equivFinsuppOfBasisRight b x
  have hc : ∀ i, (c i : Z → ℂ) = fun z => b.coord i (f z) := fun i => funext fun z => by
    rw [coord_tensorToMaps, hx]
  have hsum : f = ∑ i ∈ c.support, (tensorToMaps R V : R ⊗[ℂ] V →ₗ[ℂ] Z → V) (c i ⊗ₜ[ℂ] b i) := by
    rw [← hx, ← (TensorProduct.equivFinsuppOfBasisRight b).symm_apply_apply x,
      TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum, map_sum]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => smul_vec_mem_regularMaps (hc i ▸ h _) _

/-! ### Forms with values in regular maps -/

variable (I R V) in
/-- The forms whose coefficients are regular maps to `V`. -/
def formsIn : Submodule ℂ (Finset I → Z → V) where
  carrier := {m | ∀ T, m T ∈ regularMaps R V}
  add_mem' hm hm' T := add_mem (hm T) (hm' T)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ hm T := Submodule.smul_mem _ c (hm T)

omit [Fintype I] in
theorem single_mem_formsIn (A : Finset I) {f : Z → V} (hf : f ∈ regularMaps R V) :
    Forms.single A f ∈ formsIn I R V := fun T => by
  by_cases h : T = A
  · rwa [h, Forms.single_apply_self]
  · rw [Forms.single_apply_ne h]; exact Submodule.zero_mem _

omit [Fintype I] in
theorem mul_mem_formsIn {V' V'' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup V'']
    [Module ℂ V''] (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'') (σ : V →ₗ[ℂ] V) {x : Finset I → Z → V}
    {y : Finset I → Z → V'} (hx : x ∈ formsIn I R V) (hy : y ∈ formsIn I R V') :
    Forms.mul B σ x y ∈ formsIn I R V'' := fun T => by
  have : Forms.mul B σ x y T = ∑ U ∈ T.powerset, fun z => Forms.shuffle U (T \ U) •
      B ((σ ^ (T \ U).card) (x U z)) (y (T \ U) z) := by
    funext z
    rw [Finset.sum_apply]
    rfl
  rw [this]
  exact Submodule.sum_mem _ fun U _ => Submodule.smul_mem _ _
    (bilinear_mem_regularMaps B (linearMap_comp_mem_regularMaps _ (hx U)) (hy _))

variable (I R) in
/-- The algebra of forms with coefficients in `R`. -/
def ScalarForms : Type _ :=
  formsIn I R ℂ

namespace ScalarForms

instance : AddCommGroup (ScalarForms I R) :=
  inferInstanceAs (AddCommGroup (formsIn I R ℂ))

instance : Module ℂ (ScalarForms I R) :=
  inferInstanceAs (Module ℂ (formsIn I R ℂ))

/-- The coefficients of a scalar form. -/
def coeff : ScalarForms I R →ₗ[ℂ] (Finset I → Z → ℂ) :=
  (formsIn I R ℂ).subtype

/-- The scalar form with given coefficients. -/
def mk (m : Finset I → Z → ℂ) (hm : m ∈ formsIn I R ℂ) : ScalarForms I R :=
  ⟨m, hm⟩

omit [LinearOrder I] [Fintype I] in
@[simp]
theorem coeff_mk (m : Finset I → Z → ℂ) (hm : m ∈ formsIn I R ℂ) : (mk m hm).coeff = m :=
  rfl

omit [LinearOrder I] [Fintype I] in
theorem coeff_mem (x : ScalarForms I R) : x.coeff ∈ formsIn I R ℂ :=
  x.2

omit [LinearOrder I] [Fintype I] in
@[ext]
theorem ext {x y : ScalarForms I R} (h : x.coeff = y.coeff) : x = y :=
  Subtype.ext h

instance : Mul (ScalarForms I R) :=
  ⟨fun x y => mk (Forms.mul (LinearMap.mul ℂ ℂ) LinearMap.id x.coeff y.coeff)
    (mul_mem_formsIn _ _ x.coeff_mem y.coeff_mem)⟩

instance : One (ScalarForms I R) :=
  ⟨mk (Forms.single ∅ fun _ => (1 : ℂ)) (single_mem_formsIn ∅ (const_mem_regularMaps 1))⟩

omit [Fintype I] in
theorem coeff_mul (x y : ScalarForms I R) :
    (x * y).coeff = Forms.mul (LinearMap.mul ℂ ℂ) LinearMap.id x.coeff y.coeff :=
  rfl

omit [Fintype I] in
theorem coeff_one : (1 : ScalarForms I R).coeff = Forms.single ∅ fun _ => (1 : ℂ) :=
  rfl

instance : Ring (ScalarForms I R) where
  __ := (inferInstance : AddCommGroup (ScalarForms I R))
  mul_assoc x y w := ext <| Forms.mul_assoc' _ _ _ _ _ _ _ (fun a b c => mul_assoc a b c)
    (fun _ _ => rfl) x.coeff y.coeff w.coeff
  one_mul x := ext <| by
    rw [coeff_mul, coeff_one, Forms.single_empty_mul]
    funext S z
    simp
  mul_one x := ext <| by
    rw [coeff_mul, coeff_one, Forms.mul_single_empty]
    funext S z
    simp
  left_distrib x y w := ext <| by simp only [coeff_mul, map_add, Forms.mul_add]
  right_distrib x y w := ext <| by simp only [coeff_mul, map_add, Forms.add_mul]
  zero_mul x := ext <| by simp only [coeff_mul, map_zero, Forms.zero_mul]
  mul_zero x := ext <| by simp only [coeff_mul, map_zero, Forms.mul_zero]

instance : Algebra ℂ (ScalarForms I R) :=
  Algebra.ofModule (fun c x y => ext <| by simp only [coeff_mul, map_smul, Forms.smul_const_mul])
    fun c x y => ext <| by simp only [coeff_mul, map_smul, Forms.mul_smul_const]

/-- The parity automorphism: `ξ^S f ↦ (-1)^|S| ξ^S f`. -/
def parity : ScalarForms I R →ₐ[ℂ] ScalarForms I R :=
  AlgHom.ofLinearMap
    { toFun := fun x => mk (Forms.totalSign LinearMap.id x.coeff) fun T =>
        Submodule.smul_mem _ ((-1 : ℂ) ^ T.card) (x.coeff_mem T)
      map_add' := fun x y => ext <| by
        simp only [map_add, coeff_mk, Forms.totalSign_add]
        rfl
      map_smul' := fun c x => ext <| funext fun S => funext fun z => by
        simp only [map_smul, coeff_mk, RingHom.id_apply, Pi.smul_apply, Forms.totalSign,
          LinearMap.id_apply]
        exact smul_comm _ c _ }
    (ext <| by
      change Forms.totalSign LinearMap.id (1 : ScalarForms I R).coeff = _
      rw [coeff_one, Forms.totalSign_single]
      simp)
    fun x y => ext <| funext fun S => funext fun z => by
      show Forms.totalSign LinearMap.id (x * y).coeff S z = Forms.mul _ _
        (Forms.totalSign LinearMap.id x.coeff) (Forms.totalSign LinearMap.id y.coeff) S z
      simp only [Forms.totalSign, coeff_mul, Forms.mul, Forms.id_pow, LinearMap.id_apply,
        LinearMap.mul_apply', smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [← Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.1 hT), pow_add]
      ring

@[simp]
theorem coeff_parity (x : ScalarForms I R) :
    (parity x).coeff = Forms.totalSign LinearMap.id x.coeff :=
  rfl

theorem parity_parity (x : ScalarForms I R) : parity (parity x) = x :=
  ext <| funext fun S => funext fun z => by
    simp [Forms.totalSign, ← mul_assoc, ← mul_pow]

end ScalarForms

instance : SMul (ScalarForms I R) (formsIn I R V) :=
  ⟨fun x m => ⟨Forms.mul (LinearMap.lsmul ℂ V) LinearMap.id x.coeff m,
    mul_mem_formsIn _ _ x.coeff_mem m.2⟩⟩

omit [Fintype I] in
theorem coe_smul_formsIn (x : ScalarForms I R) (m : formsIn I R V) :
    ((x • m : formsIn I R V) : Finset I → Z → V) =
      Forms.mul (LinearMap.lsmul ℂ V) LinearMap.id x.coeff m :=
  rfl

instance : Module (ScalarForms I R) (formsIn I R V) where
  one_smul m := Subtype.ext <| by
    rw [coe_smul_formsIn, ScalarForms.coeff_one, Forms.single_empty_mul]
    funext S z
    simp
  mul_smul x y m := Subtype.ext <| Forms.mul_assoc' _ _ _ _ _ _ _
    (fun a b c => mul_smul a b c) (fun _ _ => rfl) x.coeff y.coeff m.1
  smul_zero x := Subtype.ext <| Forms.mul_zero _ _ _
  smul_add x m m' := Subtype.ext <| Forms.mul_add _ _ _ _ _
  add_smul x y m := Subtype.ext <| by
    simp only [coe_smul_formsIn, map_add, Submodule.coe_add, Forms.add_mul]
  zero_smul m := Subtype.ext <| by
    simp only [coe_smul_formsIn, map_zero, Forms.zero_mul, ZeroMemClass.coe_zero]

instance : IsScalarTower ℂ (ScalarForms I R) (formsIn I R V) :=
  ⟨fun c x m => Subtype.ext <| by
    simp only [coe_smul_formsIn, map_smul, SetLike.val_smul, Forms.smul_const_mul]⟩

variable (I R V) in
/-- The map of `ω ⊗ v` is `(S, z) ↦ ω S z • v`. -/
def tensorToForms : ScalarForms I R ⊗[ℂ] V →ₗ[ℂ] (Finset I → Z → V) :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun (ω : ScalarForms I R) (v : V) S z => ω.coeff S z • v)
    (fun a b v => funext fun S => funext fun z => by simp [add_smul])
    (fun c a v => funext fun S => funext fun z => by simp [smul_smul])
    (fun a v w => funext fun S => funext fun z => smul_add _ v w)
    (fun c a v => funext fun S => funext fun z => smul_comm _ c v)

@[simp]
theorem tensorToForms_tmul (ω : ScalarForms I R) (v : V) (S : Finset I) (z : Z) :
    tensorToForms I R V (ω ⊗ₜ v) S z = ω.coeff S z • v :=
  rfl

theorem coord_tensorToForms {κ : Type*} [DecidableEq κ] (b : Module.Basis κ ℂ V)
    (x : ScalarForms I R ⊗[ℂ] V)
    (i : κ) (S : Finset I) (z : Z) :
    (TensorProduct.equivFinsuppOfBasisRight b x i).coeff S z =
      b.coord i (tensorToForms I R V x S z) := by
  induction x with
  | zero => simp
  | tmul a v => simp [mul_comm]
  | add x y hx hy => simp [hx, hy]

theorem tensorToForms_injective : Function.Injective (tensorToForms I R V) := by
  classical
  intro x y h
  refine (TensorProduct.equivFinsuppOfBasisRight (Module.Free.chooseBasis ℂ V)).injective ?_
  ext i : 1
  refine ScalarForms.ext (funext fun S => funext fun z => ?_)
  simp [coord_tensorToForms, h]

theorem range_tensorToForms : LinearMap.range (tensorToForms I R V) = formsIn I R V := by
  refine le_antisymm ?_ fun m hm => ?_
  · rintro _ ⟨x, rfl⟩
    induction x with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul ω v =>
      exact fun T => smul_vec_mem_regularMaps (regularMaps_complex.1 (ω.coeff_mem T)) v
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · rw [← Forms.sum_single m]
    refine Submodule.sum_mem _ fun A _ => regularMaps_induction
      (P := fun f => Forms.single A f ∈ LinearMap.range (tensorToForms I R V)) (hm A)
      (fun a ha v => ⟨ScalarForms.mk (Forms.single A a)
        (single_mem_formsIn A (regularMaps_complex.2 ha)) ⊗ₜ v, ?_⟩) fun f g hf hg => ?_
    · funext S z
      by_cases h : S = A
      · subst h
        simp only [tensorToForms_tmul, ScalarForms.coeff_mk, Forms.single_apply_self]
      · simp only [tensorToForms_tmul, ScalarForms.coeff_mk, Forms.single_apply_ne h,
          Pi.zero_apply, zero_smul]
    · convert add_mem hf hg using 1
      funext S
      by_cases h : S = A
      · simp [h, Forms.single_apply_self]
      · simp [Forms.single_apply_ne h]

variable (I R V) in
/-- The forms with values in regular maps to `V` are the free module on `V`. -/
def formsInEquiv : ScalarForms I R ⊗[ℂ] V ≃ₗ[ℂ] formsIn I R V :=
  (LinearEquiv.ofInjective _ tensorToForms_injective).trans
    (LinearEquiv.ofEq _ _ range_tensorToForms)

@[simp]
theorem coe_formsInEquiv (x : ScalarForms I R ⊗[ℂ] V) :
    (formsInEquiv I R V x : Finset I → Z → V) = tensorToForms I R V x :=
  rfl

/-- The comparison is linear over the forms. -/
theorem formsInEquiv_smul (ω : ScalarForms I R) (x : ScalarForms I R ⊗[ℂ] V) :
    formsInEquiv I R V (ω • x) = ω • formsInEquiv I R V x := by
  induction x with
  | zero => simp
  | tmul ω' v =>
    refine Subtype.ext (funext fun S => funext fun z => ?_)
    simp [smul_tmul', coe_smul_formsIn, ScalarForms.coeff_mul, Forms.mul, Finset.sum_smul,
      smul_smul, mul_comm]
  | add x y hx hy => simp [smul_add, hx, hy]

/-! ### The Chevalley–Eilenberg differential -/

namespace ScalarForms

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  (S : BorelSpace G R₀ n ℓ) (K : Finset (Fin ℓ))

/-- The Chevalley–Eilenberg differential of the copies in `K` on scalar forms. -/
def ce : ScalarForms (Root n ℓ) S.ring →ₗ[ℂ] ScalarForms (Root n ℓ) S.ring where
  toFun x := mk (S.ceOn (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) K x.coeff)
    (BorelSpace.ceOn_mem_cochains isRationalRep_trivial x.coeff_mem)
  map_add' x y := ext <| by
    simp only [coeff_mk, map_add]
    exact BorelSpace.ceOn_add isRationalRep_trivial x.coeff_mem y.coeff_mem
  map_smul' c x := ext <| by
    simp only [coeff_mk, map_smul, RingHom.id_apply]
    exact BorelSpace.ceOn_smul isRationalRep_trivial c x.coeff_mem

theorem coeff_ce (x : ScalarForms (Root n ℓ) S.ring) :
    (ce S K x).coeff = S.ceOn (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) K x.coeff :=
  rfl

/-- The differential of the cochains of a representation is semilinear. -/
theorem ceOn_smul_forms {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} (hρ : IsRationalRep R₀ ρ)
    (x : ScalarForms (Root n ℓ) S.ring) (m : formsIn (Root n ℓ) S.ring W) :
    S.ceOn ρ K ((x • m : formsIn (Root n ℓ) S.ring W) : Finset (Root n ℓ) → S.Point → W) =
      Forms.mul (LinearMap.lsmul ℂ W) LinearMap.id (ce S K x).coeff m +
        Forms.mul (LinearMap.lsmul ℂ W) LinearMap.id (parity x).coeff (S.ceOn ρ K m) :=
  BorelSpace.ceOn_mul isRationalRep_trivial hρ hρ _ (fun h a w => by simp) (fun _ => rfl)
    (fun _ _ => by simp) x.coeff_mem m.2

end ScalarForms

end MatrixFactorization
