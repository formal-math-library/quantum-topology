/-
Weyl filtrations and dual Weyl filtrations as chains of submodules, over any commutative ring.
-/
import Canon.Tilting.TiltingModule
import Canon.Tilting.Basic
import Canon.Lemmas.Tilting.DualTilting
import Canon.Lemmas.Tilting.TrivialModule

/-!
# Chains of submodules, duals of Weyl modules and tilting modules

Let `U` be the restricted quantum group of the root lattice datum of a Cartan datum at a unit `ζ`
of a commutative ring `B`.

## Main results

* `Tilting.hasWeylFiltration_iff_exists_chain`: a `U`-module has a Weyl filtration exactly when
  one of its finite chains of submodules is a Weyl filtration.
* `Tilting.isTiltingModule_iff_hasFiltration`: a `U`-module is a tilting module exactly when it
  has a filtration with Weyl modules of dominant highest weights as subquotients and one with
  their duals as subquotients.
* `Tilting.IsTiltingModule.DualWeyl.smul_apply`: the action on the dual of a Weyl module.
* `Tilting.smul_weylZero`, `Tilting.IsTiltingModule.DualWeyl.smul_zero`: on the Weyl module of
  highest weight `0` and on its dual every element of `U` acts by the same scalar, so that the
  two are isomorphic (`Tilting.weylZeroDualEquiv`).
* `Tilting.isTiltingModule_iff_isTilting`: when `B` is an algebra over the rational numbers, the
  tilting modules are those of `Tilting.IsTilting`, defined with the Hopf algebra structure.
-/

namespace Tilting

open QuantumGroup

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)

section Chain

variable {V : Type*} [AddCommGroup V] [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]

/-- A module has a Weyl filtration exactly when some finite chain of its submodules is a Weyl
filtration. -/
theorem hasWeylFiltration_iff_exists_chain :
    HasWeylFiltration C B ζ V ↔
      ∃ (n : ℕ) (F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V),
        IsWeylFiltration C B ζ F := by
  constructor
  · rintro ⟨n, F, h0, hn, hle, hq⟩
    exact ⟨n, F, h0, hn, hle, fun j => by
      obtain ⟨x, hx⟩ := hq j
      exact ⟨x.1, x.2, hx⟩⟩
  · rintro ⟨n, F, h0, hn, hle, hq⟩
    exact ⟨n, F, h0, hn, hle, fun j => by
      obtain ⟨x, hx, he⟩ := hq j
      exact ⟨⟨x, hx⟩, he⟩⟩

/-- A module is a tilting module exactly when it has a filtration whose subquotients are Weyl
modules of dominant highest weights and a filtration whose subquotients are duals of such Weyl
modules. -/
theorem isTiltingModule_iff_hasFiltration :
    IsTiltingModule C B ζ V ↔
      HasFiltration (RestrictedUq (RootDatum.rootLattice C) B ζ)
          (fun x : {x : I → ℤ // C.IsDominant x} => WeylModule C B ζ x.1) V ∧
        HasFiltration (RestrictedUq (RootDatum.rootLattice C) B ζ)
          (fun x : {x : I → ℤ // C.IsDominant x} => IsTiltingModule.DualWeyl C B ζ x.1) V := by
  refine and_congr (hasWeylFiltration_iff_exists_chain C B ζ).symm ?_
  constructor
  · rintro ⟨n, F, h0, hn, hle, hq⟩
    exact ⟨n, F, h0, hn, hle, fun j => by
      obtain ⟨x, hx, he⟩ := hq j
      exact ⟨⟨x, hx⟩, he⟩⟩
  · rintro ⟨n, F, h0, hn, hle, hq⟩
    exact ⟨n, F, h0, hn, hle, fun j => by
      obtain ⟨x, hx⟩ := hq j
      exact ⟨x.1, x.2, hx⟩⟩

end Chain

section Dual

variable (x : I → ℤ)

/-- On the dual of a Weyl module an element `u` of the restricted quantum group sends a linear
map `φ` to `w ↦ φ (S u • w)`, for the antipode `S`. -/
theorem IsTiltingModule.DualWeyl.smul_apply (u : RestrictedUq (RootDatum.rootLattice C) B ζ)
    (φ : IsTiltingModule.DualWeyl C B ζ x) (w : WeylModule C B ζ x) :
    (u • φ) w =
      φ ((RestrictedUq.antipodeHom (RootDatum.rootLattice C) B ζ u).unop • w) :=
  rfl

/-- Two elements of the dual of a Weyl module with the same values are equal. -/
theorem IsTiltingModule.DualWeyl.ext {φ ψ : IsTiltingModule.DualWeyl C B ζ x}
    (h : ∀ w, φ w = ψ w) : φ = ψ :=
  DFunLike.ext φ ψ h

end Dual

section WeylZero

/-- The character of the restricted quantum group that kills the divided powers `E_i^(n)` and
`F_i^(n)` with `n ≠ 0` and sends every `K_μ` to `1`, on a divided power `E_i^(n)`. -/
theorem signHom_zero_E (i : I) (n : ℕ) :
    RestrictedUq.signHom (RootDatum.rootLattice C) B ζ 0
      (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · rw [hn, RestrictedUq.E_zero, map_one]
  · exact RestrictedUq.signHom_E _ B ζ 0 i hn

/-- The same character on a divided power `F_i^(n)`. -/
theorem signHom_zero_F (i : I) (n : ℕ) :
    RestrictedUq.signHom (RootDatum.rootLattice C) B ζ 0
      (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · rw [hn, RestrictedUq.F_zero, map_one]
  · exact RestrictedUq.signHom_F _ B ζ 0 i hn

/-- The same character on `K_μ`. -/
theorem signHom_zero_K (μ : I →₀ ℤ) :
    RestrictedUq.signHom (RootDatum.rootLattice C) B ζ 0
      (RestrictedUq.K (RootDatum.rootLattice C) B ζ μ) = 1 := by
  rw [RestrictedUq.signHom_K, AddMonoidHom.zero_apply, zpow_zero, Units.val_one]

/-- Every element of the restricted quantum group acts on the Weyl module of highest weight `0`
by a scalar: the value of the character that kills the divided powers `E_i^(n)`, `F_i^(n)` with
`n ≠ 0` and sends every `K_μ` to `1`. -/
theorem smul_weylZero (u : RestrictedUq (RootDatum.rootLattice C) B ζ)
    (w : WeylModule C B ζ 0) :
    u • w = RestrictedUq.signHom (RootDatum.rootLattice C) B ζ 0 u • w := by
  have h : WeylModule.action C B ζ 0 =
      (Algebra.ofId B (Module.End B (WeylModule C B ζ 0))).comp
        (RestrictedUq.signHom (RootDatum.rootLattice C) B ζ 0) := by
    refine RestrictedUq.algHom_ext _ B ζ (fun i n => ?_) (fun i n => ?_) (fun μ => ?_)
    · refine LinearMap.ext fun v => (weylZeroEquiv C B ζ).injective ?_
      rw [AlgHom.comp_apply, signHom_zero_E]
      change weylZeroEquiv C B ζ (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n • v) =
        weylZeroEquiv C B ζ ((if n = 0 then (1 : B) else 0) • v)
      rw [weylZeroEquiv_E_smul, map_smul, smul_eq_mul]
    · refine LinearMap.ext fun v => (weylZeroEquiv C B ζ).injective ?_
      rw [AlgHom.comp_apply, signHom_zero_F]
      change weylZeroEquiv C B ζ (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n • v) =
        weylZeroEquiv C B ζ ((if n = 0 then (1 : B) else 0) • v)
      rw [weylZeroEquiv_F_smul, map_smul, smul_eq_mul]
    · refine LinearMap.ext fun v => ?_
      rw [AlgHom.comp_apply, signHom_zero_K]
      change RestrictedUq.K (RootDatum.rootLattice C) B ζ μ • v = (1 : B) • v
      rw [K_smul_weylZero, one_smul]
  change WeylModule.action C B ζ 0 u w = _
  rw [h]
  rfl

/-- The character by which the restricted quantum group acts on the Weyl module of highest
weight `0` is invariant under the antipode. -/
theorem signHom_zero_antipodeHom (u : RestrictedUq (RootDatum.rootLattice C) B ζ) :
    RestrictedUq.signHom (RootDatum.rootLattice C) B ζ 0
        (RestrictedUq.antipodeHom (RootDatum.rootLattice C) B ζ u).unop =
      RestrictedUq.signHom (RootDatum.rootLattice C) B ζ 0 u := by
  have h : (AlgEquiv.toOpposite B B).symm.toAlgHom.comp
      ((AlgHom.op (RestrictedUq.signHom (RootDatum.rootLattice C) B ζ 0)).comp
        (RestrictedUq.antipodeHom (RootDatum.rootLattice C) B ζ)) =
      RestrictedUq.signHom (RootDatum.rootLattice C) B ζ 0 := by
    refine RestrictedUq.algHom_ext _ B ζ (fun i n => ?_) (fun i n => ?_) (fun μ => ?_)
    · change RestrictedUq.signHom (RootDatum.rootLattice C) B ζ 0
        (RestrictedUq.antipodeHom (RootDatum.rootLattice C) B ζ
          (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n)).unop = _
      rw [RestrictedUq.antipodeHom_E, MulOpposite.unop_op, map_smul, map_mul, map_pow,
        signHom_zero_K, one_pow, mul_one, signHom_zero_E]
      split_ifs with hn
      · rw [hn]; simp
      · rw [smul_zero]
    · change RestrictedUq.signHom (RootDatum.rootLattice C) B ζ 0
        (RestrictedUq.antipodeHom (RootDatum.rootLattice C) B ζ
          (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n)).unop = _
      rw [RestrictedUq.antipodeHom_F, MulOpposite.unop_op, map_smul, map_mul, map_pow,
        signHom_zero_K, one_pow, one_mul, signHom_zero_F]
      split_ifs with hn
      · rw [hn]; simp
      · rw [smul_zero]
    · change RestrictedUq.signHom (RootDatum.rootLattice C) B ζ 0
        (RestrictedUq.antipodeHom (RootDatum.rootLattice C) B ζ
          (RestrictedUq.K (RootDatum.rootLattice C) B ζ μ)).unop = _
      rw [RestrictedUq.antipodeHom_K, MulOpposite.unop_op, signHom_zero_K, signHom_zero_K]
  exact DFunLike.congr_fun h u

/-- Every element of the restricted quantum group acts on the dual of the Weyl module of highest
weight `0` by the same scalar as on that Weyl module. -/
theorem IsTiltingModule.DualWeyl.smul_zero (u : RestrictedUq (RootDatum.rootLattice C) B ζ)
    (φ : IsTiltingModule.DualWeyl C B ζ 0) :
    u • φ = RestrictedUq.signHom (RootDatum.rootLattice C) B ζ 0 u • φ := by
  refine IsTiltingModule.DualWeyl.ext C B ζ 0 fun w => ?_
  rw [IsTiltingModule.DualWeyl.smul_apply, smul_weylZero, signHom_zero_antipodeHom]
  exact map_smul (show Module.Dual B (WeylModule C B ζ 0) from φ) _ w

/-- The Weyl module of highest weight `0` is isomorphic to its dual: both are free of rank one
over `B`, and every element of the restricted quantum group acts on both by the same scalar. -/
noncomputable def weylZeroDualEquiv :
    WeylModule C B ζ 0 ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ]
      IsTiltingModule.DualWeyl C B ζ 0 :=
  let e : WeylModule C B ζ 0 ≃ₗ[B] Module.Dual B (WeylModule C B ζ 0) :=
    (weylZeroEquiv C B ζ).trans
      ((weylZeroEquiv C B ζ).symm.dualMap.trans (LinearMap.ringLmapEquivSelf B B B)).symm
  { toFun := fun w => e w
    map_add' := e.map_add
    map_smul' := fun u w =>
      ((congrArg e (smul_weylZero C B ζ u w)).trans (e.map_smul _ w)).trans
        (IsTiltingModule.DualWeyl.smul_zero C B ζ u (e w)).symm
    invFun := fun φ => e.symm φ
    left_inv := e.left_inv
    right_inv := e.right_inv }

end WeylZero

section Rational

variable [Algebra ℚ B] (x : I → ℤ)

/-- Over an algebra over the rational numbers the dual of a Weyl module is the dual Weyl module
`Tilting.DualWeylModule`, defined with the antipode of the Hopf algebra structure: the identity
map is linear over the restricted quantum group. -/
noncomputable def IsTiltingModule.DualWeyl.equivDualWeylModule :
    IsTiltingModule.DualWeyl C B ζ x ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ]
      DualWeylModule C B ζ x :=
  { toFun := fun φ => φ
    map_add' := fun _ _ => rfl
    map_smul' := fun u φ => by
      change RestrictedUq.contragredient (WeylModule.action C B ζ x) u φ =
        Hopf.dualRep (WeylModule.action C B ζ x) u φ
      rw [RestrictedUq.contragredient_eq_dualRep]
    invFun := fun φ => φ
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

variable {V : Type*} [AddCommGroup V] [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]

/-- Over an algebra over the rational numbers the tilting modules are the modules that have a
Weyl filtration and a dual Weyl filtration, the tilting modules of `Tilting.IsTilting`. -/
theorem isTiltingModule_iff_isTilting : IsTiltingModule C B ζ V ↔ IsTilting C B ζ V := by
  rw [isTiltingModule_iff_hasFiltration]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · exact HasFiltration.of_forall_exists_linearEquiv h fun y _ =>
      ⟨y, ⟨IsTiltingModule.DualWeyl.equivDualWeylModule C B ζ y.1⟩⟩
  · exact HasFiltration.of_forall_exists_linearEquiv h fun y _ =>
      ⟨y, ⟨(IsTiltingModule.DualWeyl.equivDualWeylModule C B ζ y.1).symm⟩⟩

end Rational

end Tilting
