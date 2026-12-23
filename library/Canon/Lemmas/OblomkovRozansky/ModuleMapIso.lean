/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FactorisationBridge
import Canon.Lemmas.OblomkovRozansky.ModuleCone

/-!
# Factorisations with module maps to one module

A map of modules out of a free factorisation is the extension of an equivariant chain map given
on generators. So two factorisations with trivial `G` are isomorphic up to homotopy when their
free modules map to one semilinear module over the invariant forms with cones that are acyclic
from every free factorisation, which is how products of stabilisations are compared.

## Main results

* `OblomkovRozansky.exists_moduleHom_lift`: maps out of free modules lift through maps with
  acyclic cone, keeping acyclicity.
* `OblomkovRozansky.IsModuleHom.isEquivariantChainMap`,
  `OblomkovRozansky.IsModuleHom.extend_generators`.
* `MatrixFactorization.EquivariantFactorization.nonempty_iso_of_moduleHoms`.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace OblomkovRozansky

variable {K : Type*} [Field K] {Ω : Type*} [Ring Ω] [Algebra K Ω] {S : Type*} [Monoid S]
  {W : Type*} [AddCommGroup W] [Module K W] {N : Type*} [AddCommGroup N] [Module K N]
  [Module Ω N] [IsScalarTower K Ω N] {a : S →* Module.End K Ω} {ρ : S →* Module.End K W}
  {ρN : S →* Module.End K N} {DX : Module.End K (Ω ⊗[K] W)} {D : Module.End K N}
  {f : Ω ⊗[K] W →ₗ[K] N} (hf : IsModuleHom (Ω := Ω) (tensorAction a ρ) ρN DX D f)

include hf

/-- A map of modules out of a free one is the extension of its values on generators. -/
theorem IsModuleHom.extend_generators :
    extend (AlgHom.id K Ω) (f ∘ₗ TensorProduct.mk K Ω W 1) = f :=
  (eq_extend_of_smul (AlgHom.id K Ω) f fun ω x => by rw [hf.map_smul', AlgHom.id_apply]).symm

/-- Its values on generators are an equivariant chain map. -/
theorem IsModuleHom.isEquivariantChainMap (ha1 : ∀ s, a s 1 = 1) :
    IsEquivariantChainMap ρ ρN DX D (f ∘ₗ TensorProduct.mk K Ω W 1) := by
  refine ⟨fun s w => ?_, LinearMap.ext fun w => ?_⟩
  · have h := hf.intertwines s (1 ⊗ₜ w)
    rw [tensorAction_tmul, ha1] at h
    exact h
  · rw [homDifferential_apply, hf.extend_generators, LinearMap.comp_apply, TensorProduct.mk_apply,
      hf.comm, neg_smul, one_smul, add_neg_cancel, LinearMap.zero_apply]

omit hf

variable {σ : Ω →ₐ[K] Ω} {d : Ω →ₗ[K] Ω} {F : Ω} {χ : S →* Kˣ} {M : Type*} [AddCommGroup M]
  [Module K M] [Module Ω M] [IsScalarTower K Ω M] {ρM : S →* Module.End K M}
  {DM : Module.End K M} {h : M →ₗ[K] N}

/-- A map of modules out of a free one lifts, up to homotopy, through a map with acyclic cone.
The lift has acyclic cone from a free factorisation from which both maps have. -/
theorem exists_moduleHom_lift (hσσ : ∀ ω, σ (σ ω) = ω) (hσd : ∀ ω, σ (d ω) = -d (σ ω))
    (hσa : ∀ s ω, σ (a s ω) = a s (σ ω)) (ha1 : ∀ s, a s 1 = 1)
    (hN : IsSemilinearFactor σ d F D) (hM : IsSemilinearFactor σ d F DM)
    (hX : IsSemilinearFactor σ d F DX) (hsmulN : ∀ s ω x, ρN s (ω • x) = a s ω • ρN s x)
    (hsmulM : ∀ s ω x, ρM s (ω • x) = a s ω • ρM s x)
    (hf : IsModuleHom (Ω := Ω) (tensorAction a ρ) ρN DX D f)
    (hh : IsModuleHom (Ω := Ω) ρM ρN DM D h)
    (hCh : IsTotallyAcyclicFrom σ χ ρ DX (moduleConeAction σ χ ρN ρM)
      (moduleConeOperator σ D DM h)) :
    ∃ g : Ω ⊗[K] W →ₗ[K] M, IsModuleHom (Ω := Ω) (tensorAction a ρ) ρM DX DM g ∧
      ∀ {Q : Type*} [AddCommGroup Q] [Module K Q] (ρQ : S →* Module.End K Q)
        (DQ : Module.End K (Ω ⊗[K] Q)),
        IsTotallyAcyclicFrom σ χ ρQ DQ (moduleConeAction σ χ ρN ρM)
          (moduleConeOperator σ D DM h) →
        IsTotallyAcyclicFrom σ χ ρQ DQ (moduleConeAction σ χ ρN (tensorAction a ρ))
          (moduleConeOperator σ D DX f) →
        IsTotallyAcyclicFrom σ χ ρQ DQ (moduleConeAction σ χ ρM (tensorAction a ρ))
          (moduleConeOperator σ DM DX g) := by
  obtain ⟨v, hv, k, hk, e⟩ := exists_lift hσσ hCh (hf.isEquivariantChainMap ha1)
  have hg := hv.isModuleHom hM hX hsmulM
  refine ⟨extend (AlgHom.id K Ω) v, hg, fun ρQ DQ hQh hQf => ?_⟩
  refine isTotallyAcyclicFrom_of_comp hσσ hh hg hQh (isTotallyAcyclicFrom_of_homotopic hσσ
    (k := -extend σ k) ?_ ?_ ?_ hQf)
  · intro s x
    simp [intertwinesUpTo_extend hsmulN hσa hk s x]
  · exact fun ω x => by simp [extend_smul]
  · intro x
    have h1 := LinearMap.congr_fun (extend_homDifferential_odd hN hX hσσ hσd k) x
    have h2 : extend (AlgHom.id K Ω) (f ∘ₗ TensorProduct.mk K Ω W 1 - h ∘ₗ v) =
        f - h ∘ₗ extend (AlgHom.id K Ω) v := TensorProduct.ext' fun ω w => by
      conv_rhs => rw [LinearMap.sub_apply, LinearMap.comp_apply, extend_tmul,
        show ω ⊗ₜ[K] w = ω • ((1 : Ω) ⊗ₜ[K] w) by rw [smul_tmul', smul_eq_mul, mul_one],
        hf.map_smul', hh.map_smul']
      simp [smul_sub]
    rw [e, h2, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply] at h1
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg]
    linear_combination (norm := module) -h1

end OblomkovRozansky

namespace MatrixFactorization.EquivariantFactorization

open OblomkovRozansky

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {X Y : MixedFactorization S F} {hX : X.LeftTrivial} {hY : Y.LeftTrivial}
  {N : Type*} [AddCommGroup N] [Module ℂ N] [Module S.InvariantForms N]
  [IsScalarTower ℂ S.InvariantForms N] {ρN : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ N}
  {D : Module.End ℂ N}

/-- Factorisations whose free modules map to one module with totally acyclic cones are
isomorphic up to homotopy. -/
theorem nonempty_iso_of_moduleHoms (hF : F ∈ S.leftInvariants)
    (hN : IsSemilinearFactor ScalarForms.parity S.invariantCe (invariantPotential hF) D)
    (hsmul : ∀ s ω x, ρN s (ω • x) = S.invariantAction s ω • ρN s x)
    {f : S.InvariantForms ⊗[ℂ] X.carrier →ₗ[ℂ] N}
    (hf : IsModuleHom (Ω := S.InvariantForms) X.freeAction ρN (freeTotal hX) D f)
    {g : S.InvariantForms ⊗[ℂ] Y.carrier →ₗ[ℂ] N}
    (hg : IsModuleHom (Ω := S.InvariantForms) Y.freeAction ρN (freeTotal hY) D g)
    (hCf : ∀ (Q : MixedFactorization S F) (hQ : Q.LeftTrivial),
      IsTotallyAcyclicFrom ScalarForms.parity (degreeCharacter n ℓ 1) Q.generatorAction
        (freeTotal hQ)
        (moduleConeAction (ScalarForms.parity (I := Root n ℓ) (R := S.leftInvariants))
          (degreeCharacter n ℓ 1) ρN X.freeAction)
        (moduleConeOperator ScalarForms.parity D (freeTotal hX) f))
    (hCg : ∀ (Q : MixedFactorization S F) (hQ : Q.LeftTrivial),
      IsTotallyAcyclicFrom ScalarForms.parity (degreeCharacter n ℓ 1) Q.generatorAction
        (freeTotal hQ)
        (moduleConeAction (ScalarForms.parity (I := Root n ℓ) (R := S.leftInvariants))
          (degreeCharacter n ℓ 1) ρN Y.freeAction)
        (moduleConeOperator ScalarForms.parity D (freeTotal hY) g)) :
    Nonempty (((CategoryTheory.Quotient.functor homotopic).obj X :
        LargeHomotopyCategory S F (split := false)) ≅
          (CategoryTheory.Quotient.functor homotopic).obj Y) := by
  refine nonempty_iso_of_cones hX hY hF hN hsmul
    (hf.isEquivariantChainMap BorelSpace.invariantAction_one)
    (hg.isEquivariantChainMap BorelSpace.invariantAction_one) ?_ ?_ ?_ ?_ <;>
    simp only [coneOperator_eq_moduleConeOperator, coneAction_eq_moduleConeAction,
      hf.extend_generators, hg.extend_generators]
  exacts [(hCf X hX).isAcyclicFrom, (hCf Y hY).isAcyclicFrom, (hCg X hX).isAcyclicFrom,
    (hCg Y hY).isAcyclicFrom]

end MatrixFactorization.EquivariantFactorization
