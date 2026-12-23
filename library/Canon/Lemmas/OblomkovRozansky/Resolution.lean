/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ModuleMapHom

/-!
# Resolutions of semilinear modules by factorisations

A factorisation with trivial `G` resolves a semilinear module over the invariant forms when its
free module maps to the module with a cone that is acyclic from every free factorisation. Two
factorisations resolving one module are isomorphic up to homotopy, and a resolution is carried
along maps with acyclic cone in both directions. Products of stabilisations are identified by
following their resolutions.

## Main definitions

* `MatrixFactorization.EquivariantFactorization.IsAcyclicMap`: a map of semilinear modules with
  cone acyclic from every free factorisation.
* `MatrixFactorization.EquivariantFactorization.IsResolvedBy`.

## Main results

* `MatrixFactorization.EquivariantFactorization.IsResolvedBy.map`,
  `MatrixFactorization.EquivariantFactorization.IsResolvedBy.lift`.
* `MatrixFactorization.EquivariantFactorization.IsResolvedBy.nonempty_iso`.
-/

noncomputable section

open CategoryTheory TensorProduct OblomkovRozansky

namespace MatrixFactorization.EquivariantFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {M N L : Type*} [AddCommGroup M] [Module ℂ M] [Module S.InvariantForms M]
  [IsScalarTower ℂ S.InvariantForms M] [AddCommGroup N] [Module ℂ N] [Module S.InvariantForms N]
  [IsScalarTower ℂ S.InvariantForms N] [AddCommGroup L] [Module ℂ L] [Module S.InvariantForms L]
  [IsScalarTower ℂ S.InvariantForms L]

/-- A map of semilinear modules whose cone is acyclic from every free factorisation. -/
structure IsAcyclicMap (F : S.Point → ℂ) (ρM : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ M)
    (ρN : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ N) (DM : Module.End ℂ M) (D : Module.End ℂ N)
    (f : M →ₗ[ℂ] N) : Prop where
  moduleHom : IsModuleHom (Ω := S.InvariantForms) ρM ρN DM D f
  acyclic : ∀ (Q : MixedFactorization S F) (hQ : Q.LeftTrivial),
    IsTotallyAcyclicFrom ScalarForms.parity (degreeCharacter n ℓ 1) Q.generatorAction
      (freeTotal hQ)
      (moduleConeAction (ScalarForms.parity (I := Root n ℓ) (R := S.leftInvariants))
        (degreeCharacter n ℓ 1) ρN ρM)
      (moduleConeOperator ScalarForms.parity D DM f)

variable {F : S.Point → ℂ} {ρM : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ M}
  {ρN : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ N} {ρL : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ L}
  {DM : Module.End ℂ M} {D : Module.End ℂ N} {DL : Module.End ℂ L} {f : M →ₗ[ℂ] N}
  {g : L →ₗ[ℂ] M}

/-- Acyclic maps compose. -/
theorem IsAcyclicMap.comp (hf : IsAcyclicMap F ρM ρN DM D f)
    (hg : IsAcyclicMap F ρL ρM DL DM g) : IsAcyclicMap F ρL ρN DL D (f ∘ₗ g) :=
  ⟨hf.moduleHom.comp hg.moduleHom, fun Q hQ => isTotallyAcyclicFrom_comp
    ScalarForms.parity_parity hf.moduleHom hg.moduleHom (hf.acyclic Q hQ) (hg.acyclic Q hQ)⟩

/-- A bijective map of modules is acyclic. -/
theorem IsAcyclicMap.of_bijective
    (hf : IsModuleHom (Ω := S.InvariantForms) ρM ρN DM D f) (hbij : Function.Bijective f) :
    IsAcyclicMap F ρM ρN DM D f :=
  ⟨hf, fun _ _ => isTotallyAcyclicFrom_of_bijective ScalarForms.parity_parity hf hbij⟩

variable {X Y : MixedFactorization S F}

variable (X ρN D) in
/-- The free module of the factorisation maps to the module by an acyclic map. -/
def IsResolvedBy : Prop :=
  ∃ (hX : X.LeftTrivial) (f : S.InvariantForms ⊗[ℂ] X.carrier →ₗ[ℂ] N),
    IsAcyclicMap F X.freeAction ρN (freeTotal hX) D f

/-- A resolution is carried along an acyclic map. -/
theorem IsResolvedBy.map (h : X.IsResolvedBy ρM DM) (hf : IsAcyclicMap F ρM ρN DM D f) :
    X.IsResolvedBy ρN D :=
  let ⟨hX, _, hg⟩ := h
  ⟨hX, _, hf.comp hg⟩

/-- A resolution lifts through an acyclic map. -/
theorem IsResolvedBy.lift (h : X.IsResolvedBy ρN D) (hF : F ∈ S.leftInvariants)
    (hN : IsSemilinearFactor ScalarForms.parity S.invariantCe (invariantPotential hF) D)
    (hM : IsSemilinearFactor ScalarForms.parity S.invariantCe (invariantPotential hF) DM)
    (hsmulN : ∀ s ω x, ρN s (ω • x) = S.invariantAction s ω • ρN s x)
    (hsmulM : ∀ s ω x, ρM s (ω • x) = S.invariantAction s ω • ρM s x)
    (hf : IsAcyclicMap F ρM ρN DM D f) : X.IsResolvedBy ρM DM := by
  obtain ⟨hX, g, hg⟩ := h
  obtain ⟨v, hv, hC⟩ := exists_moduleHom_lift ScalarForms.parity_parity
    BorelSpace.parity_invariantCe BorelSpace.parity_invariantAction BorelSpace.invariantAction_one
    hN hM (isSemilinearFactor_freeTotal hX hF) hsmulN hsmulM hg.moduleHom hf.moduleHom
    (hf.acyclic X hX)
  exact ⟨hX, v, hv, fun Q hQ => hC _ _ (hf.acyclic Q hQ) (hg.acyclic Q hQ)⟩

/-- Factorisations resolving one module are isomorphic up to homotopy. -/
theorem IsResolvedBy.nonempty_iso (hX : X.IsResolvedBy ρN D) (hY : Y.IsResolvedBy ρN D)
    (hF : F ∈ S.leftInvariants)
    (hN : IsSemilinearFactor ScalarForms.parity S.invariantCe (invariantPotential hF) D)
    (hsmul : ∀ s ω x, ρN s (ω • x) = S.invariantAction s ω • ρN s x) :
    Nonempty (((CategoryTheory.Quotient.functor homotopic).obj X :
        LargeHomotopyCategory S F (split := false)) ≅
          (CategoryTheory.Quotient.functor homotopic).obj Y) :=
  let ⟨_, _, hf⟩ := hX
  let ⟨_, _, hg⟩ := hY
  nonempty_iso_of_moduleHoms hF hN hsmul hf.moduleHom hg.moduleHom hf.acyclic hg.acyclic

end MatrixFactorization.EquivariantFactorization
