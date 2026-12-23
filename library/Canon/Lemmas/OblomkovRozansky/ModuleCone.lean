/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FreeModuleCone
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Cones of linear maps of semilinear modules

A product of crossings is compared with the functions on an image through modules that are not
free: forms on subspaces and their invariant parts. We form the cone of an equivariant map linear
over the forms between any two semilinear modules and call it acyclic from a free factorisation
when the equivariant cycles of every degree are boundaries, which is what a leading component
gives. Such maps compose, their cones only depend on the homotopy class, and they can be
cancelled on the left. So a zigzag of them ends in an equivariant chain map with acyclic cone.

## Main definitions

* `OblomkovRozansky.IsModuleHom`, `OblomkovRozansky.moduleConeOperator`,
  `OblomkovRozansky.moduleConeAction`.
* `OblomkovRozansky.IsExactFrom`, `OblomkovRozansky.IsTotallyAcyclicFrom`.

## Main results

* `OblomkovRozansky.isTotallyAcyclicFrom_comp`: composites.
* `OblomkovRozansky.isTotallyAcyclicFrom_of_comp`: cancellation.
* `OblomkovRozansky.isTotallyAcyclicFrom_of_homotopic`: invariance under homotopy.
* `OblomkovRozansky.exists_lift`: lifting through a map with acyclic cone.
* `OblomkovRozansky.isTotallyAcyclicFrom_of_leading`.
-/

noncomputable section

namespace OblomkovRozansky

open MatrixFactorization MatrixFactorization.Perturbation TensorProduct

variable {K : Type*} [Field K] {Ω : Type*} [Ring Ω] [Algebra K Ω] {S : Type*}
  {W L M N : Type*} [AddCommGroup W] [Module K W]
  [AddCommGroup L] [Module K L] [Module Ω L] [IsScalarTower K Ω L]
  [AddCommGroup M] [Module K M] [Module Ω M] [IsScalarTower K Ω M]
  [AddCommGroup N] [Module K N] [Module Ω N] [IsScalarTower K Ω N]

section Cone

variable [Monoid S] (σ : Ω →ₐ[K] Ω)

/-- The operator of the cone of a map of modules. -/
def moduleConeOperator (D : Module.End K N) (DM : Module.End K M) (f : M →ₗ[K] N) :
    Module.End K (N × Twisted σ M) :=
  ((D ∘ₗ LinearMap.fst K N _) +
      f ∘ₗ (toTwisted σ M).symm.toLinearMap ∘ₗ LinearMap.snd K N _).prod
    (-((toTwisted σ M).toLinearMap ∘ₗ DM ∘ₗ (toTwisted σ M).symm.toLinearMap ∘ₗ
      LinearMap.snd K N _))

omit [Module Ω M] [IsScalarTower K Ω M] [Module Ω N] [IsScalarTower K Ω N] in
theorem moduleConeOperator_apply (D : Module.End K N) (DM : Module.End K M) (f : M →ₗ[K] N)
    (n : N) (y : Twisted σ M) :
    moduleConeOperator σ D DM f (n, y) =
      (D n + f ((toTwisted σ M).symm y), -toTwisted σ M (DM ((toTwisted σ M).symm y))) :=
  rfl

/-- The action on the cone of a map of modules. -/
def moduleConeAction (χ : S →* Kˣ) (ρN : S →* Module.End K N) (ρM : S →* Module.End K M) :
    S →* Module.End K (N × Twisted σ M) where
  toFun s := (ρN s).prodMap ((((χ s)⁻¹ : Kˣ) : K) • (toTwisted σ M).conj (ρM s))
  map_one' := by
    refine LinearMap.ext fun x => Prod.ext ?_ ?_ <;> simp
  map_mul' s s' := by
    refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · simp
    · simp [smul_smul, mul_comm]

/-- The cone of the extension of a map given on generators is the cone of the map. -/
theorem coneOperator_eq_moduleConeOperator {P : Type*} [AddCommGroup P] [Module K P]
    (D : Module.End K N) (DP : Module.End K (Ω ⊗[K] P)) (u : P →ₗ[K] N) :
    coneOperator σ D DP u = moduleConeOperator σ D DP (extend (AlgHom.id K Ω) u) :=
  rfl

omit [Module Ω N] [IsScalarTower K Ω N] in
theorem coneAction_eq_moduleConeAction {P : Type*} [AddCommGroup P] [Module K P] (χ : S →* Kˣ)
    (ρN : S →* Module.End K N) (ρP : S →* Module.End K (Ω ⊗[K] P)) :
    coneAction σ χ ρN ρP = moduleConeAction σ χ ρN ρP :=
  rfl

variable {σ} {χ : S →* Kˣ} {ρN : S →* Module.End K N} {ρM : S →* Module.End K M}

omit [Module Ω M] [IsScalarTower K Ω M] [Module Ω N] [IsScalarTower K Ω N] in
theorem moduleConeAction_apply (s : S) (n : N) (y : Twisted σ M) :
    moduleConeAction σ χ ρN ρM s (n, y) =
      (ρN s n, (((χ s)⁻¹ : Kˣ) : K) • toTwisted σ M (ρM s ((toTwisted σ M).symm y))) :=
  rfl

omit [IsScalarTower K Ω N] in
/-- The scalars of the cone are compatible with its action. -/
theorem moduleConeAction_smul {a : S →* Module.End K Ω}
    (hN : ∀ s ω x, ρN s (ω • x) = a s ω • ρN s x)
    (hM : ∀ s ω x, ρM s (ω • x) = a s ω • ρM s x) (hσa : ∀ s ω, σ (a s ω) = a s (σ ω))
    (s : S) (ω : Ω) (x : N × Twisted σ M) :
    moduleConeAction σ χ ρN ρM s (ω • x) = a s ω • moduleConeAction σ χ ρN ρM s x := by
  obtain ⟨n, x⟩ := x
  obtain ⟨x, rfl⟩ := (toTwisted σ M).surjective x
  simp only [Prod.smul_mk, smul_toTwisted, moduleConeAction_apply, LinearEquiv.symm_apply_apply,
    hN, hM]
  rw [← smul_comm (((χ s)⁻¹ : Kˣ) : K) (a s ω), smul_toTwisted, hσa]

omit [Module Ω M] [IsScalarTower K Ω M] [Module Ω N] [IsScalarTower K Ω N] in
/-- The cone is a sum of weight spaces when the two factors are. -/
theorem iSup_weightVectors_moduleConeAction (hN : ⨆ ψ, weightVectors ρN ψ = ⊤)
    (hM : ⨆ ψ, weightVectors ρM ψ = ⊤) :
    ⨆ ψ, weightVectors (moduleConeAction σ χ ρN ρM) ψ = ⊤ := by
  refine eq_top_iff.2 fun x hx => ?_
  clear hx
  obtain ⟨n, x⟩ := x
  obtain ⟨x, rfl⟩ := (toTwisted σ M).surjective x
  rw [show ((n, toTwisted σ M x) : N × Twisted σ M) =
    (n, toTwisted σ M 0) + (0, toTwisted σ M x) by simp]
  refine Submodule.add_mem _ ?_ ?_
  · have hn : n ∈ ⨆ ψ, weightVectors ρN ψ := hN ▸ Submodule.mem_top
    rw [map_zero]
    induction hn using Submodule.iSup_induction' with
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => simpa using Submodule.add_mem _ hy hz
    | mem ψ y hy =>
      exact Submodule.mem_iSup_of_mem ψ fun s => by
        simp [moduleConeAction_apply, hy s, show ψ s • (0 : Twisted σ M) = 0 from smul_zero _]
  · have hx : x ∈ ⨆ ψ, weightVectors ρM ψ := hM ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => simpa using Submodule.add_mem _ hy hz
    | mem ψ y hy =>
      exact Submodule.mem_iSup_of_mem (toCharacter χ⁻¹ * ψ) fun s => by
        simp [moduleConeAction_apply, hy s, smul_smul]

end Cone

section Hom

variable [Monoid S] {σ : Ω →ₐ[K] Ω} {d : Ω →ₗ[K] Ω} {F : Ω} {χ : S →* Kˣ}

/-- An equivariant map of modules, linear over the forms, that commutes with the operators. -/
structure IsModuleHom (ρM : S →* Module.End K M) (ρN : S →* Module.End K N) (DM : Module.End K M)
    (D : Module.End K N) (f : M →ₗ[K] N) : Prop where
  map_smul' : ∀ (ω : Ω) x, f (ω • x) = ω • f x
  comm : ∀ x, D (f x) = f (DM x)
  intertwines : IntertwinesUpTo ρM ρN 1 f

variable {ρL : S →* Module.End K L} {ρM : S →* Module.End K M} {ρN : S →* Module.End K N}
  {DL : Module.End K L} {DM : Module.End K M} {D : Module.End K N}

omit [Algebra K Ω] [IsScalarTower K Ω L] [IsScalarTower K Ω M] [IsScalarTower K Ω N] in
theorem IsModuleHom.comp {f : M →ₗ[K] N} {g : L →ₗ[K] M}
    (hf : IsModuleHom (Ω := Ω) ρM ρN DM D f) (hg : IsModuleHom (Ω := Ω) ρL ρM DL DM g) :
    IsModuleHom (Ω := Ω) ρL ρN DL D (f ∘ₗ g) where
  map_smul' ω x := by simp [hg.map_smul', hf.map_smul']
  comm x := by simp [hf.comm, hg.comm]
  intertwines := mul_one (1 : S →* Kˣ) ▸ IntertwinesUpTo.comp hf.intertwines hg.intertwines

omit [IsScalarTower K Ω M] [IsScalarTower K Ω N] in
/-- The cone of a map of modules is a semilinear factorisation. -/
theorem isSemilinearFactor_moduleConeOperator (hN : IsSemilinearFactor σ d F D)
    (hM : IsSemilinearFactor σ d F DM) (hσσ : ∀ ω, σ (σ ω) = ω)
    (hσd : ∀ ω, σ (d ω) = -d (σ ω)) (hσF : σ F = F) {f : M →ₗ[K] N}
    (hf : IsModuleHom (Ω := Ω) ρM ρN DM D f) :
    IsSemilinearFactor σ d F (moduleConeOperator σ D DM f) where
  map_smul ω x := by
    obtain ⟨n, x⟩ := x
    obtain ⟨x, rfl⟩ := (toTwisted σ M).surjective x
    refine Prod.ext ?_ ((toTwisted σ M).symm.injective ?_)
    · simp [moduleConeOperator_apply, hN.map_smul, hf.map_smul', smul_add, smul_toTwisted]
      abel
    · simp [moduleConeOperator_apply, hM.map_smul, hσσ, hσd, smul_toTwisted,
        smul_neg]
      abel
  sq x := by
    obtain ⟨n, x⟩ := x
    obtain ⟨x, rfl⟩ := (toTwisted σ M).surjective x
    simp [moduleConeOperator_apply, smul_toTwisted, hN.sq, hM.sq, hσF, hf.comm]

omit [Module Ω M] [IsScalarTower K Ω M] [Module Ω N] [IsScalarTower K Ω N] in
/-- The operator of the cone has the weight of the differentials. -/
theorem intertwinesUpTo_moduleConeOperator (hD : IntertwinesUpTo ρN ρN χ D)
    (hDM : IntertwinesUpTo ρM ρM χ DM) {f : M →ₗ[K] N} (hf : IntertwinesUpTo ρM ρN 1 f) :
    IntertwinesUpTo (moduleConeAction σ χ ρN ρM) (moduleConeAction σ χ ρN ρM) χ
      (moduleConeOperator σ D DM f) := by
  intro s x
  obtain ⟨n, x⟩ := x
  obtain ⟨x, rfl⟩ := (toTwisted σ M).surjective x
  have hf' := hf s x
  simp only [MonoidHom.one_apply, Units.val_one, one_smul] at hf'
  simp only [moduleConeOperator_apply, moduleConeAction_apply, LinearEquiv.symm_apply_apply,
    map_add, map_neg, hD s n, hDM s x, hf', map_smul, Prod.smul_mk, smul_add, smul_smul, smul_neg]
  simp

/-- A map linear over the forms commutes with extensions. -/
theorem extend_comp_of_map_smul {f : M →ₗ[K] N} (hf : ∀ (ω : Ω) x, f (ω • x) = ω • f x)
    (τ : Ω →ₐ[K] Ω) (g : W →ₗ[K] M) : extend τ (f ∘ₗ g) = f ∘ₗ extend τ g :=
  TensorProduct.ext' fun ω w => by simp [hf]

/-- The differential of maps commutes with a map of modules. -/
theorem homDifferential_comp {f : M →ₗ[K] N} (hf : IsModuleHom (Ω := Ω) ρM ρN DM D f)
    (DX : Module.End K (Ω ⊗[K] W)) (τ : Ω →ₐ[K] Ω) (c : K) (g : W →ₗ[K] M) :
    homDifferential D DX τ c (f ∘ₗ g) = f ∘ₗ homDifferential DM DX τ c g :=
  LinearMap.ext fun w => by
    simp [homDifferential_apply, hf.comm, extend_comp_of_map_smul hf.map_smul', map_smul]

/-- An equivariant chain map followed by a map of modules is one. -/
theorem IsEquivariantChainMap.moduleHom_comp {ρ : S →* Module.End K W}
    {DX : Module.End K (Ω ⊗[K] W)} {f : M →ₗ[K] N} (hf : IsModuleHom (Ω := Ω) ρM ρN DM D f)
    {u : W →ₗ[K] M} (hu : IsEquivariantChainMap ρ ρM DX DM u) :
    IsEquivariantChainMap ρ ρN DX D (f ∘ₗ u) :=
  ⟨mul_one (1 : S →* Kˣ) ▸ IntertwinesUpTo.comp hf.intertwines hu.1, by
    rw [homDifferential_comp hf, hu.2, LinearMap.comp_zero]⟩

/-- The extension of an equivariant chain map is a map of modules. -/
theorem IsEquivariantChainMap.isModuleHom {a : S →* Module.End K Ω}
    {ρ : S →* Module.End K W} {DX : Module.End K (Ω ⊗[K] W)}
    (hM : IsSemilinearFactor σ d F DM) (hX : IsSemilinearFactor σ d F DX)
    (hsmul : ∀ s ω x, ρM s (ω • x) = a s ω • ρM s x) {u : W →ₗ[K] M}
    (hu : IsEquivariantChainMap ρ ρM DX DM u) :
    IsModuleHom (Ω := Ω) (tensorAction a ρ) ρM DX DM (extend (AlgHom.id K Ω) u) where
  map_smul' ω x := by rw [extend_smul, AlgHom.id_apply]
  comm := extend_comm hM hX hu.2
  intertwines := intertwinesUpTo_extend hsmul (τ := AlgHom.id K Ω) (fun _ _ => rfl) hu.1

end Hom

section Exact

variable [Monoid S] {σ : Ω →ₐ[K] Ω} {χ : S →* Kˣ} {ρ : S →* Module.End K W}
  {DX : Module.End K (Ω ⊗[K] W)}

variable (χ ρ DX) in
/-- The equivariant cycles of every degree of one parity are boundaries: cycles for the
differential twisted by `τ'` with sign `-c`, boundaries for the one twisted by `τ` with sign
`c`. -/
def IsExactFrom (τ τ' : Ω →ₐ[K] Ω) (c : K) (ρN : S →* Module.End K N) (D : Module.End K N) :
    Prop :=
  ∀ (θ : S →* Kˣ) (h : W →ₗ[K] N), IntertwinesUpTo ρ ρN (χ * θ) h →
    homDifferential D DX τ' (-c) h = 0 →
    ∃ k, IntertwinesUpTo ρ ρN θ k ∧ homDifferential D DX τ c k = h

variable (σ χ ρ DX) in
/-- The equivariant cycles of all degrees are boundaries of equivariant maps. -/
def IsTotallyAcyclicFrom (ρN : S →* Module.End K N) (D : Module.End K N) : Prop :=
  IsExactFrom χ ρ DX σ (AlgHom.id K Ω) 1 ρN D ∧ IsExactFrom χ ρ DX (AlgHom.id K Ω) σ (-1) ρN D

variable {ρN : S →* Module.End K N} {D : Module.End K N}

theorem IsTotallyAcyclicFrom.isAcyclicFrom (h : IsTotallyAcyclicFrom σ χ ρ DX ρN D) :
    IsAcyclicFrom σ χ ρ ρN DX D :=
  ⟨fun g hg => h.1 χ⁻¹ g ((character_mul_inv χ).symm ▸ hg.1) hg.2,
    fun g hg hc => h.2 (χ⁻¹ * χ⁻¹) g ((character_mul_inv_mul_inv χ).symm ▸ hg)
      ((neg_neg (1 : K)).symm ▸ hc)⟩

variable {ρM : S →* Module.End K M} {DM : Module.End K M}

omit [Module Ω M] [IsScalarTower K Ω M] [Module Ω N] [IsScalarTower K Ω N] in
/-- Components of a map into the cone. -/
theorem intertwinesUpTo_moduleCone_iff {θ : S →* Kˣ} {f : W →ₗ[K] N} {g : W →ₗ[K] M} :
    IntertwinesUpTo ρ (moduleConeAction σ χ ρN ρM) θ
        (f.prod ((toTwisted σ M).toLinearMap ∘ₗ g)) ↔
      IntertwinesUpTo ρ ρN θ f ∧ IntertwinesUpTo ρ ρM (θ * χ) g := by
  have key : ∀ s v, ρM s (g v) = ((θ * χ) s : K) • g (ρ s v) ↔
      (((χ s)⁻¹ : Kˣ) : K) • ρM s (g v) = (θ s : K) • g (ρ s v) := fun s v => by
    rw [show ((θ * χ) s : K) = (χ s : K) * (θ s : K) by simp [mul_comm], mul_smul,
      show (((χ s)⁻¹ : Kˣ) : K) = (χ s : K)⁻¹ from Units.val_inv_eq_inv_val _,
      inv_smul_eq_iff₀ (χ s).ne_zero]
  refine ⟨fun h => ⟨fun s v => ?_, fun s v => (key s v).2 ?_⟩, fun h s v => ?_⟩
  · simpa [moduleConeAction_apply] using congrArg Prod.fst (h s v)
  · have := congrArg Prod.snd (h s v)
    simp only [LinearMap.prod_apply, Function.prod, LinearMap.comp_apply, LinearEquiv.coe_coe,
      moduleConeAction_apply, LinearEquiv.symm_apply_apply, Prod.smul_mk,
      ← map_smul (toTwisted σ M)] at this
    exact (toTwisted σ M).injective this
  · simp only [LinearMap.prod_apply, Function.prod, LinearMap.comp_apply, LinearEquiv.coe_coe,
      moduleConeAction_apply, LinearEquiv.symm_apply_apply, Prod.smul_mk,
      ← map_smul (toTwisted σ M), h.1 s v, (key s v).1 (h.2 s v)]

/-- The differential of maps into the cone. -/
theorem homDifferential_moduleConeOperator {τ τ' : Ω →ₐ[K] Ω} (hτ : σ.comp τ = τ') (c : K)
    (u : M →ₗ[K] N) (f : W →ₗ[K] N) (g : W →ₗ[K] M) :
    homDifferential (moduleConeOperator σ D DM u) DX τ c
        (f.prod ((toTwisted σ M).toLinearMap ∘ₗ g)) =
      (homDifferential D DX τ c f + u ∘ₗ g).prod
        ((toTwisted σ M).toLinearMap ∘ₗ (-homDifferential DM DX τ' (-c) g)) := by
  have hext : ∀ x : Ω ⊗[K] W, extend τ (f.prod ((toTwisted σ M).toLinearMap ∘ₗ g)) x =
      (extend τ f x, toTwisted σ M (extend τ' g x)) := by
    intro x
    induction x with
    | zero => simp [Prod.mk_zero_zero]
    | tmul ω v => simp [smul_toTwisted, ← hτ]
    | add x y hx hy => simp [map_add, hx, hy]
  refine LinearMap.ext fun w => ?_
  simp only [homDifferential_apply, hext, LinearMap.prod_apply, Function.prod, LinearMap.comp_apply,
    LinearEquiv.coe_coe, moduleConeOperator_apply, LinearEquiv.symm_apply_apply, Prod.smul_mk,
    Prod.mk_add_mk, LinearMap.add_apply, LinearMap.neg_apply, neg_smul, map_add, map_smul, map_neg,
    neg_add, neg_neg]
  congr 1
  abel

omit [Module Ω M] [IsScalarTower K Ω M] [Module Ω N] [IsScalarTower K Ω N] in
/-- Every map into a cone is a pair of maps. -/
theorem exists_eq_prod (h : W →ₗ[K] N × Twisted σ M) :
    ∃ (f : W →ₗ[K] N) (g : W →ₗ[K] M), h = f.prod ((toTwisted σ M).toLinearMap ∘ₗ g) :=
  ⟨LinearMap.fst K _ _ ∘ₗ h, (toTwisted σ M).symm.toLinearMap ∘ₗ LinearMap.snd K _ _ ∘ₗ h,
    LinearMap.ext fun w => by simp⟩

omit [Module Ω M] [IsScalarTower K Ω M] [Module Ω N] [IsScalarTower K Ω N] in
/-- A pair in the cone, up to the twist. -/
theorem prod_toTwisted_inj {f f' : W →ₗ[K] N} {g g' : W →ₗ[K] M} :
    f.prod ((toTwisted σ M).toLinearMap ∘ₗ g) = f'.prod ((toTwisted σ M).toLinearMap ∘ₗ g') ↔
      f = f' ∧ g = g' := by
  refine ⟨fun h => ⟨LinearMap.ext fun w => congrArg Prod.fst (LinearMap.congr_fun h w),
    LinearMap.ext fun w => (toTwisted σ M).injective (congrArg Prod.snd (LinearMap.congr_fun h w))⟩,
    fun h => by rw [h.1, h.2]⟩

omit [Module Ω M] [IsScalarTower K Ω M] [Module Ω N] [IsScalarTower K Ω N] in
theorem prod_toTwisted_zero :
    (0 : W →ₗ[K] N).prod ((toTwisted σ M).toLinearMap ∘ₗ (0 : W →ₗ[K] M)) = 0 :=
  LinearMap.ext fun w => by simp [Prod.mk_zero_zero]

theorem IntertwinesUpTo.neg' {θ : S →* Kˣ} {g : W →ₗ[K] N}
    (h : IntertwinesUpTo ρ ρN θ g) : IntertwinesUpTo ρ ρN θ (-g) := fun s v => by
  simp [h s v]

variable {ρL : S →* Module.End K L} {DL : Module.End K L}

variable {τ τ' : Ω →ₐ[K] Ω} (hτ : σ.comp τ = τ') (hτ' : σ.comp τ' = τ) {c : K}

include hτ hτ' in
/-- The cone of a composite is exact when the cones of the factors are. -/
theorem isExactFrom_comp {f : M →ₗ[K] N} {g : L →ₗ[K] M}
    (hf : IsModuleHom (Ω := Ω) ρM ρN DM D f)
    (hCf : IsExactFrom χ ρ DX τ τ' c (moduleConeAction σ χ ρN ρM) (moduleConeOperator σ D DM f))
    (hCg : IsExactFrom χ ρ DX τ τ' c (moduleConeAction σ χ ρM ρL) (moduleConeOperator σ DM DL g))
    (hg : IsModuleHom (Ω := Ω) ρL ρM DL DM g) :
    IsExactFrom χ ρ DX τ τ' c (moduleConeAction σ χ ρN ρL)
      (moduleConeOperator σ D DL (f ∘ₗ g)) := by
  intro θ h hh hcyc
  obtain ⟨h₁, h₂, rfl⟩ := exists_eq_prod h
  obtain ⟨hh₁, hh₂⟩ := intertwinesUpTo_moduleCone_iff.1 hh
  rw [homDifferential_moduleConeOperator hτ', ← prod_toTwisted_zero (σ := σ) (M := L),
    prod_toTwisted_inj, neg_neg, neg_eq_zero] at hcyc
  obtain ⟨e₁, e₂⟩ := hcyc
  obtain ⟨k, hk, ek⟩ := hCf θ (h₁.prod ((toTwisted σ M).toLinearMap ∘ₗ (g ∘ₗ h₂)))
    (intertwinesUpTo_moduleCone_iff.2 ⟨hh₁, one_mul (χ * θ * χ) ▸ IntertwinesUpTo.comp hg.intertwines hh₂⟩) (by
      rw [homDifferential_moduleConeOperator hτ', neg_neg, homDifferential_comp hg, e₂,
        LinearMap.comp_zero, neg_zero, ← LinearMap.comp_assoc, e₁]
      exact prod_toTwisted_zero)
  obtain ⟨k₁, k₂, rfl⟩ := exists_eq_prod k
  obtain ⟨hk₁, hk₂⟩ := intertwinesUpTo_moduleCone_iff.1 hk
  rw [homDifferential_moduleConeOperator hτ, prod_toTwisted_inj] at ek
  obtain ⟨ek₁, ek₂⟩ := ek
  obtain ⟨l, hl, el⟩ := hCg θ (k₂.prod ((toTwisted σ L).toLinearMap ∘ₗ h₂))
    (intertwinesUpTo_moduleCone_iff.2 ⟨mul_comm θ χ ▸ hk₂, hh₂⟩) (by
      rw [homDifferential_moduleConeOperator hτ', neg_neg, e₂, neg_zero, ← ek₂,
        show homDifferential DM DX τ' (-c) k₂ + -homDifferential DM DX τ' (-c) k₂ = 0 from
          add_neg_cancel _]
      exact prod_toTwisted_zero)
  obtain ⟨l₁, l₂, rfl⟩ := exists_eq_prod l
  obtain ⟨hl₁, hl₂⟩ := intertwinesUpTo_moduleCone_iff.1 hl
  rw [homDifferential_moduleConeOperator hτ, prod_toTwisted_inj] at el
  obtain ⟨el₁, el₂⟩ := el
  refine ⟨(k₁ + f ∘ₗ l₁).prod ((toTwisted σ L).toLinearMap ∘ₗ l₂),
    intertwinesUpTo_moduleCone_iff.2 ⟨?_, hl₂⟩, ?_⟩
  · intro s v
    have h3 := IntertwinesUpTo.comp hf.intertwines hl₁ s v
    simp only [MonoidHom.mul_apply, MonoidHom.one_apply, one_mul, LinearMap.comp_apply] at h3
    simp [hk₁ s v, h3, smul_add]
  · rw [homDifferential_moduleConeOperator hτ, el₂, map_add, homDifferential_comp hf, ← ek₁, ← el₁,
      LinearMap.comp_add, LinearMap.comp_assoc]
    congr 1
    abel

include hτ hτ' in
/-- A map homotopic to one with exact cone has exact cone. -/
theorem isExactFrom_of_homotopic {f f' : M →ₗ[K] N} {k : M →ₗ[K] N}
    (hk : IntertwinesUpTo ρM ρN χ⁻¹ k) (hkσ : ∀ (ω : Ω) x, k (ω • x) = σ ω • k x)
    (hff' : ∀ x, f' x = f x + (D (k x) + k (DM x)))
    (hC : IsExactFrom χ ρ DX τ τ' c (moduleConeAction σ χ ρN ρM) (moduleConeOperator σ D DM f)) :
    IsExactFrom χ ρ DX τ τ' c (moduleConeAction σ χ ρN ρM)
      (moduleConeOperator σ D DM f') := by
  have hext : ∀ (τ₀ τ₁ : Ω →ₐ[K] Ω), σ.comp τ₁ = τ₀ → ∀ g : W →ₗ[K] M,
      extend τ₀ (k ∘ₗ g) = k ∘ₗ extend τ₁ g := fun τ₀ τ₁ h g =>
    TensorProduct.ext' fun ω w => by simp [hkσ, ← h]
  intro θ h hh hcyc
  obtain ⟨h₁, h₂, rfl⟩ := exists_eq_prod h
  obtain ⟨hh₁, hh₂⟩ := intertwinesUpTo_moduleCone_iff.1 hh
  rw [homDifferential_moduleConeOperator hτ', ← prod_toTwisted_zero (σ := σ) (M := M),
    prod_toTwisted_inj, neg_neg, neg_eq_zero] at hcyc
  obtain ⟨e₁, e₂⟩ := hcyc
  obtain ⟨l, hl, el⟩ := hC θ ((h₁ + k ∘ₗ h₂).prod ((toTwisted σ M).toLinearMap ∘ₗ h₂))
    (intertwinesUpTo_moduleCone_iff.2 ⟨fun s v => by
      have h3 := IntertwinesUpTo.comp hk hh₂ s v
      simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, LinearMap.comp_apply] at h3
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, hh₁ s v, h3, smul_add]
      congr 1
      simp [mul_comm], hh₂⟩) (by
      rw [homDifferential_moduleConeOperator hτ', neg_neg, e₂, neg_zero,
        ← prod_toTwisted_zero (σ := σ) (M := M)]
      refine congrArg (LinearMap.prod · _) (LinearMap.ext fun w => ?_)
      have h5 := LinearMap.congr_fun e₁ w
      have h6 := congrArg k (LinearMap.congr_fun e₂ w)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, homDifferential_apply,
        LinearMap.zero_apply, map_zero, map_add, map_smul, hff', neg_smul] at h5 h6 ⊢
      rw [hext τ' τ hτ, LinearMap.comp_apply]
      linear_combination (norm := module) h5 - h6)
  obtain ⟨l₁, l₂, rfl⟩ := exists_eq_prod l
  obtain ⟨hl₁, hl₂⟩ := intertwinesUpTo_moduleCone_iff.1 hl
  rw [homDifferential_moduleConeOperator hτ, prod_toTwisted_inj] at el
  obtain ⟨el₁, el₂⟩ := el
  refine ⟨(l₁ - k ∘ₗ l₂).prod ((toTwisted σ M).toLinearMap ∘ₗ l₂),
    intertwinesUpTo_moduleCone_iff.2 ⟨fun s v => ?_, hl₂⟩, ?_⟩
  · have h3 := IntertwinesUpTo.comp hk hl₂ s v
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, LinearMap.comp_apply] at h3
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hl₁ s v, h3, smul_sub]
    congr 1
    simp [mul_comm]
  · rw [homDifferential_moduleConeOperator hτ, el₂]
    refine congrArg (LinearMap.prod · _) (LinearMap.ext fun w => ?_)
    have h5 := LinearMap.congr_fun el₁ w
    have h6 := congrArg k (LinearMap.congr_fun el₂ w)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      homDifferential_apply, map_add, map_smul, map_sub, map_neg, hff', neg_smul]
      at h5 h6 ⊢
    rw [hext τ τ' hτ', LinearMap.comp_apply]
    linear_combination (norm := module) h5 - h6

include hτ hτ' in
/-- A map is exact when its composite with a map with acyclic cone is. -/
theorem isExactFrom_of_comp {f : M →ₗ[K] N} {g : L →ₗ[K] M}
    (hf : IsModuleHom (Ω := Ω) ρM ρN DM D f) (hg : IsModuleHom (Ω := Ω) ρL ρM DL DM g)
    (hCf : IsExactFrom χ ρ DX τ' τ (-c) (moduleConeAction σ χ ρN ρM) (moduleConeOperator σ D DM f))
    (hCfg : IsExactFrom χ ρ DX τ τ' c (moduleConeAction σ χ ρN ρL)
      (moduleConeOperator σ D DL (f ∘ₗ g))) :
    IsExactFrom χ ρ DX τ τ' c (moduleConeAction σ χ ρM ρL)
      (moduleConeOperator σ DM DL g) := by
  intro θ h hh hcyc
  obtain ⟨h₁, h₂, rfl⟩ := exists_eq_prod h
  obtain ⟨hh₁, hh₂⟩ := intertwinesUpTo_moduleCone_iff.1 hh
  rw [homDifferential_moduleConeOperator hτ', ← prod_toTwisted_zero (σ := σ) (M := L),
    prod_toTwisted_inj, neg_neg, neg_eq_zero] at hcyc
  obtain ⟨e₁, e₂⟩ := hcyc
  obtain ⟨k, hk, ek⟩ := hCfg θ ((f ∘ₗ h₁).prod ((toTwisted σ L).toLinearMap ∘ₗ h₂))
    (intertwinesUpTo_moduleCone_iff.2 ⟨one_mul (χ * θ) ▸ IntertwinesUpTo.comp hf.intertwines hh₁, hh₂⟩) (by
      rw [homDifferential_moduleConeOperator hτ', neg_neg, e₂, neg_zero, homDifferential_comp hf,
        LinearMap.comp_assoc, ← LinearMap.comp_add, e₁, LinearMap.comp_zero]
      exact prod_toTwisted_zero)
  obtain ⟨k₁, k₂, rfl⟩ := exists_eq_prod k
  obtain ⟨hk₁, hk₂⟩ := intertwinesUpTo_moduleCone_iff.1 hk
  rw [homDifferential_moduleConeOperator hτ, prod_toTwisted_inj] at ek
  obtain ⟨ek₁, ek₂⟩ := ek
  have hχθ : χ * (χ⁻¹ * θ) = θ := MonoidHom.ext fun s => mul_inv_cancel_left (χ s) (θ s)
  have hgk : IntertwinesUpTo ρ ρM (χ * θ) (g ∘ₗ k₂) := by
    intro s v
    have h3 := IntertwinesUpTo.comp hg.intertwines hk₂ s v
    simpa [mul_comm] using h3
  obtain ⟨l, hl, el⟩ := hCf (χ⁻¹ * θ) ((-k₁).prod ((toTwisted σ M).toLinearMap ∘ₗ (h₁ - g ∘ₗ k₂)))
    (intertwinesUpTo_moduleCone_iff.2 ⟨hχθ.symm ▸ IntertwinesUpTo.neg' hk₁,
      hχθ.symm ▸ mul_comm χ θ ▸ intertwinesUpTo_sub hh₁ hgk⟩) (by
      rw [neg_neg, homDifferential_moduleConeOperator hτ, ← prod_toTwisted_zero (σ := σ) (M := M),
        prod_toTwisted_inj]
      refine ⟨?_, ?_⟩
      · rw [map_neg, LinearMap.comp_sub, ← ek₁, ← LinearMap.comp_assoc]
        abel
      · rw [map_sub, homDifferential_comp hg, show homDifferential DL DX τ' (-c) k₂ = -h₂ by
          rw [← ek₂, neg_neg], LinearMap.comp_neg, sub_neg_eq_add, e₁, neg_zero])
  obtain ⟨l₁, l₂, rfl⟩ := exists_eq_prod l
  obtain ⟨hl₁, hl₂⟩ := intertwinesUpTo_moduleCone_iff.1 hl
  rw [homDifferential_moduleConeOperator hτ', prod_toTwisted_inj, neg_neg] at el
  obtain ⟨-, el₂⟩ := el
  refine ⟨(-l₂).prod ((toTwisted σ L).toLinearMap ∘ₗ k₂),
    intertwinesUpTo_moduleCone_iff.2 ⟨?_, hk₂⟩, ?_⟩
  · rw [show χ⁻¹ * θ * χ = θ from MonoidHom.ext fun s => by simp] at hl₂
    exact IntertwinesUpTo.neg' hl₂
  · rw [homDifferential_moduleConeOperator hτ, ek₂, map_neg, el₂, sub_add_cancel]

end Exact

section Total

variable [Monoid S] {σ : Ω →ₐ[K] Ω} {d : Ω →ₗ[K] Ω} {F : Ω} {χ : S →* Kˣ}
  {ρ : S →* Module.End K W} {DX : Module.End K (Ω ⊗[K] W)}
  {ρL : S →* Module.End K L} {ρM : S →* Module.End K M} {ρN : S →* Module.End K N}
  {DL : Module.End K L} {DM : Module.End K M} {D : Module.End K N}
  (hσσ : ∀ ω, σ (σ ω) = ω)

include hσσ

/-- Maps with acyclic cone compose. -/
theorem isTotallyAcyclicFrom_comp {f : M →ₗ[K] N} {g : L →ₗ[K] M}
    (hf : IsModuleHom (Ω := Ω) ρM ρN DM D f) (hg : IsModuleHom (Ω := Ω) ρL ρM DL DM g)
    (hCf : IsTotallyAcyclicFrom σ χ ρ DX (moduleConeAction σ χ ρN ρM)
      (moduleConeOperator σ D DM f))
    (hCg : IsTotallyAcyclicFrom σ χ ρ DX (moduleConeAction σ χ ρM ρL)
      (moduleConeOperator σ DM DL g)) :
    IsTotallyAcyclicFrom σ χ ρ DX (moduleConeAction σ χ ρN ρL)
      (moduleConeOperator σ D DL (f ∘ₗ g)) :=
  ⟨isExactFrom_comp (AlgHom.ext hσσ : σ.comp σ = AlgHom.id K Ω) (AlgHom.comp_id σ) hf hCf.1 hCg.1 hg,
    isExactFrom_comp (AlgHom.comp_id σ) (AlgHom.ext hσσ : σ.comp σ = AlgHom.id K Ω) hf hCf.2 hCg.2 hg⟩

/-- A map with acyclic cone can be cancelled on the left. -/
theorem isTotallyAcyclicFrom_of_comp {f : M →ₗ[K] N} {g : L →ₗ[K] M}
    (hf : IsModuleHom (Ω := Ω) ρM ρN DM D f) (hg : IsModuleHom (Ω := Ω) ρL ρM DL DM g)
    (hCf : IsTotallyAcyclicFrom σ χ ρ DX (moduleConeAction σ χ ρN ρM)
      (moduleConeOperator σ D DM f))
    (hCfg : IsTotallyAcyclicFrom σ χ ρ DX (moduleConeAction σ χ ρN ρL)
      (moduleConeOperator σ D DL (f ∘ₗ g))) :
    IsTotallyAcyclicFrom σ χ ρ DX (moduleConeAction σ χ ρM ρL) (moduleConeOperator σ DM DL g) :=
  ⟨isExactFrom_of_comp (AlgHom.ext hσσ : σ.comp σ = AlgHom.id K Ω) (AlgHom.comp_id σ) hf hg hCf.2 hCfg.1,
    isExactFrom_of_comp (AlgHom.comp_id σ) (AlgHom.ext hσσ : σ.comp σ = AlgHom.id K Ω) hf hg
      ((neg_neg (1 : K)).symm ▸ hCf.1) hCfg.2⟩

/-- Homotopic maps have acyclic cones together. -/
theorem isTotallyAcyclicFrom_of_homotopic {f f' : M →ₗ[K] N} {k : M →ₗ[K] N}
    (hk : IntertwinesUpTo ρM ρN χ⁻¹ k) (hkσ : ∀ (ω : Ω) x, k (ω • x) = σ ω • k x)
    (hff' : ∀ x, f' x = f x + (D (k x) + k (DM x)))
    (hC : IsTotallyAcyclicFrom σ χ ρ DX (moduleConeAction σ χ ρN ρM)
      (moduleConeOperator σ D DM f)) :
    IsTotallyAcyclicFrom σ χ ρ DX (moduleConeAction σ χ ρN ρM) (moduleConeOperator σ D DM f') :=
  ⟨isExactFrom_of_homotopic (AlgHom.ext hσσ : σ.comp σ = AlgHom.id K Ω) (AlgHom.comp_id σ) hk hkσ hff' hC.1,
    isExactFrom_of_homotopic (AlgHom.comp_id σ) (AlgHom.ext hσσ : σ.comp σ = AlgHom.id K Ω) hk hkσ hff' hC.2⟩

/-- An equivariant chain map lifts, up to homotopy, through a map with acyclic cone. -/
theorem exists_lift {f : M →ₗ[K] N}
    (hCf : IsTotallyAcyclicFrom σ χ ρ DX (moduleConeAction σ χ ρN ρM)
      (moduleConeOperator σ D DM f))
    {u : W →ₗ[K] N} (hu : IsEquivariantChainMap ρ ρN DX D u) :
    ∃ v, IsEquivariantChainMap ρ ρM DX DM v ∧
      IsEquivariantlyHomotopic σ χ ρ ρN DX D u (f ∘ₗ v) := by
  obtain ⟨k, hk, e⟩ := hCf.1 χ⁻¹ (u.prod ((toTwisted σ M).toLinearMap ∘ₗ 0))
    (intertwinesUpTo_moduleCone_iff.2 ⟨(character_mul_inv χ).symm ▸ hu.1, fun s v => by simp⟩) (by
      rw [homDifferential_moduleConeOperator (AlgHom.comp_id σ), hu.2, LinearMap.comp_zero,
        add_zero, map_zero, neg_zero]
      exact prod_toTwisted_zero)
  obtain ⟨k₁, k₂, rfl⟩ := exists_eq_prod k
  obtain ⟨hk₁, hk₂⟩ := intertwinesUpTo_moduleCone_iff.1 hk
  rw [character_inv_mul] at hk₂
  rw [homDifferential_moduleConeOperator (AlgHom.ext hσσ : σ.comp σ = AlgHom.id K Ω), prod_toTwisted_inj, neg_eq_zero] at e
  exact ⟨k₂, ⟨hk₂, e.2⟩, k₁, hk₁, eq_sub_of_add_eq e.1⟩

end Total

section Leading

variable [Group S] {a : S →* Module.End K Ω} {χ : S →* Kˣ} {σ : Ω →ₐ[K] Ω} {d : Ω →ₗ[K] Ω} {F : Ω}
  {ρ : S →* Module.End K W} {ρN : S →* Module.End K N} {DX : Module.End K (Ω ⊗[K] W)}
  {D : Module.End K N}

/-- An exact lowest component makes every degree acyclic from every free factorisation. -/
theorem isTotallyAcyclicFrom_of_leading (hsmul : ∀ s ω x, ρN s (ω • x) = a s ω • ρN s x)
    (ha : ⨆ ψ, weightVectors a ψ = ⊤) (ha1 : ∀ s, a s 1 = 1)
    (hρ : ⨆ ψ, weightVectors ρ ψ = ⊤) (hρN : ⨆ ψ, weightVectors ρN ψ = ⊤)
    (hD : IntertwinesUpTo ρN ρN χ D)
    (hDX : IntertwinesUpTo (tensorAction a ρ) (tensorAction a ρ) χ DX)
    (hσσ : ∀ ω, σ (σ ω) = ω) (hσd : ∀ ω, σ (d ω) = -d (σ ω)) (hσF : σ F = F)
    (hσa : ∀ s ω, σ (a s ω) = a s (σ ω)) (hN : IsSemilinearFactor σ d F D)
    (hX : IsSemilinearFactor σ d F DX) (G : FiniteGrading N)
    (hlin : ∀ i (r : K) x, G.π i (r • x) = r • G.π i x)
    (hπ : ∀ i s x, ρN s (G.π i x) = G.π i (ρN s x))
    (hΩ : ∀ (ω : Ω) i j, j < i → ∀ x, G.π j (ω • G.π i x) = 0) {t : ℤ} (ht : t < 0)
    (hlow : ∀ i j, j < i + t → ∀ x, G.π j (D (G.π i x)) = 0)
    (hex : ∀ i x, G.π i x = x → G.π (i + t) (D x) = 0 → ∃ y, G.π i (D (G.π (i - t) y)) = x) :
    IsTotallyAcyclicFrom σ χ ρ DX ρN D :=
  ⟨fun _ _ hh hc => exists_intertwining_homotopy_even hsmul ha ha1 hρ hρN hD hDX hσσ hσd hσF hσa
    hN hX G hlin hπ hΩ ht hlow hex hh hc,
    fun _ _ hh hc => exists_intertwining_homotopy_odd hsmul ha ha1 hρ hρN hD hDX hN hX G hlin hπ hΩ
      ht hlow hex hh ((neg_neg (1 : K)) ▸ hc)⟩

end Leading

end OblomkovRozansky
