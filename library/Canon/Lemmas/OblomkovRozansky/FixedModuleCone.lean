/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FixedPart
import Canon.Lemmas.OblomkovRozansky.ModuleCone

/-!
# Maps of modules on invariant parts

An equivariant map of semilinear modules restricts to the invariant parts of the two modules, and
the cone of the restriction is the invariant part of the cone. So when the cone upstairs has a
grading stable under the action with exact lowest component, the cone of the restriction is
acyclic from every free factorisation over the invariant scalars.

## Main definitions

* `OblomkovRozansky.IsFixedPart.restrictModuleHom`: the restriction of a map of modules.

## Main results

* `OblomkovRozansky.IsFixedPart.moduleCone`, `OblomkovRozansky.map_moduleConeOperator`: the cone
  of a restriction is the invariant part of the cone.
* `OblomkovRozansky.IsFixedPart.isTotallyAcyclicFrom_of_leading`.
* `OblomkovRozansky.IsFixedPart.isTotallyAcyclicFrom_restrictModuleHom`.
-/

noncomputable section

namespace OblomkovRozansky

open MatrixFactorization MatrixFactorization.Perturbation TensorProduct

variable {K : Type*} [Field K] {S S' T : Type*} [Monoid S] [Monoid S'] [Monoid T]
  {Ω Ω' : Type*} [Ring Ω] [Algebra K Ω] [Ring Ω'] [Algebra K Ω']
  {M₀ M N₀ N : Type*} [AddCommGroup M₀] [Module K M₀] [Module Ω M₀] [AddCommGroup M] [Module K M]
  [Module Ω' M] [AddCommGroup N₀] [Module K N₀] [Module Ω N₀] [AddCommGroup N] [Module K N]
  [Module Ω' N] {φ : Ω →ₐ[K] Ω'} {ι : S →* S'} {κ : T →* S'}

namespace IsFixedPart

variable {ρM₀ : S →* Module.End K M₀} {ρM : S' →* Module.End K M} {ΨM : M₀ →ₗ[K] M}
  {ρN₀ : S →* Module.End K N₀} {ρN : S' →* Module.End K N} {ΨN : N₀ →ₗ[K] N}
  (h : IsFixedPart φ ι κ ρN₀ ρN ΨN) (hM : IsFixedPart φ ι κ ρM₀ ρM ΨM) {f : M →ₗ[K] N}
  (hf : IntertwinesUpTo ρM ρN 1 f)

include h hM in
/-- The restriction of an equivariant map to the invariant parts. -/
def restrictModuleHom : M₀ →ₗ[K] N₀ :=
  (LinearEquiv.ofInjective ΨN h.injective).symm.toLinearMap ∘ₗ
    (f ∘ₗ ΨM).codRestrict (LinearMap.range ΨN) fun x => h.mem_range_of_fixed fun t => by
      show ρN (κ t) (f (ΨM x)) = f (ΨM x)
      rw [hf, hM.fixed, MonoidHom.one_apply, Units.val_one, one_smul]

include h hM in
/-- The restricted map commutes with the inclusions. -/
theorem map_restrictModuleHom (x : M₀) : ΨN (h.restrictModuleHom hM hf x) = f (ΨM x) := by
  have := congrArg Subtype.val ((LinearEquiv.ofInjective ΨN h.injective).apply_symm_apply
    ((f ∘ₗ ΨM).codRestrict (LinearMap.range ΨN) (fun x => h.mem_range_of_fixed fun t => by
      show ρN (κ t) (f (ΨM x)) = f (ΨM x)
      rw [hf, hM.fixed, MonoidHom.one_apply, Units.val_one, one_smul]) x))
  rwa [LinearEquiv.ofInjective_apply] at this

include h hM in
/-- The restriction of a map of modules is a map of modules. -/
theorem isModuleHom_restrictModuleHom {DM : Module.End K M} {D : Module.End K N}
    {DM₀ : Module.End K M₀} {D₀ : Module.End K N₀} (hDM : ∀ x, ΨM (DM₀ x) = DM (ΨM x))
    (hD : ∀ x, ΨN (D₀ x) = D (ΨN x)) (hfM : IsModuleHom (Ω := Ω') ρM ρN DM D f) :
    IsModuleHom (Ω := Ω) ρM₀ ρN₀ DM₀ D₀ (h.restrictModuleHom hM hfM.intertwines) where
  map_smul' ω x := h.injective <| by
    rw [map_restrictModuleHom, hM.map_scalar, hfM.map_smul', h.map_scalar, map_restrictModuleHom]
  comm x := h.injective <| by
    rw [hD, map_restrictModuleHom, map_restrictModuleHom, hDM, hfM.comm]
  intertwines s x := h.injective <| by
    simp only [MonoidHom.one_apply, Units.val_one, one_smul]
    rw [h.map_action, map_restrictModuleHom, map_restrictModuleHom, hfM.intertwines,
      hM.map_action, MonoidHom.one_apply, Units.val_one, one_smul]

include h hM in
/-- The cone over invariant parts is the invariant part of the cone. -/
theorem moduleCone {σ : Ω →ₐ[K] Ω} {σ' : Ω' →ₐ[K] Ω'} (hφσ : ∀ ω, φ (σ ω) = σ' (φ ω))
    {χ : S →* Kˣ} {χ' : S' →* Kˣ} (hχι : ∀ s, χ' (ι s) = χ s) (hχκ : ∀ t, χ' (κ t) = 1) :
    IsFixedPart φ ι κ (moduleConeAction σ χ ρN₀ ρM₀) (moduleConeAction σ' χ' ρN ρM)
      (ΨN.prodMap ((toTwisted σ' _).toLinearMap ∘ₗ ΨM ∘ₗ (toTwisted σ _).symm.toLinearMap)) where
  injective x y e := Prod.ext (h.injective (congrArg Prod.fst e))
    ((toTwisted σ _).symm.injective
      (hM.injective ((toTwisted σ' _).injective (congrArg Prod.snd e))))
  range_eq := by
    ext ⟨n, y⟩
    obtain ⟨y, rfl⟩ := (toTwisted σ' _).surjective y
    have key : ((n, toTwisted σ' _ y) : N × Twisted σ' M) ∈
        weightVectors ((moduleConeAction σ' χ' ρN ρM).comp κ) 1 ↔
        (∀ t, ρN (κ t) n = n) ∧ ∀ t, ρM (κ t) y = y := by
      refine ⟨fun e => ⟨fun t => ?_, fun t => ?_⟩, fun e t => ?_⟩
      · simpa [moduleConeAction_apply] using congrArg Prod.fst (e t)
      · have := congrArg (fun z => (toTwisted σ' _).symm z.2) (e t)
        simpa [moduleConeAction_apply, hχκ] using this
      · simp [moduleConeAction_apply, hχκ, e.1 t, e.2 t]
    rw [key]
    constructor
    · rintro ⟨⟨m, x⟩, e⟩
      have e₁ := congrArg Prod.fst e
      have e₂ := congrArg (fun z => (toTwisted σ' _).symm z.2) e
      simp at e₁ e₂
      subst e₁ e₂
      exact ⟨h.fixed m, hM.fixed _⟩
    · rintro ⟨hn, hy⟩
      obtain ⟨m, rfl⟩ := h.mem_range_of_fixed hn
      obtain ⟨x, rfl⟩ := hM.mem_range_of_fixed hy
      exact ⟨(m, toTwisted σ _ x), by simp⟩
  map_scalar ω x := by
    obtain ⟨m, x⟩ := x
    obtain ⟨x, rfl⟩ := (toTwisted σ _).surjective x
    simp [smul_toTwisted, h.map_scalar, hM.map_scalar, hφσ]
  map_action s x := by
    obtain ⟨m, x⟩ := x
    obtain ⟨x, rfl⟩ := (toTwisted σ _).surjective x
    simp [moduleConeAction_apply, h.map_action, hM.map_action, hχι]

end IsFixedPart

omit [Module Ω N₀] [Module Ω' N] in
/-- The operators of two cones agree along inclusions compatible with the maps. -/
theorem map_moduleConeOperator [IsScalarTower K Ω M₀] [IsScalarTower K Ω' M] {σ : Ω →ₐ[K] Ω}
    {σ' : Ω' →ₐ[K] Ω'} {ΨM : M₀ →ₗ[K] M} {ΨN : N₀ →ₗ[K] N} {DM : Module.End K M}
    {D : Module.End K N} {DM₀ : Module.End K M₀} {D₀ : Module.End K N₀}
    (hDM : ∀ x, ΨM (DM₀ x) = DM (ΨM x)) (hD : ∀ x, ΨN (D₀ x) = D (ΨN x)) {f₀ : M₀ →ₗ[K] N₀}
    {f : M →ₗ[K] N} (hf : ∀ x, ΨN (f₀ x) = f (ΨM x)) (x : N₀ × Twisted σ M₀) :
    ΨN.prodMap ((toTwisted σ' _).toLinearMap ∘ₗ ΨM ∘ₗ (toTwisted σ _).symm.toLinearMap)
        (moduleConeOperator σ D₀ DM₀ f₀ x) =
      moduleConeOperator σ' D DM f
        (ΨN.prodMap ((toTwisted σ' _).toLinearMap ∘ₗ ΨM ∘ₗ (toTwisted σ _).symm.toLinearMap)
          x) := by
  obtain ⟨n, x⟩ := x
  obtain ⟨x, rfl⟩ := (toTwisted σ _).surjective x
  simp [moduleConeOperator_apply, hDM, hD, hf]

section Free

variable {P Q : Type*} [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
  [IsScalarTower K Ω N₀] [IsScalarTower K Ω' N] {ρN₀ : S →* Module.End K N₀}
  {ρN : S' →* Module.End K N} {ΨN : N₀ →ₗ[K] N} (h : IsFixedPart φ ι κ ρN₀ ρN ΨN)
  {ρP : S' →* Module.End K (Ω' ⊗[K] P)} {ρQ : S →* Module.End K (Ω ⊗[K] Q)}
  {Φ : Ω ⊗[K] Q →ₗ[K] Ω' ⊗[K] P} (hΦ : IsFixedPart φ ι κ ρQ ρP Φ)

omit [IsScalarTower K Ω N₀] [IsScalarTower K Ω' N] in
include h hΦ in
/-- **The cone.** The cone of a map given on generators of the invariant part of a free module is
the invariant part of the cone. -/
theorem IsFixedPart.cone {σ : Ω →ₐ[K] Ω} {σ' : Ω' →ₐ[K] Ω'} (hφσ : ∀ ω, φ (σ ω) = σ' (φ ω))
    {χ : S →* Kˣ} {χ' : S' →* Kˣ} (hχι : ∀ s, χ' (ι s) = χ s) (hχκ : ∀ t, χ' (κ t) = 1) :
    IsFixedPart φ ι κ (coneAction σ χ ρN₀ ρQ) (coneAction σ' χ' ρN ρP)
      (ΨN.prodMap ((toTwisted σ' _).toLinearMap ∘ₗ Φ ∘ₗ (toTwisted σ _).symm.toLinearMap)) :=
  h.moduleCone hΦ hφσ hχι hχκ

end Free

section Leading

variable {S : Type*} [Group S] [IsScalarTower K Ω N₀] {ι : S →* S'}
  {ρN₀ : S →* Module.End K N₀} {ρN : S' →* Module.End K N}
  {ΨN : N₀ →ₗ[K] N} {a : S →* Module.End K Ω} {a' : S' →* Module.End K Ω'} {χ : S →* Kˣ}
  {χ' : S' →* Kˣ} {σ : Ω →ₐ[K] Ω} {σ' : Ω' →ₐ[K] Ω'} {d : Ω →ₗ[K] Ω} {d' : Ω' →ₗ[K] Ω'}
  {F : Ω} {F' : Ω'} {W : Type*} [AddCommGroup W] [Module K W] {ρ : S →* Module.End K W}
  {DX : Module.End K (Ω ⊗[K] W)} {D : Module.End K N} {D₀ : Module.End K N₀}

/-- **Acyclicity on invariants.** If the module upstairs has a grading stable under the action
with exact lowest component, the invariant part is acyclic from every free factorisation over the
invariant scalars. -/
theorem IsFixedPart.isTotallyAcyclicFrom_of_leading (h : IsFixedPart φ ι κ ρN₀ ρN ΨN)
    (hφσ : ∀ ω, φ (σ ω) = σ' (φ ω)) (hφd : ∀ ω, φ (d ω) = d' (φ ω)) (hφF : φ F = F')
    (hφa : ∀ s ω, φ (a s ω) = a' (ι s) (φ ω)) (hχι : ∀ s, χ' (ι s) = χ s)
    (hχκ : ∀ t, χ' (κ t) = 1) (hsmul : ∀ s ω x, ρN s (ω • x) = a' s ω • ρN s x)
    (hρN : ⨆ ψ, weightVectors ρN ψ = ⊤) (hD : IntertwinesUpTo ρN ρN χ' D)
    (hN : IsSemilinearFactor σ' d' F' D) (hD₀ : ∀ x, ΨN (D₀ x) = D (ΨN x))
    (ha : ⨆ ψ, weightVectors a ψ = ⊤) (ha1 : ∀ s, a s 1 = 1)
    (hρ : ⨆ ψ, weightVectors ρ ψ = ⊤)
    (hDX : IntertwinesUpTo (tensorAction a ρ) (tensorAction a ρ) χ DX)
    (hσσ : ∀ ω, σ (σ ω) = ω) (hσd : ∀ ω, σ (d ω) = -d (σ ω)) (hσF : σ F = F)
    (hσa : ∀ s ω, σ (a s ω) = a s (σ ω)) (hX : IsSemilinearFactor σ d F DX)
    (G : FiniteGrading N) (hlin : ∀ i (r : K) x, G.π i (r • x) = r • G.π i x)
    (hπ : ∀ i s x, ρN s (G.π i x) = G.π i (ρN s x))
    (hΩ : ∀ (ω : Ω') i j, j < i → ∀ x, G.π j (ω • G.π i x) = 0) {t : ℤ} (ht : t < 0)
    (hlow : ∀ i j, j < i + t → ∀ x, G.π j (D (G.π i x)) = 0)
    (hex : ∀ i x, G.π i x = x → G.π (i + t) (D x) = 0 → ∃ y, G.π i (D (G.π (i - t) y)) = x) :
    IsTotallyAcyclicFrom σ χ ρ DX ρN₀ D₀ :=
  OblomkovRozansky.isTotallyAcyclicFrom_of_leading (h.map_action_smul hφa hsmul) ha ha1 hρ
    (h.iSup_weightVectors hρN) (h.intertwinesUpTo hχι hD hD₀) hDX hσσ hσd hσF hσa
    (h.isSemilinearFactor hφσ hφd hφF hN hD₀) hX (h.grading G hlin hπ)
    (fun i r x => h.injective <| by simp [IsFixedPart.map_grading, hlin])
    (fun i s x => h.injective <| by simp [IsFixedPart.map_grading, h.map_action, hπ])
    (fun ω i j hij x => h.injective <| by
      simp [IsFixedPart.map_grading, h.map_scalar, hΩ _ i j hij])
    ht (fun i j hij x => h.injective <| by simp [IsFixedPart.map_grading, hD₀, hlow i j hij])
    (h.exact_grading hρN hχκ hD hD₀ G hlin hπ hex)

variable [IsScalarTower K Ω M₀] [IsScalarTower K Ω' M]
  {ρM₀ : S →* Module.End K M₀} {ρM : S' →* Module.End K M} {ΨM : M₀ →ₗ[K] M}
  {DM : Module.End K M} {DM₀ : Module.End K M₀} {f : M →ₗ[K] N}

/-- If the cone of a map of modules has a stable grading that its operator lowers by at most one,
with exact lowest component, then the cone of the restriction to invariant parts is acyclic from
every free factorisation over the invariant scalars. -/
theorem IsFixedPart.isTotallyAcyclicFrom_restrictModuleHom (h : IsFixedPart φ ι κ ρN₀ ρN ΨN)
    (hM : IsFixedPart φ ι κ ρM₀ ρM ΨM)
    (hφσ : ∀ ω, φ (σ ω) = σ' (φ ω)) (hφd : ∀ ω, φ (d ω) = d' (φ ω)) (hφF : φ F = F')
    (hφa : ∀ s ω, φ (a s ω) = a' (ι s) (φ ω)) (hχι : ∀ s, χ' (ι s) = χ s)
    (hχκ : ∀ t, χ' (κ t) = 1) (hσσ' : ∀ ω, σ' (σ' ω) = ω)
    (hσd' : ∀ ω, σ' (d' ω) = -d' (σ' ω)) (hσF' : σ' F' = F')
    (hσa' : ∀ s ω, σ' (a' s ω) = a' s (σ' ω))
    (hsmulN : ∀ s ω x, ρN s (ω • x) = a' s ω • ρN s x)
    (hsmulM : ∀ s ω x, ρM s (ω • x) = a' s ω • ρM s x)
    (hρN : ⨆ ψ, weightVectors ρN ψ = ⊤) (hρM : ⨆ ψ, weightVectors ρM ψ = ⊤)
    (hD : IntertwinesUpTo ρN ρN χ' D) (hDM : IntertwinesUpTo ρM ρM χ' DM)
    (hN : IsSemilinearFactor σ' d' F' D) (hM' : IsSemilinearFactor σ' d' F' DM)
    (hf : IsModuleHom (Ω := Ω') ρM ρN DM D f) (hD₀ : ∀ x, ΨN (D₀ x) = D (ΨN x))
    (hDM₀ : ∀ x, ΨM (DM₀ x) = DM (ΨM x))
    (ha : ⨆ ψ, weightVectors a ψ = ⊤) (ha1 : ∀ s, a s 1 = 1)
    (hρ : ⨆ ψ, weightVectors ρ ψ = ⊤)
    (hDX : IntertwinesUpTo (tensorAction a ρ) (tensorAction a ρ) χ DX)
    (hσσ : ∀ ω, σ (σ ω) = ω) (hσd : ∀ ω, σ (d ω) = -d (σ ω)) (hσF : σ F = F)
    (hσa : ∀ s ω, σ (a s ω) = a s (σ ω)) (hX : IsSemilinearFactor σ d F DX)
    (G : FiniteGrading (N × Twisted σ' M))
    (hlin : ∀ i (r : K) x, G.π i (r • x) = r • G.π i x)
    (hπ : ∀ i s x, moduleConeAction σ' χ' ρN ρM s (G.π i x) =
      G.π i (moduleConeAction σ' χ' ρN ρM s x))
    (hΩ : ∀ (ω : Ω') i j, j < i → ∀ x, G.π j (ω • G.π i x) = 0)
    (hlow : ∀ i j, j < i - 1 → ∀ x, G.π j (moduleConeOperator σ' D DM f (G.π i x)) = 0)
    (hex : ∀ i x, G.π i x = x → G.π (i - 1) (moduleConeOperator σ' D DM f x) = 0 →
      ∃ y, G.π i (moduleConeOperator σ' D DM f (G.π (i + 1) y)) = x) :
    IsTotallyAcyclicFrom σ χ ρ DX (moduleConeAction σ χ ρN₀ ρM₀)
      (moduleConeOperator σ D₀ DM₀ (h.restrictModuleHom hM hf.intertwines)) :=
  (h.moduleCone hM hφσ hχι hχκ).isTotallyAcyclicFrom_of_leading hφσ hφd hφF hφa hχι hχκ
    (moduleConeAction_smul hsmulN hsmulM hσa')
    (iSup_weightVectors_moduleConeAction hρN hρM)
    (intertwinesUpTo_moduleConeOperator hD hDM hf.intertwines)
    (isSemilinearFactor_moduleConeOperator hN hM' hσσ' hσd' hσF' hf)
    (map_moduleConeOperator hDM₀ hD₀ (h.map_restrictModuleHom hM hf.intertwines))
    ha ha1 hρ hDX hσσ hσd hσF hσa hX G hlin hπ hΩ (t := -1) (by norm_num)
    (fun i j hij => hlow i j (by omega))
    (fun i x hx hx' => by
      simpa [sub_neg_eq_add] using hex i x hx (by simpa [← sub_eq_add_neg] using hx'))

/-- The invariant part is acyclic in the degrees of maps and homotopies. -/
theorem IsFixedPart.isAcyclicFrom_of_leading (h : IsFixedPart φ ι κ ρN₀ ρN ΨN)
    (hφσ : ∀ ω, φ (σ ω) = σ' (φ ω)) (hφd : ∀ ω, φ (d ω) = d' (φ ω)) (hφF : φ F = F')
    (hφa : ∀ s ω, φ (a s ω) = a' (ι s) (φ ω)) (hχι : ∀ s, χ' (ι s) = χ s)
    (hχκ : ∀ t, χ' (κ t) = 1) (hsmul : ∀ s ω x, ρN s (ω • x) = a' s ω • ρN s x)
    (hρN : ⨆ ψ, weightVectors ρN ψ = ⊤) (hD : IntertwinesUpTo ρN ρN χ' D)
    (hN : IsSemilinearFactor σ' d' F' D) (hD₀ : ∀ x, ΨN (D₀ x) = D (ΨN x))
    (ha : ⨆ ψ, weightVectors a ψ = ⊤) (ha1 : ∀ s, a s 1 = 1)
    (hρ : ⨆ ψ, weightVectors ρ ψ = ⊤)
    (hDX : IntertwinesUpTo (tensorAction a ρ) (tensorAction a ρ) χ DX)
    (hσσ : ∀ ω, σ (σ ω) = ω) (hσd : ∀ ω, σ (d ω) = -d (σ ω)) (hσF : σ F = F)
    (hσa : ∀ s ω, σ (a s ω) = a s (σ ω)) (hX : IsSemilinearFactor σ d F DX)
    (G : FiniteGrading N) (hlin : ∀ i (r : K) x, G.π i (r • x) = r • G.π i x)
    (hπ : ∀ i s x, ρN s (G.π i x) = G.π i (ρN s x))
    (hΩ : ∀ (ω : Ω') i j, j < i → ∀ x, G.π j (ω • G.π i x) = 0) {t : ℤ} (ht : t < 0)
    (hlow : ∀ i j, j < i + t → ∀ x, G.π j (D (G.π i x)) = 0)
    (hex : ∀ i x, G.π i x = x → G.π (i + t) (D x) = 0 → ∃ y, G.π i (D (G.π (i - t) y)) = x) :
    IsAcyclicFrom σ χ ρ ρN₀ DX D₀ :=
  (h.isTotallyAcyclicFrom_of_leading hφσ hφd hφF hφa hχι hχκ hsmul hρN hD hN hD₀ ha ha1 hρ hDX
    hσσ hσd hσF hσa hX G hlin hπ hΩ ht hlow hex).isAcyclicFrom

end Leading

end OblomkovRozansky

end
