/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.IntertwinerProjection
import Canon.Lemmas.OblomkovRozansky.FreeModuleCone

/-!
# The invariant part of a semilinear factorisation

A torus `T` acts on a module `N` over an algebra `Ω'` and commutes with a second monoid `S`. The
invariant part is a module `M` over a subalgebra `Ω` of invariant scalars, given by an inclusion
`Ψ : M → N`. A semilinear operator of weight zero for `T` restricts to `M`, an equivariant chain
map from a free factorisation to `N` restricts to one to `M` from the invariant part of its
source, and a grading stable under `T` with exact lowest component restricts to one of `M`.

## Main definitions

* `OblomkovRozansky.IsFixedPart`: the inclusion of the invariant part.
* `OblomkovRozansky.fixedAction`: the action on the invariants.
* `OblomkovRozansky.IsFixedPart.restrictEnd`, `OblomkovRozansky.IsFixedPart.grading`.
* `OblomkovRozansky.IsFixedPart.restrictMap`: the restriction of a map from generators.

## Main results

* `OblomkovRozansky.IsFixedPart.isEquivariantChainMap_restrictMap`.
* `OblomkovRozansky.IsFixedPart.exact_grading`: exactness passes to invariants.
-/

noncomputable section

namespace OblomkovRozansky

open MatrixFactorization MatrixFactorization.Perturbation TensorProduct

variable {K : Type*} [Field K] {S S' T : Type*} [Monoid S] [Monoid S'] [Monoid T]

/-- The weight spaces of an action are weight spaces along a homomorphism of monoids. -/
theorem iSup_weightVectors_comp {N : Type*} [AddCommGroup N] [Module K N]
    {ρN : S' →* Module.End K N} (hρN : ⨆ χ, weightVectors ρN χ = ⊤) (ι : S →* S') :
    ⨆ χ, weightVectors (ρN.comp ι) χ = ⊤ :=
  eq_top_iff.2 <| hρN ▸ iSup_le fun χ =>
    le_iSup_of_le (χ.comp ι) fun _ hv s => hv (ι s)

/-- The orbit map of a sum of weight vectors is a combination of characters. -/
theorem orbit_mem_span_characters {N : Type*} [AddCommGroup N] [Module K N]
    {ρN : S →* Module.End K N} (hρN : ⨆ χ, weightVectors ρN χ = ⊤) (v : N) :
    (fun s => ρN s v) ∈
      Submodule.span K {f : S → N | ∃ (χ : S →* K) (w : N), f = fun s => χ s • w} := by
  have hv : v ∈ ⨆ χ, weightVectors ρN χ := hρN ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem χ x hx => exact Submodule.subset_span ⟨χ, x, funext hx⟩
  | zero =>
    simp only [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simp only [map_add]
    exact Submodule.add_mem _ hx hy

variable {Ω Ω' : Type*} [Ring Ω] [Algebra K Ω] [Ring Ω'] [Algebra K Ω'] {M N : Type*}
  [AddCommGroup M] [Module K M] [Module Ω M] [AddCommGroup N] [Module K N] [Module Ω' N]

/-- `Ψ` identifies `M` with the invariants of `N` under `κ`, compatibly with the scalars along
`φ` and with the actions along `ι`. -/
structure IsFixedPart (φ : Ω →ₐ[K] Ω') (ι : S →* S') (κ : T →* S') (ρM : S →* Module.End K M)
    (ρN : S' →* Module.End K N) (Ψ : M →ₗ[K] N) : Prop where
  injective : Function.Injective Ψ
  range_eq : LinearMap.range Ψ = weightVectors (ρN.comp κ) 1
  map_scalar : ∀ (ω : Ω) x, Ψ (ω • x) = φ ω • Ψ x
  map_action : ∀ s x, Ψ (ρM s x) = ρN (ι s) (Ψ x)

namespace IsFixedPart

variable {φ : Ω →ₐ[K] Ω'} {ι : S →* S'} {κ : T →* S'} {ρM : S →* Module.End K M}
  {ρN : S' →* Module.End K N} {Ψ : M →ₗ[K] N} (h : IsFixedPart φ ι κ ρM ρN Ψ)
include h

/-- The image of the inclusion is invariant. -/
theorem fixed (x : M) (t : T) : ρN (κ t) (Ψ x) = Ψ x := by
  have hx : Ψ x ∈ weightVectors (ρN.comp κ) 1 := h.range_eq ▸ LinearMap.mem_range_self Ψ x
  simpa using hx t

/-- An invariant element is in the image of the inclusion. -/
theorem mem_range_of_fixed {y : N} (hy : ∀ t, ρN (κ t) y = y) : y ∈ LinearMap.range Ψ := by
  rw [h.range_eq]
  exact fun t => by simpa using hy t

/-- The invariant part is the sum of its weight spaces. -/
theorem iSup_weightVectors (hρN : ⨆ χ, weightVectors ρN χ = ⊤) :
    ⨆ χ, weightVectors ρM χ = ⊤ := by
  refine eq_top_iff.2 fun x _ => mem_iSup_weightVectors ?_
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective Ψ (LinearMap.ker_eq_bot.2 h.injective)
  have hx : (fun s => ρM s x) = fun s => L (ρN (ι s) (Ψ x)) := funext fun s => by
    rw [← h.map_action]
    exact (LinearMap.congr_fun hL _).symm
  rw [hx]
  have h' := orbit_mem_span_characters (iSup_weightVectors_comp hρN ι) (Ψ x)
  have hspan : ∀ f ∈ Submodule.span K {f : S → N | ∃ (χ : S →* K) (w : N), f = fun s => χ s • w},
      (fun s => L (f s)) ∈
        Submodule.span K {f : S → M | ∃ (χ : S →* K) (w : M), f = fun s => χ s • w} := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨χ, w, rfl⟩ := hf
      exact Submodule.subset_span ⟨χ, L w, funext fun s => _root_.map_smul L _ _⟩
    | zero =>
      simp only [Pi.zero_apply, map_zero]
      exact Submodule.zero_mem _
    | add f g _ _ hf hg =>
      simp only [Pi.add_apply, map_add]
      exact Submodule.add_mem _ hf hg
    | smul c f _ hf =>
      simp only [Pi.smul_apply, _root_.map_smul]
      exact Submodule.smul_mem _ c hf
  exact hspan _ h'

/-- The restriction of a linear map that keeps the invariant elements. -/
def restrictEnd (D : Module.End K N) (hD : ∀ x t, ρN (κ t) (D (Ψ x)) = D (Ψ x)) :
    Module.End K M :=
  (LinearEquiv.ofInjective Ψ h.injective).symm.toLinearMap ∘ₗ
    (D ∘ₗ Ψ).codRestrict (LinearMap.range Ψ) fun x => h.mem_range_of_fixed (hD x)

/-- The restriction commutes with the inclusion. -/
theorem map_restrictEnd (D : Module.End K N) (hD : ∀ x t, ρN (κ t) (D (Ψ x)) = D (Ψ x)) (x : M) :
    Ψ (h.restrictEnd D hD x) = D (Ψ x) := by
  have := congrArg Subtype.val ((LinearEquiv.ofInjective Ψ h.injective).apply_symm_apply
    ((D ∘ₗ Ψ).codRestrict (LinearMap.range Ψ) (fun x => h.mem_range_of_fixed (hD x)) x))
  rwa [LinearEquiv.ofInjective_apply] at this

/-- An operator of weight zero for the torus keeps invariant elements. -/
theorem fixed_of_intertwinesUpTo {χ' : S' →* Kˣ} (hχκ : ∀ t, χ' (κ t) = 1) {D : Module.End K N}
    (hD : IntertwinesUpTo ρN ρN χ' D) (x : M) (t : T) : ρN (κ t) (D (Ψ x)) = D (Ψ x) := by
  rw [hD, hχκ, h.fixed, Units.val_one, one_smul]

/-- A restricted operator has the restricted weight. -/
theorem intertwinesUpTo {χ : S →* Kˣ} {χ' : S' →* Kˣ} (hχι : ∀ s, χ' (ι s) = χ s)
    {D : Module.End K N} (hD : IntertwinesUpTo ρN ρN χ' D) {DM : Module.End K M}
    (hDM : ∀ x, Ψ (DM x) = D (Ψ x)) : IntertwinesUpTo ρM ρM χ DM := fun s x => h.injective <| by
  rw [map_smul, h.map_action, hDM, hDM, h.map_action, hD, hχι]

/-- The actions on scalars and on the invariant part are compatible. -/
theorem map_action_smul {a : S →* Module.End K Ω} {a' : S' →* Module.End K Ω'}
    (hφa : ∀ s ω, φ (a s ω) = a' (ι s) (φ ω))
    (hsmul : ∀ s ω x, ρN s (ω • x) = a' s ω • ρN s x) (s : S) (ω : Ω) (x : M) :
    ρM s (ω • x) = a s ω • ρM s x := h.injective <| by
  rw [h.map_action, h.map_scalar, hsmul, h.map_scalar, h.map_action, hφa]

/-- A restricted semilinear operator is semilinear. -/
theorem isSemilinearFactor {σ : Ω →ₐ[K] Ω} {σ' : Ω' →ₐ[K] Ω'} {d : Ω →ₗ[K] Ω}
    {d' : Ω' →ₗ[K] Ω'} {F : Ω} {F' : Ω'} (hφσ : ∀ ω, φ (σ ω) = σ' (φ ω))
    (hφd : ∀ ω, φ (d ω) = d' (φ ω)) (hφF : φ F = F') {D : Module.End K N}
    (hN : IsSemilinearFactor σ' d' F' D) {DM : Module.End K M}
    (hDM : ∀ x, Ψ (DM x) = D (Ψ x)) : IsSemilinearFactor σ d F DM where
  map_smul ω x := h.injective <| by
    rw [hDM, map_add, h.map_scalar, h.map_scalar, h.map_scalar, hN.map_smul, hDM, hφd, hφσ]
  sq x := h.injective <| by rw [hDM, hDM, h.map_scalar, hN.sq, hφF]

/-- A grading stable under the torus restricts to the invariant part. -/
def grading (G : FiniteGrading N) (hlin : ∀ i (r : K) x, G.π i (r • x) = r • G.π i x)
    (hπ : ∀ i s x, ρN s (G.π i x) = G.π i (ρN s x)) : FiniteGrading M where
  lo := G.lo
  hi := G.hi
  π i := (h.restrictEnd { toFun := G.π i, map_add' := (G.π i).map_add, map_smul' := hlin i }
    fun x t => by
      show ρN (κ t) (G.π i (Ψ x)) = G.π i (Ψ x)
      rw [hπ, h.fixed]).toAddMonoidHom
  π_self i x := h.injective <| by simp [map_restrictEnd, G.π_self]
  π_of_ne hij x := h.injective <| by simp [map_restrictEnd, G.π_of_ne hij]
  π_eq_zero hi x := h.injective <| by simp [map_restrictEnd, G.π_eq_zero hi]
  sum_π x := h.injective <| by simpa [map_sum, map_restrictEnd] using G.sum_π (Ψ x)

/-- The components of the restricted grading. -/
theorem map_grading (G : FiniteGrading N) (hlin : ∀ i (r : K) x, G.π i (r • x) = r • G.π i x)
    (hπ : ∀ i s x, ρN s (G.π i x) = G.π i (ρN s x)) (i : ℤ) (x : M) :
    Ψ ((h.grading G hlin hπ).π i x) = G.π i (Ψ x) :=
  h.map_restrictEnd { toFun := G.π i, map_add' := (G.π i).map_add, map_smul' := hlin i }
    (fun x t => by
      show ρN (κ t) (G.π i (Ψ x)) = G.π i (Ψ x)
      rw [hπ, h.fixed]) x

/-- Exactness of the lowest component passes to invariants: average a preimage by the projection
on the weight zero. -/
theorem exact_grading (hρN : ⨆ χ, weightVectors ρN χ = ⊤) {χ' : S' →* Kˣ}
    (hχκ : ∀ t, χ' (κ t) = 1) {D : Module.End K N} (hD : IntertwinesUpTo ρN ρN χ' D)
    {DM : Module.End K M} (hDM : ∀ x, Ψ (DM x) = D (Ψ x)) (G : FiniteGrading N)
    (hlin : ∀ i (r : K) x, G.π i (r • x) = r • G.π i x)
    (hπ : ∀ i s x, ρN s (G.π i x) = G.π i (ρN s x)) {t : ℤ}
    (hex : ∀ i x, G.π i x = x → G.π (i + t) (D x) = 0 → ∃ y, G.π i (D (G.π (i - t) y)) = x)
    (i : ℤ) (x : M) (hx : (h.grading G hlin hπ).π i x = x)
    (hx' : (h.grading G hlin hπ).π (i + t) (DM x) = 0) :
    ∃ y, (h.grading G hlin hπ).π i (DM ((h.grading G hlin hπ).π (i - t) y)) = x := by
  obtain ⟨y, hy⟩ := hex i (Ψ x) (by rw [← h.map_grading G hlin hπ, hx])
    (by rw [← hDM, ← h.map_grading G hlin hπ, hx', map_zero])
  have hT := iSup_weightVectors_comp hρN κ
  obtain ⟨z, hz⟩ := h.mem_range_of_fixed (y := weightProjection hT 1 y) fun s => by
    simpa using weightProjection_mem hT 1 y s
  refine ⟨z, h.injective ?_⟩
  rw [map_grading, hDM, map_grading, hz]
  let P : ℤ → Module.End K N := fun i =>
    { toFun := G.π i, map_add' := (G.π i).map_add, map_smul' := hlin i }
  have hL : ∀ s v, (P i ∘ₗ D ∘ₗ P (i - t)) ((ρN.comp κ) s v) =
      (ρN.comp κ) s ((P i ∘ₗ D ∘ₗ P (i - t)) v) := fun s v => by
    show G.π i (D (G.π (i - t) (ρN (κ s) v))) = ρN (κ s) (G.π i (D (G.π (i - t) v)))
    rw [← hπ, hπ i (κ s), hD (κ s) (G.π (i - t) v), hχκ, Units.val_one, one_smul]
  have := map_weightProjection hT hT (P i ∘ₗ D ∘ₗ P (i - t)) hL 1 y
  refine this.trans ?_
  show weightProjection hT 1 (G.π i (D (G.π (i - t) y))) = Ψ x
  rw [hy]
  exact weightProjection_of_mem hT fun s => by simp [h.fixed]

section Restrict

variable [IsScalarTower K Ω M] [IsScalarTower K Ω' N] {P Q : Type*} [AddCommGroup P] [Module K P]
  [AddCommGroup Q] [Module K Q] {ρP : S' →* Module.End K (Ω' ⊗[K] P)}
  {ρQ : S →* Module.End K (Ω ⊗[K] Q)} {Φ : Ω ⊗[K] Q →ₗ[K] Ω' ⊗[K] P}
  (hΦ : IsFixedPart φ ι κ ρQ ρP Φ) {u : P →ₗ[K] N}
  (hu : IntertwinesUpTo ρP ρN 1 (extend (AlgHom.id K Ω') u))

/-- An equivariant map from generators, restricted to the invariant part. -/
def restrictMap : Q →ₗ[K] M :=
  (LinearEquiv.ofInjective Ψ h.injective).symm.toLinearMap ∘ₗ
    (extend (AlgHom.id K Ω') u ∘ₗ Φ ∘ₗ TensorProduct.mk K Ω Q 1).codRestrict (LinearMap.range Ψ)
      fun q => h.mem_range_of_fixed fun t => by
        show ρN (κ t) (extend (AlgHom.id K Ω') u (Φ (1 ⊗ₜ q))) = _
        rw [hu]
        simp [hΦ.fixed]

omit [IsScalarTower K Ω M] in
/-- The restricted map commutes with the inclusions on generators. -/
theorem map_restrictMap (q : Q) :
    Ψ (h.restrictMap hΦ hu q) = extend (AlgHom.id K Ω') u (Φ (1 ⊗ₜ q)) := by
  have := congrArg Subtype.val ((LinearEquiv.ofInjective Ψ h.injective).apply_symm_apply
    ((extend (AlgHom.id K Ω') u ∘ₗ Φ ∘ₗ TensorProduct.mk K Ω Q 1).codRestrict (LinearMap.range Ψ)
      (fun q => h.mem_range_of_fixed fun t => by
        show ρN (κ t) (extend (AlgHom.id K Ω') u (Φ (1 ⊗ₜ q))) = _
        rw [hu]
        simp [hΦ.fixed]) q))
  rwa [LinearEquiv.ofInjective_apply] at this

/-- The extension of the restricted map is the restriction of the extension. -/
theorem map_extend_restrictMap (x : Ω ⊗[K] Q) :
    Ψ (extend (AlgHom.id K Ω) (h.restrictMap hΦ hu) x) =
      extend (AlgHom.id K Ω') u (Φ x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul ω q =>
    rw [extend_tmul, AlgHom.id_apply, h.map_scalar, map_restrictMap]
    conv_rhs => rw [← mul_one ω, ← smul_eq_mul, ← smul_tmul', hΦ.map_scalar, extend_smul]
    rfl

/-- The restriction of an equivariant chain map is an equivariant chain map. -/
theorem isEquivariantChainMap_restrictMap {a : S →* Module.End K Ω} (ha1 : ∀ s, a s 1 = 1)
    {ρ : S →* Module.End K Q} (hρQ : ρQ = tensorAction a ρ) {σ' : Ω' →ₐ[K] Ω'}
    {d' : Ω' →ₗ[K] Ω'} {F' : Ω'} {D : Module.End K N} {DM : Module.End K M}
    (hDM : ∀ x, Ψ (DM x) = D (Ψ x)) {DP : Module.End K (Ω' ⊗[K] P)}
    {DQ : Module.End K (Ω ⊗[K] Q)} (hDQ : ∀ x, Φ (DQ x) = DP (Φ x))
    (hN : IsSemilinearFactor σ' d' F' D) (hP : IsSemilinearFactor σ' d' F' DP)
    (hchain : homDifferential D DP (AlgHom.id K Ω') (-1) u = 0) :
    IsEquivariantChainMap ρ ρM DQ DM (h.restrictMap hΦ hu) := by
  refine ⟨fun s q => h.injective ?_, LinearMap.ext fun q => h.injective ?_⟩
  · simp only [h.map_action, map_restrictMap, MonoidHom.one_apply, Units.val_one, one_smul]
    rw [hu]
    simp only [MonoidHom.one_apply, Units.val_one, one_smul]
    rw [← hΦ.map_action, hρQ, tensorAction_tmul, ha1]
  · simp only [homDifferential_apply, neg_smul, one_smul, map_add, map_neg, hDM, map_restrictMap,
      map_extend_restrictMap, hDQ, LinearMap.zero_apply, map_zero]
    rw [extend_comm hN hP hchain, add_neg_cancel]

end Restrict

end IsFixedPart

section Subtype

/-- The invariants of `κ`, with the action of a commuting monoid. -/
def fixedAction (ρN : S' →* Module.End K N) (ι : S →* S') (κ : T →* S')
    (hcomm : ∀ s t, Commute (ι s) (κ t)) :
    S →* Module.End K (weightVectors (ρN.comp κ) 1) :=
  restrictAction (ρN.comp ι) _ fun s v hv t => by
    show ρN (κ t) (ρN (ι s) v) = (1 : T →* K) t • ρN (ι s) v
    rw [← Module.End.mul_apply, ← map_mul, ← (hcomm s t).eq, map_mul, Module.End.mul_apply,
      show ρN (κ t) v = v by simpa using hv t, MonoidHom.one_apply, one_smul]

/-- The inclusion of the invariants identifies them with the invariant part, for any structure of
module over the invariant scalars that restricts the one upstairs. -/
theorem isFixedPart_subtype {φ : Ω →ₐ[K] Ω'} {ι : S →* S'} {κ : T →* S'}
    {ρN : S' →* Module.End K N} [Module Ω (weightVectors (ρN.comp κ) 1)]
    (hφ : ∀ (ω : Ω) (x : weightVectors (ρN.comp κ) 1), ((ω • x : weightVectors (ρN.comp κ) 1) : N) =
      φ ω • (x : N))
    (hcomm : ∀ s t, Commute (ι s) (κ t)) :
    IsFixedPart φ ι κ (fixedAction ρN ι κ hcomm) ρN (weightVectors (ρN.comp κ) 1).subtype where
  injective := Subtype.val_injective
  range_eq := Submodule.range_subtype _
  map_scalar := hφ
  map_action _ _ := rfl

end Subtype

/-- An invariant part is carried along compatible linear equivalences of both modules. -/
theorem IsFixedPart.congr {φ : Ω →ₐ[K] Ω'} {ι : S →* S'} {κ : T →* S'}
    {ρM : S →* Module.End K M} {ρN : S' →* Module.End K N} {Ψ : M →ₗ[K] N}
    (h : IsFixedPart φ ι κ ρM ρN Ψ) {M' N' : Type*} [AddCommGroup M'] [Module K M'] [Module Ω M']
    [AddCommGroup N'] [Module K N'] [Module Ω' N'] {ρM' : S →* Module.End K M'}
    {ρN' : S' →* Module.End K N'} (e : M' ≃ₗ[K] M) (e' : N ≃ₗ[K] N')
    (he : ∀ (ω : Ω) x, e (ω • x) = ω • e x) (he' : ∀ (ω : Ω') x, e' (ω • x) = ω • e' x)
    (hρ : ∀ s x, e (ρM' s x) = ρM s (e x)) (hρ' : ∀ s x, e' (ρN s x) = ρN' s (e' x)) :
    IsFixedPart φ ι κ ρM' ρN' (e'.toLinearMap ∘ₗ Ψ ∘ₗ e.toLinearMap) where
  injective := e'.injective.comp (h.injective.comp e.injective)
  range_eq := by
    ext y
    obtain ⟨y, rfl⟩ := e'.surjective y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx⟩ t
      rw [← e'.injective hx]
      simpa [← hρ'] using h.fixed (e x) t
    · obtain ⟨m, rfl⟩ := h.mem_range_of_fixed (y := y) fun t => e'.injective <| by
        simpa [hρ'] using hy t
      exact ⟨e.symm m, by simp⟩
  map_scalar ω x := by simp [he, h.map_scalar, he']
  map_action s x := by simp [hρ, h.map_action, hρ']

end OblomkovRozansky

end
