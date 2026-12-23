import Canon.NumberTheory.LocalField.ClassFieldTheory.Existence

noncomputable section

open ValuativeRel

universe u

namespace Algebra

/-- Characterisation: every norm `Nm_{L/K}(x)`, `x ∈ L^×`, lies in `Nm(L^×)` (false for the group
of `[L:K]`-th powers, e.g. `Nm(√d) = -d` in a quadratic extension).
Catalogue: nt-def-norm-group-2. -/
theorem norm_mem_normGroup {K L : Type*} [Field K] [Field L] [Algebra K L] (x : Lˣ) :
    Units.map (Algebra.norm K : L →* K) x ∈ normGroup K L :=
  ⟨x, rfl⟩

/-- Agreement with `Nm ∘ ι = (·)^{[L:K]}`: every `[L:K]`-th power lies in `Nm(L^×)`.
Catalogue: nt-def-norm-group-2. -/
theorem pow_finrank_mem_normGroup {K L : Type*} [Field K] [Field L] [Algebra K L] (a : Kˣ) :
    a ^ Module.finrank K L ∈ normGroup K L :=
  ⟨Units.map (algebraMap K L).toMonoidHom a, Units.ext (by simp [Algebra.norm_algebraMap])⟩

/-- Degenerate case `L = K`: `Nm_{K/K}(K^×) = K^×`.
Catalogue: nt-def-norm-group-2. -/
theorem normGroup_self (K : Type*) [Field K] : normGroup K K = ⊤ :=
  (Subgroup.eq_top_iff' _).2 fun a => ⟨a, Units.ext (by simp [Algebra.norm_self])⟩

end Algebra

namespace Subgroup

/-- Degenerate case: `K^×` itself is a norm group (of `L = K`).
Catalogue: nt-def-norm-group-2. -/
theorem isNormGroup_top (K : Type u) [Field K] : (⊤ : Subgroup Kˣ).IsNormGroup :=
  ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, (Algebra.normGroup_self K).symm⟩

/-- Non-instance: the trivial subgroup of `K^×` is not a norm group of a nonarchimedean local field
(a norm group contains the `[L:K]`-th powers, and `K^×` has elements of infinite order).
Catalogue: nt-def-norm-group-2. -/
theorem not_isNormGroup_bot (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : ¬ (⊥ : Subgroup Kˣ).IsNormGroup := by
  rintro ⟨L, _, _, _, _, h⟩
  obtain ⟨γ, hγ0, hγ1⟩ := ValuativeRel.IsNontrivial.exists_lt_one (R := K)
  obtain ⟨x, rfl⟩ := ValuativeRel.valuation_surjective γ
  have hx : x ≠ 0 := fun h0 => by simp [h0] at hγ0
  have hmem : Units.mk0 x hx ^ Module.finrank K L ∈ (⊥ : Subgroup Kˣ) := by
    rw [h]; exact Algebra.pow_finrank_mem_normGroup _
  have h1 : x ^ Module.finrank K L = 1 := by
    simpa using congrArg Units.val (Subgroup.mem_bot.1 hmem)
  have hlt := pow_lt_one₀ zero_le hγ1 (Module.finrank_pos (R := K) (M := L)).ne'
  rw [← map_pow, h1, map_one] at hlt
  exact lt_irrefl _ hlt

end Subgroup

namespace IsNonarchimedeanLocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ks : Type*} [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]

namespace LocalArtinMap

/-- Characterisation: norms from a finite abelian `L ⊆ K^ab` act trivially on `L`.
Catalogue: nt-def-local-artin-map. -/
theorem restrictNormal_norm_eq_one (r : LocalArtinMap K Ks)
    (L : IntermediateField K (maximalAbelianExtension K Ks)) [FiniteDimensional K L]
    [IsGalois K L] (x : Lˣ) :
    (r.toMonoidHom (Units.map (Algebra.norm K : L →* K) x)).restrictNormal L = 1 :=
  (r.restrict_eq_one_iff L _).2 ⟨x, rfl⟩

/-- Characterisation (arithmetic normalisation): for a prime element `π` and a finite unramified
`L`, `φ_K(π⁻¹)|_L` is the geometric Frobenius, i.e. its inverse is the arithmetic Frobenius.
Catalogue: nt-def-local-artin-map. -/
theorem isFrobenius_restrict_inv_inv (r : LocalArtinMap K Ks)
    (L : IntermediateField K (maximalAbelianExtension K Ks)) [FiniteDimensional K L]
    [IsGalois K L] (hL : Algebra.FormallyUnramified 𝒪[K] (integralClosure 𝒪[K] L))
    (π : Kˣ) (ϖ : 𝒪[K]) (hϖ : Irreducible ϖ) (hπ : (ϖ : K) = π) :
    IsFrobenius (AlgEquiv.restrictNormalHom L (r.toMonoidHom π⁻¹))⁻¹ := by
  rw [map_inv, map_inv, inv_inv]
  exact r.isFrobenius_restrict L hL π ϖ hϖ hπ

/-- Non-instance: if `K` has a nontrivial finite abelian extension `L ⊆ K^ab`, the trivial
homomorphism is not a local Artin map.
Catalogue: nt-def-local-artin-map. -/
theorem toMonoidHom_ne_one (r : LocalArtinMap K Ks)
    (L : IntermediateField K (maximalAbelianExtension K Ks)) [FiniteDimensional K L]
    [IsGalois K L] (σ : Gal(↥L/K)) (hσ : σ ≠ 1) : r.toMonoidHom ≠ 1 := by
  intro h
  obtain ⟨a, ha⟩ := r.restrict_surjective L σ
  apply hσ
  rw [← ha]
  simp only [h, MonoidHom.one_apply]
  exact (AlgEquiv.restrictNormal_eq_one_iff L 1).2 fun _ _ => rfl

/-- Characterisation (index law): for finite Galois `L ⊆ K^ab`, `(K^× : Nm(L^×)) = [L:K]`, since
`a ↦ φ_K(a)|_L` induces `K^×/Nm(L^×) ≅ Gal(L/K)`.
Catalogue: nt-def-local-artin-map. -/
theorem index_normGroup (r : LocalArtinMap K Ks)
    (L : IntermediateField K (maximalAbelianExtension K Ks)) [FiniteDimensional K L]
    [IsGalois K L] :
    Nat.card (Kˣ ⧸ Algebra.normGroup K L) = Module.finrank K L := by
  let f : Kˣ →* Gal(↥L/K) := (AlgEquiv.restrictNormalHom L).comp r.toMonoidHom
  have hf : Function.Surjective f := r.restrict_surjective L
  have hker : f.ker = Algebra.normGroup K L := by
    ext a
    exact r.restrict_eq_one_iff L a
  rw [← hker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv,
    IsGalois.card_aut_eq_finrank]

/-- Characterisation: `φ_K(π)` fixes `K_π` pointwise.
Catalogue: nt-con-decomposition-k-ab-k-k-un. -/
theorem toMonoidHom_apply_of_mem_uniformizerField (r : LocalArtinMap K Ks) (π : Kˣ)
    {x : maximalAbelianExtension K Ks} (hx : x ∈ r.uniformizerField π) :
    r.toMonoidHom π x = x :=
  (IntermediateField.mem_fixedField_iff _ x).1 hx _ (Subgroup.mem_zpowers _)

/-- Non-instance: a finite unramified `L` inside `K_π` has trivial Frobenius (`K_π` meets
`K^un` only where the Frobenius is `1`, i.e. in `K`).
Catalogue: nt-con-decomposition-k-ab-k-k-un. -/
theorem isFrobenius_one_of_le_uniformizerField (r : LocalArtinMap K Ks)
    (L : IntermediateField K (maximalAbelianExtension K Ks)) [FiniteDimensional K L]
    [IsGalois K L] (hL : Algebra.FormallyUnramified 𝒪[K] (integralClosure 𝒪[K] L))
    (π : Kˣ) (ϖ : 𝒪[K]) (hϖ : Irreducible ϖ) (hπ : (ϖ : K) = π)
    (hle : L ≤ r.uniformizerField π) : IsFrobenius (1 : L ≃ₐ[K] L) := by
  have h1 : (r.toMonoidHom π).restrictNormal L = 1 :=
    (AlgEquiv.restrictNormal_eq_one_iff L _).2 fun x hx =>
      toMonoidHom_apply_of_mem_uniformizerField r π (hle hx)
  have h := r.isFrobenius_restrict L hL π ϖ hϖ hπ
  rwa [h1] at h

/-- Characterisation: a finite Galois `L ⊆ K^ab` lies in `K_π` iff `π ∈ Nm(L^×)`, so `K_π` is the
union of the finite abelian `L` with `π ∈ Nm(L^×)`.
Catalogue: nt-con-decomposition-k-ab-k-k-un. -/
theorem le_uniformizerField_iff (r : LocalArtinMap K Ks) (π : Kˣ)
    (L : IntermediateField K (maximalAbelianExtension K Ks)) [FiniteDimensional K L]
    [IsGalois K L] :
    L ≤ r.uniformizerField π ↔ π ∈ Algebra.normGroup K L := by
  rw [← r.restrict_eq_one_iff L π, AlgEquiv.restrictNormal_eq_one_iff, uniformizerField,
    IntermediateField.le_iff_le, Subgroup.zpowers_le, IntermediateField.mem_fixingSubgroup_iff]

end LocalArtinMap

variable (K) in
/-- The conductor of the trivial extension `L = K` is `0`.
Catalogue: nt-def-conductor. -/
theorem conductor_self : conductor K K = 0 :=
  Nat.sInf_eq_zero.2 <| Or.inl <| by
    show _ ≤ Algebra.normGroup K K
    rw [Algebra.normGroup_self]
    exact le_top

/-- Characterisation: if `U^{(n)} ⊆ Nm(L^×)` then `f(L/K) ≤ n` and `U^{(f(L/K))} ⊆ Nm(L^×)`.
Catalogue: nt-def-conductor. -/
theorem conductor_le (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L] {n : ℕ}
    (hn : (IsLocalRing.higherUnitGroup 𝒪[K] n).map (Units.map 𝒪[K].subtype.toMonoidHom) ≤
      Algebra.normGroup K L) :
    conductor K L ≤ n ∧ (IsLocalRing.higherUnitGroup 𝒪[K] (conductor K L)).map
      (Units.map 𝒪[K].subtype.toMonoidHom) ≤ Algebra.normGroup K L :=
  ⟨Nat.sInf_le hn, Nat.sInf_mem (s := {f : ℕ | (IsLocalRing.higherUnitGroup 𝒪[K] f).map
    (Units.map 𝒪[K].subtype.toMonoidHom) ≤ Algebra.normGroup K L}) ⟨n, hn⟩⟩

/-- Non-instance: if some unit of `𝒪_K` is not a norm from `L`, the conductor is positive.
Catalogue: nt-def-conductor. -/
theorem conductor_pos (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L] {n : ℕ}
    (hn : (IsLocalRing.higherUnitGroup 𝒪[K] n).map (Units.map 𝒪[K].subtype.toMonoidHom) ≤
      Algebra.normGroup K L) {u : Kˣ}
    (hu : u ∈ (IsLocalRing.higherUnitGroup 𝒪[K] 0).map (Units.map 𝒪[K].subtype.toMonoidHom))
    (hnot : u ∉ Algebra.normGroup K L) : 0 < conductor K L := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  have h := (conductor_le L hn).2
  rw [h0] at h
  exact hnot (h hu)

/-- Characterisation: an element acting on `K^un` as `Frob_K` lies in `W_K`.
Catalogue: nt-def-weil-deligne-representation-5. -/
theorem mem_weilGroup_of_frobenius (σ : Ks ≃ₐ[K] Ks)
    (h : ∀ x : IntermediateField.maxUnramified 𝒪[K] K Ks,
      σ x = (frobeniusMaxUnramified K Ks x : Ks)) : σ ∈ weilGroup K Ks :=
  ⟨1, fun x => by rw [zpow_one]; exact h x⟩

/-- Characterisation: the inertia group (elements fixing `K^un`) lies in `W_K`.
Catalogue: nt-def-weil-deligne-representation-5. -/
theorem mem_weilGroup_of_inertia (σ : Ks ≃ₐ[K] Ks)
    (h : ∀ x : IntermediateField.maxUnramified 𝒪[K] K Ks, σ x = x) : σ ∈ weilGroup K Ks :=
  ⟨0, fun x => by rw [zpow_zero]; exact h x⟩

namespace WeilDeligneRepresentation

variable {n : ℕ}

/-- Characterisation (source normalisation): a Frobenius lift `σ` satisfies
`r(σ) N r(σ)⁻¹ = q⁻¹ N` (`|φ_K⁻¹(σ)| = |π| = q⁻¹`).
Catalogue: nt-def-weil-deligne-representation-5. -/
theorem conj_N_frobenius (W : WeilDeligneRepresentation K Ks n) (σ : weilGroup K Ks)
    (h : ∀ x : IntermediateField.maxUnramified 𝒪[K] K Ks,
      (σ : Ks ≃ₐ[K] Ks) x = (frobeniusMaxUnramified K Ks x : Ks)) :
    W.ρ σ * W.N * W.ρ σ⁻¹ = (Nat.card 𝓀[K] : ℂ)⁻¹ • W.N := by
  have h' := W.conj_N σ 1 fun x => by rw [zpow_one]; exact h x
  rwa [zpow_neg, zpow_one] at h'

/-- Non-instance: if `r` is trivial on a Frobenius lift, then `N = 0` (no nonzero `N` commutes
with `r(Frob)` while being scaled by `q⁻¹ ≠ 1`).
Catalogue: nt-def-weil-deligne-representation-5. -/
theorem N_eq_zero_of_rho_frobenius (W : WeilDeligneRepresentation K Ks n) (σ : weilGroup K Ks)
    (h : ∀ x : IntermediateField.maxUnramified 𝒪[K] K Ks,
      (σ : Ks ≃ₐ[K] Ks) x = (frobeniusMaxUnramified K Ks x : Ks)) (hρ : W.ρ σ = 1) :
    W.N = 0 := by
  have h1 := conj_N_frobenius W σ h
  have hinv : W.ρ σ⁻¹ = 1 := calc
    W.ρ σ⁻¹ = W.ρ σ⁻¹ * W.ρ σ := by rw [hρ, mul_one]
    _ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  rw [hρ, hinv, one_mul, mul_one] at h1
  have hq1 : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  have hq : (Nat.card 𝓀[K] : ℂ)⁻¹ ≠ 1 := fun h =>
    hq1.ne' (Nat.cast_eq_one.1 (inv_eq_one.1 h))
  refine LinearMap.ext fun v => ?_
  have hv := LinearMap.congr_fun h1 v
  rw [LinearMap.smul_apply] at hv
  have h0 : ((1 : ℂ) - (Nat.card 𝓀[K] : ℂ)⁻¹) • W.N v = 0 := by
    rw [sub_smul, one_smul, ← hv, sub_self]
  exact (smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hq.symm)

/-- Degenerate case `n = 0`: `G_0(K)` has at most one element.
Catalogue: nt-def-weil-deligne-representation-5. -/
theorem isoClass_zero_eq (W W' : WeilDeligneRepresentation K Ks 0) :
    (Quot.mk _ W : IsoClass K Ks 0) = Quot.mk _ W' :=
  Quot.sound ⟨LinearEquiv.refl ℂ _, fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _,
    LinearMap.ext fun _ => Subsingleton.elim _ _⟩

/-- Non-instance: `(r, 0)` and `(r', N')` with `N' ≠ 0` are never equivalent (`N` is part of
the isomorphism class, not only `r`).
Catalogue: nt-def-weil-deligne-representation-5. -/
theorem isoClass_ne_of_N (W W' : WeilDeligneRepresentation K Ks n) (hW : W.N = 0)
    (hW' : W'.N ≠ 0) : (Quot.mk _ W : IsoClass K Ks n) ≠ Quot.mk _ W' := by
  have key : ∀ A B : WeilDeligneRepresentation K Ks n,
      (∃ g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
        (∀ σ, g.toLinearMap ∘ₗ A.ρ σ = B.ρ σ ∘ₗ g.toLinearMap) ∧
          g.toLinearMap ∘ₗ A.N = B.N ∘ₗ g.toLinearMap) → (A.N = 0 ↔ B.N = 0) := by
    rintro A B ⟨g, -, hg⟩
    constructor
    · intro hA
      rw [hA, LinearMap.comp_zero] at hg
      exact LinearMap.ext fun v => by simpa using (LinearMap.congr_fun hg (g.symm v)).symm
    · intro hB
      rw [hB, LinearMap.zero_comp] at hg
      exact LinearMap.ext fun v => g.injective (by simpa using LinearMap.congr_fun hg v)
  intro h
  have hE := Quot.eqvGen_exact h
  have hiff : W.N = 0 ↔ W'.N = 0 := by
    clear h hW hW'
    induction hE with
    | rel A B hAB => exact key A B hAB
    | refl A => exact Iff.rfl
    | symm A B _ ih => exact ih.symm
    | trans A B C _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact hW' (hiff.1 hW)

end WeilDeligneRepresentation

end IsNonarchimedeanLocalField
