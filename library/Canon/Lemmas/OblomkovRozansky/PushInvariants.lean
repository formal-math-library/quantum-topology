/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.ScalarForms
import Canon.Lemmas.OblomkovRozansky.FixedPart
import Canon.Lemmas.OblomkovRozansky.RationalWeights
import Canon.MatrixFactorization.Equivariant.Push

/-!
# Pushing forward is taking invariants of the forgotten torus

Along a projection that forgets one copy of the Borel subgroup, flattening identifies the cochains
of the smaller space with values in the invariant forms on the fibre with the part of the cochains
of the larger space that the torus of the forgotten copy fixes. It is semilinear along the pull
back of scalar forms and commutes with the remaining torus, the parity and the total
differentials.

## Main definitions

* `MatrixFactorization.BorelSpace.Morphism.scalarComap`: the pull back of scalar forms.
* `MatrixFactorization.copyTorusHom`, `MatrixFactorization.extendTorus`: the torus of one copy
  and the inclusion of the torus of the other copies.
* `MatrixFactorization.BorelSpace.Projection.flattenCochains`: flattening, on cochains.

## Main results

* `MatrixFactorization.BorelSpace.Projection.isFixedPart_flattenCochains`.
* `MatrixFactorization.BorelSpace.Projection.flattenCochains_total`.
-/

noncomputable section

namespace MatrixFactorization

variable {n ℓ ℓ' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-! ### Tori -/

/-- The torus of the copy `k` inside `T^(ℓ+1) × T_sc`. -/
def copyTorusHom (n : ℕ) (k : Fin (ℓ + 1)) : (Fin n → ℂˣ) →* ScaledTorus n (ℓ + 1) :=
  (MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ : Fin (ℓ + 1) => Fin n → ℂˣ) k)

/-- The torus of the copies other than `k` inside `T^(ℓ+1) × T_sc`. -/
def extendTorus (n : ℕ) (k : Fin (ℓ + 1)) : ScaledTorus n ℓ →* ScaledTorus n (ℓ + 1) where
  toFun s := (k.insertNth 1 s.1, s.2)
  map_one' := Prod.ext (funext fun j => by cases j using Fin.succAboveCases k <;> simp) rfl
  map_mul' s t := Prod.ext (funext fun j => by cases j using Fin.succAboveCases k <;> simp) rfl

/-- The degree characters agree along the torus of the other copies. -/
theorem degreeCharacter_extendTorus (k : Fin (ℓ + 1)) (p : ℤ) (x : ScaledTorus n ℓ × ℤˣ) :
    degreeCharacter n (ℓ + 1) p ((extendTorus n k).prodMap (MonoidHom.id ℤˣ) x) =
      degreeCharacter n ℓ p x :=
  rfl

/-- The degree characters are trivial on the torus of one copy. -/
theorem degreeCharacter_copyTorusHom (k : Fin (ℓ + 1)) (p : ℤ) (c : Fin n → ℂˣ) :
    degreeCharacter n (ℓ + 1) p ((MonoidHom.inl _ ℤˣ).comp (copyTorusHom n k) c) = 1 := by
  simp [degreeCharacter, copyTorusHom]

namespace BorelSpace

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The torus translates of a form are those by the strong group. -/
theorem formsAction_eq_formRep {S : BorelSpace G R₀ n ℓ}
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) (s : ScaledTorus n ℓ)
    (m : Finset (Root n ℓ) → S.Point → W) :
    formsAction S ρ s m = S.formRep ρ ((1 : G), s) m :=
  rfl

/-- The torus and the parity on the forms with values in a representation. -/
abbrev signedFormsAction (S : BorelSpace G R₀ n ℓ)
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) {σ : Module.End ℂ W}
    (hσ : ∀ w, σ (σ w) = w) (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w)) :
    ScaledTorus n ℓ × ℤˣ →* Module.End ℂ (formsIn (Root n ℓ) S.ring W) :=
  signedAction (cochainAction S ρ) (cochainSign S σ) (cochainSign_mul_self hσ)
    (commute_cochainSign hσρ)

/-- An even element of the signed torus translates. -/
theorem coe_signedFormsAction_one {S : BorelSpace G R₀ n ℓ}
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : Module.End ℂ W} (hσ : ∀ w, σ (σ w) = w)
    (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w)) (s : ScaledTorus n ℓ)
    (m : formsIn (Root n ℓ) S.ring W) :
    (S.signedFormsAction ρ hσ hσρ (s, 1) m).1 = formsAction S ρ s m.1 :=
  congrArg Subtype.val (LinearMap.congr_fun (signedAction_one_right (cochainAction S ρ)
    (cochainSign_mul_self hσ) (commute_cochainSign hσρ) s) m)

/-- An odd element of the signed torus translates the form with its parity. -/
theorem coe_signedFormsAction_neg_one {S : BorelSpace G R₀ n ℓ}
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : Module.End ℂ W} (hσ : ∀ w, σ (σ w) = w)
    (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w)) (s : ScaledTorus n ℓ)
    (m : formsIn (Root n ℓ) S.ring W) :
    (S.signedFormsAction ρ hσ hσρ (s, -1) m).1 = formsAction S ρ s (Forms.totalSign σ m.1) :=
  congrArg Subtype.val (LinearMap.congr_fun (signedAction_neg_one (cochainAction S ρ)
    (cochainSign_mul_self hσ) (commute_cochainSign hσρ) s) m)

/-- The torus and the parity on scalar forms. -/
def scalarAction (S : BorelSpace G R₀ n ℓ) :
    ScaledTorus n ℓ × ℤˣ →* Module.End ℂ (ScalarForms (Root n ℓ) S.ring) :=
  S.signedFormsAction (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) (σ := LinearMap.id)
    (fun _ => rfl) fun _ _ => rfl

/-- An even element translates the coefficients. -/
theorem coeff_scalarAction_one {S : BorelSpace G R₀ n ℓ} (s : ScaledTorus n ℓ)
    (x : ScalarForms (Root n ℓ) S.ring) :
    (S.scalarAction (s, 1) x).coeff = formsAction S 1 s x.coeff :=
  coe_signedFormsAction_one (fun _ => rfl) (fun _ _ => rfl) s x

/-- An odd element translates the coefficients with their parity. -/
theorem coeff_scalarAction_neg_one {S : BorelSpace G R₀ n ℓ} (s : ScaledTorus n ℓ)
    (x : ScalarForms (Root n ℓ) S.ring) :
    (S.scalarAction (s, -1) x).coeff = formsAction S 1 s (ScalarForms.parity x).coeff :=
  coe_signedFormsAction_neg_one (fun _ => rfl) (fun _ _ => rfl) s x

/-- The translates are multiplicative over scalar forms. -/
theorem formsAction_mul {S : BorelSpace G R₀ n ℓ} (ρ : Representation ℂ (EquivGroup G n ℓ) W)
    (s : ScaledTorus n ℓ) (a : Finset (Root n ℓ) → S.Point → ℂ)
    (m : Finset (Root n ℓ) → S.Point → W) :
    formsAction S ρ s (Forms.mul (LinearMap.lsmul ℂ W) LinearMap.id a m) =
      Forms.mul (LinearMap.lsmul ℂ W) LinearMap.id (formsAction S 1 s a)
        (formsAction S ρ s m) := by
  funext T z
  simp only [formsAction_apply, Pi.smul_apply, mapRep_apply, Forms.mul, Forms.id_pow,
    LinearMap.lsmul_apply, map_sum, map_smul, MonoidHom.one_apply, Module.End.one_apply,
    smul_eq_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun U hU => ?_
  congr 1
  rw [show monomialWeight G T = monomialWeight G U * monomialWeight G (T \ U) by
    rw [← monomialWeight_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hU)], MonoidHom.mul_apply,
    Units.val_mul]
  ring

/-- The parity is multiplicative over scalar forms. -/
theorem totalSign_mul {S : BorelSpace G R₀ n ℓ} (σ : W →ₗ[ℂ] W)
    (a : Finset (Root n ℓ) → S.Point → ℂ) (m : Finset (Root n ℓ) → S.Point → W) :
    Forms.totalSign σ (Forms.mul (LinearMap.lsmul ℂ W) LinearMap.id a m) =
      Forms.mul (LinearMap.lsmul ℂ W) LinearMap.id (Forms.totalSign LinearMap.id a)
        (Forms.totalSign σ m) := by
  funext T z
  simp only [Forms.totalSign, Forms.mul, Forms.id_pow, LinearMap.lsmul_apply, map_sum, map_smul,
    LinearMap.id_apply, Finset.smul_sum, smul_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun U hU => ?_
  congr 1
  rw [← Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.1 hU), pow_add]
  ring

/-! ### Pull back of scalar forms -/

namespace Morphism

variable {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ} (φ : Morphism S' S)

/-- Pulling back is homogeneous. -/
theorem comap_smul (c : ℂ) (m : Finset (Root n ℓ) → S.Point → W) :
    φ.comap (c • m) = c • φ.comap m := by
  funext T
  by_cases h : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy φ.copies)
  · obtain ⟨U, rfl⟩ := h
    simp only [comap, Pi.smul_apply, Forms.comap_apply_map]
    rfl
  · push Not at h
    simp [comap, Forms.comap_apply_of_forall_ne _ _ h]

/-- Pulling back commutes with the parity. -/
theorem comap_totalSign (σ : W →ₗ[ℂ] W) (m : Finset (Root n ℓ) → S.Point → W) :
    φ.comap (Forms.totalSign σ m) = Forms.totalSign σ (φ.comap m) := by
  funext T z
  by_cases h : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy φ.copies)
  · obtain ⟨U, rfl⟩ := h
    simp [comap, Forms.totalSign, Forms.comap_apply_map]
  · push Not at h
    simp [comap, Forms.totalSign, Forms.comap_apply_of_forall_ne _ _ h]

/-- Pulling back commutes with the translates by the strong group. -/
theorem comap_formRep (ρ : Representation ℂ (EquivGroup G n ℓ) W) (s : StrongGroup G n ℓ')
    (m : Finset (Root n ℓ) → S.Point → W) :
    S'.formRep (φ.pullRep ρ) s (φ.comap m) =
      φ.comap (S.formRep ρ (restrictStrong G n φ.copies s) m) := by
  funext T z
  by_cases h : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy φ.copies)
  · obtain ⟨U, rfl⟩ := h
    simp only [formRep, comap, Forms.comap_apply_map, Pi.smul_apply, mapRep_apply, φ.map_smul,
      monomialWeight_map, MonoidHom.coe_comp, Function.comp_apply, map_inv,
      restrictHom_strongIncl]
  · push Not at h
    simp [formRep, comap, Forms.comap_apply_of_forall_ne _ _ h]

/-- The pull back of scalar forms, as a map of algebras. -/
def scalarComap : ScalarForms (Root n ℓ) S.ring →ₐ[ℂ] ScalarForms (Root n ℓ') S'.ring :=
  AlgHom.ofLinearMap
    { toFun := fun x => ScalarForms.mk (φ.comap x.coeff) (φ.comap_mem_cochains x.coeff_mem)
      map_add' := fun x y => ScalarForms.ext <| by
        simp only [map_add, ScalarForms.coeff_mk]
        exact Forms.comap_add φ.toFun _ _
      map_smul' := fun c x => ScalarForms.ext <| by
        simp only [RingHom.id_apply]
        exact φ.comap_smul c _ }
    (ScalarForms.ext <| φ.comap_single_empty (1 : ℂ))
    fun x y => ScalarForms.ext <|
      Forms.comap_mul φ.toFun (Root.mapCopy_strictMono φ.copies) _ _ x.coeff y.coeff

/-- The coefficients of a pulled back scalar form. -/
@[simp]
theorem coeff_scalarComap (x : ScalarForms (Root n ℓ) S.ring) :
    (φ.scalarComap x).coeff = φ.comap x.coeff :=
  rfl

/-- Pulling back scalar forms commutes with the parity. -/
theorem scalarComap_parity (x : ScalarForms (Root n ℓ) S.ring) :
    φ.scalarComap (ScalarForms.parity x) = ScalarForms.parity (φ.scalarComap x) :=
  ScalarForms.ext <| φ.comap_totalSign LinearMap.id x.coeff

end Morphism

/-! ### Flattening -/

namespace Projection

variable {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (P : Projection S' S)

/-- Pulled back scalar forms commute with the torus of the other copies. -/
theorem formsAction_extendTorus_comap (s : ScaledTorus n ℓ) (α : Finset (Root n ℓ) → S.Point → ℂ) :
    formsAction S' (1 : Representation ℂ (EquivGroup G n (ℓ + 1)) ℂ) (extendTorus n P.copy s)
        (P.toMorphism.comap α) =
      P.toMorphism.comap (formsAction S (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) s α) := by
  have h := P.toMorphism.comap_formRep (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)
    (extendStrong G n P.copy ((1 : G), s)) α
  rw [P.pullRep_one, show restrictStrong G n P.toMorphism.copies (extendStrong G n P.copy _) = _
    from restrictStrong_extendStrong P.copy _] at h
  exact h

/-- Pulled back scalar forms are invariant under the torus of the forgotten copy. -/
theorem formsAction_copyTorusHom_comap (c : Fin n → ℂˣ)
    (α : Finset (Root n ℓ) → S.Point → ℂ) :
    formsAction S' (1 : Representation ℂ (EquivGroup G n (ℓ + 1)) ℂ) (copyTorusHom n P.copy c)
        (P.toMorphism.comap α) =
      P.toMorphism.comap α := by
  have h := P.toMorphism.comap_formRep (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)
    (copyTorus G P.copy c) α
  rw [P.pullRep_one, show restrictStrong G n P.toMorphism.copies (copyTorus G P.copy c) = 1
    from restrictStrong_copyTorus P.copy c] at h
  refine h.trans (congrArg _ ?_)
  funext T z
  simp [formRep]

variable {W : Type} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W)

/-- Flattening commutes with the strong group of the other copies. -/
theorem formRep_flattenFibre (s : StrongGroup G n ℓ)
    (m : Finset (Root n ℓ) → S.Point → P.fibreModule ρ) :
    S'.formRep ρ (extendStrong G n P.copy s) (P.flattenFibre ρ m) =
      P.flattenFibre ρ (S.formRep (P.fibreRep ρ) s m) := by
  funext T z
  obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join P.copy U V = T := ⟨_, _, Root.join_parts P.copy T⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := P.equiv.symm.surjective z
  have hV : monomialWeight G (V.map (Root.inner P.copy)) (extendStrong G n P.copy s) =
      (s.2.2.2)⁻¹ ^ V.card := by
    simp only [monomialWeight, MonoidHom.finsetProd_apply, Finset.prod_map]
    refine Finset.prod_eq_pow_card fun b _ => ?_
    have hb : (Root.inner P.copy b).copy = P.copy := rfl
    simp [rootWeight, extendStrong, hb]
  rw [P.flatten_apply_join]
  simp only [formRep, Pi.smul_apply, mapRep_apply, P.monomialWeight_join,
    restrictStrong_extendStrong, hV]
  rw [P.equiv_symm_smul, map_inv, restrictHom_strongIncl, restrictStrong_extendStrong,
    P.flatten_apply_join, map_smul, ← extendHom_strongIncl]
  show _ = Root.joinSign P.copy U V • (monomialWeight G U s : ℂ) •
    P.rawRep ρ (strongIncl G n ℓ s) (m U ((strongIncl G n ℓ s)⁻¹ • x)).1 V y
  simp only [rawRep_apply, smul_smul]
  congr 1
  simp [strongIncl]
  ring

/-- Flattening commutes with the parity. -/
theorem flattenFibre_totalSign (σ : W →ₗ[ℂ] W) (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w))
    (m : Finset (Root n ℓ) → S.Point → P.fibreModule ρ) :
    P.flattenFibre ρ (Forms.totalSign (P.fibreSign ρ σ hσρ) m) =
      Forms.totalSign σ (P.flattenFibre ρ m) := by
  funext T z
  obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join P.copy U V = T := ⟨_, _, Root.join_parts P.copy T⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := P.equiv.symm.surjective z
  rw [P.flatten_apply_join]
  simp only [Forms.totalSign, P.flatten_apply_join, Root.card_join, map_smul, Submodule.coe_smul,
    Pi.smul_apply, fibreSign_apply, smul_smul, pow_add]
  congr 1
  ring

/-- Flattening, on cochains. -/
def flattenCochains :
    formsIn (Root n ℓ) S.ring (P.fibreModule ρ) →ₗ[ℂ] formsIn (Root n (ℓ + 1)) S'.ring W where
  toFun m := ⟨P.flattenFibre ρ m.1, P.flatten_mem_cochains ρ m.2⟩
  map_add' m m' := Subtype.ext (P.flattenFibre_add ρ m.1 m'.1)
  map_smul' c m := Subtype.ext (P.flatten_smul c fun U x => (m.1 U x).1)

/-- The coefficients of a flattened cochain. -/
@[simp]
theorem coe_flattenCochains (m : formsIn (Root n ℓ) S.ring (P.fibreModule ρ)) :
    (P.flattenCochains ρ m : Finset (Root n (ℓ + 1)) → S'.Point → W) = P.flattenFibre ρ m.1 :=
  rfl

variable {ρ} {σ : Module.End ℂ W} (hσ : ∀ w, σ (σ w) = w) (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w))

include hσ in
/-- The parity of forms on the fibre is an involution. -/
theorem fibreSign_fibreSign (w : P.fibreModule ρ) :
    P.fibreSign ρ σ hσρ (P.fibreSign ρ σ hσρ w) = w :=
  Subtype.ext (funext fun V => funext fun y => by simp [hσ, smul_smul, ← mul_pow])

omit hσ in
/-- The parity of forms on the fibre commutes with the smaller group. -/
theorem fibreSign_fibreRep (h : EquivGroup G n ℓ) (w : P.fibreModule ρ) :
    P.fibreSign ρ σ hσρ (P.fibreRep ρ h w) = P.fibreRep ρ h (P.fibreSign ρ σ hσρ w) :=
  Subtype.ext (funext fun V => funext fun y => by
    show (-1 : ℂ) ^ V.card • σ (P.rawRep ρ h w.1 V y) =
      P.rawRep ρ h (P.fibreSign ρ σ hσρ w).1 V y
    simp [hσρ, smul_comm ((-1 : ℂ) ^ V.card)])

/-- **Flattening is taking invariants.** The cochains of the smaller space with values in the
invariant forms on the fibre are the invariants of the torus of the forgotten copy in the cochains
of the larger one. -/
theorem isFixedPart_flattenCochains :
    OblomkovRozansky.IsFixedPart (M := formsIn (Root n ℓ) S.ring (P.fibreModule ρ))
      P.toMorphism.scalarComap
      ((extendTorus n P.copy).prodMap (MonoidHom.id ℤˣ))
      ((MonoidHom.inl (ScaledTorus n (ℓ + 1)) ℤˣ).comp (copyTorusHom n P.copy))
      (signedFormsAction S (P.fibreRep ρ) (P.fibreSign_fibreSign hσ hσρ)
        (P.fibreSign_fibreRep hσρ))
      (signedFormsAction S' ρ hσ hσρ) (P.flattenCochains ρ) where
  injective _ _ h := Subtype.ext (P.flattenFibre_injective ρ (congrArg Subtype.val h))
  range_eq := by
    ext m
    constructor
    · rintro ⟨m, rfl⟩ c
      rw [MonoidHom.one_apply, one_smul]
      exact Subtype.ext ((coe_signedFormsAction_one hσ hσρ _ _).trans
        (P.isFibreInvariant_flatten ρ m.1 c))
    · intro hm
      have hi : P.IsFibreInvariant ρ m.1 := fun c => by
        have h := hm c
        rw [MonoidHom.one_apply, one_smul] at h
        exact (coe_signedFormsAction_one hσ hσρ (copyTorusHom n P.copy c) m).symm.trans
          (congrArg Subtype.val h)
      exact ⟨⟨fun U x => ⟨P.unflatten m.1 U x, P.unflatten_mem ρ m.2 hi U x⟩,
          P.unflatten_regular ρ m.2 hi⟩, Subtype.ext (P.flatten_unflatten m.1)⟩
  map_scalar ω m := Subtype.ext <| by
    simp only [coe_flattenCochains, coe_smul_formsIn, Morphism.coeff_scalarComap]
    exact P.flattenFibre_scalarMul ρ ω.coeff m.1
  map_action := by
    rintro ⟨s, u⟩ m
    refine Subtype.ext ?_
    rcases Int.units_eq_one_or u with rfl | rfl
    · refine Eq.trans ?_ (coe_signedFormsAction_one hσ hσρ (extendTorus n P.copy s) _).symm
      rw [coe_flattenCochains, coe_signedFormsAction_one]
      exact (P.formRep_flattenFibre ρ ((1 : G), s) m.1).symm
    · refine Eq.trans ?_ (coe_signedFormsAction_neg_one hσ hσρ (extendTorus n P.copy s) _).symm
      rw [coe_flattenCochains, coe_signedFormsAction_neg_one, coe_flattenCochains,
        ← P.flattenFibre_totalSign ρ σ hσρ]
      exact (P.formRep_flattenFibre ρ ((1 : G), s) _).symm

variable {F : S.Point → ℂ}

/-- The total differential of a pushed factorisation is that of the factorisation, on flattened
cochains. -/
theorem flattenCochains_total (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z))
    {D : Module.End ℂ (formsIn (Root n (ℓ + 1)) S'.ring X.carrier)}
    {D' : Module.End ℂ (formsIn (Root n ℓ) S.ring (P.fibreModule X.rep))}
    (hD : ∀ m, (D m).1 = X.total m.1) (hD' : ∀ m, (D' m).1 = (P.pushObj X).total m.1)
    (m : formsIn (Root n ℓ) S.ring (P.fibreModule X.rep)) :
    P.flattenCochains X.rep (D' m) = D (P.flattenCochains X.rep m) :=
  Subtype.ext <| by
    rw [coe_flattenCochains, hD, hD']
    exact P.flatten_total X m.2

end Projection

end BorelSpace

end MatrixFactorization
