import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Regular.Free
import Canon.Lemmas.RingTheory.RegularLocal.Domain

/-!
# Serre's criterion of regularity

A Noetherian local ring whose residue field has finite projective dimension is regular.

The proof is by induction on the number of generators of the maximal ideal `m`. If `m` is an
associated prime of the ring, finite modules of finite projective dimension are free, so `m = 0`.
Otherwise there is a nonzerodivisor `x` in `m` off `m ^ 2`, and the residue field is a retract of
`m ⧸ x m` over `R ⧸ (x)`, so it has finite projective dimension there.

## Main results

* `IsLocalRing.free_of_hasProjectiveDimensionLE_of_socle`: over a Noetherian local ring with
  nonzero socle, a finite module of finite projective dimension is free.
* `QuotSMulTop.hasProjectiveDimensionLE`: reduction modulo a regular element does not raise
  the projective dimension of a module on which it is regular.
* `IsRegularLocalRing.of_hasProjectiveDimensionLE_residueField`: Serre's criterion.
-/

universe u

open CategoryTheory IsLocalRing Module

open scoped Pointwise TensorProduct

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
/-- If a nonzero element is killed by the maximal ideal, an injection of a flat module stays
injective over the residue field. -/
theorem lTensor_residueField_injective_of_socle {s : R} (hs : s ≠ 0)
    (hsm : ∀ r ∈ maximalIdeal R, r * s = 0) {K F : Type u} [AddCommGroup K] [Module R K]
    [AddCommGroup F] [Module R F] [Module.Flat R K]
    (i : K →ₗ[R] F) (hi : Function.Injective i) :
    Function.Injective (i.lTensor (ResidueField R)) := by
  let σ : ResidueField R →ₗ[R] R :=
    Submodule.liftQ (maximalIdeal R) (LinearMap.toSpanSingleton R R s) fun r hr => hsm r hr
  have hσ : Function.Injective σ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    refine (Submodule.Quotient.mk_eq_zero _).2 ((mem_maximalIdeal r).2 fun hr => hs ?_)
    exact hr.mul_right_eq_zero.1 hc
  have hK := (TensorProduct.lid R K).injective.comp
    (Module.Flat.rTensor_preserves_injective_linearMap σ hσ)
  intro t t' h
  refine hK (hi ?_)
  have key : i ∘ₗ (TensorProduct.lid R K).toLinearMap ∘ₗ σ.rTensor K =
      (TensorProduct.lid R F).toLinearMap ∘ₗ σ.rTensor F ∘ₗ i.lTensor (ResidueField R) := by
    ext c a
    simp
  exact (LinearMap.congr_fun key t).trans
    ((congrArg (fun z => TensorProduct.lid R F (σ.rTensor F z)) h).trans
      (LinearMap.congr_fun key t').symm)

/-- Over a Noetherian local ring with nonzero socle, a finite module of finite projective
dimension is free. -/
theorem free_of_hasProjectiveDimensionLE_of_socle {s : R} (hs : s ≠ 0)
    (hsm : ∀ r ∈ maximalIdeal R, r * s = 0) (n : ℕ) (M : ModuleCat.{u} R) [Module.Finite R M]
    [HasProjectiveDimensionLE M n] : Module.Free R M := by
  induction n generalizing M with
  | zero =>
    have : HasProjectiveDimensionLT M 1 := ‹_›
    have : Module.Projective R M := (IsProjective.iff_projective M).2 inferInstance
    have : Module.Flat R M := inferInstance
    exact Module.free_of_flat_of_isLocalRing
  | succ n ih =>
    obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R M
    have hS : f.shortComplexKer.ShortExact := LinearMap.shortExact_shortComplexKer hf
    have : CategoryTheory.Projective f.shortComplexKer.X₂ :=
      (IsProjective.iff_projective (R := R) _).1
        (inferInstance : Module.Projective R (Fin r → R))
    have hK : HasProjectiveDimensionLE f.shortComplexKer.X₁ n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n this).1 ‹_›
    have : Module.Finite R f.shortComplexKer.X₁ := inferInstanceAs (Module.Finite R f.ker)
    have hfree : Module.Free R f.ker := ih f.shortComplexKer.X₁
    refine Module.free_of_lTensor_residueField_injective f.ker.subtype f hf
      (LinearMap.exact_subtype_ker_map f) ?_
    exact lTensor_residueField_injective_of_socle hs hsm _ Subtype.val_injective

end IsLocalRing

namespace QuotSMulTop

variable {R : Type u} [CommRing R] {x : R}

/-- Reduction modulo an element `x` does not raise the projective dimension of a module on which
`x` is regular, when `x` is regular on the ring. -/
theorem hasProjectiveDimensionLE (hx : IsSMulRegular R x) (n : ℕ) (M : ModuleCat.{u} R)
    (hM : IsSMulRegular M x) [HasProjectiveDimensionLE M n] :
    HasProjectiveDimensionLE (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) n := by
  induction n generalizing M with
  | zero =>
    have : Module.Projective R M := (IsProjective.iff_projective M).2 inferInstance
    let e : (R ⧸ Ideal.span {x}) ⊗[R] M ≃ₗ[R ⧸ Ideal.span {x}] QuotSMulTop x M :=
      LinearEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
        (QuotSMulTop.equivQuotTensor x M).symm
    have : Module.Projective (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
      Module.Projective.of_equiv e
    exact (projective_iff_hasProjectiveDimensionLE_zero _).1
      ((IsProjective.iff_projective _).1 this)
  | succ n ih =>
    let f : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R (_root_.id : M → M)
    have hf : Function.Surjective f := Finsupp.linearCombination_id_surjective R M
    have hS : f.shortComplexKer.ShortExact := LinearMap.shortExact_shortComplexKer hf
    have : CategoryTheory.Projective f.shortComplexKer.X₂ :=
      (IsProjective.iff_projective (R := R) _).1
        (inferInstance : Module.Projective R (M →₀ R))
    have hK : HasProjectiveDimensionLE f.shortComplexKer.X₁ n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n this).1 ‹_›
    have hF : IsSMulRegular (M →₀ R) x := fun a b hab =>
      Finsupp.ext fun m => hx (DFunLike.congr_fun hab m)
    have hKreg : IsSMulRegular f.shortComplexKer.X₁ x :=
      hF.of_injective f.ker.subtype Subtype.val_injective
    have hKR' := ih _ hKreg
    have : HasProjectiveDimensionLE (ModuleCat.of R (M →₀ R)) 0 :=
      (projective_iff_hasProjectiveDimensionLE_zero _).1 (by assumption)
    let i : QuotSMulTop x f.ker →ₗ[R ⧸ Ideal.span {x}] QuotSMulTop x (M →₀ R) :=
      (QuotSMulTop.map x f.ker.subtype).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    let p : QuotSMulTop x (M →₀ R) →ₗ[R ⧸ Ideal.span {x}] QuotSMulTop x M :=
      (QuotSMulTop.map x f).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    have hip : Function.Exact i p :=
      QuotSMulTop.map_exact x (LinearMap.exact_subtype_ker_map f) hf
    have hi : Function.Injective i := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro t ht
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ t
      have ht' : (Submodule.Quotient.mk (z : M →₀ R) : QuotSMulTop x (M →₀ R)) = 0 := ht
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at ht'
      obtain ⟨w, -, hw⟩ := ht'
      have hfw : f w = 0 := hM (by
        change x • f w = x • 0
        rw [smul_zero, ← map_smul, hw]
        exact z.2)
      refine (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.mem_smul_pointwise_iff_exists _ _ _).2
        ⟨⟨w, hfw⟩, Submodule.mem_top, Subtype.ext hw⟩)
    have hS' : (ShortComplex.moduleCatMkOfKerLERange (ModuleCat.ofHom i) (ModuleCat.ofHom p)
        hip.linearMap_ker_eq.ge).ShortExact :=
      .mk' ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 hip)
        ((ModuleCat.mono_iff_injective _).2 hi)
        ((ModuleCat.epi_iff_surjective _).2 (QuotSMulTop.map_surjective x hf :))
    have h2 : CategoryTheory.Projective (ModuleCat.of (R ⧸ Ideal.span {x})
        (QuotSMulTop x (M →₀ R))) :=
      (IsProjective.iff_projective _).1 (Module.Projective.of_free)
    exact (hS'.hasProjectiveDimensionLT_X₃_iff n h2).2 hKR'

end QuotSMulTop

namespace IsRegularLocalRing

/-- **Serre's criterion**: a Noetherian local ring whose residue field has finite projective
dimension is regular. -/
theorem of_hasProjectiveDimensionLE_residueField (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (n : ℕ)
    (h : HasProjectiveDimensionLE (ModuleCat.of R (ResidueField R)) n) :
    IsRegularLocalRing R := by
  induction hd : (maximalIdeal R).spanFinrank using Nat.strong_induction_on generalizing R n with
  | _ d ih =>
    by_cases hm : maximalIdeal R = ⊥
    · refine of_spanFinrank_maximalIdeal_le R ?_
      rw [hm, Submodule.spanFinrank_bot]
      exact_mod_cast ringKrullDim_nonneg_of_nontrivial
    have hsq : ¬ maximalIdeal R ≤ maximalIdeal R ^ 2 := fun h =>
      hm (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
        (maximalIdeal R).fg_of_isNoetherianRing (by rwa [smul_eq_mul, ← pow_two])
        (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge)
    by_cases hass : maximalIdeal R ∈ associatedPrimes R R
    · -- finite modules of finite projective dimension are free, the residue field among them
      exfalso
      obtain ⟨-, s, hann⟩ := (isAssociatedPrime_iff.1 hass)
      have hsm : ∀ r ∈ maximalIdeal R, r * s = 0 := fun r hr => by
        rw [hann] at hr
        simpa using hr
      have hs : s ≠ 0 := fun h0 => (maximalIdeal.isMaximal R).ne_top <| by
        rw [hann, h0, Ideal.eq_top_iff_one]
        simp
      have := free_of_hasProjectiveDimensionLE_of_socle hs hsm n (ModuleCat.of R (ResidueField R))
      apply hm
      rw [eq_bot_iff]
      intro r hr
      have : Module.Free R (ResidueField R) := this
      let b := Module.Free.chooseBasis R (ResidueField R)
      have : Nontrivial (ResidueField R) := Ideal.Quotient.nontrivial_iff.2
        (maximalIdeal.isMaximal R).ne_top
      obtain ⟨i⟩ : Nonempty (Module.Free.ChooseBasisIndex R (ResidueField R)) :=
        b.index_nonempty
      have hz : r • b i = 0 := by
        rw [Algebra.smul_def, ResidueField.algebraMap_eq, residue_eq_zero_iff r |>.2 hr, zero_mul]
      simpa using congrArg (fun z => b.repr z i) hz
    -- a nonzerodivisor in the maximal ideal off its square
    have hfin := associatedPrimes.finite R R
    have hav : ¬ ((maximalIdeal R : Set R) ⊆
        ⋃ P ∈ (↑(insert (maximalIdeal R ^ 2) hfin.toFinset) : Set (Ideal R)), (P : Set R)) := by
      rw [Ideal.subset_union_prime (maximalIdeal R ^ 2) (maximalIdeal R ^ 2)]
      · rintro ⟨P, hP, hle⟩
        rcases Finset.mem_insert.1 hP with rfl | hP'
        · exact hsq hle
        · have hP'' := hfin.mem_toFinset.1 hP'
          exact hass ((((maximalIdeal.isMaximal R).eq_of_le hP''.isPrime.ne_top hle).symm) ▸ hP'')
      · intro P hP hne _
        rcases Finset.mem_insert.1 hP with rfl | hP'
        · exact absurd rfl hne
        · exact (hfin.mem_toFinset.1 hP').isPrime
    obtain ⟨x, hx, hxU⟩ := Set.not_subset.1 hav
    simp only [Finset.coe_insert, Set.mem_iUnion, not_exists, SetLike.mem_coe] at hxU
    have hx2 : x ∉ maximalIdeal R ^ 2 := fun h => hxU _ (Set.mem_insert _ _) h
    have hreg : IsSMulRegular R x := by
      by_contra hnr
      have : x ∈ ⋃ p ∈ associatedPrimes R R, (p : Set R) := by
        rw [biUnion_associatedPrimes_eq_compl_regular]
        exact hnr
      obtain ⟨P, hP, hxP⟩ := Set.mem_iUnion₂.1 this
      exact hxU P (Set.mem_insert_of_mem _ (hfin.mem_toFinset.2 hP)) hxP
    let R' := R ⧸ Ideal.span {x}
    have hne : Ideal.span {x} ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ (Ideal.span_singleton_le_iff_mem _).2 hx))
    have : Nontrivial R' := Ideal.Quotient.nontrivial_iff.2 hne
    have : IsLocalRing R' :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have hmap : maximalIdeal R' = (maximalIdeal R).map (Ideal.Quotient.mk _) :=
      (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
    -- generators of the maximal ideal of the quotient, with `x`, generate the maximal ideal
    have hgen : (maximalIdeal R).spanFinrank ≤ (maximalIdeal R').spanFinrank + 1 ∧
        (maximalIdeal R').spanFinrank < (maximalIdeal R).spanFinrank := by
      constructor
      · obtain ⟨T, hTcard, hT⟩ :=
          Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal R').fg_of_isNoetherianRing
        let σ := Function.surjInv (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))
        have hσ : ∀ w, Ideal.Quotient.mk (Ideal.span {x}) (σ w) = w := Function.surjInv_eq _
        have hT' : (maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span {x})) =
            (Ideal.span (σ '' T)).map (Ideal.Quotient.mk _) := by
          rw [Ideal.map_span, Set.image_image]
          simp only [hσ, Set.image_id']
          rw [← hmap]
          exact hT.symm
        have hgen' : Ideal.span (insert x (σ '' T)) = maximalIdeal R := by
          have h1 := congrArg (Ideal.comap (Ideal.Quotient.mk (Ideal.span {x}))) hT'
          rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
            Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
            ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
            sup_eq_left.2 ((Ideal.span_singleton_le_iff_mem _).2 hx)] at h1
          rw [h1, Ideal.span_insert, sup_comm]
        rw [← hgen', ← hTcard]
        refine (Submodule.spanFinrank_span_le_ncard_of_finite
          ((T.finite_toSet.image σ).insert x)).trans ?_
        refine (Set.ncard_insert_le _ _).trans ?_
        gcongr
        exact (Set.ncard_image_le T.finite_toSet).trans_eq (Set.ncard_coe_finset T)
      · obtain ⟨t, htfin, htcard, htspan⟩ := exists_span_insert_eq_maximalIdeal hx hx2
        have h0 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self x)
        have hR' : maximalIdeal R' = Ideal.span (Ideal.Quotient.mk _ '' t) := by
          rw [hmap, ← htspan, Ideal.map_span, Set.image_insert_eq, h0]
          exact Submodule.span_insert_zero
        rw [hR']
        refine (Submodule.spanFinrank_span_le_ncard_of_finite (htfin.image _)).trans_lt ?_
        exact (Set.ncard_image_le htfin).trans_lt (Nat.lt_of_succ_le htcard)
    -- the residue field is a retract of `m / xm`
    have hpd : HasProjectiveDimensionLE (ModuleCat.of R' (ResidueField R')) n := by
      -- `m` has projective dimension at most `n`, so has `m / xm` over the quotient
      let q : R →ₗ[R] ResidueField R := (maximalIdeal R).mkQ
      have hq : Function.Surjective q := Submodule.mkQ_surjective _
      have hS : q.shortComplexKer.ShortExact := LinearMap.shortExact_shortComplexKer hq
      have hPR : CategoryTheory.Projective q.shortComplexKer.X₂ :=
        (IsProjective.iff_projective (R := R) _).1 (inferInstance : Module.Projective R R)
      have hm' : HasProjectiveDimensionLE q.shortComplexKer.X₁ n :=
        hS.hasProjectiveDimensionLT_X₁ (n + 1) inferInstance
          (hasProjectiveDimensionLT_of_ge _ (n + 1) (n + 1 + 1) (Nat.le_succ _))
      let N := QuotSMulTop x q.ker
      have hN : HasProjectiveDimensionLE (ModuleCat.of R' N) n :=
        QuotSMulTop.hasProjectiveDimensionLE hreg n q.shortComplexKer.X₁
          (hreg.of_injective q.ker.subtype Subtype.val_injective)
      have hker : q.ker = maximalIdeal R := Submodule.ker_mkQ _
      let ξ : q.ker := ⟨x, hker.symm ▸ hx⟩
      have hker' : ∀ r ∈ maximalIdeal R, algebraMap R (ResidueField R') r = 0 := fun r hr => by
        rw [IsScalarTower.algebraMap_apply R R' (ResidueField R'), ResidueField.algebraMap_eq]
        refine (residue_eq_zero_iff _).2 ?_
        rw [hmap]
        exact Ideal.mem_map_of_mem (Ideal.Quotient.mk _) hr
      -- the inclusion of the residue field, onto the class of `x`
      let ι : ResidueField R' →ₗ[R'] N :=
        Submodule.liftQ (maximalIdeal R')
          (LinearMap.toSpanSingleton R' N (Submodule.Quotient.mk ξ)) fun r' hr' => by
            obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
              Ideal.Quotient.mk_surjective).1 (hmap ▸ hr')
            change r • Submodule.Quotient.mk ξ = (0 : N)
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
              Submodule.mem_smul_pointwise_iff_exists]
            exact ⟨⟨r, hker.symm ▸ hr⟩, Submodule.mem_top, Subtype.ext (mul_comm x r)⟩
      -- a functional on the cotangent space that is `1` at the class of `x`
      obtain ⟨φ, hφ⟩ : ∃ φ : CotangentSpace R →ₗ[ResidueField R] ResidueField R,
          φ ((maximalIdeal R).toCotangent ⟨x, hx⟩) = 1 :=
        Module.Projective.exists_dual_eq_one (ResidueField R)
          fun h => hx2 (((maximalIdeal R).toCotangent_eq_zero ⟨x, hx⟩).1 h)
      let θ : ResidueField R →ₗ[R] ResidueField R' :=
        Submodule.liftQ (maximalIdeal R) (Algebra.linearMap R (ResidueField R'))
          fun r hr => hker' r hr
      let φ' : q.ker →ₗ[R] ResidueField R' :=
        θ ∘ₗ φ.restrictScalars R ∘ₗ (maximalIdeal R).toCotangent ∘ₗ
          (LinearEquiv.ofEq _ _ hker).toLinearMap
      let ρ : N →ₗ[R] ResidueField R' := Submodule.liftQ _ φ' fun z hz => by
        obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
        rw [LinearMap.mem_ker, map_smul, Algebra.smul_def, hker' x hx, zero_mul]
      have hρι : ∀ c, ρ (ι c) = c := by
        intro c
        obtain ⟨r', rfl⟩ := Submodule.Quotient.mk_surjective _ c
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
        change φ' (r • ξ) = _
        rw [map_smul]
        change r • θ (φ ((maximalIdeal R).toCotangent ⟨x, hx⟩)) = residue R' (Ideal.Quotient.mk _ r)
        rw [hφ, Algebra.smul_def]
        change algebraMap R (ResidueField R') r * algebraMap R (ResidueField R') 1 = _
        rw [map_one, mul_one]
        rfl
      exact (Retract.mk (ModuleCat.ofHom ι)
        (ModuleCat.ofHom (ρ.extendScalarsOfSurjective Ideal.Quotient.mk_surjective))
        (by ext c; exact hρι c) : Retract (ModuleCat.of R' (ResidueField R'))
          (ModuleCat.of R' N)).hasProjectiveDimensionLT (n + 1)
    have := ih _ (hd ▸ hgen.2) R' n hpd rfl
    refine of_spanFinrank_maximalIdeal_le R ?_
    rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hreg hx,
      ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R')]
    exact_mod_cast hgen.1

end IsRegularLocalRing
