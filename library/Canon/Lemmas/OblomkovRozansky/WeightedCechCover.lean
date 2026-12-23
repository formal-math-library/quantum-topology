/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCech
import Canon.Lemmas.OblomkovRozansky.CoverIndependence

/-!
# Change of cover for Čech complexes with weights

The Čech complex with weights of the members of a cover in the image of an ordered embedding is
that of the module pulled back along the embedding.  When the monoid is a group, the sections of
each weight decompose every localization.  So if a second ring acts, in which the differential has
a leading term for a finite grading with null-homotopic scalars, a subcover computes the same
homology of each weight as soon as the further members lie in the radical of the ideal of the
null-homotopic scalars and the members of the subcover.

## Main definitions

* `LocalizedCech.WeightedModule.comapIndex`: the module over fewer indices.
* `LocalizedCech.WeightedModule.coverRestriction`: the restriction to a subcover.

## Main results

* `LocalizedCech.WeightedModule.nonempty_comapIndex_homology_equiv`: the homology on an image.
* `LocalizedCech.WeightedModule.iSup_localWeight`,
  `LocalizedCech.WeightedModule.iSupIndep_localWeight`: the weights of the localizations.
* `LocalizedCech.WeightedModule.coverRestriction_bijective`: a subcover computes the same.
-/

noncomputable section

open Finset MatrixFactorization MvPolynomial

namespace LocalizedCech.WeightedModule

theorem weight_mul_inv_mul {Γ : Type*} [CommMonoid Γ] (a b : Γ →* ℂˣ) : a * b⁻¹ * b = a :=
  MonoidHom.ext fun s => by simp

/-- Every section is a quotient by a power of the product of the indices. -/
theorem exists_smul_pow_eq_toLocal {ι : Type} {Γ : Type*} [CommMonoid Γ] {χ : ι → Γ →* ℂˣ}
    {δ : Γ →* ℂˣ} (N : WeightedModule χ δ) {J : Finset ι} (x : N.Local J) :
    ∃ (k : ℕ) (m : N.carrier), indexProd J ^ k • x = N.toLocal J m := by
  obtain ⟨⟨m, ⟨_, k, rfl⟩⟩, h⟩ :=
    IsLocalizedModule.surj (Submonoid.powers (indexProd J)) (N.toLocal J) x
  exact ⟨k, m, h⟩

/-! ### The indices in the image of an embedding -/

section Comap

variable {ι ι' : Type} [LinearOrder ι] [LinearOrder ι'] {Γ : Type*} [CommMonoid Γ]
  {χ : ι' → Γ →* ℂˣ} {δ : Γ →* ℂˣ} (M : WeightedModule χ δ) (e : ι ↪o ι')

/-- The module over the polynomials in the indices of an embedded order. -/
@[reducible]
def comapIndex : WeightedModule (fun i => χ (e i)) δ :=
  letI : Module (MvPolynomial ι ℂ) M.carrier :=
    Module.compHom _ (rename (R := ℂ) e).toRingHom
  { carrier := M.carrier
    module := inferInstance
    scalarTower := IsScalarTower.of_algebraMap_smul fun a m => by
      show rename (R := ℂ) e (algebraMap ℂ _ a) • m = a • m
      rw [AlgHom.commutes, algebraMap_smul]
    action := M.action
    action_smul := fun s i m => by
      show M.action s (rename (R := ℂ) e (X i) • m) =
        (χ (e i) s : ℂ) • rename (R := ℂ) e (X i) • M.action s m
      rw [rename_X, M.action_smul]
    differential :=
      { toFun := M.differential
        map_add' := map_add M.differential
        map_smul' := fun p m => M.differential.map_smul (rename e p) m }
    differential_action := M.differential_action
    iSup_weightVectors := M.iSup_weightVectors }

theorem rename_indexProd (J : Finset ι) :
    rename e (indexProd J) = (indexProd (J.map e.toEmbedding) : MvPolynomial ι' ℂ) := by
  simp [indexProd, map_prod, Finset.prod_map]

theorem isUnit_rename (J : Finset ι) (x : Submonoid.powers (indexProd J)) :
    IsUnit (algebraMap (MvPolynomial ι' ℂ)
      (Module.End (MvPolynomial ι' ℂ) (M.Local (J.map e.toEmbedding))) (rename e x.1)) := by
  obtain ⟨_, k, rfl⟩ := x
  exact IsLocalizedModule.map_units (M.toLocal (J.map e.toEmbedding))
    (⟨_, k, by simp [← rename_indexProd e J]⟩ :
      Submonoid.powers (indexProd (J.map e.toEmbedding)))

/-- The sections of the module over fewer indices as sections over the image. -/
def comapLocal (J : Finset ι) :
    (M.comapIndex e).Local J →ₗ[ℂ] M.Local (J.map e.toEmbedding) :=
  letI : Module (MvPolynomial ι ℂ) (M.Local (J.map e.toEmbedding)) :=
    Module.compHom _ (rename (R := ℂ) e).toRingHom
  haveI : IsScalarTower ℂ (MvPolynomial ι ℂ) (M.Local (J.map e.toEmbedding)) :=
    IsScalarTower.of_algebraMap_smul fun a y => by
      show rename (R := ℂ) e (algebraMap ℂ _ a) • y = a • y
      rw [AlgHom.commutes, algebraMap_smul]
  (LocalizedModule.lift (Submonoid.powers (indexProd J))
    (show (M.comapIndex e).carrier →ₗ[MvPolynomial ι ℂ] M.Local (J.map e.toEmbedding) from
      { toFun := fun m : M.carrier => M.toLocal (J.map e.toEmbedding) m
        map_add' := fun m m' => map_add (M.toLocal (J.map e.toEmbedding)) m m'
        map_smul' := fun p m => (M.toLocal (J.map e.toEmbedding)).map_smul (rename e p) m })
    fun x => (Module.End.isUnit_iff _).2 (by
      have h := (Module.End.isUnit_iff _).1 (M.isUnit_rename e J x)
      exact h)).restrictScalars ℂ

theorem comapLocal_toLocal (J : Finset ι) (m : M.carrier) :
    M.comapLocal e J ((M.comapIndex e).toLocal J m) = M.toLocal (J.map e.toEmbedding) m := by
  let : Module (MvPolynomial ι ℂ) (M.Local (J.map e.toEmbedding)) :=
    Module.compHom _ (rename (R := ℂ) e).toRingHom
  delta comapLocal
  rw [LinearMap.restrictScalars_apply, LocalizedModule.mkLinearMap_apply, LocalizedModule.lift_mk]
  refine (Module.End.algebraMap_isUnit_inv_apply_eq_iff (R := MvPolynomial ι ℂ) _ _ _ _).2 ?_
  exact (one_smul (MvPolynomial ι ℂ) (M.toLocal (J.map e.toEmbedding) m)).symm

theorem comapLocal_smul (J : Finset ι) (p : MvPolynomial ι ℂ) (x : (M.comapIndex e).Local J) :
    M.comapLocal e J (p • x) = rename e p • M.comapLocal e J x := by
  let : Module (MvPolynomial ι ℂ) (M.Local (J.map e.toEmbedding)) :=
    Module.compHom _ (rename (R := ℂ) e).toRingHom
  delta comapLocal
  rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, map_smul]
  rfl

theorem smul_pow_comapLocal {J : Finset ι} {k : ℕ} {x : (M.comapIndex e).Local J} {m : M.carrier}
    (h : indexProd J ^ k • x = (M.comapIndex e).toLocal J m) :
    indexProd (J.map e.toEmbedding) ^ k • M.comapLocal e J x =
      M.toLocal (J.map e.toEmbedding) m := by
  have := congrArg (M.comapLocal e J) h
  rwa [comapLocal_smul, comapLocal_toLocal, map_pow, rename_indexProd] at this

theorem comapLocal_injective (J : Finset ι) : Function.Injective (M.comapLocal e J) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨k, m, hm⟩ := exists_smul_pow_eq_toLocal _ x
  have h := M.smul_pow_comapLocal e hm
  rw [hx, smul_zero, eq_comm, IsLocalizedModule.eq_zero_iff
    (Submonoid.powers (indexProd (J.map e.toEmbedding)))] at h
  obtain ⟨⟨_, l, rfl⟩, hl⟩ := h
  refine (M.comapIndex e).smul_pow_injective J k ?_
  show indexProd J ^ k • x = indexProd J ^ k • 0
  rw [smul_zero, hm, IsLocalizedModule.eq_zero_iff (Submonoid.powers (indexProd J))]
  refine ⟨⟨_, l, rfl⟩, ?_⟩
  show rename e (indexProd J ^ l) • m = 0
  rw [map_pow, rename_indexProd]
  exact hl

theorem weightProd_map (J : Finset ι) :
    weightProd χ (J.map e.toEmbedding) = weightProd (fun i => χ (e i)) J := by
  simp [weightProd, Finset.prod_map]

theorem comapLocal_mem_localWeight {J : Finset ι} {c : Γ →* ℂˣ} {x : (M.comapIndex e).Local J}
    (hx : x ∈ (M.comapIndex e).localWeight J c) :
    M.comapLocal e J x ∈ M.localWeight (J.map e.toEmbedding) c := by
  obtain ⟨k, m, hm, hk⟩ := hx
  refine ⟨k, m, ?_, M.smul_pow_comapLocal e hk⟩
  rw [weightProd_map]
  exact hm

theorem exists_comapLocal_eq {J : Finset ι} {c : Γ →* ℂˣ} {y : M.Local (J.map e.toEmbedding)}
    (hy : y ∈ M.localWeight (J.map e.toEmbedding) c) :
    ∃ x ∈ (M.comapIndex e).localWeight J c, M.comapLocal e J x = y := by
  obtain ⟨k, m, hm, hk⟩ := hy
  obtain ⟨x, hx⟩ := (M.comapIndex e).exists_smul_pow_eq J k m
  refine ⟨x, ⟨k, m, ?_, hx⟩, M.smul_pow_injective _ k ((M.smul_pow_comapLocal e hx).trans hk.symm)⟩
  rwa [weightProd_map] at hm

theorem comapLocal_localEnd (J : Finset ι) (x : (M.comapIndex e).Local J) :
    M.comapLocal e J (localEnd (fun i => (X i : MvPolynomial ι ℂ)) (M.comapIndex e).toLocal J
        (M.comapIndex e).differential x) =
      localEnd (fun i => (X i : MvPolynomial ι' ℂ)) M.toLocal (J.map e.toEmbedding) M.differential
        (M.comapLocal e J x) := by
  obtain ⟨k, m, hm⟩ := exists_smul_pow_eq_toLocal _ x
  refine M.smul_pow_injective _ k ?_
  show indexProd (J.map e.toEmbedding) ^ k • _ = indexProd (J.map e.toEmbedding) ^ k • _
  rw [M.smul_pow_comapLocal e (m := M.differential m), ← map_smul, M.smul_pow_comapLocal e hm,
    localEnd_apply]
  rw [← map_smul, hm, localEnd_apply]
  rfl

theorem comapLocal_restrict {J K : Finset ι} (h : J ⊆ K) (x : (M.comapIndex e).Local J) :
    M.comapLocal e K
        (restrict (fun i => (X i : MvPolynomial ι ℂ)) (M.comapIndex e).toLocal J K x) =
      restrict (fun i => (X i : MvPolynomial ι' ℂ)) M.toLocal (J.map e.toEmbedding)
        (K.map e.toEmbedding) (M.comapLocal e J x) := by
  obtain ⟨k, m, hm⟩ := exists_smul_pow_eq_toLocal _ x
  refine ((Module.End.isUnit_iff _).1 (isUnit_prod_of_subset (fun i => (X i : MvPolynomial ι' ℂ))
    M.toLocal (Finset.map_subset_map.2 h) (⟨_, k, rfl⟩ :
      Submonoid.powers (∏ i ∈ J.map e.toEmbedding, (X i : MvPolynomial ι' ℂ))))).1 ?_
  simp only [Module.algebraMap_end_apply]
  rw [← map_smul (restrict (fun i => (X i : MvPolynomial ι' ℂ)) M.toLocal _ _),
    M.smul_pow_comapLocal e hm,
    restrict_apply _ _ (Finset.map_subset_map.2 h),
    show (∏ i ∈ J.map e.toEmbedding, (X i : MvPolynomial ι' ℂ)) ^ k = rename e (indexProd J ^ k) by
      rw [map_pow, rename_indexProd],
    ← comapLocal_smul, ← map_smul, hm,
    restrict_apply (fun i => (X i : MvPolynomial ι ℂ)) (M.comapIndex e).toLocal h,
    comapLocal_toLocal]

/-- Cochains over the members of a cover in the image of the embedding. -/
def comapCochain (I : Finset ι) : (M.comapIndex e).Cochain →ₗ[ℂ] M.Cochain :=
  ∑ J ∈ I.powerset, LinearMap.single ℂ (fun J => M.Local J) (J.map e.toEmbedding) ∘ₗ
    M.comapLocal e J ∘ₗ LinearMap.proj J

theorem comapCochain_map {I J : Finset ι} (hJ : J ⊆ I) (x : (M.comapIndex e).Cochain) :
    M.comapCochain e I x (J.map e.toEmbedding) = M.comapLocal e J (x J) := by
  simp only [comapCochain, LinearMap.sum_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single J (fun K _ hK => ?_) (fun h => absurd (Finset.mem_powerset.2 hJ) h)]
  · simp
  · simp [Pi.single_eq_of_ne fun h => hK (Finset.map_injective _ h).symm]

theorem comapCochain_of_forall_ne {I : Finset ι} {K : Finset ι'}
    (h : ∀ J ⊆ I, J.map e.toEmbedding ≠ K) (x : (M.comapIndex e).Cochain) :
    M.comapCochain e I x K = 0 := by
  simp only [comapCochain, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun J hJ => by
    simp [Pi.single_eq_of_ne (h J (Finset.mem_powerset.1 hJ)).symm]

theorem map_mem_cover_iff {I J : Finset ι} :
    J.map e.toEmbedding ∈ cover (I.map e.toEmbedding) ↔ J ∈ cover I := by
  simp [cover]

theorem comapCochain_coverDifferential (I : Finset ι) (x : (M.comapIndex e).Cochain) :
    M.comapCochain e I ((M.comapIndex e).coverDifferential I x) =
      M.coverDifferential (I.map e.toEmbedding) (M.comapCochain e I x) := by
  funext K
  by_cases hK : ∃ J ⊆ I, J.map e.toEmbedding = K
  · obtain ⟨J, hJ, rfl⟩ := hK
    rw [comapCochain_map M e hJ, coverDifferential_apply, coverDifferential_apply]
    by_cases hne : J ∈ cover I
    swap
    · rw [proj_apply_of_notMem hne, map_zero,
        proj_apply_of_notMem fun h => hne ((map_mem_cover_iff e).1 h)]
    rw [proj_apply_of_mem hne, proj_apply_of_mem ((map_mem_cover_iff e).2 hne),
      LocalizedCech.differential_apply, LocalizedCech.differential_apply, map_add, map_sum,
      Finset.sum_map, Finset.card_map, comapLocal_smul, comapLocal_localEnd,
      comapCochain_map M e hJ]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [comapLocal_smul, comapLocal_restrict M e (J.erase_subset i)]
      congr 1
      · simp [LocalizedCech.sign, Finset.filter_map]
      · rw [← comapCochain_map M e ((J.erase_subset i).trans hJ) x]
        exact congrArg (fun C => restrict (fun i => (X i : MvPolynomial ι' ℂ)) M.toLocal C
          (J.map e.toEmbedding) (M.comapCochain e I x C)) (Finset.map_erase _ _ _)
  · rw [comapCochain_of_forall_ne M e fun J hJ h => hK ⟨J, hJ, h⟩,
      coverDifferential_apply, proj_apply_of_notMem]
    rintro ⟨-, h⟩
    obtain ⟨J, hJ, rfl⟩ := Finset.subset_map_iff.1 h
    exact hK ⟨J, hJ, rfl⟩

theorem comapCochain_mem_graded {I : Finset ι} {c : Γ →* ℂˣ} {x : (M.comapIndex e).Cochain}
    (hx : x ∈ (M.comapIndex e).graded I c) :
    M.comapCochain e I x ∈ M.graded (I.map e.toEmbedding) c := by
  refine ⟨fun K hK => ?_, fun K => ?_⟩ <;> by_cases h : ∃ J ⊆ I, J.map e.toEmbedding = K
  · obtain ⟨J, hJ, rfl⟩ := h
    rw [comapCochain_map M e hJ, hx.1 J fun h => hK ((map_mem_cover_iff e).2 h), map_zero]
  · exact comapCochain_of_forall_ne M e (fun J hJ hJK => h ⟨J, hJ, hJK⟩) x
  · obtain ⟨J, hJ, rfl⟩ := h
    rw [comapCochain_map M e hJ, Finset.card_map]
    exact M.comapLocal_mem_localWeight e (hx.2 J)
  · rw [comapCochain_of_forall_ne M e (fun J hJ hJK => h ⟨J, hJ, hJK⟩) x]
    exact Submodule.zero_mem _

theorem eq_zero_of_comapCochain_eq_zero {I : Finset ι} {c : Γ →* ℂˣ}
    {x : (M.comapIndex e).Cochain} (hx : x ∈ (M.comapIndex e).graded I c)
    (h : M.comapCochain e I x = 0) : x = 0 := by
  funext J
  by_cases hJ : J ∈ cover I
  · refine M.comapLocal_injective e J ?_
    rw [← comapCochain_map M e hJ.2, h, Pi.zero_apply, Pi.zero_apply, map_zero]
  · exact hx.1 J hJ

theorem exists_comapCochain_eq {I : Finset ι} {c : Γ →* ℂˣ} {y : M.Cochain}
    (hy : y ∈ M.graded (I.map e.toEmbedding) c) :
    ∃ x ∈ (M.comapIndex e).graded I c, M.comapCochain e I x = y := by
  have h : ∀ J, ∃ z ∈ (M.comapIndex e).localWeight J (c * δ ^ J.card),
      (J ∉ cover I → z = 0) ∧ (J ⊆ I → M.comapLocal e J z = y (J.map e.toEmbedding)) := by
    intro J
    by_cases hJ : J ∈ cover I
    swap
    · exact ⟨0, Submodule.zero_mem _, fun _ => rfl, fun _ => by
        rw [map_zero, hy.1 _ fun h => hJ ((map_mem_cover_iff e).1 h)]⟩
    have := hy.2 (J.map e.toEmbedding)
    rw [Finset.card_map] at this
    obtain ⟨z, hz, hzy⟩ := M.exists_comapLocal_eq e this
    exact ⟨z, hz, fun h => absurd hJ h, fun _ => hzy⟩
  choose z hz hz0 hzy using h
  refine ⟨z, ⟨hz0, hz⟩, funext fun K => ?_⟩
  by_cases h : ∃ J ⊆ I, J.map e.toEmbedding = K
  · obtain ⟨J, hJ, rfl⟩ := h
    rw [comapCochain_map M e hJ, hzy J hJ]
  · rw [comapCochain_of_forall_ne M e (fun J hJ hJK => h ⟨J, hJ, hJK⟩) z, hy.1 K]
    rintro ⟨-, hK⟩
    obtain ⟨J, hJ, rfl⟩ := Finset.subset_map_iff.1 hK
    exact h ⟨J, hJ, rfl⟩

/-- **The homology on the members in the image** is that of the module over fewer indices. -/
theorem nonempty_comapIndex_homology_equiv (I : Finset ι) (c : Γ →* ℂˣ) :
    Nonempty ((M.comapIndex e).Homology I c ≃ₗ[ℂ] M.Homology (I.map e.toEmbedding) c) := by
  let f : (M.comapIndex e).cycles I c →ₗ[ℂ] M.cycles (I.map e.toEmbedding) c :=
    (M.comapCochain e I).restrict fun x hx => ⟨M.comapCochain_mem_graded e hx.1, by
      show M.coverDifferential (I.map e.toEmbedding) (M.comapCochain e I x) = 0
      rw [← comapCochain_coverDifferential, show (M.comapIndex e).coverDifferential I x = 0 from
        hx.2, map_zero]⟩
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun x hx => Subtype.ext
      (M.eq_zero_of_comapCochain_eq_zero e x.2.1 (congrArg Subtype.val hx)), fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ := M.exists_comapCochain_eq e y.2.1
    refine ⟨⟨x, hx, ?_⟩, Subtype.ext hxy⟩
    refine M.eq_zero_of_comapCochain_eq_zero e (c := c * δ⁻¹)
      ((M.comapIndex e).coverDifferential_mem_graded I (by rwa [weight_mul_inv_mul])) ?_
    rw [comapCochain_coverDifferential, hxy]
    exact y.2.2
  refine ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofBijective f hf) ?_⟩
  ext y
  simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
    Submodule.subtype_apply, boundaries]
  constructor
  · rintro ⟨x, ⟨z, hz, hzx⟩, rfl⟩
    refine ⟨M.comapCochain e I z, M.comapCochain_mem_graded e hz, ?_⟩
    rw [← comapCochain_coverDifferential, hzx]
    rfl
  · rintro ⟨z', hz', hzy⟩
    obtain ⟨z, hz, rfl⟩ := M.exists_comapCochain_eq e hz'
    obtain ⟨x, rfl⟩ := hf.2 y
    refine ⟨x, ⟨z, hz, sub_eq_zero.1 (M.eq_zero_of_comapCochain_eq_zero e
      (sub_mem ((M.comapIndex e).coverDifferential_mem_graded I hz) x.2.1) ?_)⟩, rfl⟩
    rw [map_sub, comapCochain_coverDifferential, hzy]
    exact sub_self _

end Comap

/-! ### The weights of the localizations -/

section Weights

variable {ι : Type} {Γ : Type*}

section Monoid

variable [CommMonoid Γ] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ} (M : WeightedModule χ δ)

theorem iSupIndep_weightSpace : iSupIndep M.weightSpace :=
  (iSupIndep_weightVectors M.action).comp fun _ _ h =>
    MonoidHom.ext fun s => Units.ext (DFunLike.congr_fun h s)

/-- The weights of a localization are independent. -/
theorem iSupIndep_localWeight [LinearOrder ι] (J : Finset ι) :
    iSupIndep (M.localWeight J) := by
  classical
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun t w hw hsum c hc => ?_
  choose! k m hm hk using hw
  let K := t.sup k
  let m' : (Γ →* ℂˣ) → M.carrier := fun a => indexProd J ^ (K - k a) • m a
  have hK : ∀ a ∈ t, indexProd J ^ K • w a = M.toLocal J (m' a) := fun a ha => by
    rw [map_smul, ← hk a ha, smul_smul, ← pow_add, Nat.sub_add_cancel (Finset.le_sup ha)]
  have hm' : ∀ a ∈ t, m' a ∈ M.weightSpace (a * weightProd χ J ^ K) := fun a ha =>
    M.weightSpace_congr (fun s => by
      have h : k a + (K - k a) = K := Nat.add_sub_cancel' (Finset.le_sup (f := k) ha)
      simp [mul_assoc, ← pow_add, h])
      (M.smul_pow_mem_weightSpace J (K - k a) (hm a ha))
  have h0 : M.toLocal J (∑ a ∈ t, m' a) = 0 := by
    rw [map_sum, ← Finset.sum_congr rfl hK, ← Finset.smul_sum, hsum, smul_zero]
  obtain ⟨⟨_, l, rfl⟩, hl⟩ := (IsLocalizedModule.eq_zero_iff
    (Submonoid.powers (indexProd J)) (M.toLocal J)).1 h0
  rw [Submonoid.smul_def] at hl
  simp only at hl
  rw [Finset.smul_sum] at hl
  have hinj : Function.Injective fun a : Γ →* ℂˣ => a * weightProd χ J ^ (K + l) := fun a b h =>
    mul_right_cancel h
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
    (M.iSupIndep_weightSpace.comp hinj) t (fun a => indexProd J ^ l • m' a)
    (fun a ha => M.weightSpace_congr (fun s => by simp [pow_add, mul_assoc])
      (M.smul_pow_mem_weightSpace J l (hm' a ha))) hl c hc
  refine M.smul_pow_injective J K ?_
  show indexProd J ^ K • w c = indexProd J ^ K • 0
  rw [smul_zero, hK c hc, IsLocalizedModule.eq_zero_iff (Submonoid.powers (indexProd J))]
  exact ⟨⟨_, l, rfl⟩, hzero⟩

theorem iSupIndep_graded [LinearOrder ι] (I : Finset ι) : iSupIndep (M.graded I) := by
  refine fun c => Submodule.disjoint_def.2 fun x hx hx' => funext fun J => ?_
  refine Submodule.disjoint_def.1 (M.iSupIndep_localWeight J (c * δ ^ J.card)) _ (hx.2 J) ?_
  have := Submodule.mem_map_of_mem (f := (LinearMap.proj J : M.Cochain →ₗ[ℂ] M.Local J)) hx'
  rw [Submodule.map_iSup] at this
  refine SetLike.le_def.1 (iSup_le fun a => ?_) this
  rw [Submodule.map_iSup]
  refine iSup_le fun ha => Submodule.map_le_iff_le_comap.2 fun z hz => ?_
  exact le_iSup₂ (f := fun b (_ : b ≠ c * δ ^ J.card) => M.localWeight J b) (a * δ ^ J.card)
    (fun h => ha (mul_right_cancel h)) (hz.2 J)

end Monoid

section Group

variable [LinearOrder ι] [CommGroup Γ] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ} (M : WeightedModule χ δ)

omit [LinearOrder ι] in
theorem iSup_weightSpace : ⨆ c, M.weightSpace c = ⊤ :=
  eq_top_iff.2 <| M.iSup_weightVectors.symm.le.trans <| iSup_le fun c =>
    le_iSup_of_le c.toHomUnits fun _ hv s => hv s

/-- The weights of a localization span it. -/
theorem iSup_localWeight (J : Finset ι) : ⨆ c, M.localWeight J c = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨k, m, hx⟩ := exists_smul_pow_eq_toLocal M x
  have hm : m ∈ ⨆ c, M.weightSpace c := M.iSup_weightSpace ▸ Submodule.mem_top
  induction hm using Submodule.iSup_induction' generalizing x with
  | mem c m hm =>
    exact Submodule.mem_iSup_of_mem (c * (weightProd χ J ^ k)⁻¹)
      ⟨k, m, M.weightSpace_congr (fun s => by simp) hm, hx⟩
  | zero =>
    rw [show x = 0 from M.smul_pow_injective J k (by simpa using hx)]
    exact Submodule.zero_mem _
  | add m₁ m₂ _ _ h₁ h₂ =>
    obtain ⟨y, hy⟩ := M.exists_smul_pow_eq J k m₁
    rw [← add_sub_cancel y x]
    exact add_mem (h₁ y trivial hy)
      (h₂ (x - y) trivial (by rw [smul_sub, hx, hy, map_add, add_sub_cancel_left]))

theorem mem_iSup_graded [Fintype ι] {I : Finset ι} {y : M.Cochain}
    (hy : ∀ J ∉ cover I, y J = 0) : y ∈ ⨆ c, M.graded I c := by
  rw [← Finset.univ_sum_single y]
  refine Submodule.sum_mem _ fun J _ => ?_
  by_cases hJ : J ∈ cover I
  swap
  · rw [hy J hJ, Pi.single_zero]
    exact Submodule.zero_mem _
  generalize y J = u
  have h : u ∈ ⨆ c, M.localWeight J c := M.iSup_localWeight J ▸ Submodule.mem_top
  induction h using Submodule.iSup_induction' with
  | mem c v hv =>
    refine Submodule.mem_iSup_of_mem (c * (δ ^ J.card)⁻¹) ⟨fun K hK => ?_, fun K => ?_⟩
    · exact Pi.single_eq_of_ne (by rintro rfl; exact hK hJ) v
    · rcases eq_or_ne K J with rfl | h
      · rw [Pi.single_eq_same, weight_mul_inv_mul]
        exact hv
      · rw [Pi.single_eq_of_ne h]
        exact Submodule.zero_mem _
  | zero => simp
  | add v w _ _ hv hw =>
    rw [Pi.single_add]
    exact add_mem hv hw

/-- A cycle of a weight that is a boundary on a convex part of the cover is the boundary of a
cochain of that weight. -/
theorem exists_graded_primitive [Fintype ι] {I : Finset ι} {W : Set (Finset ι)} (hW : W ⊆ cover I)
    {c : Γ →* ℂˣ} {x : M.Cochain} (hx : x ∈ M.graded I c) (hxW : ∀ J ∉ W, x J = 0)
    {y : M.Cochain} (hy : ∀ J ∉ W, y J = 0)
    (hyx : ∀ J ∈ W, M.cochainDifferential y J = x J) :
    ∃ z ∈ M.graded I (c * δ), (∀ J ∉ W, z J = 0) ∧
      ∀ J ∈ W, M.cochainDifferential z J = x J := by
  let P : Module.End ℂ M.Cochain := (proj (R := MvPolynomial ι ℂ) W).restrictScalars ℂ
  have hP : ∀ {a z}, z ∈ M.graded I a → P z ∈ M.graded I a := by
    refine fun {a z} hz => ⟨fun J hJ => proj_apply_of_notMem fun h => hJ (hW h), fun J => ?_⟩
    by_cases hJ : J ∈ W
    · show proj (R := MvPolynomial ι ℂ) W z J ∈ _
      rw [proj_apply_of_mem hJ]
      exact hz.2 J
    · show proj (R := MvPolynomial ι ℂ) W z J ∈ _
      rw [proj_apply_of_notMem hJ]
      exact Submodule.zero_mem _
  let Q : Module.End ℂ M.Cochain := P * M.coverDifferential I * P
  have hQ : ∀ {a z}, z ∈ M.graded I (a * δ) → Q z ∈ M.graded I a := fun hz =>
    hP (M.coverDifferential_mem_graded I (hP hz))
  have hQy : ∀ {z : M.Cochain}, (∀ J ∉ W, z J = 0) → ∀ J ∈ W,
      Q z J = M.cochainDifferential z J := fun {z} hz J hJ => by
    show proj (R := MvPolynomial ι ℂ) W
      (proj (R := MvPolynomial ι ℂ) (cover I) (M.cochainDifferential (P z))) J = _
    rw [proj_apply_of_mem hJ, proj_apply_of_mem (hW hJ),
      show P z = z from proj_eq_self_iff.2 hz]
  have hQx : Q y = x := funext fun J => by
    by_cases hJ : J ∈ W
    · rw [hQy hy J hJ, hyx J hJ]
    · rw [hxW J hJ]
      exact proj_apply_of_notMem hJ
  have hmem := M.mem_iSup_graded fun J hJ => hy J fun h => hJ (hW h)
  rw [iSup_split_single (M.graded I) (c * δ)] at hmem
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hmem
  have hy₂' : Q y₂ ∈ ⨆ (a) (_ : a ≠ c), M.graded I a := by
    have hle : ⨆ (a) (_ : a ≠ c * δ), M.graded I a ≤
        (⨆ (a) (_ : a ≠ c), M.graded I a).comap Q := by
      refine iSup₂_le fun a ha z hz => ?_
      rw [← weight_mul_inv_mul a δ] at hz
      exact le_iSup₂ (f := fun b (_ : b ≠ c) => M.graded I b) (a * δ⁻¹)
        (fun h => ha (by rw [← h, weight_mul_inv_mul])) (hQ hz)
    exact hle hy₂
  have h0 : Q y₂ = 0 := by
    refine Submodule.disjoint_def.1 (M.iSupIndep_graded I c) _ ?_ hy₂'
    rw [← add_sub_cancel_left (Q y₁) (Q y₂), ← map_add, hQx]
    exact sub_mem hx (hQ hy₁)
  have hPy : ∀ J ∉ W, P y₁ J = 0 := fun J hJ => proj_apply_of_notMem hJ
  refine ⟨P y₁, hP hy₁, hPy, fun J hJ => ?_⟩
  rw [← hQy hPy J hJ, ← hQx, map_add, h0, add_zero]
  show P (M.coverDifferential I (P (P y₁))) J = _
  rw [show P (P y₁) = P y₁ from proj_eq_self_iff.2 hPy]
  rfl

end Group

end Weights

/-! ### Subcovers -/

section Subcover

variable {ι : Type} [LinearOrder ι] {Γ : Type*}

section Monoid

variable [CommMonoid Γ] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ} (M : WeightedModule χ δ)
  {I₀ I₁ : Finset ι}

theorem graded_mono (h : I₀ ⊆ I₁) (c : Γ →* ℂˣ) : M.graded I₀ c ≤ M.graded I₁ c :=
  fun _ hx => ⟨fun J hJ => hx.1 J fun h' => hJ ⟨h'.1, h'.2.trans h⟩, hx.2⟩

theorem proj_mem_graded {c : Γ →* ℂˣ} {x : M.Cochain} (hx : x ∈ M.graded I₁ c) :
    proj (R := MvPolynomial ι ℂ) (cover I₀) x ∈ M.graded I₀ c := by
  refine ⟨fun J hJ => proj_apply_of_notMem hJ, fun J => ?_⟩
  by_cases hJ : J ∈ cover I₀
  · rw [proj_apply_of_mem hJ]
    exact hx.2 J
  · rw [proj_apply_of_notMem hJ]
    exact Submodule.zero_mem _

theorem proj_coverDifferential (h : I₀ ⊆ I₁) {x : M.Cochain} (hx : ∀ J ∉ cover I₁, x J = 0) :
    proj (R := MvPolynomial ι ℂ) (cover I₀) (M.coverDifferential I₁ x) =
      M.coverDifferential I₀ (proj (R := MvPolynomial ι ℂ) (cover I₀) x) := by
  funext J
  by_cases hJ : J ∈ cover I₀
  swap
  · rw [proj_apply_of_notMem hJ, coverDifferential_apply, proj_apply_of_notMem hJ]
  rw [proj_apply_of_mem hJ, coverDifferential_apply, coverDifferential_apply,
    proj_apply_of_mem hJ, proj_apply_of_mem (show J ∈ cover I₁ from ⟨hJ.1, hJ.2.trans h⟩)]
  refine (differential_congr _ _ _ fun K hK => ?_).symm
  by_cases hK₀ : K ∈ cover I₀
  · exact proj_apply_of_mem hK₀
  · rw [proj_apply_of_notMem hK₀, hx K fun h' => hK₀ ⟨h'.1, hK.trans hJ.2⟩]

/-- The restriction to a subcover. -/
def coverRestriction (h : I₀ ⊆ I₁) (c : Γ →* ℂˣ) : M.Homology I₁ c →ₗ[ℂ] M.Homology I₀ c :=
  Submodule.mapQ _ _
    (((proj (R := MvPolynomial ι ℂ) (cover I₀)).restrictScalars ℂ).restrict fun x hx =>
      ⟨M.proj_mem_graded hx.1, by
        show M.coverDifferential I₀ (proj (R := MvPolynomial ι ℂ) (cover I₀) x) = 0
        rw [← M.proj_coverDifferential h hx.1.1,
          show M.coverDifferential I₁ x = 0 from hx.2, map_zero]⟩)
    fun x hx => by
      obtain ⟨z, hz, e⟩ := Submodule.mem_map.1 hx
      refine Submodule.mem_map.2 ⟨proj (R := MvPolynomial ι ℂ) (cover I₀) z,
        M.proj_mem_graded hz, ?_⟩
      rw [← M.proj_coverDifferential h hz.1, e]
      rfl

theorem coverRestriction_mk (h : I₀ ⊆ I₁) {c : Γ →* ℂˣ} (x : M.cycles I₁ c) :
    ∃ hx : proj (R := MvPolynomial ι ℂ) (cover I₀) (x : M.Cochain) ∈ M.cycles I₀ c,
      M.coverRestriction h c (M.homologyClass x) = M.homologyClass ⟨_, hx⟩ :=
  ⟨_, rfl⟩

end Monoid

variable [CommGroup Γ] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ} {M : WeightedModule χ δ}
  {I₀ I₁ : Finset ι} [Fintype ι]

/-- A subcover computes the same homology of each weight if the sets of indices that it misses
form an exact subquotient. -/
theorem coverRestriction_bijective_of_exactOn (hsq : M.differential * M.differential = 0)
    (h : I₀ ⊆ I₁) (hex : ExactOn (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal M.differential
      {J | J ⊆ I₁ ∧ ¬J ⊆ I₀}) (c : Γ →* ℂˣ) :
    Function.Bijective (M.coverRestriction h c) := by
  let W : Set (Finset ι) := {J | J ⊆ I₁ ∧ ¬J ⊆ I₀}
  have hW : W ⊆ cover I₁ := fun J hJ =>
    ⟨(Finset.not_subset.1 hJ.2).imp fun _ ha => ha.1, hJ.1⟩
  have hsquare : ∀ {z : M.Cochain}, (∀ J ∉ cover I₁, z J = 0) →
      M.coverDifferential I₁ (M.coverDifferential I₁ z) = 0 := fun {z} hz => funext fun J => by
    rw [coverDifferential_apply]
    by_cases hJ : J ∈ cover I₁
    · rw [proj_apply_of_mem hJ]
      exact differential_proj_differential _ _ hsq (ordConnected_cover I₁) hz hJ
    · exact proj_apply_of_notMem hJ
  have key : ∀ {a : Γ →* ℂˣ} {u : M.Cochain}, u ∈ M.graded I₁ a →
      M.coverDifferential I₁ u = 0 → proj (R := MvPolynomial ι ℂ) (cover I₀) u = 0 →
      ∃ w ∈ M.graded I₁ (a * δ), proj (R := MvPolynomial ι ℂ) (cover I₀) w = 0 ∧
        M.coverDifferential I₁ w = u := by
    intro a u hu hcyc hu0
    have huW : ∀ J ∉ W, u J = 0 := fun J hJ => by
      by_cases hJ₁ : J ∈ cover I₁
      · have := congrFun hu0 J
        rwa [proj_apply_of_mem
          (show J ∈ cover I₀ from ⟨hJ₁.1, by_contra fun h' => hJ ⟨hJ₁.2, h'⟩⟩)] at this
      · exact hu.1 J hJ₁
    obtain ⟨y, hy, hyu⟩ := hex u huW fun J hJ => by
      have := congrFun hcyc J
      rwa [coverDifferential_apply, proj_apply_of_mem (hW hJ)] at this
    obtain ⟨w, hw, hwW, hwu⟩ := M.exists_graded_primitive hW hu huW hy hyu
    refine ⟨w, hw, funext fun J => ?_, funext fun J => ?_⟩
    · by_cases hJ : J ∈ cover I₀
      · rw [proj_apply_of_mem hJ, hwW J fun h' => h'.2 hJ.2]
        rfl
      · exact proj_apply_of_notMem hJ
    · rw [coverDifferential_apply]
      by_cases hJ₁ : J ∈ cover I₁
      swap
      · rw [proj_apply_of_notMem hJ₁, hu.1 J hJ₁]
      rw [proj_apply_of_mem hJ₁]
      by_cases hJ : J ∈ W
      · exact hwu J hJ
      · rw [huW J hJ, show M.cochainDifferential w J = M.cochainDifferential 0 J from
          differential_congr _ _ _ fun K hK => hwW K fun hKW => hJ
            ⟨hJ₁.2, fun h' => hKW.2 (hK.trans h')⟩, map_zero, Pi.zero_apply]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    induction a using Submodule.Quotient.induction_on with
    | _ x =>
      obtain ⟨hx, e⟩ := M.coverRestriction_mk h x
      obtain ⟨z, hz, hzx⟩ := (M.homologyClass_eq_iff (y := 0)).1
        ((e.symm.trans ha).trans (Submodule.Quotient.mk_zero _).symm)
      simp only [ZeroMemClass.coe_zero, sub_zero] at hzx
      have hz₁ := M.graded_mono h _ hz
      obtain ⟨w, hw, -, hwx⟩ := key
        (u := (x : M.Cochain) - M.coverDifferential I₁ z)
        (sub_mem x.2.1 (M.coverDifferential_mem_graded I₁ hz₁))
        (by rw [map_sub, hsquare hz₁.1, show M.coverDifferential I₁ (x : M.Cochain) = 0 from x.2.2,
          sub_zero])
        (by rw [map_sub, M.proj_coverDifferential h hz₁.1, proj_eq_self_iff.2 hz.1, hzx, sub_self])
      rw [← Submodule.Quotient.mk_zero]
      refine M.homologyClass_eq_iff.2 ⟨z + w, add_mem hz₁ hw, ?_⟩
      rw [map_add, hwx]
      simp
  · intro a
    induction a using Submodule.Quotient.induction_on with
    | _ v =>
      have hv₁ := M.graded_mono h _ v.2.1
      obtain ⟨w, hw, hw0, hwv⟩ := key (a := c * δ⁻¹) (u := M.coverDifferential I₁ (v : M.Cochain))
        (M.coverDifferential_mem_graded I₁ (by rwa [weight_mul_inv_mul])) (hsquare hv₁.1)
        (by rw [M.proj_coverDifferential h hv₁.1, proj_eq_self_iff.2 v.2.1.1]; exact v.2.2)
      rw [weight_mul_inv_mul] at hw
      refine ⟨M.homologyClass ⟨v - w, sub_mem hv₁ hw, by
        show M.coverDifferential I₁ ((v : M.Cochain) - w) = 0
        rw [map_sub, hwv, sub_self]⟩, ?_⟩
      obtain ⟨hx, e⟩ := M.coverRestriction_mk h
        ⟨(v : M.Cochain) - w, sub_mem hv₁ hw, by
          show M.coverDifferential I₁ ((v : M.Cochain) - w) = 0
          rw [map_sub, hwv, sub_self]⟩
      refine e.trans (congrArg Submodule.Quotient.mk (Subtype.ext ?_))
      show proj (R := MvPolynomial ι ℂ) (cover I₀) ((v : M.Cochain) - w) = v
      rw [map_sub, hw0, sub_zero, proj_eq_self_iff.2 v.2.1.1]

variable {R' : Type*} [CommRing R'] [Module R' M.carrier] [SMulCommClass ℂ R' M.carrier]
  {g : ι → R'} {d : Module.End R' M.carrier} {S : Set R'}

omit [LinearOrder ι] [Fintype ι] in
theorem smulCommClass_index (hX : ∀ i (m : M.carrier), (X i : MvPolynomial ι ℂ) • m = g i • m) :
    SMulCommClass R' (MvPolynomial ι ℂ) M.carrier := by
  have := SMulCommClass.symm ℂ R' M.carrier
  refine ⟨fun r p m => ?_⟩
  induction p using MvPolynomial.induction_on generalizing m with
  | C a => rw [← algebraMap_eq, algebraMap_smul, algebraMap_smul, smul_comm]
  | add p q hp hq => rw [add_smul, add_smul, smul_add, hp, hq]
  | mul_X p i hp => rw [mul_smul, mul_smul, hX, hX, hp, smul_comm r (g i)]

omit [LinearOrder ι] [Fintype ι] [SMulCommClass ℂ R' M.carrier] in
theorem indexProd_pow_smul (hX : ∀ i (m : M.carrier), (X i : MvPolynomial ι ℂ) • m = g i • m)
    (J : Finset ι) (k : ℕ) (m : M.carrier) :
    indexProd J ^ k • m = (∏ i ∈ J, g i) ^ k • m := by
  classical
  have h1 : ∀ m : M.carrier, indexProd J • m = (∏ i ∈ J, g i) • m := by
    induction J using Finset.induction_on with
    | empty => simp [indexProd]
    | insert i J hi ih =>
      intro m
      rw [indexProd, Finset.prod_insert hi, Finset.prod_insert hi, mul_smul, mul_smul, hX, ih]
  induction k generalizing m with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, mul_smul, mul_smul, h1, ih]

/-- The sets of indices missed by a subcover form an exact subquotient, if the differential has a
leading term over a second ring whose null-homotopic scalars and members of the subcover have the
further members in the radical of their ideal. -/
theorem exactOn_of_leading (hX : ∀ i (m : M.carrier), (X i : MvPolynomial ι ℂ) • m = g i • m)
    (hd : d * d = 0) (hS : ∀ a ∈ S, ∃ h, d * h + h * d = a • 1)
    (G : OblomkovRozansky.CoverIndependence.ModuleGrading d)
    (hlead : ∀ i j, j ≤ i → ∀ m, G.π j (M.differential (G.π i m)) = G.π j (d (G.π i m)))
    (hsq : M.differential * M.differential = 0) (h : I₀ ⊆ I₁)
    (hrad : ∀ j ∈ I₁, g j ∈ (Ideal.span (S ∪ g '' I₀)).radical) :
    ExactOn (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal M.differential
      {J | J ⊆ I₁ ∧ ¬J ⊆ I₀} := by
  have := smulCommClass_index hX
  let scalar (J : Finset ι) : R' →+* Module.End (MvPolynomial ι ℂ) (M.Local J) :=
    { toFun := fun r => localEnd (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal J
        (Module.toModuleEnd (MvPolynomial ι ℂ) M.carrier r)
      map_one' := by rw [map_one, localEnd_one]
      map_mul' := fun r r' => by rw [map_mul, localEnd_mul]
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun r r' => by rw [map_add, map_add] }
  let (J : Finset ι) : Module R' (M.Local J) := Module.compHom _ (scalar J)
  let φ (J : Finset ι) : M.carrier →ₗ[R'] M.Local J :=
    { toFun := M.toLocal J
      map_add' := map_add _
      map_smul' := fun r m => by
        show M.toLocal J (r • m) = localEnd (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal J
          (Module.toModuleEnd (MvPolynomial ι ℂ) M.carrier r) (M.toLocal J m)
        rw [localEnd_apply]
        rfl }
  have hpow : ∀ (J : Finset ι) {K : Finset ι} (k : ℕ) (x : M.Local K),
      (∏ i ∈ J, g i) ^ k • x = indexProd J ^ k • x := by
    intro J K k x
    show localEnd (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal K
      (Module.toModuleEnd (MvPolynomial ι ℂ) M.carrier ((∏ i ∈ J, g i) ^ k)) x = _
    rw [show Module.toModuleEnd (MvPolynomial ι ℂ) M.carrier ((∏ i ∈ J, g i) ^ k) =
      indexProd J ^ k • (1 : Module.End (MvPolynomial ι ℂ) M.carrier) from
        LinearMap.ext fun m => (indexProd_pow_smul hX J k m).symm, map_smul, localEnd_one]
    rfl
  have (J : Finset ι) : IsLocalizedModule (Submonoid.powers (∏ i ∈ J, g i)) (φ J) := by
    refine ⟨?_, fun x => ?_, fun {x₁ x₂} hx => ?_⟩
    · rintro ⟨_, k, rfl⟩
      refine (Module.End.isUnit_iff _).2 ?_
      show Function.Bijective fun x : M.Local J => (∏ i ∈ J, g i) ^ k • x
      simp only [hpow]
      exact ⟨M.smul_pow_injective J k, ((Module.End.isUnit_iff _).1
        (IsLocalizedModule.map_units (M.toLocal J)
          (⟨_, k, rfl⟩ : Submonoid.powers (indexProd J)))).2⟩
    · obtain ⟨k, m, hm⟩ := exists_smul_pow_eq_toLocal M x
      exact ⟨⟨m, ⟨_, k, rfl⟩⟩, (hpow J k x).trans hm⟩
    · obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
        IsLocalizedModule.exists_of_eq (S := Submonoid.powers (indexProd J)) (f := M.toLocal J) hx
      refine ⟨⟨_, k, rfl⟩, ?_⟩
      show (∏ i ∈ J, g i) ^ k • x₁ = (∏ i ∈ J, g i) ^ k • x₂
      rw [← indexProd_pow_smul hX, ← indexProd_pow_smul hX]
      exact hk
  have hrestrict : ∀ {J K : Finset ι}, J ⊆ K → ∀ x : M.Local J,
      restrict (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal J K x = restrict g φ J K x := by
    intro J K hJK x
    obtain ⟨k, m, hm⟩ := exists_smul_pow_eq_toLocal M x
    refine ((Module.End.isUnit_iff _).1 (isUnit_prod_of_subset (fun i => (X i : MvPolynomial ι ℂ))
      M.toLocal hJK (⟨_, k, rfl⟩ : Submonoid.powers (indexProd J)))).1 ?_
    simp only [Module.algebraMap_end_apply]
    rw [← map_smul, hm, restrict_apply _ _ hJK]
    have hk : (∏ i ∈ J, g i) ^ k • x = φ J m := (hpow J k x).trans hm
    rw [← hpow J k (restrict g φ J K x), ← map_smul, hk, restrict_apply g φ hJK]
    rfl
  have hsign : ∀ (J : Finset ι) (n : ℕ) (x : M.Local J),
      (-1 : MvPolynomial ι ℂ) ^ n • x = (-1 : R') ^ n • x := fun J n x => by
    rcases n.even_or_odd with hn | hn
    · rw [hn.neg_one_pow, hn.neg_one_pow, one_smul, one_smul]
    · rw [hn.neg_one_pow, hn.neg_one_pow, neg_one_smul, neg_one_smul]
  let T : M.Cochain →+ M.Cochain := M.cochainDifferential.toAddMonoidHom
  have hT : OblomkovRozansky.CoverIndependence.IsPerturbation g φ G T := by
    refine ⟨fun x J hx => ?_, differential_differential _ _ hsq,
      fun i j hij x => funext fun J => ?_⟩
    · show M.cochainDifferential x J = 0
      rw [show M.cochainDifferential x J = M.cochainDifferential 0 J from
        differential_congr _ _ _ hx, map_zero, Pi.zero_apply]
    simp only [OblomkovRozansky.CoverIndependence.ModuleGrading.cochainπ_apply]
    show localEnd g φ J (G.π j) (M.cochainDifferential (G.cochainπ g φ i x) J) = _
    rw [LocalizedCech.differential_apply, LocalizedCech.differential_apply, map_add, map_add]
    congr 1
    · simp only [OblomkovRozansky.CoverIndependence.ModuleGrading.cochainπ_apply, hsign, map_smul]
      congr 1
      obtain ⟨k, m, hm⟩ := exists_smul_pow_eq_toLocal M (x J)
      refine M.smul_pow_injective J k ?_
      have hk : (∏ i ∈ J, g i) ^ k • x J = φ J m := (hpow J k (x J)).trans hm
      show indexProd J ^ k • _ = indexProd J ^ k • _
      rw [← hpow, ← map_smul, hpow, ← map_smul, ← hpow, ← map_smul, hk, localEnd_apply,
        show localEnd (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal J M.differential
          (φ J (G.π i m)) = φ J (M.differential (G.π i m)) from localEnd_apply _ _ _ _ _,
        localEnd_apply, ← hpow, ← map_smul, ← map_smul, ← map_smul, hk, localEnd_apply,
        localEnd_apply, localEnd_apply, hlead i j hij]
    · refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
      rw [LocalizedCech.sign, LocalizedCech.sign, hsign, hrestrict (J.erase_subset l)]
  intro x hx hcycle
  have hexW : ExactOn g φ d {J | J ⊆ I₁ ∧ ¬J ⊆ I₀} := by
    have := exactOn_not_subset g φ hd hS (I₀ := I₀) (B := I₁) hrad
    rwa [Finset.union_eq_right.2 h] at this
  obtain ⟨y, hy, hyx⟩ := OblomkovRozansky.CoverIndependence.exact_total hT
    (U := {J | J ⊆ I₁ ∧ ¬J ⊆ I₀})
    ⟨fun _ hA _ hC _ hK => ⟨hK.2.trans hC.1, fun h' => hA.2 (hK.1.trans h')⟩⟩ hexW
    (proj_eq_self_iff.2 hx) (funext fun J => by
      by_cases hJ : J ∈ {J : Finset ι | J ⊆ I₁ ∧ ¬J ⊆ I₀}
      · rw [proj_apply_of_mem hJ]
        exact hcycle J hJ
      · exact proj_apply_of_notMem hJ)
  refine ⟨y, proj_eq_self_iff.1 hy, fun J hJ => ?_⟩
  rw [← hyx, proj_apply_of_mem hJ]
  rfl

/-- **A subcover computes the same** homology of each weight, by restriction. -/
theorem coverRestriction_bijective
    (hX : ∀ i (m : M.carrier), (X i : MvPolynomial ι ℂ) • m = g i • m)
    (hd : d * d = 0) (hS : ∀ a ∈ S, ∃ h, d * h + h * d = a • 1)
    (G : OblomkovRozansky.CoverIndependence.ModuleGrading d)
    (hlead : ∀ i j, j ≤ i → ∀ m, G.π j (M.differential (G.π i m)) = G.π j (d (G.π i m)))
    (hsq : M.differential * M.differential = 0) (h : I₀ ⊆ I₁)
    (hrad : ∀ j ∈ I₁, g j ∈ (Ideal.span (S ∪ g '' I₀)).radical) (c : Γ →* ℂˣ) :
    Function.Bijective (M.coverRestriction h c) :=
  coverRestriction_bijective_of_exactOn hsq h
    (exactOn_of_leading hX hd hS G hlead hsq h hrad) c

/-- The homologies of a cover and of such a subcover. -/
theorem nonempty_subcover_homology_equiv
    (hX : ∀ i (m : M.carrier), (X i : MvPolynomial ι ℂ) • m = g i • m)
    (hd : d * d = 0) (hS : ∀ a ∈ S, ∃ h, d * h + h * d = a • 1)
    (G : OblomkovRozansky.CoverIndependence.ModuleGrading d)
    (hlead : ∀ i j, j ≤ i → ∀ m, G.π j (M.differential (G.π i m)) = G.π j (d (G.π i m)))
    (hsq : M.differential * M.differential = 0) (h : I₀ ⊆ I₁)
    (hrad : ∀ j ∈ I₁, g j ∈ (Ideal.span (S ∪ g '' I₀)).radical) (c : Γ →* ℂˣ) :
    Nonempty (M.Homology I₁ c ≃ₗ[ℂ] M.Homology I₀ c) :=
  ⟨LinearEquiv.ofBijective _ (coverRestriction_bijective hX hd hS G hlead hsq h hrad c)⟩

end Subcover

end LocalizedCech.WeightedModule

end
