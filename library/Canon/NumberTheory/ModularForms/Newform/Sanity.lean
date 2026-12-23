import Canon.NumberTheory.ModularForms.Newform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.ModularForms.QExpansion

open scoped MatrixGroups ModularForm Pointwise Real

open UpperHalfPlane CongruenceSubgroup ModularForm

noncomputable section

/-- `δ₁ = 1`: catches `δ_t` normalised by a sign or scalar (`-δ_t`, `(t 0; 0 t)`), which acts on
`ℍ` in the same way but changes the slash by `(-1)^k` or `t^{k-2}`.
Catalogue: nt-con-degeneracy-map-on-spaces-of-cusp-forms-2. -/
theorem ModularForm.degeneracyMatrix_one : degeneracyMatrix 1 = 1 :=
  Matrix.GeneralLinearGroup.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [degeneracyMatrix]

/-- `δ_t τ = tτ`: catches the transposed normalisation `(1 0; 0 t)`, which gives `τ ↦ τ/t`
(`f(q) ↦ f(q^{1/t})`).
Catalogue: nt-con-degeneracy-map-on-spaces-of-cusp-forms-2. -/
theorem ModularForm.degeneracyMatrix_smul (t : ℕ+) (τ : ℍ) :
    (((degeneracyMatrix t).map (Rat.castHom ℝ) • τ : ℍ) : ℂ) = t * τ := by
  rw [coe_smul_of_det_pos (by simp [degeneracyMatrix, Matrix.det_fin_two])]
  simp [num, denom, degeneracyMatrix]

/-- `slashLinear` is Mathlib's slash `f ↦ f ∣[k] g`: catches a slash renormalised by a power of
`det g` (Stein's `f|[g]_k` versus `det(g)^{k/2}`-normalised conventions).
Catalogue: nt-con-degeneracy-map-on-spaces-of-cusp-forms-2. -/
theorem ModularForm.coe_slashLinear {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    [Γ'.HasDetOne] (k : ℤ) (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val)
    (h : Γ' ≤ ConjAct.toConjAct g⁻¹ • Γ) (f : ModularForm Γ k) :
    ⇑(slashLinear k g hg h f) = ⇑f ∣[k] g :=
  rfl

/-- Slashing by the identity is the identity (`Γ' ≤ Γ`): catches a spurious scalar factor.
Catalogue: nt-con-degeneracy-map-on-spaces-of-cusp-forms-2. -/
theorem ModularForm.coe_slashLinear_one {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    [Γ'.HasDetOne] (k : ℤ) (h : Γ' ≤ ConjAct.toConjAct (1 : GL (Fin 2) ℝ)⁻¹ • Γ)
    (f : ModularForm Γ k) : ⇑(slashLinear k 1 (by simp) h f) = ⇑f :=
  (coe_slashLinear k 1 _ h f).trans (SlashAction.slash_one k ⇑f)

/-- `α_t f (τ) = f(tτ)`, i.e. `f(q) ↦ f(q^t)` (Stein (9.2.1)): catches a missing or inverted
normalisation `t^{1-k}` (`f ∣[k] δ_t = t^{k-1} f(tτ)`) and a sign in `δ_t` for odd `k`.
Catalogue: nt-con-degeneracy-map-on-spaces-of-cusp-forms-2. -/
theorem ModularForm.degeneracyAlpha_apply {M N t : ℕ+} (ht : (M : ℕ) * t ∣ N) {k : ℤ}
    (f : ModularForm (Gamma1 M) k) (τ τ' : ℍ) (hτ : (τ' : ℂ) = t * τ) :
    degeneracyAlpha M N t ht k f τ = f τ' := by
  set g : GL (Fin 2) ℝ := (degeneracyMatrix t).map (Rat.castHom ℝ)
  have ht0 : (0 : ℝ) < t := by exact_mod_cast t.pos
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  have hdet : g.det.val = t := by simp [g, degeneracyMatrix, Matrix.det_fin_two]
  have hσ : ∀ z, σ g z = z := fun z ↦ by simp [σ, hdet, ht0]
  have hgτ : g • τ = τ' := UpperHalfPlane.ext (by rw [degeneracyMatrix_smul, hτ])
  have hden : denom g τ = 1 := by simp [denom, g, degeneracyMatrix]
  change (t : ℂ) ^ (1 - k) * (⇑f ∣[k] g) τ = f τ'
  rw [ModularForm.slash_apply, hσ, hgτ, hden, hdet, abs_of_pos ht0, one_zpow, mul_one]
  push_cast
  rw [show (t : ℂ) ^ (1 - k) = ((t : ℂ) ^ (k - 1))⁻¹ by rw [← zpow_neg, neg_sub]]
  field_simp [zpow_ne_zero (k - 1) htC]

/-- `α₁ : M_k(Γ₁(N)) → M_k(Γ₁(N))` is the identity.
Catalogue: nt-con-degeneracy-map-on-spaces-of-cusp-forms-2. -/
theorem ModularForm.degeneracyAlpha_self_one (N : ℕ+) (h : (N : ℕ) * (1 : ℕ+) ∣ N) (k : ℤ)
    (f : ModularForm (Gamma1 N) k) : degeneracyAlpha N N 1 h k f = f := by
  ext τ
  exact degeneracyAlpha_apply h f τ τ (by simp)

/-- `α_t` maps `S_k(Γ₁(M))` into `S_k(Γ₁(N))` (the source's statement is on cusp forms): catches a
map that leaves the cusp forms, e.g. one adding a constant or slashing by a matrix that moves the
cusps of `Γ₁(N)` off those of `Γ₁(M)`.
Catalogue: nt-con-degeneracy-map-on-spaces-of-cusp-forms-2. -/
theorem ModularForm.degeneracyAlpha_mem_cuspFormSubmodule {M N t : ℕ+} (ht : (M : ℕ) * t ∣ N)
    {k : ℤ} {f : ModularForm (Gamma1 M) k} (hf : f ∈ cuspFormSubmodule (Gamma1 M) k) :
    degeneracyAlpha M N t ht k f ∈ cuspFormSubmodule (Gamma1 N) k := by
  set δ : GL (Fin 2) ℝ := (degeneracyMatrix t).map (Rat.castHom ℝ)
  rw [mem_cuspFormSubmodule_iff, isCuspForm_iff] at hf ⊢
  intro c hc
  have := Subgroup.IsArithmetic.conj (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) (degeneracyMatrix t)
  have hc' : IsCusp (δ • c) (Gamma1 M) := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Gamma1 M : Subgroup (GL (Fin 2) ℝ)),
      ← Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
        (ConjAct.toConjAct δ • (Gamma1 N : Subgroup (GL (Fin 2) ℝ)))]
    exact hc.smul _
  have h1 := hf hc'
  rw [OnePoint.IsZeroAt.smul_iff] at h1
  have hcoe : ⇑(degeneracyAlpha M N t ht k f) = (t : ℂ) ^ (1 - k) • (⇑f ∣[k] δ) := rfl
  rw [hcoe]
  intro g hg
  rw [ModularForm.smul_slash]
  exact Filter.ZeroAtFilter.smul _ (h1 g hg)

private theorem mem_univ_ofFinite {α : Type*} {i : Finite α} (a : α) :
    a ∈ @Finset.univ α (@Fintype.ofFinite α i) :=
  @Finset.mem_univ α (@Fintype.ofFinite α i) a

/-- `β₁ : M_k(Γ₁(N)) → M_k(Γ₁(N))` (`M = N`, `t = 1`) is the identity: one coset, no twist.
Catches a sign or a spurious scalar in `β_t`, or a sum over the wrong coset space.
Catalogue: nt-con-degeneracy-map-on-spaces-of-cusp-forms-3. -/
theorem ModularForm.degeneracyBeta_self_one (N : ℕ+) (k : ℤ) (f : ModularForm (Gamma1 N) k) :
    degeneracyBeta N N 1 k f = f := by
  have hδ : (degeneracyMatrix 1).map (Rat.castHom ℝ) = 1 := by
    rw [degeneracyMatrix_one, map_one]
  ext τ
  simp only [degeneracyBeta, LinearMap.coe_mk, AddHom.coe_mk, ModularForm.coe_trace,
    Finset.sum_apply]
  rw [Finset.sum_eq_single (QuotientGroup.mk 1)]
  · refine (congrFun (SlashInvariantForm.quotientFunc_mk _ 1) τ).trans ?_
    simp only [OneMemClass.coe_one, inv_one, SlashAction.slash_one]
    refine (congrFun (ModularForm.coe_translate f _) τ).trans ?_
    rw [hδ, inv_one, SlashAction.slash_one]
  · intro q _ hq
    refine absurd ?_ hq
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simp [hδ]
  · exact fun h ↦ (h (mem_univ_ofFinite _)).elim

/-- `β_t` maps `S_k(Γ₁(N))` into `S_k(Γ₁(M))`: catches a `β_t` that leaves the cusp forms (a trace
over a non-finite-index or wrong group, or an added constant term).
Catalogue: nt-con-degeneracy-map-on-spaces-of-cusp-forms-3. -/
theorem ModularForm.degeneracyBeta_mem_cuspFormSubmodule (M N t : ℕ+) {k : ℤ}
    {f : ModularForm (Gamma1 N) k} (hf : f ∈ cuspFormSubmodule (Gamma1 N) k) :
    degeneracyBeta M N t k f ∈ cuspFormSubmodule (Gamma1 M) k := by
  obtain ⟨g, rfl⟩ := hf
  set δ : GL (Fin 2) ℝ := (degeneracyMatrix t).map (Rat.castHom ℝ)
  have : (ConjAct.toConjAct δ⁻¹⁻¹ • (Gamma1 N : Subgroup (GL (Fin 2) ℝ))).IsFiniteRelIndex
      (Gamma1 M) := by
    rw [inv_inv]
    have h1 := (Subgroup.IsArithmetic.conj (Gamma1 N : Subgroup (GL (Fin 2) ℝ))
      (degeneracyMatrix t)).is_commensurable
    have h2 := (inferInstance : (Gamma1 M : Subgroup (GL (Fin 2) ℝ)).IsArithmetic).is_commensurable
    exact ⟨(h1.trans h2.symm).1⟩
  refine ⟨CuspForm.trace _ (CuspForm.translate g δ⁻¹), ?_⟩
  ext τ
  rfl

/-- `β_t ∘ α_t` is a nonzero scalar on `M_k(Γ₁(M))` for every `t` with `Mt ∣ N` (in particular
`t > 1`), namely `t^{1-k} [Γ₁(M) : δ_t Γ₁(N) δ_t⁻¹ ∩ Γ₁(M)]`: catches `β_t` slashing by `δ_t` in
place of `δ_t⁻¹` (then `β_t ∘ α_t f` is a trace of `f(t²τ)`, not a multiple of `f`) and a trace
over the wrong coset space.
Catalogue: nt-con-degeneracy-map-on-spaces-of-cusp-forms-3. -/
theorem ModularForm.degeneracyBeta_comp_degeneracyAlpha {M N t : ℕ+} (ht : (M : ℕ) * t ∣ N)
    (k : ℤ) : ∃ c : ℂ, c ≠ 0 ∧
      (degeneracyBeta M N t k).comp (degeneracyAlpha M N t ht k) = c • LinearMap.id := by
  set δ : GL (Fin 2) ℝ := (degeneracyMatrix t).map (Rat.castHom ℝ) with hδ
  set 𝒢 : Subgroup (GL (Fin 2) ℝ) := ConjAct.toConjAct δ⁻¹⁻¹ • (Gamma1 N : Subgroup (GL (Fin 2) ℝ))
  set ℋ : Subgroup (GL (Fin 2) ℝ) := Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (Gamma1 M)
  have hfin : 𝒢.IsFiniteRelIndex ℋ := by
    simp only [𝒢, inv_inv]
    have h1 := (Subgroup.IsArithmetic.conj (Gamma1 N : Subgroup (GL (Fin 2) ℝ))
      (degeneracyMatrix t)).is_commensurable
    have h2 := (inferInstance : (Gamma1 M : Subgroup (GL (Fin 2) ℝ)).IsArithmetic).is_commensurable
    exact ⟨(h1.trans h2.symm).1⟩
  have hcard : 0 < Nat.card (ℋ ⧸ 𝒢.subgroupOf ℋ) := Nat.card_pos
  have ht0 : (0 : ℝ) < t := by exact_mod_cast t.pos
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  have hdet : δ.det.val = t := by
    simp [δ, degeneracyMatrix, Matrix.det_fin_two]
  have hσ : ∀ z, σ δ⁻¹ z = z := fun z ↦ by
    simp [σ, hdet, ht0]
  refine ⟨(Nat.card (ℋ ⧸ 𝒢.subgroupOf ℋ) : ℂ) * (t : ℂ) ^ (1 - k),
    mul_ne_zero (by exact_mod_cast hcard.ne') (zpow_ne_zero _ htC), ?_⟩
  refine LinearMap.ext fun f ↦ ?_
  ext τ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, degeneracyBeta,
    LinearMap.coe_mk, AddHom.coe_mk, ModularForm.coe_trace, Finset.sum_apply]
  have hterm : ∀ q : ℋ ⧸ 𝒢.subgroupOf ℋ, SlashInvariantForm.quotientFunc
      (translate (degeneracyAlpha M N t ht k f) δ⁻¹) q τ = (t : ℂ) ^ (1 - k) * f τ := by
    intro q
    induction q using Quotient.inductionOn with
    | h r =>
      obtain ⟨γ, -, hγ⟩ := Subgroup.mem_map.mp r.2
      have hr : σ r.val⁻¹ = σ 1 := by
        rw [← hγ]
        simp [σ]
      change ((⇑(translate (degeneracyAlpha M N t ht k f) δ⁻¹)) ∣[k] r.val⁻¹) τ = _
      rw [ModularForm.coe_translate]
      change ((((t : ℂ) ^ (1 - k) • (⇑f ∣[k] δ)) ∣[k] δ⁻¹) ∣[k] r.val⁻¹) τ = _
      rw [ModularForm.smul_slash, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one,
        ModularForm.smul_slash, SlashInvariantFormClass.slash_action_eq f _ (inv_mem r.2), hσ, hr]
      simp
  let := Fintype.ofFinite (ℋ ⧸ 𝒢.subgroupOf ℋ)
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_const, Finset.card_univ,
    Fintype.card_eq_nat_card]
  simp [smul_eq_mul, mul_assoc]

private theorem eq_one_of_mul_dvd_pnat_one {M t : ℕ+} (ht : (M : ℕ) * t ∣ (1 : ℕ+)) : M = 1 :=
  (by simpa using ht : M = 1 ∧ t = 1).1

/-- `S_k(Γ₁(1))^old = 0`: catches a sum over all divisors `M` of `N` (`M = N`, `t = 1` makes
everything old) and an intersection in place of the sum.
Catalogue: nt-def-old-subspace. -/
theorem ModularForm.oldSubspace_one (k : ℤ) : oldSubspace 1 k = ⊥ := by
  simp only [oldSubspace, iSup_eq_bot]
  intro M t ht hM
  exact absurd (eq_one_of_mul_dvd_pnat_one ht) hM

/-- `α_t(S_k(Γ₁(M))) ⊆ S_k(Γ₁(N))^old` for `M` a proper divisor of `N`, `t ∣ N/M`.
Catalogue: nt-def-old-subspace. -/
theorem ModularForm.map_degeneracyAlpha_le_oldSubspace {M N t : ℕ+} (ht : (M : ℕ) * t ∣ N)
    (hM : M ≠ N) (k : ℤ) :
    (cuspFormSubmodule (Gamma1 M) k).map (degeneracyAlpha M N t ht k) ≤ oldSubspace N k :=
  le_iSup_of_le M <| le_iSup_of_le t <| le_iSup_of_le ht <| le_iSup_of_le hM le_rfl

/-- `S_k(Γ₁(N))^old ⊆ S_k(Γ₁(N))`: catches an old subspace built from the images of all of
`M_k(Γ₁(M))` (which contain non-cuspidal forms such as the constant `1` in weight `0`).
Catalogue: nt-def-old-subspace. -/
theorem ModularForm.oldSubspace_le_cuspFormSubmodule (N : ℕ+) (k : ℤ) :
    oldSubspace N k ≤ cuspFormSubmodule (Gamma1 N) k :=
  iSup_le fun M ↦ iSup_le fun t ↦ iSup_le fun ht ↦ iSup_le fun _ ↦ by
    rintro _ ⟨f, hf, rfl⟩
    exact degeneracyAlpha_mem_cuspFormSubmodule ht hf

/-- `S_k(Γ₁(1))^new = S_k(SL(2, ℤ))`: catches kernels of `β_t` taken also for `M = N` (`β₁` is the
identity, so everything would be killed) and a missing restriction to cusp forms.
Catalogue: nt-def-new-subspace-2. -/
theorem ModularForm.newSubspace_one (k : ℤ) :
    newSubspace 1 k = cuspFormSubmodule (Gamma1 (1 : ℕ+)) k := by
  refine inf_eq_left.mpr (le_iInf fun M ↦ le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun hM ↦ ?_)
  exact absurd (eq_one_of_mul_dvd_pnat_one ht) hM

/-- The new subspace is not all of `M₀(Γ₁(1))`: the constant `1` is not new. Catches a new subspace
cut out of `M_k` rather than `S_k`.
Catalogue: nt-def-new-subspace-2. -/
theorem ModularForm.newSubspace_one_zero_ne_top : newSubspace 1 0 ≠ ⊤ := by
  rw [newSubspace_one]
  intro h
  have hmem : (1 : ModularForm (Gamma1 (1 : ℕ+)) 0) ∈ cuspFormSubmodule _ 0 := by
    rw [h]; exact Submodule.mem_top
  obtain ⟨g, hg⟩ := LinearMap.mem_range.mp hmem
  have h1 : (1 : ℝ) ∈ (Gamma1 ((1 : ℕ+) : ℕ) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have h0 := CuspFormClass.qExpansion_coeff_zero g one_pos h1
  have hg' : ⇑g = (1 : ℍ → ℂ) := by
    ext τ
    exact congrArg (fun f : ModularForm _ 0 ↦ f τ) hg
  rw [hg', qExpansion_one] at h0
  simp at h0

/-- An oldform `α_t f`, `f ≠ 0`, is not new, since `β_t(α_t f) = c f` with `c ≠ 0`. A test at
level `N > 1`: catches a new subspace without the clause `⋂ ker β_t` (all of `S_k(Γ₁(N))`).
Catalogue: nt-def-new-subspace-2. -/
theorem ModularForm.degeneracyAlpha_not_mem_newSubspace {M N t : ℕ+} (ht : (M : ℕ) * t ∣ N)
    (hM : M ≠ N) {k : ℤ} {f : ModularForm (Gamma1 M) k} (hf0 : f ≠ 0) :
    degeneracyAlpha M N t ht k f ∉ newSubspace N k := by
  intro h
  obtain ⟨c, hc, hcomp⟩ := degeneracyBeta_comp_degeneracyAlpha ht k
  have hker := (Submodule.mem_inf.mp h).2
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hker
  have h1 := hker M t ht hM
  have h2 := LinearMap.congr_fun hcomp f
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h2
  rw [h2] at h1
  exact hf0 ((smul_eq_zero.mp h1).resolve_left hc)

/-- `0` is not a newform: catches a definition without the normalisation `a₁ = 1` (the zero form is
new, has every character and is an eigenvector of every `Tₙ`).
Catalogue: nt-def-newform. -/
theorem ModularForm.not_isNewform_zero (N : ℕ+) (k : ℤ) :
    ¬ IsNewform (0 : ModularForm (Gamma1 N) k) := by
  rintro ⟨-, -, h⟩
  simp [qExpansion_zero] at h

/-- A newform is a cusp form: catches a newform drawn from `M_k` rather than `S_k^new`.
Catalogue: nt-def-newform. -/
theorem ModularForm.IsNewform.mem_cuspFormSubmodule {N : ℕ+} {k : ℤ}
    {f : ModularForm (Gamma1 N) k} (hf : IsNewform f) : f ∈ cuspFormSubmodule (Gamma1 N) k :=
  (Submodule.mem_inf.mp hf.1).1

/-- The constant `1` in weight `0` is not a newform: its `q`-expansion is `1`, so `a₁ = 0`.
Catches a normalisation on the constant term (`a₀ = 1`) in place of `a₁ = 1`.
Catalogue: nt-def-newform. -/
theorem ModularForm.not_isNewform_one (N : ℕ+) :
    ¬ IsNewform (1 : ModularForm (Gamma1 N) 0) := by
  rintro ⟨-, -, h⟩
  rw [ModularForm.qExpansion_one] at h
  simp at h

/-- `w_N = (0 -1; N 0)`: catches the opposite sign `(0 1; -N 0)` and the transpose `(0 N; -1 0)`.
Catalogue: nt-def-atkin-lehner-involution-2. -/
theorem ModularForm.atkinLehnerMatrix_apply (N : ℕ+) :
    ((atkinLehnerMatrix N : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = !![0, -1; (N : ℚ), 0] :=
  rfl

/-- `W_N² = (-1)^k` (Stein §10.5): catches any other power of `N` in the normalisation
`N^{(2-k)/2}` (e.g. `N^{(k-2)/2}`, `N^{-k/2}`) and a slash by `w_N` without the determinant factor.
Catalogue: nt-def-atkin-lehner-involution-2. -/
theorem ModularForm.atkinLehner_atkinLehner (N : ℕ+) (k : ℤ) (f : ModularForm (Gamma1 N) k) :
    atkinLehner N k (atkinLehner N k f) = (-1 : ℂ) ^ k • f := by
  set w : GL (Fin 2) ℝ := (atkinLehnerMatrix N).map (Rat.castHom ℝ)
  set c : ℂ := (((N : ℝ) ^ ((2 - k : ℝ) / 2) : ℝ) : ℂ) with hc
  have hN : (0 : ℝ) < N := by exact_mod_cast N.pos
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast N.ne_zero
  have hA : ∀ g : ModularForm (Gamma1 N) k, ⇑(atkinLehner N k g) = c • (⇑g ∣[k] w) :=
    fun _ ↦ rfl
  have hwdet : w.det.val = N := by simp [w, atkinLehnerMatrix, Matrix.det_fin_two]
  have hσ : ∀ z, σ w z = z := fun z ↦ by simp [σ, hwdet, hN]
  set D : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-(N : ℝ), 0; 0, -(N : ℝ)]
    (by simp [Matrix.det_fin_two_of, hN.ne'])
  have hww : w * w = D := Matrix.GeneralLinearGroup.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [w, D, atkinLehnerMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  have hDdet : D.det.val = (N : ℝ) ^ 2 := by simp [D, Matrix.det_fin_two_of, sq]
  have hσD : ∀ z, σ D z = z := fun z ↦ by simp [σ, hDdet, hN2]
  have hcc : c * c = (N : ℂ) ^ (2 - k) := by
    rw [hc, ← Complex.ofReal_mul, ← Real.rpow_add hN,
      show (2 - k : ℝ) / 2 + (2 - k : ℝ) / 2 = ((2 - k : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast]
    push_cast; ring
  have hm1 : (-1 : ℂ) ^ (-k) = (-1) ^ k := by rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  apply DFunLike.coe_injective
  rw [hA, hA, ModularForm.smul_slash, hσ, smul_smul, ← SlashAction.slash_mul, hww,
    FunLike.coe_smul, hcc]
  ext τ
  have hDτ : D • τ = τ := UpperHalfPlane.ext <| by
    rw [coe_smul_of_det_pos (hDdet ▸ hN2)]
    simp [num, denom, D]
  have hden : denom D τ = -(N : ℂ) := by simp [denom, D]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [ModularForm.slash_apply, hσD, hDτ, hden, hDdet, abs_of_pos hN2]
  push_cast
  rw [neg_eq_neg_one_mul (N : ℂ), mul_zpow, hm1, ← zpow_natCast, ← zpow_mul]
  have hpow : (N : ℂ) ^ (2 - k) * (N : ℂ) ^ (((2 : ℕ) : ℤ) * (k - 1)) * (N : ℂ) ^ (-k) = 1 := by
    rw [← zpow_add₀ hNC, ← zpow_add₀ hNC,
      show 2 - k + ((2 : ℕ) : ℤ) * (k - 1) + -k = 0 by push_cast; ring, zpow_zero]
  linear_combination (-1 : ℂ) ^ k * f τ * hpow

/-- `W₁ = id`: at level `1`, `w₁ = (0 -1; 1 0) = S ∈ SL(2, ℤ)` and the scalar `1^{(2-k)/2}` is `1`.
The degenerate case; catches a normalising scalar that is not `1` at `N = 1` (a sign, a factor
`2`, `(2N)^{(2-k)/2}`) and a `w_N` whose level-`1` case is not in `Γ₁(1) = SL(2, ℤ)`.
Catalogue: nt-def-atkin-lehner-involution-2. -/
theorem ModularForm.atkinLehner_one (k : ℤ) (f : ModularForm (Gamma1 (1 : ℕ+)) k) :
    atkinLehner 1 k f = f := by
  set w : GL (Fin 2) ℝ := (atkinLehnerMatrix 1).map (Rat.castHom ℝ)
  have : Subsingleton (ZMod ((1 : ℕ+) : ℕ)) := ZMod.subsingleton_iff.mpr rfl
  have hmem : w ∈ (Gamma1 ((1 : ℕ+) : ℕ) : Subgroup (GL (Fin 2) ℝ)) := by
    refine ⟨ModularGroup.S, (Gamma1_mem _ _).2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩, Matrix.GeneralLinearGroup.ext fun i j ↦ ?_⟩
    change ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℝ)) i j = _
    fin_cases i <;> fin_cases j <;> simp [w, ModularGroup.S, atkinLehnerMatrix]
  have hc : (((((1 : ℕ+) : ℕ) : ℝ) ^ ((2 - k : ℝ) / 2) : ℝ) : ℂ) = 1 := by simp
  apply DFunLike.coe_injective
  change (((((1 : ℕ+) : ℕ) : ℝ) ^ ((2 - k : ℝ) / 2) : ℝ) : ℂ) • (⇑f ∣[k] w) = ⇑f
  rw [hc, one_smul, SlashInvariantFormClass.slash_action_eq f w hmem]

/-- `V_f ⊆ S_k(Γ₁(N))`: catches a span of all forms with conjugate coefficients (for `f = 1` in
weight `0` that contains the non-cuspidal constant `1`).
Catalogue: nt-def-vf-the-span-of-the-galois-conjugates-of-a-newform. -/
theorem ModularForm.galoisConjugateSpan_le_cuspFormSubmodule {N : ℕ+} {k : ℤ}
    (f : ModularForm (Gamma1 N) k) : galoisConjugateSpan f ≤ cuspFormSubmodule (Gamma1 N) k :=
  Submodule.span_le.mpr fun _ hg ↦ hg.1

/-- A cusp form lies in its own `V_f` (`τ = id`): catches a span of the other conjugates only, or
of conjugates under a subgroup not containing the identity.
Catalogue: nt-def-vf-the-span-of-the-galois-conjugates-of-a-newform. -/
theorem ModularForm.mem_galoisConjugateSpan_self {N : ℕ+} {k : ℤ} {f : ModularForm (Gamma1 N) k}
    (hf : f ∈ cuspFormSubmodule (Gamma1 N) k) : f ∈ galoisConjugateSpan f :=
  Submodule.subset_span ⟨hf, RingEquiv.refl ℂ, fun _ ↦ rfl⟩

/-- `V_0 = 0`: the conjugates of `0` have all `aₙ = τ(0) = 0`, hence are `0` (injectivity of the
`q`-expansion). The degenerate case; catches a span of all cusp forms (no coefficient condition).
Catalogue: nt-def-vf-the-span-of-the-galois-conjugates-of-a-newform. -/
theorem ModularForm.galoisConjugateSpan_zero (N : ℕ+) (k : ℤ) :
    galoisConjugateSpan (0 : ModularForm (Gamma1 N) k) = ⊥ := by
  rw [galoisConjugateSpan, Submodule.span_eq_bot]
  rintro g ⟨-, τ, hτ⟩
  have h1 : (1 : ℝ) ∈ (Gamma1 (N : ℕ) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  refine (ModularForm.qExpansion_eq_zero_iff one_pos h1 g).mp (PowerSeries.ext fun n ↦ ?_)
  rw [hτ n, FunLike.coe_zero, qExpansion_zero]
  simp

/-- For a cusp form `f` with rational `aₙ`, `V_f = ℂ f`: every automorphism of `ℂ` fixes `ℚ`, so
each conjugate has the `q`-expansion of `f` and equals `f`. Tests the conjugation clause: catches
a span of all cusp forms (clause dropped) and a clause weaker than `aₙ(g) = τ(aₙ(f))` for all `n`
(e.g. only for prime `n`).
Catalogue: nt-def-vf-the-span-of-the-galois-conjugates-of-a-newform. -/
theorem ModularForm.galoisConjugateSpan_eq_span_singleton_of_rat {N : ℕ+} {k : ℤ}
    {f : ModularForm (Gamma1 N) k} (hf : f ∈ cuspFormSubmodule (Gamma1 N) k)
    (hrat : ∀ n, ∃ q : ℚ, (qExpansion 1 f).coeff n = q) :
    galoisConjugateSpan f = ℂ ∙ f := by
  have h1 : (1 : ℝ) ∈ (Gamma1 (N : ℕ) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  rw [galoisConjugateSpan]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, τ, hτ⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hf, RingEquiv.refl ℂ, fun _ ↦ rfl⟩⟩
  rw [← sub_eq_zero, ← ModularForm.qExpansion_eq_zero_iff one_pos h1, FunLike.coe_sub,
    ModularForm.qExpansion_sub one_pos h1]
  refine PowerSeries.ext fun n ↦ ?_
  obtain ⟨q, hq⟩ := hrat n
  rw [map_sub, hτ n, hq, map_ratCast, sub_self, map_zero]

/-- `Λ(2) = N^{1} (2π)^{-2} Γ(2) L(2) = N L(2) / (4π²)`: catches `N^s` for `N^{s/2}`, `(2π)^s` for
`(2π)^{-s}`, and `(2π)^{-s/2}` (the `Γ_ℝ` convention).
Catalogue: nt-def-root-number. -/
theorem LSeries.completedOfConductor_two (N : ℕ+) (L : ℂ → ℂ) :
    completedOfConductor N L 2 = N * L 2 / (4 * (π : ℂ) ^ 2) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΓ : Complex.Gamma 2 = 1 := by
    rw [show (2 : ℂ) = (1 : ℕ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
    simp
  rw [completedOfConductor, show (2 : ℂ) / 2 = 1 by norm_num, Complex.cpow_one,
    Complex.cpow_neg, Complex.cpow_ofNat, hΓ]
  field_simp
  ring

/-- A test `L`: `L(s) = (s - 1)² / (N^{s/2} (2π)^{-s} Γ(s))`, so `Λ(s) = (s - 1)²` off the poles. -/
def LSeries.symmetricTestL (N : ℕ+) (s : ℂ) : ℂ :=
  (s - 1) ^ 2 / ((N : ℂ) ^ (s / 2) * (2 * π : ℂ) ^ (-s) * Complex.Gamma s)

/-- `Λ(s) = (s - 1)²` is symmetric under `s ↦ 2 - s`, so has root number `1`: catches the centre
`s ↦ 1 - s` (where `(s - 1)²` is not symmetric) and a sign flip in the functional equation.
Catalogue: nt-def-root-number. -/
theorem LSeries.isRootNumber_symmetricTestL (N : ℕ+) : IsRootNumber N (symmetricTestL N) 1 := by
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast N.ne_zero
  have h2π : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have key : ∀ z : ℂ, (∀ n : ℕ, z ≠ -n) →
      completedOfConductor N (symmetricTestL N) z = (z - 1) ^ 2 := by
    intro z hz
    have h1 : (N : ℂ) ^ (z / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ hNC h.1
    have h2 : (2 * π : ℂ) ^ (-z) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ h2π h.1
    have h3 := Complex.Gamma_ne_zero hz
    rw [completedOfConductor, symmetricTestL]
    field_simp
  refine ⟨Or.inl rfl, fun s hs ↦ ?_⟩
  rw [key s fun n ↦ (hs n).1, key (2 - s) fun n ↦ (hs n).2]
  push_cast
  ring

/-- `0` is not a root number, even of `L = 0` (where `Λ = 0` satisfies every functional equation):
catches a definition without `ε ∈ {±1}`.
Catalogue: nt-def-root-number. -/
theorem LSeries.not_isRootNumber_zero (N : ℕ+) (L : ℂ → ℂ) : ¬ IsRootNumber N L 0 := by
  rintro ⟨h | h, -⟩ <;> norm_num at h
