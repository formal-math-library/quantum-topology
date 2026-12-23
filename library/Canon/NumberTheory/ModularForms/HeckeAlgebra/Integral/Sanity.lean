import Canon.NumberTheory.ModularForms.HeckeAlgebra.Integral
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

open scoped MatrixGroups ModularForm Pointwise TensorProduct

open UpperHalfPlane CongruenceSubgroup ConjAct Matrix.SpecialLinearGroup

noncomputable section

namespace CuspForm

/-- `Γ₁(1) ≤ SL(2, ℤ)` inside `GL(2, ℝ)`. -/
theorem gamma1_one_le_SL : (Gamma1 1 : Subgroup (GL (Fin 2) ℝ)) ≤ 𝒮ℒ := by
  rintro _ ⟨γ, -, rfl⟩
  exact MonoidHom.mem_range.2 ⟨γ, rfl⟩

/-- `SL(2, ℤ) ≤ Γ₀(1)` inside `GL(2, ℝ)`. -/
theorem SL_le_gamma0_one : 𝒮ℒ ≤ (Gamma0 1 : Subgroup (GL (Fin 2) ℝ)) := by
  rintro _ ⟨γ, rfl⟩
  exact ⟨γ, Gamma0_mem.2 (Subsingleton.elim _ _), rfl⟩

/-- `Δ ≠ 0` as a cusp form. -/
theorem discriminant_ne_zero_cuspForm : discriminant ≠ 0 := fun h ↦ by
  have h1 := ModularForm.discriminant_qExpansion_coeff_one
  rw [← coe_discriminant, h] at h1
  simp only [FunLike.coe_zero, qExpansion_zero, map_zero, zero_ne_one] at h1

/-- `γ_d ∈ Γ₀(N)`. -/
theorem diamondMatrix_mem_Gamma0 (N : ℕ) (d : (ZMod N)ˣ) : diamondMatrix N d ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp only [diamondMatrix, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, Int.cast_natCast, CharP.cast_eq_zero]

/-- The lower-right entry of `γ_d` is `d` modulo `N`. -/
theorem diamondMatrix_lowerRight (N : ℕ) [NeZero N] (d : (ZMod N)ˣ) :
    (((diamondMatrix N d) 1 1 : ℤ) : ZMod N) = d := by
  simp only [diamondMatrix, ZMod.natCast_val, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_one, Matrix.cons_val_fin_one, ZMod.intCast_cast, ZMod.cast_id', id_eq]

/-- Every diamond operator `⟨d⟩` lies in `𝕋_ℤ`. -/
theorem diamond_mem_heckeRing (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne]
    (k : ℤ) (N : ℕ) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) (d : (ZMod N)ˣ) :
    diamond Γ k N d ∈ heckeRing Γ k N hΓ hΓ₀ :=
  Algebra.subset_adjoin (Or.inr ⟨d, rfl⟩)

/-- Every `T_p` lies in `𝕋_ℤ`. -/
theorem heckeT_mem_heckeRing (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne]
    (k : ℤ) (N : ℕ) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) (p : Nat.Primes) :
    heckeT Γ k p ∈ heckeRing Γ k N hΓ hΓ₀ :=
  Algebra.subset_adjoin (Or.inl ⟨p, rfl⟩)

/-- `𝕋_A = 0` for the zero ring `A`. -/
theorem heckeRingOver_zeroRing (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne]
    (k : ℤ) (N : ℕ) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :
    Subsingleton (heckeRingOver Γ k N hΓ hΓ₀ (ZMod 1)) :=
  Module.subsingleton (ZMod 1) _

/-- `[Γ g Γ] = 1` for `g ∈ Γ`: one coset, and `f ∣[k] g = f`. -/
theorem doubleCoset_eq_one_of_mem (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne]
    (k : ℤ) (g₀ : GL (Fin 2) ℚ) (hdet : 0 < (g₀.map (Rat.castHom ℝ)).det.val)
    (hg : g₀.map (Rat.castHom ℝ) ∈ Γ) : doubleCoset Γ k g₀ hdet = 1 := by
  have hsub : Subsingleton (Γ ⧸ (toConjAct (g₀.map (Rat.castHom ℝ))⁻¹ • Γ).subgroupOf Γ) := by
    rw [Subgroup.subgroupOf_eq_top.2 fun x hx ↦ ?_]
    · exact QuotientGroup.subsingleton_quotient_top
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, smul_def,
      ofConjAct_toConjAct]
    exact Γ.mul_mem (Γ.mul_mem hg hx) (Γ.inv_mem hg)
  ext f τ
  simp only [doubleCoset, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
  rw [CuspForm.coe_trace, Finset.sum_eq_single (QuotientGroup.mk 1)
    (fun b _ hb ↦ absurd (Subsingleton.elim b _) hb)
    fun h ↦ absurd (@Finset.mem_univ _ (Fintype.ofFinite _) _) h,
    SlashInvariantForm.quotientFunc_mk, OneMemClass.coe_one, inv_one, SlashAction.slash_one]
  change (⇑f ∣[k] (g₀.map (Rat.castHom ℝ))) τ = f τ
  rw [SlashInvariantFormClass.slash_action_eq f _ hg]

/-- At level one `⟨d⟩ = 1` on `S_k(SL(2, ℤ))`. -/
theorem diamond_levelOne (k : ℤ) (d : (ZMod 1)ˣ) : diamond 𝒮ℒ k 1 d = 1 :=
  doubleCoset_eq_one_of_mem 𝒮ℒ k _ _ ⟨diamondMatrix 1 d, by
    ext i j
    simp only [mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe, RingHom.mapMatrix_apply,
      Int.coe_castRingHom, Matrix.map_apply, Matrix.GeneralLinearGroup.map_apply, map_intCast]⟩

/-- `f ∈ S_k(SL(2, ℤ), ℤ)` iff every Fourier coefficient `aₙ(f)` is an integer. -/
theorem mem_integralForms_iff {k : ℤ} (f : CuspForm 𝒮ℒ k) :
    f ∈ integralForms 𝒮ℒ k 1 gamma1_one_le_SL ↔ ∀ n, ∃ m : ℤ, (qExpansion 1 f).coeff n = m := by
  constructor
  · rintro ⟨F, hF⟩ n
    change PowerSeries.map (Int.castRingHom ℂ) F = qExpansion 1 ⇑f at hF
    exact ⟨F.coeff n, by rw [← hF, PowerSeries.coeff_map]; simp only [eq_intCast]⟩
  · intro h
    choose m hm using h
    refine ⟨PowerSeries.mk m, ?_⟩
    ext n
    change _ = (qExpansion 1 ⇑f).coeff n
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast, hm]

/-- `Δ/2 ∉ S₁₂(SL(2, ℤ), ℤ)`, since `a₁(Δ/2) = 1/2`. -/
theorem half_discriminant_not_mem_integralForms :
    (1 / 2 : ℂ) • discriminant ∉ integralForms 𝒮ℒ 12 1 gamma1_one_le_SL := by
  rw [mem_integralForms_iff]
  intro h
  obtain ⟨m, hm⟩ := h 1
  rw [show ⇑((1 / 2 : ℂ) • discriminant) = (1 / 2 : ℂ) • ⇑discriminant from rfl,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_smul,
    coe_discriminant, ModularForm.discriminant_qExpansion_coeff_one, smul_eq_mul, mul_one] at hm
  have h2 : ((m * 2 : ℤ) : ℂ) = 1 := by push_cast; rw [← hm]; norm_num
  have h3 : m * 2 = 1 := by exact_mod_cast h2
  omega

/-- `S₁₂(SL(2, ℤ), A) = 0` for the zero ring `A`. -/
theorem formsOver_zeroRing :
    Subsingleton (formsOver 𝒮ℒ 12 1 gamma1_one_le_SL (ZMod 1)) :=
  Module.subsingleton (ZMod 1) _

/-- `S₂(SL(2, ℤ), ℤ) = 0` (dimension zero). -/
theorem formsOver_weightTwo_int : Subsingleton (formsOver 𝒮ℒ 2 1 gamma1_one_le_SL ℤ) := by
  have h0 : Module.rank ℂ (CuspForm 𝒮ℒ 2) = 0 := rank_eq_zero_of_weight_lt_twelve (by norm_num)
  have : Subsingleton (CuspForm 𝒮ℒ 2) := rank_zero_iff.1 h0
  have : Subsingleton (integralForms 𝒮ℒ 2 1 gamma1_one_le_SL) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  exact (TensorProduct.lid ℤ (integralForms 𝒮ℒ 2 1 gamma1_one_le_SL)).toEquiv.subsingleton

/-- On `S_k(N, χ, A)`, any base-changed restriction of `⟨d⟩` acts as `χ(d)`. -/
theorem baseChange_eq_of_mem_formsOverWithCharacter {k : ℤ} {N : ℕ} [NeZero N] {A : Type*}
    [CommRing A] {χ : (ZMod N)ˣ →* Aˣ} {x : A ⊗[ℤ] integralForms (Gamma1 N) k N le_rfl}
    (hx : x ∈ formsOverWithCharacter k N A χ) (d : (ZMod N)ˣ)
    (φ : integralForms (Gamma1 N) k N le_rfl →ₗ[ℤ] integralForms (Gamma1 N) k N le_rfl)
    (hφ : ∀ f, (φ f : CuspForm (Gamma1 N) k) = diamond (Gamma1 N) k N d (f : CuspForm _ k)) :
    φ.baseChange A x = ((χ d : Aˣ) : A) • x := by
  have h := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hx d) φ) hφ
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at h

/-- `S_k(N, χ, A)` is everything for the zero ring `A`. -/
theorem formsOverWithCharacter_zeroRing (k : ℤ) (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* (ZMod 1)ˣ) :
    formsOverWithCharacter k N (ZMod 1) χ = ⊤ := by
  have := Module.subsingleton (ZMod 1) ((ZMod 1) ⊗[ℤ] integralForms (Gamma1 N) k N le_rfl)
  exact eq_top_iff.2 fun x _ ↦ by rw [Subsingleton.elim x 0]; exact zero_mem _

/-- `⟨d⟩ = 1` on `S_k(Γ₁(1))`: `γ_d ∈ Γ₁(1)`. -/
theorem diamond_gamma1_one (k : ℤ) (d : (ZMod 1)ˣ) : diamond (Gamma1 1) k 1 d = 1 :=
  doubleCoset_eq_one_of_mem _ k _ _ ⟨diamondMatrix 1 d,
    (Gamma1_mem 1 _).2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, by
    ext i j
    simp only [mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe, RingHom.mapMatrix_apply,
      Int.coe_castRingHom, Matrix.map_apply, Matrix.GeneralLinearGroup.map_apply, map_intCast]⟩

/-- `S_k(1, 1, A) = S_k(1, A)`: at level one the trivial character cuts out everything. -/
theorem formsOverWithCharacter_levelOne (k : ℤ) (A : Type*) [CommRing A] :
    formsOverWithCharacter k 1 A 1 = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  simp only [formsOverWithCharacter, Submodule.mem_iInf, LinearMap.mem_ker]
  intro d φ hφ
  have h : φ = LinearMap.id := LinearMap.ext fun g ↦ Subtype.ext <| by
    rw [hφ, diamond_gamma1_one, Module.End.one_apply, LinearMap.id_apply]
  rw [h, LinearMap.baseChange_id, MonoidHom.one_apply, Units.val_one, one_smul,
    LinearMap.sub_apply, sub_self]

/-- Stein's old subspace at level `1` is `0` (no proper divisors). -/
theorem oldSubspace_one (k : ℤ) : ModularForm.oldSubspace 1 k = ⊥ := by
  simp only [ModularForm.oldSubspace, iSup_eq_bot]
  intro M t ht hM
  exact absurd (PNat.coe_eq_one_iff.1 (Nat.dvd_one.1 (dvd_trans (dvd_mul_right _ _) ht))) hM

/-- The old subspace of `S_k(SL(2, ℤ))` is `0`; for `k = 12` it does not contain `Δ`. -/
theorem oldForms_levelOne (k : ℤ) : oldForms 𝒮ℒ k 1 gamma1_one_le_SL = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro f ⟨g, hg, hgf⟩
  have hg0 : g = 0 := (Submodule.mem_bot ℂ).1 (by rw [oldSubspace_one] at hg; exact hg)
  subst hg0
  refine (Submodule.mem_bot ℂ).2 (DFunLike.coe_injective ?_)
  exact (hgf.symm.trans (map_zero _) : _)

/-- `g(tτ)` is old at level `N ≠ 1` for `g ∈ S_k(Γ₁(1))` and `t ∣ N`. -/
theorem degeneracyAlpha_mem_oldForms {k : ℤ} (N t : ℕ+) (hN : N ≠ 1)
    (ht : ((1 : ℕ+) : ℕ) * t ∣ N) (g : ModularForm (Gamma1 ((1 : ℕ+) : ℕ)) k)
    (hg : g ∈ ModularForm.cuspFormSubmodule (Gamma1 ((1 : ℕ+) : ℕ)) k) (f : CuspForm (Gamma1 N) k)
    (hf : ⇑f = ⇑(ModularForm.degeneracyAlpha 1 N t ht k g)) :
    f ∈ oldForms (Gamma1 N) k N le_rfl :=
  ⟨ModularForm.degeneracyAlpha 1 N t ht k g, Submodule.mem_iSup_of_mem 1
    (Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem ht (Submodule.mem_iSup_of_mem
      (Ne.symm hN) (Submodule.mem_map_of_mem hg)))), hf.symm⟩

/-- `⟨f, f⟩` is a non-negative real number. -/
theorem peterssonProduct_self_nonneg (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    [Γ.HasDetOne] (k : ℤ) (f : CuspForm Γ k) :
    ∃ r : ℝ, 0 ≤ r ∧ peterssonProduct Γ k f f = r := by
  refine ⟨∫ τ in ModularGroup.fd, ∑ᶠ q : SL(2, ℤ) ⧸ Γ.comap (mapGL ℝ),
    Complex.normSq (f (q.out⁻¹ • τ)) * (q.out⁻¹ • τ).im ^ k,
    MeasureTheory.integral_nonneg fun τ ↦ finsum_nonneg fun q ↦
      mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg (q.out⁻¹ • τ).im_pos.le _), ?_⟩
  rw [peterssonProduct, ← integral_complex_ofReal]
  congr 1
  funext τ
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ.comap (mapGL ℝ))
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [petersson, ModularGroup.sl_moeb, map_inv, Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self, Complex.ofReal_zpow]

/-- The new subspace of `S_k(SL(2, ℤ))` is everything. -/
theorem newForms_levelOne (k : ℤ) : newForms 𝒮ℒ k 1 gamma1_one_le_SL = ⊤ := by
  refine eq_top_iff.2 fun f _ ↦ Submodule.subset_span fun g hg ↦ ?_
  rw [oldForms_levelOne, Submodule.mem_bot] at hg
  subst hg
  simp only [peterssonProduct, petersson, ModularGroup.sl_moeb, map_inv, zero_apply, map_zero,
    zero_mul, finsum_zero, MeasureTheory.integral_zero]

/-- `Δ` is a normalized eigenform (`S₁₂(SL(2, ℤ))` is a line, `a₁(Δ) = 1`). -/
theorem discriminant_isNormalizedEigenform :
    IsNormalizedEigenform 𝒮ℒ 12 1 gamma1_one_le_SL SL_le_gamma0_one discriminant := by
  refine ⟨fun t _ ↦ ?_, by
    simpa only [coe_discriminant] using ModularForm.discriminant_qExpansion_coeff_one⟩
  have h1 : Module.finrank ℂ (CuspForm 𝒮ℒ 12) = 1 :=
    Module.finrank_eq_of_rank_eq (by rw [rank_eq_one_of_weight_eq_twelve, Nat.cast_one])
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ discriminant_ne_zero_cuspForm).1 h1
    (t discriminant)
  exact ⟨c, hc.symm⟩

/-- `2Δ` is an eigenform but not normalized (`a₁(2Δ) = 2`). -/
theorem two_smul_discriminant_not_normalized :
    ¬ IsNormalizedEigenform 𝒮ℒ 12 1 gamma1_one_le_SL SL_le_gamma0_one ((2 : ℂ) • discriminant) := by
  rintro ⟨-, h⟩
  rw [show ⇑((2 : ℂ) • discriminant) = (2 : ℂ) • ⇑discriminant from rfl,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_smul,
    coe_discriminant, ModularForm.discriminant_qExpansion_coeff_one, smul_eq_mul, mul_one] at h
  norm_num at h

/-- `t f = θ_f(t) f` for `t ∈ 𝕋_ℤ`. -/
theorem eigenvalueHom_smul (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne]
    (k : ℤ) {N : ℕ} {hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ}
    {hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))} {f : CuspForm Γ k}
    (hf : IsNormalizedEigenform Γ k N hΓ hΓ₀ f) (t : heckeRing Γ k N hΓ hΓ₀) :
    eigenvalueHom Γ k hf t • f = t.1 f :=
  (Classical.choose_spec (hf.1 t t.2)).symm

/-- `θ_f(t) = a₁(t f)`, so `θ_f(Tₙ) = aₙ(f)` (level `1`). -/
theorem eigenvalueHom_eq_coeff_one {k : ℤ} {f : CuspForm 𝒮ℒ k}
    (hf : IsNormalizedEigenform 𝒮ℒ k 1 gamma1_one_le_SL SL_le_gamma0_one f)
    (t : heckeRing 𝒮ℒ k 1 gamma1_one_le_SL SL_le_gamma0_one) :
    eigenvalueHom 𝒮ℒ k hf t = (qExpansion 1 (t.1 f)).coeff 1 := by
  rw [← eigenvalueHom_smul 𝒮ℒ k hf t,
    show ⇑(eigenvalueHom 𝒮ℒ k hf t • f) = eigenvalueHom 𝒮ℒ k hf t • ⇑f from rfl,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_smul, hf.2,
    smul_eq_mul, mul_one]

/-- `θ_f(⟨d⟩) = 1` at level one (`⟨d⟩` is the identity on `S_k(SL(2, ℤ))`). -/
theorem eigenvalueHom_diamond_levelOne {k : ℤ} {f : CuspForm 𝒮ℒ k}
    (hf : IsNormalizedEigenform 𝒮ℒ k 1 gamma1_one_le_SL SL_le_gamma0_one f) (d : (ZMod 1)ˣ) :
    eigenvalueHom 𝒮ℒ k hf ⟨diamond 𝒮ℒ k 1 d, diamond_mem_heckeRing 𝒮ℒ k 1 _ _ d⟩ = 1 := by
  rw [eigenvalueHom_eq_coeff_one]
  change (qExpansion 1 ⇑(diamond 𝒮ℒ k 1 d f)).coeff 1 = 1
  rw [diamond_levelOne, Module.End.one_apply]
  exact hf.2

/-- `a₁ : S_k(Γ, ℤ) → ℤ` is the first Fourier coefficient. -/
theorem coeffOneInt_spec (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne] (k : ℤ)
    (N : ℕ) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ) (g : integralForms Γ k N hΓ) :
    (coeffOneInt Γ k N hΓ g : ℂ) = (qExpansion 1 (g : CuspForm Γ k)).coeff 1 := by
  have h := Classical.choose_spec g.2
  change PowerSeries.map (Int.castRingHom ℂ) _ = qExpansion 1 _ at h
  change ((PowerSeries.coeff 1 (Classical.choose g.2) : ℤ) : ℂ) = _
  rw [← eq_intCast (Int.castRingHom ℂ), ← PowerSeries.coeff_map, h]
  rfl

/-- `0 ∈ S_k(Γ, A)` is not a normalized eigenform for `A ≠ 0` (`a₁(0) = 0`). -/
theorem not_isNormalizedEigenformOver_zero (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    [Γ.HasDetOne] (k : ℤ) (N : ℕ) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) (A : Type*) [CommRing A] [Nontrivial A] :
    ¬ IsNormalizedEigenformOver Γ k N hΓ hΓ₀ A 0 :=
  fun hf ↦ zero_ne_one ((map_zero (coeffOneOver Γ k N hΓ A)).symm.trans hf.2)

/-- `θ_f(t) = a₁((φ ⊗ A) f)` for every restriction `φ` of `t ∈ 𝕋_ℤ` to `S_k(Γ, ℤ)`. -/
theorem eigenvalueHomOver_eq_coeffOne (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    [Γ.HasDetOne] (k : ℤ) {N : ℕ} {hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ}
    {hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))} {A : Type*} [CommRing A]
    {f : A ⊗[ℤ] integralForms Γ k N hΓ} (hf : IsNormalizedEigenformOver Γ k N hΓ hΓ₀ A f)
    (t : heckeRing Γ k N hΓ hΓ₀) (φ : integralForms Γ k N hΓ →ₗ[ℤ] integralForms Γ k N hΓ)
    (hφ : ∀ g, (φ g : CuspForm Γ k) = t.1 g) :
    eigenvalueHomOver Γ k hf t = coeffOneOver Γ k N hΓ A (φ.baseChange A f) := by
  obtain ⟨c, hc, hφc⟩ : ∃ c, eigenvalueHomOver Γ k hf t = c ∧ φ.baseChange A f = c • f :=
    ⟨_, rfl, (Classical.choose_spec (hf.1 t t.2)).2 φ hφ⟩
  rw [hc, hφc, map_smul, hf.2, smul_eq_mul, mul_one]

/-- `θ_f(⟨d⟩) = 1` at level one over any `A`. -/
theorem eigenvalueHomOver_diamond_levelOne {k : ℤ} {A : Type*} [CommRing A]
    {f : A ⊗[ℤ] integralForms 𝒮ℒ k 1 gamma1_one_le_SL}
    (hf : IsNormalizedEigenformOver 𝒮ℒ k 1 gamma1_one_le_SL SL_le_gamma0_one A f)
    (d : (ZMod 1)ˣ) :
    eigenvalueHomOver 𝒮ℒ k hf ⟨diamond 𝒮ℒ k 1 d, diamond_mem_heckeRing 𝒮ℒ k 1 _ _ d⟩ = 1 := by
  rw [eigenvalueHomOver_eq_coeffOne 𝒮ℒ k hf _ LinearMap.id fun g ↦ by
    change (g : CuspForm 𝒮ℒ k) = diamond 𝒮ℒ k 1 d g
    rw [diamond_levelOne, Module.End.one_apply], LinearMap.baseChange_id, LinearMap.id_apply]
  exact hf.2

/-- `θ_f(a ⊗ t) = a θ_f(t)` on `𝕋_K = K ⊗ 𝕋_ℤ`. -/
theorem eigenvalueAlgHom_tmul (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne]
    (k : ℤ) {N : ℕ} {hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ}
    {hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))} (K : Type*) [CommRing K] {A : Type*}
    [CommRing A] [Algebra K A] {f : A ⊗[ℤ] integralForms Γ k N hΓ}
    (hf : IsNormalizedEigenformOver Γ k N hΓ hΓ₀ A f) (a : K) (t : heckeRing Γ k N hΓ hΓ₀) :
    eigenvalueAlgHom Γ k K hf (a ⊗ₜ t) = algebraMap K A a * eigenvalueHomOver Γ k hf t :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- A newform lies in its own Galois orbit. -/
theorem self_mem_galoisOrbit {M : ℕ+} {k : ℤ} {f : ModularForm (Gamma1 M) k}
    (hf : f.IsNewform) : f ∈ ModularForm.galoisOrbit f :=
  ⟨hf, RingEquiv.refl ℂ, fun _ ↦ rfl⟩

/-- Galois orbits are symmetric: `g ∈ [f]` implies `f ∈ [g]`. -/
theorem galoisOrbit_symm {M : ℕ+} {k : ℤ} {f g : ModularForm (Gamma1 M) k}
    (hf : f.IsNewform) (hg : g ∈ ModularForm.galoisOrbit f) : f ∈ ModularForm.galoisOrbit g := by
  obtain ⟨-, σ, hσ⟩ := hg
  exact ⟨hf, σ.symm, fun n ↦ by rw [hσ, RingEquiv.symm_apply_apply]⟩

/-- Every `aₙ(f)` lies in `K_f`. -/
theorem coeff_mem_coeffField {M : ℕ+} {k : ℤ} (f : ModularForm (Gamma1 M) k) (n : ℕ) :
    (qExpansion 1 f).coeff n ∈ ModularForm.coeffField f :=
  IntermediateField.subset_adjoin _ _ ⟨n, rfl⟩

/-- `K_0 = ℚ`. -/
theorem coeffField_zero {M : ℕ+} {k : ℤ} :
    ModularForm.coeffField (0 : ModularForm (Gamma1 M) k) = ⊥ := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) bot_le
  rintro _ ⟨n, rfl⟩
  simp only [FunLike.coe_zero, qExpansion_zero, map_zero, SetLike.mem_coe, zero_mem]

/-- `[0] = ∅` (a newform has `a₁ = 1`). -/
theorem galoisOrbit_zero {M : ℕ+} {k : ℤ} :
    ModularForm.galoisOrbit (0 : ModularForm (Gamma1 M) k) = ∅ := by
  ext g
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hg, σ, hσ⟩
  have h1 := hσ 1
  rw [hg.2.2] at h1
  simp only [FunLike.coe_zero, qExpansion_zero, map_zero, one_ne_zero] at h1

/-- `S[f]` consists of forms with rational `q`-expansion. -/
theorem rationalOrbitSpace_le (N : ℕ+) {M : ℕ+} {k : ℤ} (f : ModularForm (Gamma1 M) k) :
    ModularForm.rationalOrbitSpace N f ≤ rationalSubspace (Gamma1 N) le_rfl k :=
  inf_le_right

/-- `S[0] = 0`. -/
theorem rationalOrbitSpace_zero (N M : ℕ+) {k : ℤ} :
    ModularForm.rationalOrbitSpace N (0 : ModularForm (Gamma1 M) k) = ⊥ := by
  simp only [ModularForm.rationalOrbitSpace, ModularForm.galoisOrbitSpan, galoisOrbit_zero,
    Set.mem_empty_iff_false, false_and, exists_const, Set.ofPred_false, Submodule.span_empty,
    Submodule.restrictScalars_bot, bot_le, inf_of_le_left]

/-- `S[f] = 0` at level `N` when the level `M` of `f` does not divide `N`. -/
theorem rationalOrbitSpace_eq_bot_of_not_dvd {N M : ℕ+} {k : ℤ} (f : ModularForm (Gamma1 M) k)
    (hMN : ¬ (M : ℕ) ∣ N) : ModularForm.rationalOrbitSpace N f = ⊥ := by
  have h : ModularForm.galoisOrbitSpan N f = ⊥ := by
    rw [ModularForm.galoisOrbitSpan, Submodule.span_eq_bot]
    rintro _ ⟨g, -, t, ht, -⟩
    exact absurd (dvd_trans (dvd_mul_right _ _) ht) hMN
  rw [ModularForm.rationalOrbitSpace, h, Submodule.restrictScalars_bot, bot_inf_eq]

/-- The restriction to `S_{[f]}` of any `t ∈ 𝕋_ℤ` lies in `𝕋_{ℤ,[f]}`. -/
theorem restrict_mem_orbitHeckeRing (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    [Γ.HasDetOne] (k : ℤ) (N : ℕ+) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) {M : ℕ+} (f : ModularForm (Gamma1 M) k)
    (t : Module.End ℂ (CuspForm Γ k)) (ht : t ∈ heckeRing Γ k N hΓ hΓ₀)
    (φ : Module.End ℂ ((ModularForm.galoisOrbitSpan N f).comap (coeLinear Γ k)))
    (hφ : ∀ v, (φ v : CuspForm Γ k) = t v) : φ ∈ orbitHeckeRing Γ k N hΓ hΓ₀ f :=
  Algebra.subset_adjoin ⟨t, ht, hφ⟩

/-- Every element of `𝕋_{ℤ,[f]}` is the restriction to `S_{[f]}` of some `t ∈ 𝕋_ℤ` (the converse
of `restrict_mem_orbitHeckeRing`). -/
theorem exists_mem_heckeRing_of_mem_orbitHeckeRing (Γ : Subgroup (GL (Fin 2) ℝ))
    [Γ.IsArithmetic] [Γ.HasDetOne] (k : ℤ) (N : ℕ+)
    (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) {M : ℕ+} (f : ModularForm (Gamma1 M) k)
    (φ : Module.End ℂ ((ModularForm.galoisOrbitSpan N f).comap (coeLinear Γ k)))
    (hφ : φ ∈ orbitHeckeRing Γ k N hΓ hΓ₀ f) :
    ∃ t ∈ heckeRing Γ k N hΓ hΓ₀, ∀ v, (φ v : CuspForm Γ k) = t v := by
  induction hφ using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r =>
    refine ⟨algebraMap ℤ _ r, Subalgebra.algebraMap_mem _ r, fun v ↦ ?_⟩
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
      Submodule.coe_smul_of_tower]
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨t, ht, hty⟩ := hy
    exact ⟨s + t, add_mem hs ht, fun v ↦ by
      rw [LinearMap.add_apply, Submodule.coe_add, hsx, hty, LinearMap.add_apply]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨t, ht, hty⟩ := hy
    exact ⟨s * t, mul_mem hs ht, fun v ↦ by
      rw [Module.End.mul_apply, hsx, hty, Module.End.mul_apply]⟩

/-- `𝕋_{ℤ,[0]} = 0`: `[0] = ∅`, so `S_{[0]} = 0`. -/
theorem orbitHeckeRing_zero_subsingleton (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    [Γ.HasDetOne] (k : ℤ) (N : ℕ+) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) (M : ℕ+) :
    Subsingleton (orbitHeckeRing Γ k N hΓ hΓ₀ (0 : ModularForm (Gamma1 M) k)) := by
  have hspan : ModularForm.galoisOrbitSpan N (0 : ModularForm (Gamma1 M) k) = ⊥ := by
    simp only [ModularForm.galoisOrbitSpan, galoisOrbit_zero, Set.mem_empty_iff_false, false_and,
      exists_const, Set.ofPred_false, Submodule.span_empty]
  have : Subsingleton
      ((ModularForm.galoisOrbitSpan N (0 : ModularForm (Gamma1 M) k)).comap (coeLinear Γ k)) := by
    refine ⟨fun a b ↦ Subtype.ext (DFunLike.coe_injective ?_)⟩
    have ha : coeLinear Γ k a = 0 := (Submodule.mem_bot ℂ).1 (hspan.le a.2)
    have hb : coeLinear Γ k b = 0 := (Submodule.mem_bot ℂ).1 (hspan.le b.2)
    exact ha.trans hb.symm
  infer_instance

/-- `𝕋_{ℤ,[f]} ≠ 0` when `S_{[f]} ≠ 0` (it contains the identity of `S_{[f]}`). -/
theorem orbitHeckeRing_nontrivial (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    [Γ.HasDetOne] (k : ℤ) (N : ℕ+) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) {M : ℕ+} (f : ModularForm (Gamma1 M) k)
    [Nontrivial ((ModularForm.galoisOrbitSpan N f).comap (coeLinear Γ k))] :
    Nontrivial (orbitHeckeRing Γ k N hΓ hΓ₀ f) :=
  inferInstance

/-- `𝕋_𝔪` is a local ring. -/
theorem heckeLocalFactor_isLocalRing (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    [Γ.HasDetOne] (k : ℤ) (N : ℕ) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) (ℓ : ℕ) [Fact ℓ.Prime]
    (m : MaximalSpectrum (Subalgebra.center ℤ_[ℓ] (heckeRingOver Γ k N hΓ hΓ₀ ℤ_[ℓ]))) :
    IsLocalRing (heckeLocalFactor Γ k N hΓ hΓ₀ ℓ m) := by
  have := m.isMaximal.isPrime
  infer_instance

/-- The maximal ideal of `𝕋_𝔪` is generated by `𝔪`. -/
theorem heckeLocalFactor_maximalIdeal (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    [Γ.HasDetOne] (k : ℤ) (N : ℕ) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) (ℓ : ℕ) [Fact ℓ.Prime]
    (m : MaximalSpectrum (Subalgebra.center ℤ_[ℓ] (heckeRingOver Γ k N hΓ hΓ₀ ℤ_[ℓ]))) :
    m.asIdeal.map (algebraMap _ (heckeLocalFactor Γ k N hΓ hΓ₀ ℓ m)) =
      @IsLocalRing.maximalIdeal _ _ (heckeLocalFactor_isLocalRing Γ k N hΓ hΓ₀ ℓ m) := by
  have := m.isMaximal.isPrime
  exact Localization.AtPrime.map_eq_maximalIdeal

/-- `𝕋_𝔪` is a commutative ring, found by instance search at the default budget. -/
theorem heckeLocalFactor_commRing (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    [Γ.HasDetOne] (k : ℤ) (N : ℕ) (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hΓ₀ : Γ ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) (ℓ : ℕ) [Fact ℓ.Prime]
    (m : MaximalSpectrum (Subalgebra.center ℤ_[ℓ] (heckeRingOver Γ k N hΓ hΓ₀ ℤ_[ℓ]))) :
    Nonempty (CommRing (heckeLocalFactor Γ k N hΓ hΓ₀ ℓ m)) :=
  ⟨inferInstance⟩

end CuspForm
