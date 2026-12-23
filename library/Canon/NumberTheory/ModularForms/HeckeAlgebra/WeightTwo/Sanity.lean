import Canon.NumberTheory.ModularForms.HeckeAlgebra.WeightTwo
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.LinearAlgebra.Countable

open scoped MatrixGroups ModularForm Pointwise

open UpperHalfPlane CongruenceSubgroup ConjAct

namespace CuspForm

/-- If `ℋ ≤ 𝒢` the trace from `𝒢` to `ℋ` has one term: `Σ_q f ∣ q = f`. -/
theorem sum_quotientFunc_of_le {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)} (hle : ℋ ≤ 𝒢) {F : Type*}
    [FunLike F ℍ ℂ] {k : ℤ} [SlashInvariantFormClass F 𝒢 k] (f : F)
    {_ : Fintype (ℋ ⧸ 𝒢.subgroupOf ℋ)} :
    ∑ q : ℋ ⧸ 𝒢.subgroupOf ℋ, SlashInvariantForm.quotientFunc f q = ⇑f := by
  have hq : ∀ q : ℋ ⧸ 𝒢.subgroupOf ℋ, q = (QuotientGroup.mk 1 : ℋ ⧸ 𝒢.subgroupOf ℋ) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (hle (x⁻¹ * 1).2))
  rw [Fintype.sum_eq_single (QuotientGroup.mk 1 : ℋ ⧸ 𝒢.subgroupOf ℋ)
    fun q hq' ↦ absurd (hq q) hq']
  show (⇑f ∣[k] ((1 : ℋ) : GL (Fin 2) ℝ)⁻¹) = ⇑f
  simp

/-- If `Γ₀(M) ⊆ g⁻¹ Γ₀(N) g`, then `traceTranslate N M g f = f ∣[2] g`. -/
theorem coe_traceTranslate_of_le (N M : ℕ) [NeZero N] [NeZero M] (g₀ : GL (Fin 2) ℚ)
    (hdet : 0 < (g₀.map (Rat.castHom ℝ)).det.val)
    (hle : (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) ≤
      toConjAct (g₀.map (Rat.castHom ℝ))⁻¹ • (Gamma0 N : Subgroup (GL (Fin 2) ℝ)))
    (f : CuspForm (Gamma0 N) 2) :
    ⇑(traceTranslate N M g₀ hdet f) = ⇑f ∣[(2 : ℤ)] g₀.map (Rat.castHom ℝ) := by
  exact sum_quotientFunc_of_le hle (CuspForm.translate f _)

/-- `Γ₀(N) ⊆ δ_d⁻¹ Γ₀(M) δ_d` for `Md ∣ N`. -/
theorem gamma0_le_conj_degeneracyMatrix (M N : ℕ) (d : ℕ+) (h : M * (d : ℕ) ∣ N) :
    (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ≤
      toConjAct ((ModularForm.degeneracyMatrix d).map (Rat.castHom ℝ))⁻¹ •
        (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) := by
  refine Subgroup.map_le_iff_le_comap.2 fun γ hγ ↦ mem_conjGL.2 ?_
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hγ)
  obtain ⟨r, hr⟩ := h
  have hN : (N : ℤ) = M * d * r := by exact_mod_cast hr
  rw [hN] at hc
  obtain ⟨γ', hγ'⟩ : ∃ γ' : SL(2, ℤ),
      (γ' : Matrix (Fin 2) (Fin 2) ℤ) = !![γ 0 0, d * γ 0 1; M * r * c, γ 1 1] :=
    ⟨⟨!![γ 0 0, d * γ 0 1; M * r * c, γ 1 1], by
      have h1 := γ.det_coe; rw [Matrix.det_fin_two] at h1; rw [Matrix.det_fin_two_of]
      linear_combination h1 + γ 0 1 * hc⟩, rfl⟩
  refine ⟨γ', Gamma0_mem.2 (by
    simp only [Fin.isValue, hγ', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Int.cast_mul, Int.cast_natCast,
      CharP.cast_eq_zero, zero_mul]), ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [ModularForm.degeneracyMatrix, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Units.val_mul, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
      Matrix.SpecialLinearGroup.map_apply_coe, hγ', RingHom.mapMatrix_apply, Int.coe_castRingHom,
      Matrix.GeneralLinearGroup.val_map_apply, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
      Rat.coe_castHom, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
      Rat.cast_natCast, Int.cast_mul, Int.cast_natCast, Rat.cast_zero, Rat.cast_one, mul_zero,
      mul_one, add_zero, zero_add, zero_mul, one_mul, hc] <;> ring

/-- `Γ₀(N) ⊆ Γ₀(M)` for `M ∣ N`. -/
theorem gamma0_le_gamma0 {M N : ℕ} (h : M ∣ N) :
    (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ≤ Gamma0 M := by
  refine Subgroup.map_mono fun γ hγ ↦ Gamma0_mem.2 ?_
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (dvd_trans (Int.natCast_dvd_natCast.2 h)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hγ)))

/-- `S₂(Γ₀(1)) = S₂(SL(2, ℤ)) = 0`. -/
theorem subsingleton_level_one : Subsingleton (CuspForm (Gamma0 1) 2) := by
  have hΓ : (Gamma0 1 : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
    rw [show Gamma0 1 = CongruenceSubgroup.Gamma 1 by
      ext γ; simp only [mem_Gamma_one, iff_true]; exact Gamma0_mem.2 (Subsingleton.elim _ _)]
    exact Gamma_one_coe_eq_SL
  have h2 : Subsingleton (CuspForm 𝒮ℒ 2) :=
    rank_zero_iff.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num))
  exact hΓ ▸ h2

/-- `[Γ₀(N) 1 Γ₀(N)]` is the identity. -/
theorem doubleCosetOp_one_one (N : ℕ) [NeZero N] : doubleCosetOp N 1 1 = 1 := by
  have hg : (heckeDiag 1 1).map (Rat.castHom ℝ) = 1 :=
    Matrix.GeneralLinearGroup.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [heckeDiag, Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
  have hle : (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ≤ toConjAct ((heckeDiag 1 1).map
      (Rat.castHom ℝ))⁻¹ • (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
    rw [hg, inv_one, map_one, one_smul]
  refine LinearMap.ext fun f ↦ CuspForm.ext fun τ ↦ ?_
  change traceTranslate N N (heckeDiag 1 1) _ f τ = f τ
  rw [coe_traceTranslate_of_le N N _ _ hle f, hg, SlashAction.slash_one]

/-- `T₁ = 1` on `S₂(Γ₀(N))`. -/
theorem gamma0Hecke_one (N : ℕ) [NeZero N] : gamma0Hecke N 1 = 1 := by
  rw [← doubleCosetOp_one_one N]
  simp [gamma0Hecke, Nat.divisorsAntidiagonal_one, Finset.filter_singleton]

/-- `T₂` at level `11` is the single double coset `[Γ₀(11) diag(1, 2) Γ₀(11)]`. -/
theorem gamma0Hecke_two_eleven : gamma0Hecke 11 2 = doubleCosetOp 11 1 2 := by
  have h : ((Nat.divisorsAntidiagonal 2).filter fun p : ℕ × ℕ ↦ p.1 ∣ p.2 ∧ p.1.Coprime 11) =
      {(1, 2)} := by decide
  simp only [gamma0Hecke, h, Finset.sum_singleton]

/-- `T₁₂₁ = U₁₁²` at level `11` is the single double coset `[Γ₀(11) diag(1, 121) Γ₀(11)]`: no
`diag(11, 11)` term, as `(11, 11) ≠ 1`. -/
theorem gamma0Hecke_eleven_sq : gamma0Hecke 11 121 = doubleCosetOp 11 1 121 := by
  have h : ((Nat.divisorsAntidiagonal 121).filter fun p : ℕ × ℕ ↦ p.1 ∣ p.2 ∧ p.1.Coprime 11) =
      {(1, 121)} := by decide
  simp only [gamma0Hecke, h, Finset.sum_singleton]

/-- `T_p`, `p` prime, is the single double coset `[Γ₀(N) diag(1, p) Γ₀(N)]` (`= U_p` if `p ∣ N`). -/
theorem gamma0Hecke_prime (N : ℕ) [NeZero N] {p : ℕ} (hp : p.Prime) :
    gamma0Hecke N p = doubleCosetOp N 1 p := by
  have h : ((Nat.divisorsAntidiagonal p).filter fun q : ℕ × ℕ ↦ q.1 ∣ q.2 ∧ q.1.Coprime N) =
      {(1, p)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, -⟩, hab, -⟩
      rcases Nat.prime_mul_iff.1 hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · obtain rfl := Nat.dvd_one.1 hab
        exact absurd hp Nat.not_prime_one
      · exact ⟨rfl, (one_mul b).symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨one_mul _, hp.ne_zero⟩, one_dvd _, Nat.coprime_one_left N⟩
  simp only [gamma0Hecke, h, Finset.sum_singleton]

/-- `[Γ₀(N) diag(p, p) Γ₀(N)] = 1` in weight 2: `pI` is central and `f ∣[2] pI = f`. -/
theorem doubleCosetOp_self (N : ℕ) [NeZero N] {p : ℕ} (hp : p ≠ 0) :
    doubleCosetOp N p p = 1 := by
  obtain ⟨A, hA⟩ : ∃ A : GL (Fin 2) ℝ, (heckeDiag p p).map (Rat.castHom ℝ) = A := ⟨_, rfl⟩
  have hval : (A : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, (p : ℝ)] := by
    rw [← hA, heckeDiag, dif_neg (by simp [hp])]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
  have hAc : ∀ x : GL (Fin 2) ℝ, A * x = x * A := fun x ↦ by
    ext i j
    rw [Units.val_mul, Units.val_mul, hval]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hle : (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ≤
      toConjAct A⁻¹ • (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := fun x hx ↦ by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, smul_def]
    change A * x * A⁻¹ ∈ _
    rw [hAc, mul_inv_cancel_right]
    exact hx
  have hdet : A.det.val = (p : ℝ) ^ 2 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hval, Matrix.det_fin_two_of]; ring
  have hpos : 0 < A.det.val := by rw [hdet]; positivity
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hS : ∀ f : ℍ → ℂ, f ∣[(2 : ℤ)] A = f := fun f ↦ by
    funext τ
    have hAτ : A • τ = τ := UpperHalfPlane.ext (by
      rw [coe_smul_of_det_pos hpos, num, denom, hval]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue]
      simp [hpC])
    rw [ModularForm.slash_apply, hAτ, σ, if_pos hpos, ContinuousAlgEquiv.refl_apply, hdet, denom,
      hval]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    push_cast
    simp [hpC]
  refine LinearMap.ext fun f ↦ CuspForm.ext fun τ ↦ ?_
  change traceTranslate N N (heckeDiag p p) _ f τ = f τ
  rw [coe_traceTranslate_of_le N N _ _ (hA ▸ hle) f, hA, hS]

/-- `T_{p²} = [Γ₀(N) diag(1, p²) Γ₀(N)] + 1` for `p ∤ N` (the `diag(p, p)` term is `1` in
weight 2). False for a `Tₙ` that keeps only `diag(1, n)`: at `N = 11`, `S₂(Γ₀(11)) ≠ 0`. -/
theorem gamma0Hecke_sq_prime (N : ℕ) [NeZero N] {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) :
    gamma0Hecke N (p ^ 2) = doubleCosetOp N 1 (p ^ 2) + 1 := by
  have h : ((Nat.divisorsAntidiagonal (p ^ 2)).filter fun q : ℕ × ℕ ↦
      q.1 ∣ q.2 ∧ q.1.Coprime N) = {(1, p ^ 2), (p, p)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hab, -⟩, hdvd, -⟩
      obtain ⟨m, hm, rfl⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro b hab)
      interval_cases m
      · left; simpa using hab
      · right
        refine ⟨by simp, ?_⟩
        have : p * b = p * p := by rw [← sq, ← hab, pow_one]
        exact Nat.eq_of_mul_eq_mul_left hp.pos this
      · exfalso
        have hb : b = 1 := by
          have : p ^ 2 * b = p ^ 2 * 1 := by rw [hab, mul_one]
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) this
        subst hb
        exact absurd (Nat.le_of_dvd one_pos hdvd) (by
          have := hp.two_le; nlinarith)
    · rintro (⟨rfl, rfl⟩ | ⟨ha, hb⟩)
      · exact ⟨⟨one_mul _, pow_ne_zero 2 hp.ne_zero⟩, one_dvd _, Nat.coprime_one_left N⟩
      · rw [ha, hb]
        exact ⟨⟨(sq p).symm, pow_ne_zero 2 hp.ne_zero⟩, dvd_rfl,
          (Nat.Prime.coprime_iff_not_dvd hp).2 hpN⟩
  have hne : ((1 : ℕ), p ^ 2) ≠ (p, p) := fun h' ↦ hp.ne_one (Prod.mk.inj h').1.symm
  simp only [gamma0Hecke, h, Finset.sum_pair hne, doubleCosetOp_self N hp.ne_zero]

/-- `𝕋′_ℂ` is the `ℂ`-span of `𝕋′` (the source's `𝕋′ ⊗ ℂ`, ⸢the `ℂ`-span⸣). -/
theorem heckeAlgebraComplex_eq_span (N : ℕ) [NeZero N] :
    Subalgebra.toSubmodule (heckeAlgebraComplex N) =
      Submodule.span ℂ (heckeAlgebra N : Set (Module.End ℂ (CuspForm (Gamma0 N) 2))) := by
  rw [heckeAlgebraComplex, Algebra.adjoin_eq_span]
  exact congrArg (fun S : Submonoid (Module.End ℂ (CuspForm (Gamma0 N) 2)) ↦
    Submodule.span ℂ (S : Set (Module.End ℂ (CuspForm (Gamma0 N) 2))))
    (Submonoid.closure_eq (heckeAlgebra N).toSubmonoid)

/-- `𝕋(N) ⊆ 𝕋′`. -/
theorem anemicHeckeAlgebra_le_heckeAlgebra (N : ℕ) [NeZero N] :
    anemicHeckeAlgebra N ≤ heckeAlgebra N :=
  Algebra.adjoin_mono (Set.image_subset_range _ _)

/-- At level `1`, `S₂(Γ₀(1)) = 0`, so `𝕋′ = End(S₂(Γ₀(1))) = 0`. -/
theorem heckeAlgebra_one : heckeAlgebra 1 = ⊤ := by
  have := subsingleton_level_one
  refine eq_top_iff.2 fun t _ ↦ ?_
  rw [show t = 1 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _]
  exact one_mem _

/-- `𝕋′` is countable: it is generated over `ℤ` by the countably many `Tₙ`. This is false for
`heckeAlgebra N := ⊤` whenever `S₂(Γ₀(N)) ≠ 0`, as `End_ℂ(S₂(Γ₀(N)))` is then uncountable. -/
theorem countable_heckeAlgebra (N : ℕ) [NeZero N] : Countable (heckeAlgebra N) := by
  have : Countable (FreeMonoid ℕ) := FreeMonoid.toList.injective.countable
  have hc : (Submonoid.closure (Set.range (gamma0Hecke N)) :
      Set (Module.End ℂ (CuspForm (Gamma0 N) 2))).Countable := by
    rw [← FreeMonoid.mrange_lift, MonoidHom.coe_mrange]
    exact Set.countable_range _
  have : Countable (Submonoid.closure (Set.range (gamma0Hecke N))) := hc.to_subtype
  have hspan : Countable (Submodule.span ℤ (Set.range ((↑) :
      Submonoid.closure (Set.range (gamma0Hecke N)) → Module.End ℂ (CuspForm (Gamma0 N) 2)))) :=
    inferInstance
  rw [Subtype.range_coe, ← Algebra.adjoin_eq_span] at hspan
  exact hspan

/-- `f_φ` has no constant term. -/
theorem heckeSeries_coeff_zero (N : ℕ) [NeZero N] (φ : heckeAlgebraComplex N →ₗ[ℂ] ℂ) :
    (heckeSeries N φ).coeff 0 = 0 := by
  simp [heckeSeries]

/-- The `q`-coefficient of `f_φ` is `φ(T₁) = φ(1)`. -/
theorem heckeSeries_coeff_one (N : ℕ) [NeZero N] (φ : heckeAlgebraComplex N →ₗ[ℂ] ℂ) :
    (heckeSeries N φ).coeff 1 = φ 1 := by
  rw [heckeSeries, PowerSeries.coeff_mk, if_neg one_ne_zero]
  exact congrArg φ (Subtype.ext (gamma0Hecke_one N))

/-- Second genuine check for `heckeSeries`: the `qᵖ`-coefficient of `f_φ`, `p` prime, is
`φ([Γ₀(N) diag(1, p) Γ₀(N)])`. False for an `f_φ` that drops the coefficients of index `≥ 2`. -/
theorem heckeSeries_coeff_prime (N : ℕ) [NeZero N] (φ : heckeAlgebraComplex N →ₗ[ℂ] ℂ) {p : ℕ}
    (hp : p.Prime) (hmem : doubleCosetOp N 1 p ∈ heckeAlgebraComplex N) :
    (heckeSeries N φ).coeff p = φ ⟨doubleCosetOp N 1 p, hmem⟩ := by
  rw [heckeSeries, PowerSeries.coeff_mk, if_neg hp.ne_zero]
  exact congrArg φ (Subtype.ext (gamma0Hecke_prime N hp))

/-- `α_{M,d}(f)(τ) = f(dτ)`: on `q`-expansions `f(q) ↦ f(q^d)`. -/
theorem degeneracyAlpha_apply (M N : ℕ) [NeZero M] [NeZero N] (d : ℕ+) (h : M * (d : ℕ) ∣ N)
    (f : CuspForm (Gamma0 M) 2) (τ τ' : ℍ) (hτ : (τ' : ℂ) = d * τ) :
    degeneracyAlpha M N d h f τ = f τ' := by
  obtain ⟨g, hg⟩ : ∃ g : GL (Fin 2) ℝ,
      (ModularForm.degeneracyMatrix d).map (Rat.castHom ℝ) = g := ⟨_, rfl⟩
  have hval : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![(d : ℝ), 0; 0, 1] := by
    rw [← hg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ModularForm.degeneracyMatrix, Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
  have h00 : g 0 0 = d := by simp [hval]
  have h01 : g 0 1 = 0 := by simp [hval]
  have h10 : g 1 0 = 0 := by simp [hval]
  have h11 : g 1 1 = 1 := by simp [hval]
  have hdet : g.det.val = d := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hval, Matrix.det_fin_two_of]; ring
  have hpos : 0 < g.det.val := by rw [hdet]; exact_mod_cast d.pos
  have hgτ : g • τ = τ' := UpperHalfPlane.ext (by
    rw [coe_smul_of_det_pos hpos, num, denom, h00, h01, h10, h11, hτ]; simp)
  have key : ⇑(degeneracyAlpha M N d h f) = (d : ℂ)⁻¹ • (⇑f ∣[(2 : ℤ)] g) := by
    simp only [degeneracyAlpha, LinearMap.smul_apply, FunLike.coe_smul,
      coe_traceTranslate_of_le M N _ _ (gamma0_le_conj_degeneracyMatrix M N d h), hg]
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast d.ne_zero
  rw [key, Pi.smul_apply, ModularForm.slash_apply, hgτ, σ, if_pos hpos,
    ContinuousAlgEquiv.refl_apply, hdet, denom, h10, h11]
  norm_num [Nat.abs_cast]
  field_simp

/-- `U_p(f(pτ)) = f(τ)` up to a nonzero scalar: for `Mp ∣ N`, `p` prime, `T_p = U_p` on
`S₂(Γ₀(N))` sends `α_{M,p} f` to a nonzero multiple of `α_{M,1} f`. -/
theorem gamma0Hecke_degeneracyAlpha (M N : ℕ) [NeZero M] [NeZero N] (p : ℕ+)
    (hp : (p : ℕ).Prime) (h : M * (p : ℕ) ∣ N) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f : CuspForm (Gamma0 M) 2, gamma0Hecke N p (degeneracyAlpha M N p h f) =
      c • degeneracyAlpha M N 1 (by simpa using (Nat.dvd_mul_right M p).trans h) f := by
  have hMN : M ∣ N := (Nat.dvd_mul_right M p).trans h
  have hp0 : (p : ℕ) ≠ 0 := p.ne_zero
  have hcard : Nat.card ((Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ⧸
      (toConjAct ((heckeDiag 1 p).map (Rat.castHom ℝ))⁻¹ •
        (Gamma0 N : Subgroup (GL (Fin 2) ℝ))).subgroupOf (Gamma0 N)) ≠ 0 := by
    have h' := Subgroup.IsArithmetic.conj (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) (heckeDiag 1 p)⁻¹
    rw [map_inv] at h'
    exact (h'.is_commensurable.trans (Subgroup.IsArithmetic.is_commensurable
      (𝒢 := (Gamma0 N : Subgroup (GL (Fin 2) ℝ)))).symm).1
  have hd : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hp0
  refine ⟨_ * ((p : ℕ) : ℂ)⁻¹, mul_ne_zero (Nat.cast_ne_zero.2 hcard) (inv_ne_zero hd),
    fun f ↦ ?_⟩
  have hσ : ∀ x : GL (Fin 2) ℝ, σ x (((p : ℕ) : ℂ)⁻¹) = ((p : ℕ) : ℂ)⁻¹ := fun x ↦ by
    simp
  have hαf : ⇑(degeneracyAlpha M N p h f) = ((p : ℕ) : ℂ)⁻¹ •
      (⇑f ∣[(2 : ℤ)] (ModularForm.degeneracyMatrix p).map (Rat.castHom ℝ)) := by
    simp only [degeneracyAlpha, LinearMap.smul_apply, FunLike.coe_smul, PNat.val,
      coe_traceTranslate_of_le M N _ _ (gamma0_le_conj_degeneracyMatrix M N p h)]
  have hval : (((ModularForm.degeneracyMatrix p).map (Rat.castHom ℝ) *
      (heckeDiag 1 p).map (Rat.castHom ℝ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![((p : ℕ) : ℝ), 0; 0, (p : ℕ)] := by
    rw [heckeDiag, dif_neg (by simp [hp0])]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ModularForm.degeneracyMatrix, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hS : ⇑f ∣[(2 : ℤ)] ((ModularForm.degeneracyMatrix p).map (Rat.castHom ℝ) *
      (heckeDiag 1 p).map (Rat.castHom ℝ)) = ⇑f := by
    obtain ⟨A, hA⟩ : ∃ A : GL (Fin 2) ℝ, (ModularForm.degeneracyMatrix p).map (Rat.castHom ℝ) *
        (heckeDiag 1 p).map (Rat.castHom ℝ) = A := ⟨_, rfl⟩
    rw [hA] at hval ⊢
    have hdet : A.det.val = (p : ℕ) ^ 2 := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, hval, Matrix.det_fin_two_of]; ring
    have hpos : 0 < A.det.val := by rw [hdet]; positivity
    funext τ
    have hAτ : A • τ = τ := UpperHalfPlane.ext (by
      rw [coe_smul_of_det_pos hpos, num, denom, hval]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue]
      field_simp
      push_cast
      ring)
    rw [ModularForm.slash_apply, hAτ, σ, if_pos hpos, ContinuousAlgEquiv.refl_apply, hdet, denom,
      hval]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    field_simp
    norm_num
  refine CuspForm.ext fun τ ↦ ?_
  rw [_root_.smul_apply, degeneracyAlpha_apply M N 1 _ f τ τ (by simp), gamma0Hecke_prime N hp]
  simp only [doubleCosetOp, traceTranslate, LinearMap.coe_mk, AddHom.coe_mk, CuspForm.coe_trace,
    Finset.sum_apply]
  have hsum : ∀ {α : Type} {_ : Fintype α} (x : ℂ), ∑ _q : α, x = (Nat.card α : ℂ) * x := by
    intro α _ x
    simp [Finset.card_univ, Nat.card_eq_fintype_card]
  rw [Finset.sum_congr rfl (g := fun _ ↦ ((p : ℕ) : ℂ)⁻¹ * f τ) fun q _ ↦ ?_, hsum, smul_eq_mul]
  · ring
  · induction q using Quotient.inductionOn with
    | h r =>
      change ((⇑(degeneracyAlpha M N p h f) ∣[(2 : ℤ)] (_ : GL (Fin 2) ℝ)) ∣[(2 : ℤ)]
        (r : GL (Fin 2) ℝ)⁻¹) τ = ((p : ℕ) : ℂ)⁻¹ * f τ
      rw [hαf, ModularForm.smul_slash, ModularForm.smul_slash, hσ, hσ,
        ← SlashAction.slash_mul (2 : ℤ) ((ModularForm.degeneracyMatrix p).map (Rat.castHom ℝ))
          ((heckeDiag 1 p).map (Rat.castHom ℝ)) ⇑f, hS,
        SlashInvariantFormClass.slash_action_eq f _ (inv_mem (gamma0_le_gamma0 hMN r.2)),
        Pi.smul_apply, smul_eq_mul]

/-- `φ_{M,d} ∘ α_{M,d}` is a nonzero scalar (`d⁻¹` times an index) on `S₂(Γ₀(M))`. -/
theorem degeneracyPhi_degeneracyAlpha (M N : ℕ) [NeZero M] [NeZero N] (d : ℕ+)
    (h : M * (d : ℕ) ∣ N) : ∃ c : ℂ, c ≠ 0 ∧
      ∀ f : CuspForm (Gamma0 M) 2, degeneracyPhi N M d (degeneracyAlpha M N d h f) = c • f := by
  have hcard : Nat.card ((Gamma0 M : Subgroup (GL (Fin 2) ℝ)) ⧸
      (toConjAct (((ModularForm.degeneracyMatrix d)⁻¹).map (Rat.castHom ℝ))⁻¹ •
        (Gamma0 N : Subgroup (GL (Fin 2) ℝ))).subgroupOf (Gamma0 M)) ≠ 0 := by
    have h' := Subgroup.IsArithmetic.conj (Gamma0 N : Subgroup (GL (Fin 2) ℝ))
      (ModularForm.degeneracyMatrix d)
    rw [map_inv (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)), inv_inv]
    exact (h'.is_commensurable.trans (Subgroup.IsArithmetic.is_commensurable
      (𝒢 := (Gamma0 M : Subgroup (GL (Fin 2) ℝ)))).symm).1
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast d.ne_zero
  refine ⟨_ * (d : ℂ)⁻¹, mul_ne_zero (Nat.cast_ne_zero.2 hcard) (inv_ne_zero hd), fun f ↦ ?_⟩
  have hσ : ∀ x : GL (Fin 2) ℝ, σ x ((d : ℂ)⁻¹) = (d : ℂ)⁻¹ := fun x ↦ by
    simp
  have hδ : (ModularForm.degeneracyMatrix d).map (Rat.castHom ℝ) *
      ((ModularForm.degeneracyMatrix d)⁻¹).map (Rat.castHom ℝ) = 1 := by
    rw [map_inv (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)), mul_inv_cancel]
  have hαf : ⇑(degeneracyAlpha M N d h f) = (d : ℂ)⁻¹ •
      (⇑f ∣[(2 : ℤ)] (ModularForm.degeneracyMatrix d).map (Rat.castHom ℝ)) := by
    simp only [degeneracyAlpha, LinearMap.smul_apply, FunLike.coe_smul,
      coe_traceTranslate_of_le M N _ _ (gamma0_le_conj_degeneracyMatrix M N d h)]
  refine CuspForm.ext fun τ ↦ ?_
  simp only [degeneracyPhi, traceTranslate, LinearMap.coe_mk, AddHom.coe_mk, CuspForm.coe_trace,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
  have hsum : ∀ {α : Type} {_ : Fintype α} (x : ℂ), ∑ _q : α, x = (Nat.card α : ℂ) * x := by
    intro α _ x
    simp [Finset.card_univ, Nat.card_eq_fintype_card]
  rw [Finset.sum_congr rfl (g := fun _ ↦ (d : ℂ)⁻¹ * f τ) fun q _ ↦ ?_, hsum, smul_eq_mul]
  · ring
  · induction q using Quotient.inductionOn with
    | h r =>
      change ((⇑(degeneracyAlpha M N d h f) ∣[(2 : ℤ)] (_ : GL (Fin 2) ℝ)) ∣[(2 : ℤ)]
        (r : GL (Fin 2) ℝ)⁻¹) τ = (d : ℂ)⁻¹ * f τ
      rw [hαf, ModularForm.smul_slash, ModularForm.smul_slash, hσ, hσ, ← SlashAction.slash_mul,
        ← SlashAction.slash_mul, ← mul_assoc, hδ, one_mul,
        SlashInvariantFormClass.slash_action_eq f _ (inv_mem r.2), Pi.smul_apply, smul_eq_mul]

/-- `φ_{1,d} = 0`: its target `S₂(Γ₀(1))` is `0`. -/
theorem degeneracyPhi_level_one (N : ℕ) [NeZero N] (d : ℕ+) : degeneracyPhi N 1 d = 0 := by
  have := subsingleton_level_one
  exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _

/-- `φ_{N,1} = 1`: `δ₁ = 1` and the trace from `Γ₀(N)` to itself has one term. -/
theorem degeneracyPhi_self_one (N : ℕ) [NeZero N] : degeneracyPhi N N 1 = 1 := by
  have h1 : ModularForm.degeneracyMatrix 1 = 1 :=
    Matrix.GeneralLinearGroup.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [ModularForm.degeneracyMatrix, Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
  have hg : ((ModularForm.degeneracyMatrix 1)⁻¹).map (Rat.castHom ℝ) = 1 := by
    rw [h1, inv_one, map_one]
  have hle : (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ≤ toConjAct (((ModularForm.degeneracyMatrix
      1)⁻¹).map (Rat.castHom ℝ))⁻¹ • (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
    rw [hg, inv_one, map_one, one_smul]
  refine LinearMap.ext fun f ↦ CuspForm.ext fun τ ↦ ?_
  change traceTranslate N N (ModularForm.degeneracyMatrix 1)⁻¹ _ f τ = f τ
  rw [coe_traceTranslate_of_le N N _ _ hle f, hg, SlashAction.slash_one]

/-- `0` is not an eigenform. -/
theorem not_isEigenform_zero (N : ℕ) [NeZero N] : ¬ IsEigenform (0 : CuspForm (Gamma0 N) 2) :=
  fun h ↦ h.1 rfl

/-- An eigenform is an eigenvector of every `T_p`, `p ∤ N`. -/
theorem IsEigenform.gamma0Hecke_prime {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2}
    (hf : IsEigenform f) {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ∃ c : ℂ, gamma0Hecke N p f = c • f :=
  hf.2 _ (Algebra.subset_adjoin ⟨p, ⟨hp, hpN⟩, rfl⟩)

/-- A form is an eigenform iff it is nonzero and an eigenvector of every `T_p`, `p ∤ N`. -/
theorem isEigenform_iff {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2) :
    IsEigenform f ↔ f ≠ 0 ∧ ∀ p, p.Prime → ¬ p ∣ N → ∃ c : ℂ, gamma0Hecke N p f = c • f := by
  refine ⟨fun hf ↦ ⟨hf.1, fun p hp hpN ↦ hf.gamma0Hecke_prime hp hpN⟩, fun ⟨hf0, hf⟩ ↦
    ⟨hf0, fun t ht ↦ ?_⟩⟩
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, ⟨hp, hpN⟩, rfl⟩ := hx
    exact hf p hp hpN
  | algebraMap r =>
    refine ⟨r, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
      Int.cast_smul_eq_zsmul]
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [LinearMap.add_apply, ha, hb, add_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a * b, by rw [Module.End.mul_apply, hb, map_smul, ha, smul_smul, mul_comm]⟩

/-- If there are no oldforms, every form is new. -/
theorem newSubspace_eq_top_of_oldSubspace_eq_bot {N : ℕ} [NeZero N] (h : oldSubspace N = ⊥) :
    newSubspace N = ⊤ :=
  eq_top_iff.2 (le_sSup ⟨fun _ _ _ _ ↦ Submodule.mem_top, by rw [h]; exact isCompl_top_bot⟩)

/-- If `W` is the unique `𝕋′`-stable complement of the old subspace, then `newSubspace N = W`:
the supremum encoding is the source's ⸢the complementary `𝕋′`-submodule⸣. -/
theorem newSubspace_eq_of_unique {N : ℕ} [NeZero N] {W : Submodule ℂ (CuspForm (Gamma0 N) 2)}
    (hW : ∀ t ∈ heckeAlgebra N, ∀ f ∈ W, t f ∈ W) (hWc : IsCompl W (oldSubspace N))
    (huniq : ∀ W' : Submodule ℂ (CuspForm (Gamma0 N) 2),
      (∀ t ∈ heckeAlgebra N, ∀ f ∈ W', t f ∈ W') → IsCompl W' (oldSubspace N) → W' = W) :
    newSubspace N = W := by
  have hS : {W' : Submodule ℂ (CuspForm (Gamma0 N) 2) |
      (∀ t ∈ heckeAlgebra N, ∀ f ∈ W', t f ∈ W') ∧ IsCompl W' (oldSubspace N)} = {W} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨hW, hWc⟩, fun W' hW' ↦ huniq W' hW'.1 hW'.2⟩
  rw [newSubspace, hS, sSup_singleton]

/-- At prime level `N` the only proper divisor is `1` and `S₂(Γ₀(1)) = 0`, so
`S₂(Γ₀(N))^new = S₂(Γ₀(N))`. -/
theorem newSubspace_eq_top_of_prime {N : ℕ} [NeZero N] (hN : N.Prime) : newSubspace N = ⊤ := by
  refine newSubspace_eq_top_of_oldSubspace_eq_bot ?_
  rw [oldSubspace, Submodule.span_eq_bot]
  rintro g ⟨t, -, M, hM0, d, h, f, hMN, rfl⟩
  obtain rfl : M = 1 :=
    (hN.eq_one_or_self_of_dvd M (dvd_trans (Dvd.intro _ rfl) h)).resolve_right hMN
  have := subsingleton_level_one
  rw [Subsingleton.elim f 0, map_zero, map_zero]

/-- At level `1` every form is new. -/
theorem newSubspace_one : newSubspace 1 = ⊤ := by
  refine newSubspace_eq_top_of_oldSubspace_eq_bot ?_
  rw [oldSubspace, Submodule.span_eq_bot]
  rintro g ⟨t, -, M, hM0, d, h, f, hMN, rfl⟩
  exact absurd (Nat.dvd_one.1 (dvd_trans (Dvd.intro _ rfl) h)) hMN

/-- Oldforms exist: a nonzero `f ∈ S₂(Γ₀(M))` at a proper level `M ∣ N` gives the nonzero oldform
`α_{M,1} f = f`, so `oldSubspace N ≠ ⊥`. -/
theorem oldSubspace_ne_bot {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N) (hne : M ≠ N)
    {f : CuspForm (Gamma0 M) 2} (hf : f ≠ 0) : oldSubspace N ≠ ⊥ := by
  have h : M * ((1 : ℕ+) : ℕ) ∣ N := by simpa using hMN
  have hmem : degeneracyAlpha M N 1 h f ∈ oldSubspace N :=
    Submodule.subset_span ⟨1, one_mem _, M, inferInstance, 1, h, f, hne, rfl⟩
  have hne0 : degeneracyAlpha M N 1 h f ≠ 0 := fun h0 ↦ hf (CuspForm.ext fun τ ↦ by
    rw [← degeneracyAlpha_apply M N 1 h f τ τ (by simp), h0]; rfl)
  exact (Submodule.ne_bot_iff _).2 ⟨_, hmem, hne0⟩

/-- Every form `τ ↦ f(dτ)`, `f ∈ S₂(Γ₀(M))` of a proper level `M`, `Md ∣ N`, is old: the
source's `f(q) ↦ f(q^d)` for every `d ∣ N/M`, not only `d = 1`. -/
theorem mem_oldSubspace_of_apply {M N : ℕ} [NeZero M] [NeZero N] (d : ℕ+)
    (h : M * (d : ℕ) ∣ N) (hne : M ≠ N) (f : CuspForm (Gamma0 M) 2)
    (g : CuspForm (Gamma0 N) 2) (hg : ∀ τ τ' : ℍ, (τ' : ℂ) = d * τ → g τ = f τ') :
    g ∈ oldSubspace N := by
  have hga : g = degeneracyAlpha M N d h f := CuspForm.ext fun τ ↦ by
    have hpos : 0 < ((d : ℂ) * τ).im := by
      rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      exact mul_pos (by exact_mod_cast d.pos) τ.im_pos
    rw [hg τ ⟨_, hpos⟩ rfl, degeneracyAlpha_apply M N d h f τ ⟨_, hpos⟩ rfl]
  exact Submodule.subset_span ⟨1, one_mem _, M, inferInstance, d, h, f, hne, by rw [hga]; rfl⟩

/-- Newforms are normalised: if `f` and `c f` are newforms then `c = 1`. -/
theorem IsNewform.eq_one_of_smul {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} {c : ℂ}
    (hf : IsNewform f) (hcf : IsNewform (c • f)) : c = 1 := by
  have h1 : (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp
  have h2 := hcf.2.2
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos h1 c f, PowerSeries.coeff_smul, hf.2.2,
    smul_eq_mul, mul_one] at h2
  exact h2

/-- When the new and old subspaces are complementary, as the source has them, a newform is not an
oldform. -/
theorem IsNewform.not_mem_oldSubspace {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2}
    (hc : IsCompl (newSubspace N) (oldSubspace N)) (hf : IsNewform f) :
    f ∉ oldSubspace N :=
  fun ho ↦ hf.2.1.1 ((Submodule.disjoint_def.1 hc.disjoint) f hf.1 ho)

/-- There are no newforms of level `1`. -/
theorem not_isNewform_level_one (f : CuspForm (Gamma0 1) 2) : ¬ IsNewform f := by
  have := subsingleton_level_one
  exact fun h ↦ h.2.1.1 (Subsingleton.elim _ _)

/-- At prime level the newforms are exactly the eigenforms with `a₁ = 1` (the new subspace
is everything there). False for an `IsNewform` that admits nothing, e.g. one normalised by
`a₀ = 1`: at `N = 11` a normalised eigenform exists. -/
theorem isNewform_iff_of_prime {N : ℕ} [NeZero N] (hN : N.Prime)
    (f : CuspForm (Gamma0 N) 2) :
    IsNewform f ↔ IsEigenform f ∧ (qExpansion 1 f).coeff 1 = 1 :=
  ⟨fun h ↦ ⟨h.2.1, h.2.2⟩,
    fun h ↦ ⟨newSubspace_eq_top_of_prime hN ▸ Submodule.mem_top, h.1, h.2⟩⟩

end CuspForm
