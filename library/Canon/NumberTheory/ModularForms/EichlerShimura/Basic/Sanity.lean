import Canon.NumberTheory.ModularForms.EichlerShimura.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

open Matrix MeasureTheory TensorProduct groupCohomology
open scoped MatrixGroups UpperHalfPlane

noncomputable section

local notation "𝕍" k => ℂ ⊗[ℝ] Sym[ℝ]^k (Fin 2 → ℝ)

namespace EichlerShimuraSanity

/-- The level-one group `SL(2, ℤ) ⊆ SL(2, ℝ)`. -/
abbrev levelOne : Subgroup SL(2, ℝ) := (SpecialLinearGroup.map (Int.castRingHom ℝ)).range

/-- The translation `T = (1 1; 0 1)` in `SL(2, ℝ)`. -/
def tR : SL(2, ℝ) := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩

/-- The image of `SL(2, ℤ) ⊆ SL(2, ℝ)` in `GL(2, ℝ)` is Mathlib's `𝒮ℒ`. -/
lemma levelOne_map : levelOne.map (SpecialLinearGroup.mapGL ℝ) = 𝒮ℒ := by
  rw [MonoidHom.map_range]
  congr 1

/-- `Sym f` on a pure symmetric tensor. -/
lemma mapLinear_tprod {k : ℕ} (f : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) (v : Fin k → Fin 2 → ℝ) :
    SymmetricPower.mapLinear f (SymmetricPower.tprod ℝ v) =
      SymmetricPower.tprod ℝ fun i => f (v i) := by
  change SymmetricPower.mk ℝ (Fin k) _ (PiTensorProduct.map (fun _ => f)
    (PiTensorProduct.tprod ℝ v)) = _
  rw [PiTensorProduct.map_tprod]
  rfl

/-- Additivity of `Sym¹` in its one slot. -/
lemma tprod_fin_one_add (a b : Fin 2 → ℝ) :
    SymmetricPower.tprod ℝ (fun _ : Fin 1 => a + b) =
      SymmetricPower.tprod ℝ (fun _ => a) + SymmetricPower.tprod ℝ (fun _ => b) := by
  have e : ∀ x : Fin 2 → ℝ, Function.update (fun _ : Fin 1 => a) 0 x = fun _ => x :=
    fun x => funext fun i => by fin_cases i; simp
  have := (SymmetricPower.tprod ℝ (ι := Fin 1) (M := Fin 2 → ℝ)).map_update_add
    (fun _ => a) 0 a b
  rwa [e, e, e] at this

variable (Γ : Subgroup SL(2, ℝ)) (k : ℕ)

/-- Non-instance: a group containing `-1` (of order 2) is not torsion-free, so `SL(2, ℤ)` is not
a torsion-free lattice. Guards against a predicate that omits Deligne's torsion-freeness
condition (every element of finite order is `1`).
Catalogue: nt-def-fuchsian-group-of-finite-covolume-and-its-modular-curve. -/
theorem not_isTorsionFreeLattice_of_neg_one_mem (h : (-1 : SL(2, ℝ)) ∈ Γ) :
    ¬ Γ.IsTorsionFreeLattice := fun hΓ => by
  have h1 := hΓ.eq_one_of_isOfFinOrder (-1) h
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by simp⟩)
  have := congrArg (fun g : SL(2, ℝ) => (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h1
  norm_num [SpecialLinearGroup.coe_neg] at this

/-- Degenerate case: for the trivial group `X/Γ = ℍ`, distinct points stay distinct. Catches a
quotient by a group other than `Γ` (e.g. all of `SL(2, ℝ)`, which makes `X/Γ` a point).
Catalogue: nt-def-fuchsian-group-of-finite-covolume-and-its-modular-curve. -/
theorem modularCurve_bot_injective (z w : ℍ)
    (h : (Quotient.mk'' z : (⊥ : Subgroup SL(2, ℝ)).ModularCurve) = Quotient.mk'' w) :
    z = w := by
  have h' := Quotient.exact' h
  rw [MulAction.orbitRel_apply] at h'
  obtain ⟨g, hg⟩ := h'
  change g • w = z at hg
  rw [← hg, Subgroup.smul_def, Subgroup.mem_bot.1 g.2, one_smul]

/-- Points of `ℍ` in one `Γ`-orbit (for the Möbius action) give one point of `X/Γ`. Catches a
quotient by a different action (e.g. Deligne's right action `γᵀ • z`).
Catalogue: nt-def-fuchsian-group-of-finite-covolume-and-its-modular-curve. -/
theorem modularCurve_mk_smul (γ : SL(2, ℝ)) (hγ : γ ∈ Γ) (z : ℍ) :
    (Quotient.mk'' (γ • z) : Γ.ModularCurve) = Quotient.mk'' z :=
  Quotient.sound' ⟨⟨γ, hγ⟩, rfl⟩

/-- `ℍ` has infinite hyperbolic volume (the strip `1 < Im z < 2` already does). -/
lemma volume_univ_upperHalfPlane : volume (Set.univ : Set ℍ) = ⊤ := by
  set S : Set ℂ := Complex.im ⁻¹' Set.Ioo 1 2
  have hSm : MeasurableSet S := measurableSet_Ioo.preimage Complex.measurable_im
  have hS : S ⊆ Set.range UpperHalfPlane.coe := fun w hw =>
    ⟨⟨w, lt_trans one_pos hw.1⟩, rfl⟩
  have hSvol : volume S = ⊤ := by
    have : S = Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ Set.Ioo 1 2) := by
      ext w; simp [S, Complex.measurableEquivRealProd]
    rw [this, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_univ, Real.volume_Ioo]
    norm_num
  have hle := measure_mono (μ := (volume : Measure ℍ)) (Set.subset_univ (UpperHalfPlane.coe ⁻¹' S))
  rw [UpperHalfPlane.volume_eq_lintegral, Set.image_preimage_eq_of_subset hS] at hle
  have hlow : ∫⁻ _ in S, (4⁻¹ : ENNReal) ≤ ∫⁻ z in S, ↑((1 / ‖z.im‖₊) ^ 2 : NNReal) := by
    refine setLIntegral_mono' hSm fun z hz => ?_
    have h1 : (0 : ℝ) < z.im := lt_trans one_pos hz.1
    have h4 : ((4 : NNReal))⁻¹ ≤ (1 / ‖z.im‖₊) ^ 2 := by
      rw [← NNReal.coe_le_coe]
      simp only [NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_pow,
        coe_nnnorm, Real.norm_eq_abs, abs_of_pos h1, one_div, inv_pow]
      exact inv_anti₀ (by positivity) (by nlinarith [hz.2])
    calc (4⁻¹ : ENNReal) = ((4⁻¹ : NNReal) : ENNReal) := by simp
      _ ≤ _ := ENNReal.coe_le_coe.2 h4
  rw [setLIntegral_const, hSvol, ENNReal.mul_top (by norm_num)] at hlow
  exact top_le_iff.1 (hlow.trans hle)

/-- Non-instance: the trivial group (discrete, torsion-free, fundamental domain `ℍ`) is not a
torsion-free lattice, because `ℍ` has infinite hyperbolic volume. Catches a predicate that drops
the finite-covolume condition `covolume_ne_top`.
Catalogue: nt-def-fuchsian-group-of-finite-covolume-and-its-modular-curve. -/
theorem not_isTorsionFreeLattice_bot : ¬ (⊥ : Subgroup SL(2, ℝ)).IsTorsionFreeLattice := by
  intro h
  apply h.covolume_ne_top
  unfold covolume
  rw [dif_pos h.hasFundamentalDomain]
  have hs := h.hasFundamentalDomain.ExistsIsFundamentalDomain.choose_spec
  refine top_le_iff.1 (volume_univ_upperHalfPlane ▸ measure_mono_ae ?_)
  filter_upwards [hs.ae_covers] with x ⟨g, hg⟩ _
  rwa [Subgroup.smul_def, Subgroup.mem_bot.1 g.2, one_smul] at hg

/-- Non-instance: `SL(2, ℝ)` itself is not discrete (`t ↦ (1 t; 0 1)` is a continuous injective
path), so it is not a torsion-free lattice. Catches a predicate that drops discreteness.
Catalogue: nt-def-fuchsian-group-of-finite-covolume-and-its-modular-curve. -/
theorem not_isTorsionFreeLattice_top : ¬ (⊤ : Subgroup SL(2, ℝ)).IsTorsionFreeLattice := by
  intro h
  have hd := h.discreteTopology
  let u : ℝ → (⊤ : Subgroup SL(2, ℝ)) := fun t =>
    ⟨⟨!![1, t; 0, 1], by simp [det_fin_two]⟩, Subgroup.mem_top _⟩
  have hu : Continuous u := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have hopen : IsOpen (u ⁻¹' {1}) := (isOpen_discrete _).preimage hu
  have hset : u ⁻¹' {1} = {0} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro ht
      have := congrArg (fun g : (⊤ : Subgroup SL(2, ℝ)) =>
        ((g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ht
      simpa [u] using this
    · rintro rfl
      refine Subtype.ext ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u]
  rw [hset] at hopen
  exact not_isOpen_singleton (0 : ℝ) hopen

/-- Degenerate case: the trivial group has no cusps (no parabolic element). Catches cusps taken
as all of `ℙ¹(ℝ)` modulo `Γ` (dropping the parabolic-fixed-point condition).
Catalogue: nt-con-cusps-of-a-fuchsian-group-and-the-local-q-parameter. -/
theorem cusps_bot_isEmpty : IsEmpty (⊥ : Subgroup SL(2, ℝ)).Cusps := by
  refine ⟨fun c => ?_⟩
  induction c using Quotient.inductionOn' with
  | h x =>
    obtain ⟨g, hg, hpar, -⟩ := (x.2 : IsCusp x.1 _)
    rw [Subgroup.map_bot, Subgroup.mem_bot] at hg
    subst hg
    exact hpar.1 ⟨1, by simp⟩

/-- `SL(2, ℤ)` has a cusp: `∞`, fixed by the parabolic `T`. Catches a cusp set that is always
empty (e.g. the parabolic condition strengthened to something no element satisfies).
Catalogue: nt-con-cusps-of-a-fuchsian-group-and-the-local-q-parameter. -/
theorem cusps_levelOne_nonempty : Nonempty levelOne.Cusps := by
  have h : IsCusp OnePoint.infty (levelOne.map (SpecialLinearGroup.mapGL ℝ)) := by
    rw [levelOne_map]
    exact isCusp_SL2Z_iff'.2 ⟨1, by simp⟩
  exact ⟨Quotient.mk'' ⟨OnePoint.infty, h⟩⟩

/-- In the coordinate `z' = σ⁻¹ z` of the cusp `σ ∞`, `q = e^{2πi z'}`. Catches the coordinate
`σ z` in place of `σ⁻¹ z`, and the wrong sign `e^{-2πiz}`.
Catalogue: nt-con-cusps-of-a-fuchsian-group-and-the-local-q-parameter. -/
theorem cuspParameter_smul (σ : SL(2, ℝ)) (z : ℍ) :
    UpperHalfPlane.cuspParameter σ (σ • z) = Function.Periodic.qParam 1 (z : ℂ) := by
  simp [UpperHalfPlane.cuspParameter]

/-- `q` lies in the punctured unit disc `|q| < 1` (Deligne (2.6)(b)). Catches the wrong sign
`q = e^{-2πiz}` (which has `|q| > 1` on `ℍ`).
Catalogue: nt-con-cusps-of-a-fuchsian-group-and-the-local-q-parameter. -/
theorem norm_cuspParameter_lt_one (σ : SL(2, ℝ)) (z : ℍ) :
    ‖UpperHalfPlane.cuspParameter σ z‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one one_pos (σ⁻¹ • z).im_pos

/-- `T = (1 1; 0 1)` acts on `U = ℝ²` by `(x, y) ↦ (x + y, y)` (column vectors). Catches the
trivial representation and the transposed (row-vector, Deligne right-action) convention.
Catalogue: nt-con-local-system-of-an-elliptic-modular-curve. -/
theorem localSystem_tR (h : tR ∈ Γ) (v : Fin 2 → ℝ) :
    Γ.localSystem ⟨tR, h⟩ v = ![v 0 + v 1, v 1] := by
  change SpecialLinearGroup.toLin' tR v = _
  rw [SpecialLinearGroup.toLin'_apply]
  ext i; fin_cases i <;> simp [tR, Matrix.toLin'_apply, mulVec, dotProduct, Fin.sum_univ_two]

/-- `-1` acts on `U` by `-1`. Catches the trivial representation (and any projective `PSL₂`
version that forgets the sign).
Catalogue: nt-con-local-system-of-an-elliptic-modular-curve. -/
theorem localSystem_neg_one (h : (-1 : SL(2, ℝ)) ∈ Γ) (v : Fin 2 → ℝ) :
    Γ.localSystem ⟨-1, h⟩ v = -v := by
  change SpecialLinearGroup.toLin' (-1) v = _
  rw [SpecialLinearGroup.toLin'_apply]
  simp [SpecialLinearGroup.coe_neg]

/-- On `U_1 = U`, `T e₂ = e₁ + e₂`. Catches a `Sym^k` that ignores `ρ` (trivial action) or a
`U_k` built from the trivial representation instead of `U`.
Catalogue: nt-con-symmetric-power-of-the-standard-local-system-on-a-modular-cu. -/
theorem symLocalSystem_one_tR (h : tR ∈ Γ) :
    Γ.symLocalSystem 1 ⟨tR, h⟩ (SymmetricPower.tprod ℝ fun _ => ![0, 1]) =
      SymmetricPower.tprod ℝ (fun _ => ![1, 0]) + SymmetricPower.tprod ℝ (fun _ => ![0, 1]) := by
  change SymmetricPower.mapLinear (Γ.localSystem ⟨tR, h⟩) _ = _
  rw [mapLinear_tprod, ← tprod_fin_one_add]
  congr 1; funext _; rw [localSystem_tR]; ext i; fin_cases i <;> simp

/-- Characterisation 4: `-1` acts on `U_2 = Sym² U` by `(-1)² = 1`. Catches a `Sym^k ρ` that
applies `ρ` once instead of in every factor (it would act by `-1`).
Catalogue: nt-con-symmetric-power-of-the-standard-local-system-on-a-modular-cu. -/
theorem symLocalSystem_two_neg_one (h : (-1 : SL(2, ℝ)) ∈ Γ) (f : Fin 2 → Fin 2 → ℝ) :
    Γ.symLocalSystem 2 ⟨-1, h⟩ (SymmetricPower.tprod ℝ f) = SymmetricPower.tprod ℝ f := by
  change SymmetricPower.mapLinear (Γ.localSystem ⟨-1, h⟩) _ = _
  rw [mapLinear_tprod]
  simp only [localSystem_neg_one]
  have := (SymmetricPower.tprod ℝ (ι := Fin 2) (M := Fin 2 → ℝ)).map_smul_univ
    (fun _ => (-1 : ℝ)) f
  simpa [Fin.prod_univ_two] using this

/-- `U_k ⊗ ℂ` is the base change of `U_k`: `γ (a ⊗ m) = a ⊗ γ m`. Catches a complexification
of the wrong representation (e.g. the trivial one).
Catalogue: nt-con-symmetric-power-of-the-standard-local-system-on-a-modular-cu. -/
theorem complexSymLocalSystem_tmul (γ : Γ) (a : ℂ) (m : Sym[ℝ]^k (Fin 2 → ℝ)) :
    Γ.complexSymLocalSystem k γ (a ⊗ₜ m) = a ⊗ₜ Γ.symLocalSystem k γ m :=
  LinearMap.baseChange_tmul (Γ.symLocalSystem k γ) a m

/-- `H⁰(X̄/Γ, ω^{⊗4})` for `SL(2, ℤ)` is a line (spanned by `E₄`). Catches sections required to
vanish at the cusps (cusp forms, `S₄ = 0`) instead of extending over them.
Catalogue: nt-con-canonical-extension-of-the-hodge-bundle-to-the-cusps. -/
theorem rank_hodgeSections_levelOne_four : Module.rank ℂ (levelOne.hodgeSections 4) = 1 := by
  show Module.rank ℂ (ModularForm (levelOne.map (SpecialLinearGroup.mapGL ℝ)) 4) = 1
  have key : ∀ (G : Subgroup (GL (Fin 2) ℝ)) [G.HasDetOne], G = 𝒮ℒ →
      Module.rank ℂ (ModularForm G 4) = 1 := by
    rintro G _ rfl
    exact ModularForm.levelOne_weight_four_rank_one
  exact key _ levelOne_map

/-- Degenerate case: `H⁰(X̄/Γ, ω^{⊗0}) = H⁰(X̄/Γ, 𝒪)` for `SL(2, ℤ)` is the constants. Catches the
vanishing condition at the cusps (which would kill the constants).
Catalogue: nt-con-canonical-extension-of-the-hodge-bundle-to-the-cusps. -/
theorem rank_hodgeSections_levelOne_zero : Module.rank ℂ (levelOne.hodgeSections 0) = 1 := by
  show Module.rank ℂ (ModularForm (levelOne.map (SpecialLinearGroup.mapGL ℝ)) 0) = 1
  have key : ∀ (G : Subgroup (GL (Fin 2) ℝ)) [G.HasDetOne], G = 𝒮ℒ →
      Module.rank ℂ (ModularForm G 0) = 1 := by
    rintro G _ rfl
    exact ModularForm.levelOne_weight_zero_rank_one
  exact key _ levelOne_map

/-- `S₁₂(SL(2, ℤ))` (`k = 10`) is one-dimensional, spanned by `Δ`. Catches the weight
`k` in place of `k + 2` (`S₁₀ = 0`) and non-cuspidal forms (`M₁₂` has dimension 2).
Catalogue: nt-def-space-of-cusp-forms-of-a-given-weight-for-a-fuchsian-group. -/
theorem rank_cuspForms_levelOne_ten : Module.rank ℂ (levelOne.cuspForms 10) = 1 := by
  show Module.rank ℂ (CuspForm (levelOne.map (SpecialLinearGroup.mapGL ℝ)) 12) = 1
  have key : ∀ (G : Subgroup (GL (Fin 2) ℝ)) [G.HasDetOne], G = 𝒮ℒ →
      Module.rank ℂ (CuspForm G 12) = 1 := by
    rintro G _ rfl
    exact CuspForm.rank_eq_one_of_weight_eq_twelve
  exact key _ levelOne_map

/-- `S₄(SL(2, ℤ)) = 0` (`k = 2`). Catches non-cuspidal forms (`E₄` would survive).
Catalogue: nt-def-space-of-cusp-forms-of-a-given-weight-for-a-fuchsian-group. -/
theorem rank_cuspForms_levelOne_two : Module.rank ℂ (levelOne.cuspForms 2) = 0 := by
  show Module.rank ℂ (CuspForm (levelOne.map (SpecialLinearGroup.mapGL ℝ)) 4) = 0
  have key : ∀ (G : Subgroup (GL (Fin 2) ℝ)) [G.HasDetOne], G = 𝒮ℒ →
      Module.rank ℂ (CuspForm G 4) = 0 := by
    rintro G _ rfl
    exact CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num)
  exact key _ levelOne_map

/-- Degenerate case `k = 0`: `(z e₁ + e₂)^0 = 1`. Catches a wrong normalisation of the constant
term (e.g. a factor `z`). Every binomial coefficient is `1` at `k = 0`, so a missing one is caught
by `hodgeVector_two`, not here.
Catalogue: nt-con-eichler-shimura-map-holomorphic-part. -/
theorem hodgeVector_zero (z : ℂ) :
    UpperHalfPlane.hodgeVector 0 z =
      (1 : ℂ) ⊗ₜ SymmetricPower.tprod ℝ (fun _ : Fin 0 => ![1, 0]) := by
  simp only [UpperHalfPlane.hodgeVector, zero_add, Finset.sum_range_one, Nat.choose_zero_right,
    Nat.cast_one, pow_zero, mul_one]
  congr 2
  funext j; exact j.elim0

/-- Degenerate case, weight `2`: `L f = f ⊗ 1`. Catches a sign or scalar in `L`.
Catalogue: nt-con-eichler-shimura-map-holomorphic-part. -/
theorem eichlerShimuraL_zero (f : Γ.cuspForms 0) (z : ℍ) :
    Γ.eichlerShimuraL 0 f z = (f z) ⊗ₜ SymmetricPower.tprod ℝ (fun _ : Fin 0 => ![1, 0]) := by
  change f z • UpperHalfPlane.hodgeVector 0 z = _
  rw [hodgeVector_zero, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- `k = 2`: `(z e₁ + e₂)² = e₂e₂ + 2z e₁e₂ + z² e₁e₁`. Catches a missing binomial coefficient
(the middle coefficient would be `z`, not `2z`), which `k = 0` and `k = 1` cannot see.
Catalogue: nt-con-eichler-shimura-map-holomorphic-part. -/
theorem hodgeVector_two (z : ℂ) :
    UpperHalfPlane.hodgeVector 2 z =
      (1 : ℂ) ⊗ₜ SymmetricPower.tprod ℝ (![![0, 1], ![0, 1]] : Fin 2 → Fin 2 → ℝ) +
        (2 * z) ⊗ₜ SymmetricPower.tprod ℝ (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) +
        (z ^ 2) ⊗ₜ SymmetricPower.tprod ℝ (![![1, 0], ![1, 0]] : Fin 2 → Fin 2 → ℝ) := by
  have e0 : (fun j : Fin 2 => if (j : ℕ) < 0 then (![1, 0] : Fin 2 → ℝ) else ![0, 1]) =
      ![![0, 1], ![0, 1]] := by funext j; fin_cases j <;> rfl
  have e1 : (fun j : Fin 2 => if (j : ℕ) < 1 then (![1, 0] : Fin 2 → ℝ) else ![0, 1]) =
      ![![1, 0], ![0, 1]] := by funext j; fin_cases j <;> rfl
  have e2 : (fun j : Fin 2 => if (j : ℕ) < 2 then (![1, 0] : Fin 2 → ℝ) else ![0, 1]) =
      ![![1, 0], ![1, 0]] := by funext j; fin_cases j <;> rfl
  rw [UpperHalfPlane.hodgeVector, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, e0, e1, e2]
  norm_num

/-- Weight `3` (`k = 1`): `L f = (f z · z) e₁ + f z e₂`, i.e. `f(z) (z e₁ + e₂)`. Catches the
vector `(1, z)` in place of `(z, 1)`, a missing factor `f z` in either slot, and a sign in `L`.
Catalogue: nt-con-eichler-shimura-map-holomorphic-part. -/
theorem eichlerShimuraL_one (f : Γ.cuspForms 1) (z : ℍ) :
    Γ.eichlerShimuraL 1 f z =
      (f z * z) ⊗ₜ SymmetricPower.tprod ℝ (fun _ : Fin 1 => ![1, 0]) +
        f z ⊗ₜ SymmetricPower.tprod ℝ (fun _ : Fin 1 => ![0, 1]) := by
  change f z • UpperHalfPlane.hodgeVector 1 z = _
  simp only [UpperHalfPlane.hodgeVector, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, pow_zero, pow_one,
    Nat.not_lt_zero, if_false, Fin.is_lt, if_true, smul_add, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]
  rw [add_comm]

/-- Characterisation 2 at `γ = T`, `k = 1`: `T (z e₁ + e₂) = (z + 1) e₁ + e₂` (`cz + d = 1`).
Catches the vector `(1, z)` in place of `(z, 1)` and a trivial action on `U_k ⊗ ℂ`.
Catalogue: nt-con-eichler-shimura-map-holomorphic-part. -/
theorem complexSymLocalSystem_hodgeVector_tR (h : tR ∈ Γ) (z : ℂ) :
    Γ.complexSymLocalSystem 1 ⟨tR, h⟩ (UpperHalfPlane.hodgeVector 1 z) =
      UpperHalfPlane.hodgeVector 1 (z + 1) := by
  have e1 : Γ.symLocalSystem 1 ⟨tR, h⟩ (SymmetricPower.tprod ℝ fun _ => ![1, 0]) =
      SymmetricPower.tprod ℝ fun _ => ![1, 0] := by
    change SymmetricPower.mapLinear (Γ.localSystem ⟨tR, h⟩) _ = _
    rw [mapLinear_tprod]
    congr 1; funext _; rw [localSystem_tR]; ext i; fin_cases i <;> simp
  simp only [UpperHalfPlane.hodgeVector, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    map_add, complexSymLocalSystem_tmul]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, pow_zero, pow_one,
    Nat.not_lt_zero, if_false, Fin.is_lt, if_true, symLocalSystem_one_tR, e1, tmul_add, add_tmul]
  abel

/-- Degenerate case `δ 0 = 0`: a primitive of `0` is constant, so its cocycle is a coboundary.
Catches a graph that does not tie `F` to `ω` (any cocycle of the shape `F(γz) - γF(z)`).
Catalogue: nt-con-period-map-comparison-map-to-de-rham-cohomology. -/
theorem periodMapRel_zero (x : H1 (Rep.of (Γ.complexSymLocalSystem k)))
    (hx : Γ.periodMapRel k 0 x) : x = 0 := by
  obtain ⟨F, c, hF, hc, rfl⟩ := hx
  have hconst : ∀ z w : ℍ, F z = F w := fun z w => by
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
    rw [map_sub, sub_eq_zero]
    have key := UpperHalfPlane.isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected
      (f := fun w : ℂ => φ (F (UpperHalfPlane.ofComplex w)))
      (fun w hw => (hF φ ⟨w, hw⟩).differentiableAt.differentiableWithinAt)
      (fun w hw => by simpa using (hF φ ⟨w, hw⟩).deriv) z.im_pos w.im_pos
    simpa [UpperHalfPlane.ofComplex_apply] using key
  refine (H1π_eq_zero_iff c).2 ⟨-F UpperHalfPlane.I, funext fun γ => ?_⟩
  change (Rep.of (Γ.complexSymLocalSystem k)).ρ γ (-F UpperHalfPlane.I) -
    (-F UpperHalfPlane.I) = _
  rw [hc γ UpperHalfPlane.I, hconst (γ • UpperHalfPlane.I) UpperHalfPlane.I, map_neg]
  change -(Γ.complexSymLocalSystem k γ (F UpperHalfPlane.I)) - _ = _
  abel

/-- `δ` is `ℂ`-linear: `δ (i ω) = i δ ω`. Catches a conjugation slipped into `δ`.
Catalogue: nt-con-period-map-comparison-map-to-de-rham-cohomology. -/
theorem periodMapRel_smul_I (ω : ℍ → 𝕍 k) (x : H1 (Rep.of (Γ.complexSymLocalSystem k)))
    (hx : Γ.periodMapRel k ω x) : Γ.periodMapRel k (Complex.I • ω) (Complex.I • x) := by
  obtain ⟨F, c, hF, hc, rfl⟩ := hx
  refine ⟨Complex.I • F, Complex.I • c, fun φ z => ?_, fun γ z => ?_, map_smul _ _ _⟩
  · simpa using (hF φ z).const_mul Complex.I
  · change Complex.I • c γ = _
    simp [hc γ z, smul_sub]

/-- The empty product `e_∅ ∈ Sym⁰(ℝ²)`. -/
abbrev eEmpty : Sym[ℝ]^0 (Fin 2 → ℝ) := SymmetricPower.tprod ℝ fun _ : Fin 0 => ![1, 0]

/-- The linear form `Sym⁰(ℝ²) → ℝ` sending the empty product to `1`. -/
def symZeroForm : Sym[ℝ]^0 (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun := AddCon.lift _ (PiTensorProduct.lift
      (MultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => Fin 2 → ℝ) (1 : ℝ))).toAddMonoidHom <|
    AddCon.addConGen_le.2 fun x y h => by
      cases h with
      | perm e g =>
        rw [AddCon.ker_rel]
        change PiTensorProduct.lift _ (⨂ₜ[ℝ] i, g i) = PiTensorProduct.lift _ (⨂ₜ[ℝ] i, g (e i))
        rw [PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
        rfl
  map_add' := map_add _
  map_smul' r x := AddCon.induction_on x fun t => (PiTensorProduct.lift _).map_smul r t

/-- `1 ⊗ e_∅ ≠ 0` in `U₀ ⊗ ℂ`. -/
lemma one_tmul_eEmpty_ne_zero : ((1 : ℂ) ⊗ₜ[ℝ] eEmpty) ≠ 0 := by
  intro h
  have := congrArg ((TensorProduct.rid ℝ ℂ).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id symZeroForm) h
  have h1 : symZeroForm eEmpty = 1 := by
    change PiTensorProduct.lift _ (PiTensorProduct.tprod ℝ _) = (1 : ℝ)
    rw [PiTensorProduct.lift.tprod]
    rfl
  simp [h1] at this

/-- `U₀ ⊗ ℂ` is the trivial representation. -/
lemma complexSymLocalSystem_zero_apply (γ : Γ) (v : 𝕍 0) :
    Γ.complexSymLocalSystem 0 γ v = v := by
  have h : Γ.symLocalSystem 0 γ = LinearMap.id := by
    refine LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℝ (Fin 0) (Fin 2 → ℝ)) ?_
    intro w
    change SymmetricPower.mapLinear _ _ = _
    rw [mapLinear_tprod, LinearMap.id_apply]
    congr 1
    funext i
    exact i.elim0
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => rw [complexSymLocalSystem_tmul, h, LinearMap.id_apply]
  | add v w hv hw => rw [map_add, hv, hw]

/-- `Tⁿ = (1 n; 0 1)` in `SL(2, ℝ)`. -/
lemma coe_tR_zpow (n : ℤ) :
    ((tR ^ n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (n : ℝ); 0, 1] := by
  have : tR = SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.T := by
    ext i j
    rw [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, ModularGroup.coe_T]
    fin_cases i <;> fin_cases j <;> simp [tR]
  rw [this, ← map_zpow, SpecialLinearGroup.map_apply_coe, ModularGroup.coe_T_zpow]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every element of `⟨T⟩` is `(1 b; 0 1)`, `b` its upper-right entry. -/
lemma coe_zpowers_tR (γ : Subgroup.zpowers tR) :
    ((γ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, (γ : SL(2, ℝ)) 0 1; 0, 1] := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 γ.2
  rw [← hn, coe_tR_zpow]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The cocycle `(1 b; 0 1) ↦ b ⊗ e_∅` of `⟨T⟩` in the trivial `U₀ ⊗ ℂ`. -/
def translationCocycle : cocycles₁ (Rep.of ((Subgroup.zpowers tR).complexSymLocalSystem 0)) :=
  ⟨fun γ => (((γ : SL(2, ℝ)) 0 1 : ℝ) : ℂ) ⊗ₜ eEmpty, (mem_cocycles₁_iff _).2 fun g h => by
    change _ = (Subgroup.zpowers tR).complexSymLocalSystem 0 g _ + _
    rw [complexSymLocalSystem_zero_apply, ← add_tmul]
    congr 1
    have hg := coe_zpowers_tR g
    have hh := coe_zpowers_tR h
    have : ((g * h : Subgroup.zpowers tR) : SL(2, ℝ)) 0 1 =
        ((g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (h : SL(2, ℝ)) 0 1 +
          (g : SL(2, ℝ)) 0 1 * ((h : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [this, hg, hh]
    simp [add_comm]⟩

/-- On `ℍ`, `(1 b; 0 1) z = z + b`. -/
lemma coe_zpowers_tR_smul (γ : Subgroup.zpowers tR) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) = z + (((γ : SL(2, ℝ)) 0 1 : ℝ) : ℂ) := by
  rw [Subgroup.smul_def, UpperHalfPlane.coe_specialLinearGroup_apply]
  have h := coe_zpowers_tR γ
  have h00 : (γ : SL(2, ℝ)) 0 0 = 1 := by rw [h]; simp
  have h10 : (γ : SL(2, ℝ)) 1 0 = 0 := by rw [h]; simp
  have h11 : (γ : SL(2, ℝ)) 1 1 = 1 := by rw [h]; simp
  simp [h00, h10, h11]

/-- `z ↦ z ⊗ e_∅` is a primitive of the constant form `1 ⊗ e_∅`. -/
lemma hasDerivAt_id_tmul_eEmpty (φ : Module.Dual ℂ (𝕍 0)) (z : ℍ) :
    HasDerivAt (fun w : ℂ => φ (((UpperHalfPlane.ofComplex w : ℍ) : ℂ) ⊗ₜ eEmpty))
      (φ ((1 : ℂ) ⊗ₜ eEmpty)) z := by
  have key : ∀ w : ℂ, φ (w ⊗ₜ eEmpty) = w * φ ((1 : ℂ) ⊗ₜ eEmpty) := fun w => by
    have e : w ⊗ₜ[ℝ] eEmpty = w • ((1 : ℂ) ⊗ₜ[ℝ] eEmpty) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, smul_eq_mul]
  have hd : HasDerivAt (fun w : ℂ => w * φ ((1 : ℂ) ⊗ₜ eEmpty)) (φ ((1 : ℂ) ⊗ₜ eEmpty)) z := by
    simpa using (hasDerivAt_id (z : ℂ)).mul_const (φ ((1 : ℂ) ⊗ₜ eEmpty))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw, key]

/-- The translation cocycle is not a coboundary. -/
lemma H1π_translationCocycle_ne_zero : H1π _ translationCocycle ≠ 0 := by
  intro h
  obtain ⟨y, hy⟩ := (H1π_eq_zero_iff _).1 h
  have := congrFun hy ⟨tR, Subgroup.mem_zpowers tR⟩
  change (Subgroup.zpowers tR).complexSymLocalSystem 0 _ y - y = _ at this
  rw [complexSymLocalSystem_zero_apply, sub_self] at this
  refine one_tmul_eEmpty_ne_zero ?_
  have e : ((tR : SL(2, ℝ)) 0 1 : ℂ) = 1 := by simp [tR]
  change (0 : 𝕍 0) = (((tR : SL(2, ℝ)) 0 1 : ℝ) : ℂ) ⊗ₜ eEmpty at this
  rw [e] at this
  exact this.symm

/-- Existence, `δ 0 = 0`: `F = 0` and the zero cocycle relate `ω = 0` to `0`. Catches the empty
relation (a graph that relates nothing).
Catalogue: nt-con-period-map-comparison-map-to-de-rham-cohomology. -/
theorem periodMapRel_zero_zero : Γ.periodMapRel k 0 0 := by
  refine ⟨0, 0, fun φ z => ?_, fun γ z => ?_, map_zero _⟩
  · simpa using hasDerivAt_const (z : ℂ) (0 : ℂ)
  · simp only [Pi.zero_apply, map_zero, sub_zero]
    rfl

/-- `δ` takes a nonzero value: for `Γ = ⟨T⟩`, `k = 0` and `ω = 1 ⊗ e_∅` (primitive `z ⊗ e_∅`), the
cocycle `Tⁿ ↦ n` is related, and it is not a coboundary (`U₀ ⊗ ℂ` is trivial). Catches `δ = 0`
(e.g. a graph forced to `x = 0`) and the empty relation.
Catalogue: nt-con-period-map-comparison-map-to-de-rham-cohomology. -/
theorem exists_periodMapRel_ne_zero :
    ∃ x, (Subgroup.zpowers tR).periodMapRel 0 (fun _ => (1 : ℂ) ⊗ₜ eEmpty) x ∧ x ≠ 0 :=
  ⟨H1π _ translationCocycle, ⟨fun z => (z : ℂ) ⊗ₜ eEmpty, translationCocycle,
    fun φ z => hasDerivAt_id_tmul_eEmpty φ z, fun γ z => by
      rw [complexSymLocalSystem_zero_apply, ← sub_tmul, coe_zpowers_tR_smul, add_sub_cancel_left]
      rfl, rfl⟩, H1π_translationCocycle_ne_zero⟩

/-- Complex conjugation on `U_k ⊗ ℂ`: `conj (i v) = -i conj v`. Catches the identity in place of
`conj ⊗ id`.
Catalogue: nt-con-eichler-shimura-map-combined-holomorphic-and-antiholomorphic. -/
theorem conjCoeff_smul_I (v : 𝕍 k) :
    UpperHalfPlane.conjCoeff k (Complex.I • v) =
      (-Complex.I) • UpperHalfPlane.conjCoeff k v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp [UpperHalfPlane.conjCoeff, TensorProduct.smul_tmul', TensorProduct.neg_tmul]
  | add v w hv hw => rw [smul_add, map_add, hv, hw, map_add, smul_add]

/-- `σ` is conjugate-linear: `σ (i ω) = -i σ ω`. Catches `σ = δ` (no conjugation) and the
identity in place of complex conjugation.
Catalogue: nt-con-eichler-shimura-map-combined-holomorphic-and-antiholomorphic. -/
theorem conjPeriodMapRel_smul_I (ω : ℍ → 𝕍 k) (x : H1 (Rep.of (Γ.complexSymLocalSystem k)))
    (hx : Γ.conjPeriodMapRel k ω x) :
    Γ.conjPeriodMapRel k (Complex.I • ω) ((-Complex.I) • x) := by
  obtain ⟨F, c, hF, hc, rfl⟩ := hx
  refine ⟨Complex.I • F, (-Complex.I) • c, fun φ z => ?_, fun γ z => ?_, map_smul _ _ _⟩
  · simpa using (hF φ z).const_mul Complex.I
  · change (-Complex.I) • c γ = _
    rw [hc γ z]
    simp only [Pi.smul_apply, map_smul, ← smul_sub, conjCoeff_smul_I]

/-- `sh (0, ḡ) = σ (L g)`: the holomorphic part of `sh` vanishes at `f = 0`. Catches `sh` built
with `δ` (not `σ`) on the antiholomorphic summand, or with the summands swapped.
Catalogue: nt-con-eichler-shimura-map-combined-holomorphic-and-antiholomorphic. -/
theorem eichlerShimuraRel_zero_left (g : Γ.cuspForms k)
    (x : H1 (Rep.of (Γ.complexSymLocalSystem k))) (h : Γ.eichlerShimuraRel k 0 g x) :
    Γ.conjPeriodMapRel k (Γ.eichlerShimuraL k g) x := by
  obtain ⟨y, z, hy, hz, rfl⟩ := h
  rw [map_zero] at hy
  rw [periodMapRel_zero Γ k y hy, zero_add]
  exact hz

/-- `conj ⊗ id` on a pure tensor: `conj (a ⊗ m) = ā ⊗ m`. Catches the identity, and a
conjugation acting on the `U_k` factor.
Catalogue: nt-con-eichler-shimura-map-combined-holomorphic-and-antiholomorphic. -/
theorem conjCoeff_tmul (a : ℂ) (m : Sym[ℝ]^k (Fin 2 → ℝ)) :
    UpperHalfPlane.conjCoeff k (a ⊗ₜ m) = (starRingEnd ℂ a) ⊗ₜ m :=
  rfl

/-- Existence, `σ 0 = 0`. Catches the empty relation.
Catalogue: nt-con-eichler-shimura-map-combined-holomorphic-and-antiholomorphic. -/
theorem conjPeriodMapRel_zero_zero : Γ.conjPeriodMapRel k 0 0 := by
  refine ⟨0, 0, fun φ z => ?_, fun γ z => ?_, map_zero _⟩
  · simpa using hasDerivAt_const (z : ℂ) (0 : ℂ)
  · simp only [Pi.zero_apply, map_zero, sub_zero]
    rfl

/-- `σ` takes a nonzero value: in the example of `exists_periodMapRel_ne_zero` the cocycle
`Tⁿ ↦ n` is real, so `conj` fixes it and it is related by `σ`. Catches `σ = 0` and the empty
relation.
Catalogue: nt-con-eichler-shimura-map-combined-holomorphic-and-antiholomorphic. -/
theorem exists_conjPeriodMapRel_ne_zero :
    ∃ x, (Subgroup.zpowers tR).conjPeriodMapRel 0 (fun _ => (1 : ℂ) ⊗ₜ eEmpty) x ∧ x ≠ 0 :=
  ⟨H1π _ translationCocycle, ⟨fun z => (z : ℂ) ⊗ₜ eEmpty, translationCocycle,
    fun φ z => hasDerivAt_id_tmul_eEmpty φ z, fun γ z => by
      rw [complexSymLocalSystem_zero_apply, ← sub_tmul, coe_zpowers_tR_smul, add_sub_cancel_left,
        conjCoeff_tmul, Complex.conj_ofReal]
      rfl, rfl⟩, H1π_translationCocycle_ne_zero⟩

/-- `conj ⊗ id` commutes with the real representation `U_k ⊗ ℂ`. -/
lemma conjCoeff_complexSymLocalSystem (γ : Γ) (v : 𝕍 k) :
    UpperHalfPlane.conjCoeff k (Γ.complexSymLocalSystem k γ v) =
      Γ.complexSymLocalSystem k γ (UpperHalfPlane.conjCoeff k v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => rw [complexSymLocalSystem_tmul, conjCoeff_tmul, conjCoeff_tmul,
      complexSymLocalSystem_tmul]
  | add v w hv hw => simp only [map_add, hv, hw]

/-- `σ 0 = 0` (as for `δ`, a primitive of `0` is constant). -/
lemma conjPeriodMapRel_zero (x : H1 (Rep.of (Γ.complexSymLocalSystem k)))
    (hx : Γ.conjPeriodMapRel k 0 x) : x = 0 := by
  obtain ⟨F, c, hF, hc, rfl⟩ := hx
  have hconst : ∀ z w : ℍ, F z = F w := fun z w => by
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
    rw [map_sub, sub_eq_zero]
    have key := UpperHalfPlane.isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected
      (f := fun w : ℂ => φ (F (UpperHalfPlane.ofComplex w)))
      (fun w hw => (hF φ ⟨w, hw⟩).differentiableAt.differentiableWithinAt)
      (fun w hw => by simpa using (hF φ ⟨w, hw⟩).deriv) z.im_pos w.im_pos
    simpa [UpperHalfPlane.ofComplex_apply] using key
  refine (H1π_eq_zero_iff c).2 ⟨-UpperHalfPlane.conjCoeff k (F UpperHalfPlane.I),
    funext fun γ => ?_⟩
  change (Rep.of (Γ.complexSymLocalSystem k)).ρ γ (-UpperHalfPlane.conjCoeff k
    (F UpperHalfPlane.I)) - (-UpperHalfPlane.conjCoeff k (F UpperHalfPlane.I)) = _
  rw [hc γ UpperHalfPlane.I, hconst (γ • UpperHalfPlane.I) UpperHalfPlane.I, map_neg, map_sub,
    conjCoeff_complexSymLocalSystem]
  change -(Γ.complexSymLocalSystem k γ _) - _ = _
  abel

/-- Existence, `sh (0, 0̄) = 0`. Catches the empty relation.
Catalogue: nt-con-eichler-shimura-map-combined-holomorphic-and-antiholomorphic. -/
theorem eichlerShimuraRel_zero_zero : Γ.eichlerShimuraRel k 0 0 0 :=
  ⟨0, 0, by rw [map_zero]; exact periodMapRel_zero_zero Γ k,
    by rw [map_zero]; exact conjPeriodMapRel_zero_zero Γ k, (add_zero 0).symm⟩

/-- `sh (f, 0̄) = δ (L f)`, both ways: the antiholomorphic part vanishes at `g = 0`, and every
`δ (L f)` is a value of `sh (f, 0̄)`. Catches `sh` with the summands swapped or with `δ` on the
antiholomorphic summand, and the empty relation.
Catalogue: nt-con-eichler-shimura-map-combined-holomorphic-and-antiholomorphic. -/
theorem eichlerShimuraRel_zero_right (f : Γ.cuspForms k)
    (x : H1 (Rep.of (Γ.complexSymLocalSystem k))) :
    Γ.eichlerShimuraRel k f 0 x ↔ Γ.periodMapRel k (Γ.eichlerShimuraL k f) x := by
  constructor
  · rintro ⟨y, z, hy, hz, rfl⟩
    rw [map_zero] at hz
    rw [conjPeriodMapRel_zero Γ k z hz, add_zero]
    exact hy
  · intro h
    exact ⟨x, 0, h, by rw [map_zero]; exact conjPeriodMapRel_zero_zero Γ k, (add_zero x).symm⟩

end EichlerShimuraSanity
