import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.WhittakerGLTwo
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Whittaker.Sanity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.ContinuousMonoidHom

noncomputable section

open MeasureTheory ValuativeRel Matrix
open scoped SchwartzMap

namespace WhittakerGLTwoSanity

open IsNonarchimedeanLocalField IsNonarchimedeanLocalField.GLTwo

/-- `√|4| = 2`. -/
theorem sqrt_abs_four : √|(4 : ℝ)| = 2 := by
  rw [abs_of_pos (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- `n^{1/2} ≠ 1` for `n > 1`. -/
theorem natCast_cpow_half_ne_one {n : ℕ} (hn : 1 < n) : (n : ℂ) ^ (1 / 2 : ℂ) ≠ 1 := by
  intro h
  have h2 := Complex.cpow_ofNat_inv_pow (n : ℂ) 2
  rw [show (1 / 2 : ℂ) = (2 : ℂ)⁻¹ by norm_num] at h
  rw [h, one_pow] at h2
  exact hn.ne' (by exact_mod_cast h2.symm)

/-- `∫_{(1,2]} dt/t = log 2`. -/
theorem integral_indicator_Ioc_inv :
    ∫ t : ℝ, (Set.Ioc (1 : ℝ) 2).indicator (fun t => ((t⁻¹ : ℝ) : ℂ)) t = Real.log 2 := by
  have h : ∫ t in Set.Ioc (1 : ℝ) 2, ((t⁻¹ : ℝ) : ℂ) = ((∫ t in Set.Ioc (1 : ℝ) 2, t⁻¹ : ℝ) : ℂ) :=
    integral_ofReal
  rw [integral_indicator measurableSet_Ioc, h, ← intervalIntegral.integral_of_le one_le_two,
    integral_inv_of_pos one_pos two_pos, div_one]

/-- The standard symplectic form `⟨x, y⟩ = x₁y₂ - x₂y₁` on `ℚ²`. -/
def sympForm : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x.1 * y.2 - x.2 * y.1)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- `⟨x, y⟩ = x₁y₂ - x₂y₁`. -/
theorem sympForm_apply (x y : ℚ × ℚ) : sympForm x y = x.1 * y.2 - x.2 * y.1 := rfl

/-- The line `ℚ e₁`, `e₁ = (1, 0)`. -/
abbrev lineE1 : Submodule ℚ (ℚ × ℚ) := ℚ ∙ ((1 : ℚ), (0 : ℚ))

/-- `ℚ e₁` is totally isotropic. -/
theorem lineE1_le_orthogonal : lineE1 ≤ sympForm.orthogonal lineE1 := by
  intro m hm
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro n hn
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hm
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hn
  simp [sympForm_apply]

/-- `diag(4, 1) ∈ GL(2, ℝ)`. -/
def diagFour : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![4, 0; 0, 1] (by norm_num [det_fin_two_of])

/-- `det diag(4, 1) = 4`. -/
theorem det_diagFour : ((GeneralLinearGroup.det diagFour : ℝˣ) : ℝ) = 4 := by
  rw [GeneralLinearGroup.val_det_apply]
  show Matrix.det !![(4 : ℝ), 0; 0, 1] = 4
  rw [det_fin_two_of]; norm_num

/-- `Φ₀ = 1_{(1,2]} ⊗ 1_{[1/2,1)}` on `ℝ²`. -/
def realShell : ℝ × ℝ → ℂ := fun x =>
  (Set.Ioc (1 : ℝ) 2).indicator 1 x.1 * (Set.Ico (1 / 2 : ℝ) 1).indicator 1 x.2

/-- `|·|_p : ℚ_[p]ˣ → ℂˣ`. -/
def padicAbs (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ →* ℂˣ :=
  Units.map (Complex.ofRealHom.toMonoidHom.comp (normHom : ℚ_[p] →*₀ ℝ).toMonoidHom)

/-- `|·|_p` is continuous. -/
theorem continuous_padicAbs (p : ℕ) [Fact p.Prime] : Continuous (padicAbs p) :=
  Continuous.units_map _ (Complex.continuous_ofReal.comp continuous_norm)

/-- The modulus character `δ(a, b) = |a|_p |b|_p⁻¹` of the diagonal torus `(ℚ_[p]ˣ)²` of
`GL(2, ℚ_p)`, a quasi-character (continuous, not unitary). -/
def torusModulus (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ × ℚ_[p]ˣ →ₜ* ℂˣ where
  toMonoidHom := (padicAbs p).comp (MonoidHom.fst _ _) * ((padicAbs p).comp (MonoidHom.snd _ _))⁻¹
  continuous_toFun := ((continuous_padicAbs p).comp continuous_fst).mul
    ((continuous_padicAbs p).comp continuous_snd).inv

/-- `p ∈ ℚ_[p]ˣ`. -/
def padicUnitP (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

section Helpers

variable (F : Type*) [Field F] [ValuativeRel F]

/-- A uniformiser `ϖ` as a unit of `F`. -/
def uniformizerUnit {π : 𝒪[F]} (hπ : Irreducible π) : Fˣ :=
  Units.mk0 (π : F) (by exact_mod_cast hπ.ne_zero)

/-- `U_F = 𝒪_F^×` as a subset of `F`. -/
def unitSet : Set F := {x | ∃ u : 𝒪[F]ˣ, ((u : 𝒪[F]) : F) = x}

/-- `t ∈ U_F` in `F` iff `t` is in the image of `U_F → F^×`. -/
theorem mem_unitSet_iff (t : Fˣ) : (t : F) ∈ unitSet F ↔ t ∈ Set.range (unitsEmbedding F) := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, Units.ext ((Sanity.unitsEmbedding_val F u).trans hu)⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, (Sanity.unitsEmbedding_val F u).symm⟩

/-- `1_{U_F}` on `F` restricts to `1_{U_F}` on `F^×`. -/
theorem indicator_unitSet (t : Fˣ) :
    (unitSet F).indicator (1 : F → ℂ) (t : F) = (Set.range (unitsEmbedding F)).indicator 1 t := by
  by_cases h : t ∈ Set.range (unitsEmbedding F)
  · rw [Set.indicator_of_mem ((mem_unitSet_iff F t).mpr h), Set.indicator_of_mem h]; rfl
  · rw [Set.indicator_of_notMem (mt (mem_unitSet_iff F t).mp h), Set.indicator_of_notMem h]

/-- `U_F` is closed under inverses. -/
theorem inv_mem_range_unitsEmbedding_iff (t : Fˣ) :
    t⁻¹ ∈ Set.range (unitsEmbedding F) ↔ t ∈ Set.range (unitsEmbedding F) := by
  constructor
  · rintro ⟨u, hu⟩; exact ⟨u⁻¹, by rw [map_inv, hu, inv_inv]⟩
  · rintro ⟨u, rfl⟩; exact ⟨u⁻¹, map_inv _ _⟩

/-- `Φ_a(x, y) = 1_{U_F}(a⁻¹x) 1_{U_F}(ay)`, i.e. `1_{aU_F} ⊗ 1_{a⁻¹U_F}`. -/
def shellFn (a : Fˣ) : F × F → ℂ := fun x =>
  (unitSet F).indicator 1 (((a⁻¹ : Fˣ) : F) * x.1) * (unitSet F).indicator 1 ((a : F) * x.2)

/-- `Φ'_a(x, y) = 1_{𝒪_F}(x) 1_{U_F}(a⁻¹y)`, i.e. `1_{𝒪_F} ⊗ 1_{aU_F}`. -/
def zetaFn (a : Fˣ) : F × F → ℂ := fun x =>
  {y : F | y ∈ 𝒪[F]}.indicator 1 x.1 * (unitSet F).indicator 1 (((a⁻¹ : Fˣ) : F) * x.2)

/-- `Φ_a(t, t⁻¹) = 1_{U_F}(a⁻¹t)`. -/
theorem shellFn_inv (a t : Fˣ) :
    shellFn F a ((t : F), ((t⁻¹ : Fˣ) : F)) =
      (Set.range (unitsEmbedding F)).indicator 1 (a⁻¹ * t) := by
  have h1 : ((a⁻¹ : Fˣ) : F) * (t : F) = ((a⁻¹ * t : Fˣ) : F) := (Units.val_mul _ _).symm
  have h2 : (a : F) * ((t⁻¹ : Fˣ) : F) = (((a⁻¹ * t)⁻¹ : Fˣ) : F) := by
    rw [_root_.mul_inv_rev, inv_inv, Units.val_mul]; exact mul_comm _ _
  simp only [shellFn]
  rw [h1, h2, indicator_unitSet, indicator_unitSet]
  by_cases h : a⁻¹ * t ∈ Set.range (unitsEmbedding F)
  · rw [Set.indicator_of_mem h,
      Set.indicator_of_mem ((inv_mem_range_unitsEmbedding_iff F _).mpr h)]
    simp
  · rw [Set.indicator_of_notMem h, zero_mul]

/-- `Φ'_a(0, t) = 1_{U_F}(a⁻¹t)`. -/
theorem zetaFn_zero (a t : Fˣ) :
    zetaFn F a (0, (t : F)) = (Set.range (unitsEmbedding F)).indicator 1 (a⁻¹ * t) := by
  simp only [zetaFn]
  rw [Set.indicator_of_mem (show (0 : F) ∈ {y : F | y ∈ 𝒪[F]} from
    (zero_mem (𝒪[F]) : (0 : F) ∈ 𝒪[F])), Pi.one_apply,
    one_mul, ← Units.val_mul, indicator_unitSet]

end Helpers

section Field

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- `∫_{F^×} 1_{U_F}(a⁻¹t) χ(t) d^×t = χ(a)` for `χ` trivial on `U_F` (`vol(U_F) = 1`). -/
theorem mellin_indicator_mul [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableMul Fˣ] [T1Space F]
    (χ : Fˣ →* ℂˣ) (hχ : ∀ u, χ (unitsEmbedding F u) = 1) (a : Fˣ) :
    mellin F (fun t => (Set.range (unitsEmbedding F)).indicator 1 (a⁻¹ * t)) χ = χ a := by
  rw [Sanity.mellin_comp_mul_left F ((Set.range (unitsEmbedding F)).indicator 1) χ a⁻¹]
  have h1 : mellin F ((Set.range (unitsEmbedding F)).indicator 1) χ = 1 := by
    have hφ : (fun t => (Set.range (unitsEmbedding F)).indicator (1 : Fˣ → ℂ) t * (χ t : ℂ)) =
        (Set.range (unitsEmbedding F)).indicator fun _ => (1 : ℂ) := by
      funext t
      by_cases ht : t ∈ Set.range (unitsEmbedding F)
      · obtain ⟨u, rfl⟩ := ht
        rw [Set.indicator_of_mem (Set.mem_range_self u),
          Set.indicator_of_mem (Set.mem_range_self u), hχ u]
        simp
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]
    rw [mellin, hφ, integral_indicator (Sanity.isOpen_range_unitsEmbedding F).measurableSet,
      setIntegral_const, Measure.real, (Sanity.multiplicativeHaar_spec F).2]
    simp
  rw [h1, mul_one, map_inv, inv_inv]

/-- `α_F^s(ϖ) = q^{-s}` for a uniformiser `ϖ`, `q = |𝓀_F|`.
Catalogue: nt-def-the-function-f-attached-to-a-schwartz-bruhat-function-via-th. -/
theorem absCharacter_uniformizer {π : 𝒪[F]} (hπ : Irreducible π) (s : ℂ) :
    (absCharacter F s (uniformizerUnit F hπ) : ℂ) = ((Nat.card 𝓀[F] : ℂ) ^ s)⁻¹ := by
  show ((normalizedAbsValue F (π : F) : ℝ) : ℂ) ^ s = _
  rw [normalizedAbsValue_of_irreducible hπ, NNReal.coe_inv, NNReal.coe_natCast, Complex.ofReal_inv,
    Complex.ofReal_natCast,
    Complex.inv_cpow _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)]

/-- `α_F^s` is unramified: `α_F^s(u) = 1` for `u ∈ U_F`.
Catalogue: nt-def-the-function-f-attached-to-a-schwartz-bruhat-function-via-th. -/
theorem absCharacter_unitsEmbedding (s : ℂ) (u : 𝒪[F]ˣ) :
    absCharacter F s (unitsEmbedding F u) = 1 := by
  apply Units.ext
  show ((normalizedAbsValue F ((unitsEmbedding F u : Fˣ) : F) : ℝ) : ℂ) ^ s = 1
  rw [Sanity.normalizedAbsValue_unitsEmbedding F u]
  simp

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ]

omit [IsNonarchimedeanLocalField F] in
/-- `θ(µ₁, µ₂; cΦ) = c θ(µ₁, µ₂; Φ)`.
Catalogue: nt-def-the-integral-1-2. -/
theorem thetaIntegral_smul (μ₁ μ₂ : Fˣ →* ℂˣ) (c : ℂ) (Φ : F × F → ℂ) :
    thetaIntegral F μ₁ μ₂ (c • Φ) = c * thetaIntegral F μ₁ μ₂ Φ := by
  simp only [thetaIntegral, mellin, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

omit [IsNonarchimedeanLocalField F] in
/-- `θ` only sees `µ₁µ₂⁻¹`: `θ(µ₁χ, µ₂χ; Φ) = θ(µ₁, µ₂; Φ)`.
Catalogue: nt-def-the-integral-1-2. -/
theorem thetaIntegral_mul_mul (μ₁ μ₂ χ : Fˣ →* ℂˣ) (Φ : F × F → ℂ) :
    thetaIntegral F (μ₁ * χ) (μ₂ * χ) Φ = thetaIntegral F μ₁ μ₂ Φ := by
  have h : μ₁ * χ * (μ₂ * χ)⁻¹ = μ₁ * μ₂⁻¹ := MonoidHom.ext fun t => by
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply]
    rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, mul_one]
  rw [thetaIntegral, thetaIntegral, h]

/-- `θ(µ₁, µ₂; 1_{aU_F} ⊗ 1_{a⁻¹U_F}) = µ₁(a) µ₂(a)⁻¹` for unramified `µ₁, µ₂`.
Catalogue: nt-def-the-integral-1-2. -/
theorem thetaIntegral_shellFn [MeasurableMul Fˣ] [T1Space F] (μ₁ μ₂ : Fˣ →* ℂˣ)
    (h₁ : ∀ u, μ₁ (unitsEmbedding F u) = 1) (h₂ : ∀ u, μ₂ (unitsEmbedding F u) = 1) (a : Fˣ) :
    thetaIntegral F μ₁ μ₂ (shellFn F a) = ((μ₁ a * (μ₂ a)⁻¹ : ℂˣ) : ℂ) := by
  rw [thetaIntegral]
  simp_rw [shellFn_inv]
  rw [mellin_indicator_mul F _ (fun u => by simp [h₁ u, h₂ u]) a]
  rfl

/-- `θ(1, α_F; 1_{ϖU_F} ⊗ 1_{ϖ⁻¹U_F}) = |ϖ|⁻¹ = q`.
Catalogue: nt-def-the-integral-1-2. -/
theorem thetaIntegral_shellFn_uniformizer [MeasurableMul Fˣ] [T1Space F] {π : 𝒪[F]}
    (hπ : Irreducible π) :
    thetaIntegral F 1 (absCharacter F 1) (shellFn F (uniformizerUnit F hπ)) = Nat.card 𝓀[F] := by
  rw [thetaIntegral_shellFn F 1 _ (fun _ => rfl) (absCharacter_unitsEmbedding F 1)]
  simp only [MonoidHom.one_apply, one_mul, Units.val_inv_eq_inv_val]
  rw [absCharacter_uniformizer F hπ, Complex.cpow_one, inv_inv]

/-- `z(ω, 1_{𝒪_F} ⊗ 1_{aU_F}) = ω(a)` for unramified `ω`.
Catalogue: nt-def-tate-local-zeta-integral-3. -/
theorem tateIntegral_zetaFn [MeasurableMul Fˣ] [T1Space F] (ω : Fˣ →* ℂˣ)
    (hω : ∀ u, ω (unitsEmbedding F u) = 1) (a : Fˣ) :
    tateIntegral F ω (zetaFn F a) = ω a := by
  rw [tateIntegral]
  simp_rw [zetaFn_zero]
  exact mellin_indicator_mul F ω hω a

/-- `z(α_F, 1_{𝒪_F} ⊗ 1_{ϖU_F}) = |ϖ| = q⁻¹`.
Catalogue: nt-def-tate-local-zeta-integral-3. -/
theorem tateIntegral_zetaFn_uniformizer [MeasurableMul Fˣ] [T1Space F] {π : 𝒪[F]}
    (hπ : Irreducible π) :
    tateIntegral F (absCharacter F 1) (zetaFn F (uniformizerUnit F hπ)) =
      (Nat.card 𝓀[F] : ℂ)⁻¹ := by
  rw [tateIntegral_zetaFn F _ (absCharacter_unitsEmbedding F 1), absCharacter_uniformizer F hπ,
    Complex.cpow_one]

/-- `f_Φ(diag(a, 1)n) = µ₁(a) |a|^{1/2} z(α_F µ₁ µ₂⁻¹, Φ)` for `(a x; 0 1)`: its bottom row is
`(0, 1)`, so `ρ(g)Φ(0, t) = Φ(0, t)`.
Catalogue: nt-def-the-function-f-attached-to-a-schwartz-bruhat-function-via-th. -/
theorem zetaSection_mirabolicMk (μ₁ μ₂ : Fˣ →* ℂˣ) (Φ : F × F → ℂ) (a : Fˣ) (x : F) :
    zetaSection F μ₁ μ₂ Φ (mirabolicMk F a x) =
      ((μ₁ a : ℂˣ) : ℂ) * (absCharacter F (1 / 2) a : ℂ) *
        tateIntegral F (absCharacter F 1 * μ₁ * μ₂⁻¹) Φ := by
  have h10 : (mirabolicMk F a x).val 1 0 = 0 := rfl
  have h11 : (mirabolicMk F a x).val 1 1 = 1 := rfl
  simp only [zetaSection, tateIntegral, Sanity.det_mirabolicMk, MonoidHom.mul_apply,
    Units.val_mul, h10, h11, zero_mul, mul_zero, mul_one, zero_add, add_zero]

/-- `f_Φ(1) = z(α_F, Φ) = q⁻¹` for `µ₁ = µ₂ = 1`, `Φ = 1_{𝒪_F} ⊗ 1_{ϖU_F}`.
Catalogue: nt-def-the-function-f-attached-to-a-schwartz-bruhat-function-via-th. -/
theorem zetaSection_zetaFn_one [MeasurableMul Fˣ] [T1Space F] {π : 𝒪[F]} (hπ : Irreducible π) :
    zetaSection F 1 1 (zetaFn F (uniformizerUnit F hπ)) 1 = (Nat.card 𝓀[F] : ℂ)⁻¹ := by
  have h1 : (1 : GL (Fin 2) F) = mirabolicMk F 1 0 := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [mirabolicMk]
  have h2 : absCharacter F 1 * 1 * (1 : Fˣ →* ℂˣ)⁻¹ = absCharacter F 1 :=
    MonoidHom.ext fun t => by simp
  rw [h1, zetaSection_mirabolicMk, h2]
  simp only [map_one, Units.val_one, one_mul]
  exact tateIntegral_zetaFn_uniformizer F hπ

local notation "𝒮" => compactlySupportedLocallyConstant (F × F) ℂ

omit [MeasurableSpace Fˣ] [BorelSpace Fˣ] in
/-- For `r` trivial, `r_{1,µ₂}(diag(ϖ, 1)) = |ϖ|^{1/2} = q^{-1/2}`.
Catalogue: nt-def-partial-fourier-transform. -/
theorem twistedWeil_trivial_uniformizer {π : 𝒪[F]} (hπ : Irreducible π) (Φ : 𝒮) :
    twistedWeil F 1 (Representation.trivial ℂ (GL (Fin 2) F) 𝒮)
        (mirabolicMk F (uniformizerUnit F hπ) 0) Φ =
      ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ))⁻¹ • Φ := by
  rw [twistedWeil, twist_apply, Sanity.det_mirabolicMk]
  simp only [MonoidHom.mul_apply, MonoidHom.one_apply, one_mul]
  rw [absCharacter_uniformizer F hπ]
  rfl

omit [MeasurableSpace Fˣ] [BorelSpace Fˣ] in
/-- `r_{µ₁,µ₂}(diag(u, 1)) = µ₁(u) r(diag(u, 1))` for `u ∈ U_F`.
Catalogue: nt-def-partial-fourier-transform. -/
theorem twistedWeil_unitsEmbedding (μ₁ : Fˣ →* ℂˣ) (r : Representation ℂ (GL (Fin 2) F) 𝒮)
    (u : 𝒪[F]ˣ) :
    twistedWeil F μ₁ r (mirabolicMk F (unitsEmbedding F u) 0) =
      ((μ₁ (unitsEmbedding F u) : ℂˣ) : ℂ) • r (mirabolicMk F (unitsEmbedding F u) 0) := by
  rw [twistedWeil, twist_apply, Sanity.det_mirabolicMk, MonoidHom.mul_apply,
    absCharacter_unitsEmbedding, mul_one]

/-- For `r` trivial, `W_Φ(g) = µ₁(det g) |det g|^{1/2} θ(µ₁, µ₂; Φ)`.
Catalogue: nt-def-whittaker-model-of-a-principal-series-representation-of-gl-2. -/
theorem principalWhittaker_trivial (μ₁ μ₂ : Fˣ →* ℂˣ) (Φ : 𝒮) (g : GL (Fin 2) F) :
    principalWhittaker F μ₁ μ₂ (Representation.trivial ℂ (GL (Fin 2) F) 𝒮) Φ g =
      (((μ₁ * absCharacter F (1 / 2)) (GeneralLinearGroup.det g) : ℂˣ) : ℂ) *
        thetaIntegral F μ₁ μ₂ Φ := by
  rw [principalWhittaker, twistedWeil, twist_apply]
  exact thetaIntegral_smul F μ₁ μ₂ _ Φ

/-- For `r` trivial, `W_Φ(diag(ϖ, 1)) = q^{-1/2} θ(1, µ₂; Φ)` (`µ₁ = 1`).
Catalogue: nt-def-whittaker-model-of-a-principal-series-representation-of-gl-2. -/
theorem principalWhittaker_trivial_uniformizer {π : 𝒪[F]} (hπ : Irreducible π)
    (μ₂ : Fˣ →* ℂˣ) (Φ : 𝒮) :
    principalWhittaker F 1 μ₂ (Representation.trivial ℂ (GL (Fin 2) F) 𝒮) Φ
        (mirabolicMk F (uniformizerUnit F hπ) 0) =
      ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ))⁻¹ * thetaIntegral F 1 μ₂ Φ := by
  rw [principalWhittaker_trivial, Sanity.det_mirabolicMk, MonoidHom.mul_apply,
    MonoidHom.one_apply, one_mul, absCharacter_uniformizer F hπ]

/-- `ρ(h)W_Φ = W_{r_{µ₁,µ₂}(h)Φ}`: `W_Φ(gh) = W_{r_{µ₁,µ₂}(h)Φ}(g)`.
Catalogue: nt-def-whittaker-model-of-a-principal-series-representation-of-gl-2. -/
theorem principalWhittaker_mul (μ₁ μ₂ : Fˣ →* ℂˣ) (r : Representation ℂ (GL (Fin 2) F) 𝒮)
    (Φ : 𝒮) (g h : GL (Fin 2) F) :
    principalWhittaker F μ₁ μ₂ r Φ (g * h) =
      principalWhittaker F μ₁ μ₂ r (twistedWeil F μ₁ r h Φ) g := by
  rw [principalWhittaker, principalWhittaker, map_mul, Module.End.mul_apply]

/-- For `r` trivial, `W(µ₁, µ₂; ψ)` is spanned by the `g ↦ µ₁(det g)|det g|^{1/2} θ(µ₁, µ₂; Φ)`.
Catalogue: nt-def-whittaker-model-of-a-principal-series-representation-of-gl-2. -/
theorem principalWhittakerSpace_trivial (μ₁ μ₂ : Fˣ →* ℂˣ) :
    principalWhittakerSpace F μ₁ μ₂ (Representation.trivial ℂ (GL (Fin 2) F) 𝒮) =
      Submodule.span ℂ (Set.range fun Φ : 𝒮 => fun g : GL (Fin 2) F =>
        (((μ₁ * absCharacter F (1 / 2)) (GeneralLinearGroup.det g) : ℂˣ) : ℂ) *
          thetaIntegral F μ₁ μ₂ Φ) := by
  have h : principalWhittaker F μ₁ μ₂ (Representation.trivial ℂ (GL (Fin 2) F) 𝒮) =
      fun (Φ : 𝒮) (g : GL (Fin 2) F) =>
        (((μ₁ * absCharacter F (1 / 2)) (GeneralLinearGroup.det g) : ℂˣ) : ℂ) *
          thetaIntegral F μ₁ μ₂ Φ :=
    funext fun Φ => funext fun g => principalWhittaker_trivial F μ₁ μ₂ Φ g
  rw [principalWhittakerSpace, h]

/-- For `r` trivial, the constant `1` is not in `W(1, 1; ψ)` (each `W` there has
`W(diag(ϖ, 1)) = q^{-1/2} W(1)`).
Catalogue: nt-def-whittaker-model-of-a-principal-series-representation-of-gl-2. -/
theorem one_not_mem_principalWhittakerSpace_trivial :
    (1 : GL (Fin 2) F → ℂ) ∉
      principalWhittakerSpace F 1 1 (Representation.trivial ℂ (GL (Fin 2) F) 𝒮) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  set g := mirabolicMk F (uniformizerUnit F hπ) 0
  set c : ℂ := ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ))⁻¹ with hc
  let S : Submodule ℂ (GL (Fin 2) F → ℂ) :=
    { carrier := {W | W g = c * W 1}
      zero_mem' := by simp
      add_mem' := fun {W W'} hW hW' => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at *; rw [hW, hW']; ring
      smul_mem' := fun k W hW => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *; rw [hW]; ring }
  have hle : principalWhittakerSpace F 1 1 (Representation.trivial ℂ (GL (Fin 2) F) 𝒮) ≤ S := by
    rw [principalWhittakerSpace, Submodule.span_le]
    rintro _ ⟨Φ, rfl⟩
    show principalWhittaker F 1 1 _ Φ g = c * principalWhittaker F 1 1 _ Φ 1
    rw [principalWhittaker_trivial_uniformizer F hπ, principalWhittaker_trivial, map_one, map_one,
      Units.val_one, one_mul]
  intro h
  have h1 : (1 : GL (Fin 2) F → ℂ) g = c * (1 : GL (Fin 2) F → ℂ) 1 := hle h
  simp only [Pi.one_apply, mul_one] at h1
  exact natCast_cpow_half_ne_one Finite.one_lt_card (inv_eq_one.mp (hc ▸ h1.symm))

end Field

/-- Agreement: the modulus quasi-character `δ(a, b) = |a|_p/|b|_p` of the diagonal torus of
`GL(2, ℚ_p)`, a Mathlib `ContinuousMonoidHom`, has `δ(p, 1) = p⁻¹` (not unitary).
Catalogue: nt-def-quasi-character-2. -/
theorem torusModulus_padicUnitP (p : ℕ) [Fact p.Prime] :
    (((torusModulus p : ContinuousMonoidHom (ℚ_[p]ˣ × ℚ_[p]ˣ) ℂˣ) (padicUnitP p, 1) : ℂˣ) : ℂ) =
      (p : ℂ)⁻¹ := by
  show ((padicAbs p (padicUnitP p) * (padicAbs p 1)⁻¹ : ℂˣ) : ℂ) = _
  simp [padicAbs, padicUnitP, Padic.norm_p]

/-- `ℚ e₁` (the span of `e₁` in the symplectic basis `e₁, f₁`) is a lagrangian.
Catalogue: nt-def-lagrangian-subspace. -/
theorem isLagrangian_lineE1 : LinearMap.BilinForm.IsMaximalIsotropic sympForm lineE1 := by
  refine ⟨lineE1_le_orthogonal, ?_⟩
  intro W hW hle w hw
  have h := (LinearMap.BilinForm.mem_orthogonal_iff.mp (hW hw)) _
    (hle (Submodule.mem_span_singleton_self _))
  rw [sympForm_apply] at h
  simp only [one_mul, zero_mul, sub_zero] at h
  rw [Submodule.mem_span_singleton]
  exact ⟨w.1, Prod.ext (by simp) (by simp [h])⟩

/-- `0` is totally isotropic but not a lagrangian (not maximal).
Catalogue: nt-def-lagrangian-subspace. -/
theorem not_isLagrangian_bot : ¬ LinearMap.BilinForm.IsMaximalIsotropic sympForm ⊥ := by
  intro h
  have := h.2 lineE1_le_orthogonal bot_le (Submodule.mem_span_singleton_self ((1 : ℚ), (0 : ℚ)))
  simp at this

/-- `ℚ²` is not a lagrangian (not isotropic: `⟨e₁, f₁⟩ = 1`).
Catalogue: nt-def-lagrangian-subspace. -/
theorem not_isLagrangian_top : ¬ LinearMap.BilinForm.IsMaximalIsotropic sympForm ⊤ := by
  intro h
  have := LinearMap.BilinForm.mem_orthogonal_iff.mp
    (h.1 (Submodule.mem_top : ((0 : ℚ), (1 : ℚ)) ∈ ⊤)) ((1 : ℚ), (0 : ℚ)) Submodule.mem_top
  rw [sympForm_apply] at this
  norm_num at this

/-- `θ(1, 1, 1_{(1,2]} ⊗ 1_{[1/2,1)}) = ∫_1^2 dt/t = log 2`.
Catalogue: nt-def-w-1-2-the-space-of-functions-w-for-o-2-r-finite-real-place. -/
theorem realThetaIntegral_realShell : Real.GLTwo.thetaIntegral 1 1 realShell = Real.log 2 := by
  rw [← integral_indicator_Ioc_inv, Real.GLTwo.thetaIntegral]
  congr 1
  funext t
  by_cases ht : t ∈ Set.Ioc (1 : ℝ) 2
  · have ht0 : t ≠ 0 := (zero_lt_one.trans ht.1).ne'
    have hinv : t⁻¹ ∈ Set.Ico (2⁻¹ : ℝ) 1 :=
      ⟨inv_anti₀ (zero_lt_one.trans ht.1) ht.2, inv_lt_one_of_one_lt₀ ht.1⟩
    rw [dif_neg ht0, Set.indicator_of_mem ht]
    simp [realShell, Set.indicator_of_mem ht, Set.indicator_of_mem hinv,
      abs_of_pos (zero_lt_one.trans ht.1)]
  · rw [Set.indicator_of_notMem ht]
    split_ifs with h0
    · rfl
    · simp [realShell, Set.indicator_of_notMem ht]

/-- `θ(µ₁χ, µ₂χ, Φ) = θ(µ₁, µ₂, Φ)` at the real place.
Catalogue: nt-def-w-1-2-the-space-of-functions-w-for-o-2-r-finite-real-place. -/
theorem realThetaIntegral_mul_mul (μ₁ μ₂ χ : ℝˣ →* ℂˣ) (Φ : ℝ × ℝ → ℂ) :
    Real.GLTwo.thetaIntegral (μ₁ * χ) (μ₂ * χ) Φ = Real.GLTwo.thetaIntegral μ₁ μ₂ Φ := by
  have h : μ₁ * χ * (μ₂ * χ)⁻¹ = μ₁ * μ₂⁻¹ := MonoidHom.ext fun t => by
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply]
    rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, mul_one]
  simp only [Real.GLTwo.thetaIntegral, h]

/-- `W_Φ(1) = θ(µ₁, µ₂, Φ)` at the real place.
Catalogue: nt-def-w-1-2-the-space-of-functions-w-for-o-2-r-finite-real-place. -/
theorem realPrincipalWhittaker_one (μ₁ μ₂ : ℝˣ →* ℂˣ)
    (r : Representation ℂ (GL (Fin 2) ℝ) 𝓢(ℝ × ℝ, ℂ)) (Φ : 𝓢(ℝ × ℝ, ℂ)) :
    Real.GLTwo.principalWhittaker μ₁ μ₂ r Φ 1 = Real.GLTwo.thetaIntegral μ₁ μ₂ Φ := by
  simp [Real.GLTwo.principalWhittaker]

/-- For `r` trivial and `µ₁ = 1`, `W_Φ(diag(4, 1)) = |4|^{1/2} θ(1, µ₂, Φ) = 2 θ(1, µ₂, Φ)`.
Catalogue: nt-def-w-1-2-the-space-of-functions-w-for-o-2-r-finite-real-place. -/
theorem realPrincipalWhittaker_trivial_diagFour (μ₂ : ℝˣ →* ℂˣ) (Φ : 𝓢(ℝ × ℝ, ℂ)) :
    Real.GLTwo.principalWhittaker 1 μ₂ (Representation.trivial ℂ (GL (Fin 2) ℝ) 𝓢(ℝ × ℝ, ℂ))
        Φ diagFour = 2 * Real.GLTwo.thetaIntegral 1 μ₂ Φ := by
  rw [Real.GLTwo.principalWhittaker, det_diagFour, sqrt_abs_four]
  simp

/-- For `r = χ ∘ det` every `Φ` is `O(2, ℝ)`-finite, so `W(µ₁, µ₂; ψ)` is the span of all `W_Φ`.
Catalogue: nt-def-w-1-2-the-space-of-functions-w-for-o-2-r-finite-real-place. -/
theorem realPrincipalWhittakerSpace_twist (μ₁ μ₂ χ : ℝˣ →* ℂˣ) :
    Real.GLTwo.principalWhittakerSpace μ₁ μ₂
        (twist χ (Representation.trivial ℂ (GL (Fin 2) ℝ) 𝓢(ℝ × ℝ, ℂ))) =
      Submodule.span ℂ (Set.range (Real.GLTwo.principalWhittaker μ₁ μ₂
        (twist χ (Representation.trivial ℂ (GL (Fin 2) ℝ) 𝓢(ℝ × ℝ, ℂ))))) := by
  rw [Real.GLTwo.principalWhittakerSpace]
  congr 1
  ext W
  constructor
  · rintro ⟨Φ, -, rfl⟩
    exact ⟨Φ, rfl⟩
  · rintro ⟨Φ, rfl⟩
    refine ⟨Φ, ?_, rfl⟩
    have hle : Submodule.span ℂ (Set.range fun k : Real.GLTwo.orthogonal =>
        twist χ (Representation.trivial ℂ (GL (Fin 2) ℝ) 𝓢(ℝ × ℝ, ℂ)) k Φ) ≤ ℂ ∙ Φ := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      simp only [SetLike.mem_coe, twist_apply, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self Φ)
    exact Submodule.finiteDimensional_of_le hle

/-- For `r` trivial, the constant `1` is not in `W(1, 1; ψ)` (each `W` there has
`W(diag(4, 1)) = 2 W(1)`).
Catalogue: nt-def-w-1-2-the-space-of-functions-w-for-o-2-r-finite-real-place. -/
theorem one_not_mem_realPrincipalWhittakerSpace_trivial :
    (1 : GL (Fin 2) ℝ → ℂ) ∉ Real.GLTwo.principalWhittakerSpace 1 1
      (Representation.trivial ℂ (GL (Fin 2) ℝ) 𝓢(ℝ × ℝ, ℂ)) := by
  let S : Submodule ℂ (GL (Fin 2) ℝ → ℂ) :=
    { carrier := {W | W diagFour = 2 * W 1}
      zero_mem' := by simp
      add_mem' := fun {W W'} hW hW' => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at *; rw [hW, hW']; ring
      smul_mem' := fun k W hW => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *; rw [hW]; ring }
  have hle : Real.GLTwo.principalWhittakerSpace 1 1
      (Representation.trivial ℂ (GL (Fin 2) ℝ) 𝓢(ℝ × ℝ, ℂ)) ≤ S := by
    rw [Real.GLTwo.principalWhittakerSpace, Submodule.span_le]
    rintro _ ⟨Φ, -, rfl⟩
    show Real.GLTwo.principalWhittaker 1 1 _ Φ diagFour =
      2 * Real.GLTwo.principalWhittaker 1 1 _ Φ 1
    rw [realPrincipalWhittaker_trivial_diagFour, realPrincipalWhittaker_one]
  intro h
  have h1 : (1 : GL (Fin 2) ℝ → ℂ) diagFour = 2 * (1 : GL (Fin 2) ℝ → ℂ) 1 := hle h
  norm_num at h1

end WhittakerGLTwoSanity
