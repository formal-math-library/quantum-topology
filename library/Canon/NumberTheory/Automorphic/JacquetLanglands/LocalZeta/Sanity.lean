import Canon.Lemmas.ComplementaryLemmas.SchwartzBruhat.Real
import Canon.Lemmas.ComplementaryLemmas.SchwartzBruhat.TotallyDisconnected
import Canon.Lemmas.NumberTheory.GaussianPolynomial
import Canon.NumberTheory.Automorphic.JacquetLanglands.LocalZeta
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.ZMod

noncomputable section

namespace LocalZetaSanity

open MeasureTheory Matrix ComplexConjugate Module IsNonarchimedeanLocalField
open scoped Pointwise Quaternion

/-- If `g` acts on a finite-dimensional real normed space as the real scalar `c`, its Haar module
is `|c| ^ dim`. -/
theorem distribHaarChar_of_smul_eq {G E : Type*} [Group G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [DistribMulAction G E] [ContinuousConstSMul G E] (g : G) (c : ℝ) (h : ∀ x : E, g • x = c • x) :
    (distribHaarChar E g : ℝ) = |c| ^ finrank ℝ E := by
  obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts E) := inferInstance
  have hK : Measure.addHaarMeasure K (K : Set E) = 1 := Measure.addHaarMeasure_self
  have hset : g • (K : Set E) = c • (K : Set E) := by
    show (fun x => g • x) '' (K : Set E) = (fun x => c • x) '' (K : Set E)
    exact Set.image_congr' h
  rw [distribHaarChar_eq_of_measure_smul_eq_mul (μ := Measure.addHaarMeasure K) (s := K)
    (r := Real.toNNReal (|c| ^ finrank ℝ E)) (by rw [hK]; exact one_ne_zero)
    (by rw [hK]; exact ENNReal.one_ne_top)
    (by rw [hset, Measure.addHaar_smul, abs_pow]; rfl), Real.coe_toNNReal _ (by positivity)]

/-- The twist of a `GL(2, F)`-representation by the trivial character is the representation. -/
theorem glTwoTwist_one {F X : Type*} [Field F] [AddCommGroup X] [Module ℂ X]
    (π : Representation ℂ (GL (Fin 2) F) X) : GLTwo.twist 1 π = π := by
  ext g x
  simp [GLTwo.twist_apply]

/-- The twist of a representation by the trivial character is the representation. -/
theorem twist_one {G X : Type*} [Group G] [AddCommGroup X] [Module ℂ X]
    (π : Representation ℂ G X) : π.twist 1 = π := by
  ext g x
  simp [Representation.twist]

instance : MeasurableSpace (GL (Fin 2) (ZMod 2)) := ⊤

instance : MeasurableSingletonClass (GL (Fin 2) (ZMod 2)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Over a totally disconnected field, such as a non-archimedean local one, the test functions are
the locally constant functions with compact support. -/
theorem mem_schwartzBruhat_iff {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [T2Space F] [LocallyCompactSpace F] [TotallyDisconnectedSpace F]
    {Φ : Matrix (Fin 2) (Fin 2) F → ℂ} :
    Φ ∈ ComplementaryLemmas.schwartzBruhat (Matrix (Fin 2) (Fin 2) F) ↔
      IsLocallyConstant Φ ∧ HasCompactSupport Φ := by
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → F))
  have : TotallyDisconnectedSpace (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 2 → Fin 2 → F))
  rw [ComplementaryLemmas.schwartzBruhat_eq_smoothCompactSupportVec]
  exact Iff.rfl

/-- The constant `1 ∈ S(M(2, 𝔽₂))`. -/
def oneZ : ComplementaryLemmas.schwartzBruhat (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  ⟨fun _ => 1, mem_schwartzBruhat_iff.2 ⟨IsLocallyConstant.const 1,
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _)⟩⟩

/-- A test GL(1) factor: `L(s, μ) = μ(a)`. -/
def testL {K : Type*} [Field K] (a : Kˣ) : (Kˣ →* ℂˣ) → ℂ → ℂ := fun μ _ => μ a

/-- A test GL(1) ε-factor: `ε(s, μ, ψ) = μ(a)`. -/
def testε {K : Type*} [Field K] (a : Kˣ) : (Kˣ →* ℂˣ) → AddChar K ℂ → ℂ → ℂ := fun μ _ _ => μ a

/-- Over `ℝ`, `α_A(c·1) = |c|⁴ = |det(c·1)|²`. Catches `|det g|_F` (`|c|²`), the module
of `F²` and the module of `g⁻¹`.
Catalogue: nt-not-the-module-g-a-a-g-of-a-m-2-f. -/
theorem moduleMatrix_scalar_real (c : ℝˣ) :
    (GeneralLinearGroup.moduleMatrix ℝ (GeneralLinearGroup.scalar (Fin 2) c) : ℝ) =
      |(c : ℝ)| ^ 4 := by
  have h := @distribHaarChar_of_smul_eq (GL (Fin 2) ℝ) (Fin 2 → Fin 2 → ℝ) _ _ _ _ _ _
    (inferInstanceAs (DistribMulAction (GL (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)))
    (inferInstanceAs (ContinuousConstSMul (GL (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)))
    (GeneralLinearGroup.scalar (Fin 2) c) (c : ℝ) fun (x : Matrix (Fin 2) (Fin 2) ℝ) => by
      change (↑(GeneralLinearGroup.scalar (Fin 2) c) : Matrix (Fin 2) (Fin 2) ℝ) * x = (c : ℝ) • x
      ext i j
      simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  have h4 : finrank ℝ (Fin 2 → Fin 2 → ℝ) = 4 := by
    first
      | simp
      | simp [Module.finrank_pi_fintype]
  rw [h4] at h
  exact h

/-- Over `ℂ` (with `|z|_ℂ = z z̄`), `α_A(c·1) = |c|⁸` for real `c ≠ 0`, i.e.
`|det(c·1)|_ℂ²`. Catches the ordinary `|·|` on `ℂ` (`|c|⁴`) and `|det g|_F`.
Catalogue: nt-not-the-module-g-a-a-g-of-a-m-2-f. -/
theorem moduleMatrix_scalar_complex (c : ℝ) (hc : c ≠ 0) :
    (GeneralLinearGroup.moduleMatrix ℂ
      (GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (c : ℂ) (by exact_mod_cast hc))) : ℝ) =
      |c| ^ 8 := by
  have h := @distribHaarChar_of_smul_eq (GL (Fin 2) ℂ) (Fin 2 → Fin 2 → ℂ) _ _ _ _ _ _
    (inferInstanceAs (DistribMulAction (GL (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ)))
    (inferInstanceAs (ContinuousConstSMul (GL (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ)))
    (GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (c : ℂ) (by exact_mod_cast hc))) c
    fun (x : Matrix (Fin 2) (Fin 2) ℂ) => by
      change (↑(GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (c : ℂ) (by exact_mod_cast hc))) :
        Matrix (Fin 2) (Fin 2) ℂ) * x = c • x
      ext i j
      simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Complex.real_smul]
  have h8 : finrank ℝ (Fin 2 → Fin 2 → ℂ) = 8 := by
    first
      | simp [Complex.finrank_real_complex]
      | simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  rw [h8] at h
  exact h

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `Z(π, 1, v, ṽ)` against `δ_{g₀}` is the matrix coefficient `⟨π(g₀)v, ṽ⟩`. Catches the
coefficient at `g⁻¹` and a dropped `Φ`.
Catalogue: nt-con-local-zeta-integral-of-gl-2. -/
theorem zetaIntegral_dirac (π : Representation ℂ (GL (Fin 2) (ZMod 2)) V) (g₀ : GL (Fin 2) (ZMod 2))
    (v : V) (w : Module.Dual ℂ V) :
    GeneralLinearGroup.zetaIntegral (Measure.dirac g₀) π oneZ v w = w (π g₀ v) := by
  rw [GeneralLinearGroup.zetaIntegral, integral_dirac]
  exact one_mul _

/-- `Z(π̃, 1, v, ṽ)` against `δ_{g₀}` is `⟨v, π̃(g₀)ṽ⟩ = ṽ(π(g₀⁻¹)v)`.
Catches a contragredient that integrates `⟨π(g)v, ṽ⟩` (the dual forgotten).
Catalogue: nt-con-local-zeta-integral-of-gl-2. -/
theorem zetaIntegralContragredient_dirac (π : Representation ℂ (GL (Fin 2) (ZMod 2)) V)
    (g₀ : GL (Fin 2) (ZMod 2)) (v : V) (w : Module.Dual ℂ V) :
    GeneralLinearGroup.zetaIntegralContragredient (Measure.dirac g₀) π oneZ v w = w (π g₀⁻¹ v) := by
  rw [GeneralLinearGroup.zetaIntegralContragredient, zetaIntegral_dirac]
  rfl

/-- `Z(ω ⊗ π, 1, v, ṽ)` against `δ_{g₀}` is `ω(det g₀)⟨π(g₀)v, ṽ⟩`. Catches the twist
by `ω⁻¹` and an untwisted integral.
Catalogue: nt-con-local-zeta-integral-of-gl-2. -/
theorem zetaIntegralTwist_dirac (π : Representation ℂ (GL (Fin 2) (ZMod 2)) V)
    (g₀ : GL (Fin 2) (ZMod 2)) (v : V) (w : Module.Dual ℂ V) (ω : (ZMod 2)ˣ →* ℂˣ) :
    GeneralLinearGroup.zetaIntegralTwist (Measure.dirac g₀) π oneZ v w ω =
      ω (GeneralLinearGroup.det g₀) * w (π g₀ v) := by
  rw [GeneralLinearGroup.zetaIntegralTwist, zetaIntegral_dirac]
  simp [GLTwo.twist_apply]

section Real

local instance : MeasurableSpace (GL (Fin 2) ℝ) := ⊤

local instance : MeasurableSingletonClass (GL (Fin 2) ℝ) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace in
/-- Over `ℝ` the test functions are the Schwartz functions: there is one whose zeta integral against
`δ_1` is `⟨v, ṽ⟩`.  Catches test functions that are locally constant with compact support: over `ℝ`
only `0` is one.
Catalogue: nt-con-local-zeta-integral-of-gl-2. -/
theorem exists_zetaIntegral_real (π : Representation ℂ (GL (Fin 2) ℝ) V) (v : V)
    (w : Module.Dual ℂ V) :
    ∃ Φ, GeneralLinearGroup.zetaIntegral (Measure.dirac 1) π Φ v w = w v := by
  let f : ContDiffBump (1 : Matrix (Fin 2) (Fin 2) ℝ) := default
  have hf : HasCompactSupport fun x => ((f x : ℝ) : ℂ) :=
    f.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨⟨hf.toSchwartzMap (Complex.ofRealCLM.contDiff.comp f.contDiff),
    ComplementaryLemmas.mem_schwartzBruhat_iff_exists_schwartzMap.2 ⟨_, rfl⟩⟩, ?_⟩
  rw [GeneralLinearGroup.zetaIntegral, integral_dirac, map_one]
  change ((f 1 : ℝ) : ℂ) * w v = w v
  rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le), Complex.ofReal_one, one_mul]

end Real

section Operator

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace (GL (Fin 2) F)]

/-- At `s = -1/2` the weight `|det g|^{s+1/2}` is `1`: `⟨T(-1/2, Φ)v, ṽ⟩ = ∫ Φ(g)⟨π(g)v, ṽ⟩ d×g`.
Catches the weight `|det g|^s` (shift dropped).
Catalogue: nt-con-the-operator-valued-zeta-integral-t-s. -/
theorem isOperatorZetaIntegral_neg_half (μ : Measure (GL (Fin 2) F))
    (π : Representation ℂ (GL (Fin 2) F) V) (Φ : Matrix (Fin 2) (Fin 2) F → ℂ)
    (T : Module.End ℂ V) :
    GeneralLinearGroup.IsOperatorZetaIntegral μ π Φ (-1 / 2) T ↔
      ∀ (v : V), ∀ w ∈ π.dual.smoothVectors, w (T v) = ∫ g, Φ g * w (π g v) ∂μ := by
  simp only [GeneralLinearGroup.IsOperatorZetaIntegral,
    show (-1 / 2 + 1 / 2 : ℂ) = 0 by norm_num, Complex.cpow_zero, mul_one]

/-- `⟨T(s, Φ)v, ṽ⟩ = Z(π, Ψ, v, ṽ)` for `Ψ ∈ S(A)` equal to the weighted `Φ(g)|det g|^{s+1/2}` on
`G_F`. Catches an operator not tied to `π` and `d×g`, and a dropped weight.
Catalogue: nt-con-the-operator-valued-zeta-integral-t-s. -/
theorem IsOperatorZetaIntegral.apply_eq_zetaIntegral {μ : Measure (GL (Fin 2) F)}
    {π : Representation ℂ (GL (Fin 2) F) V} {Φ : Matrix (Fin 2) (Fin 2) F → ℂ} {s : ℂ}
    {T : Module.End ℂ V} (hT : GeneralLinearGroup.IsOperatorZetaIntegral μ π Φ s T)
    (Ψ : ComplementaryLemmas.schwartzBruhat (Matrix (Fin 2) (Fin 2) F))
    (hΨ : ∀ g : GL (Fin 2) F, (Ψ : Matrix (Fin 2) (Fin 2) F → ℂ) g =
      Φ g * ((distribHaarChar F (GeneralLinearGroup.det g) : ℝ) : ℂ) ^ (s + 1 / 2))
    (v : V) {w : Module.Dual ℂ V} (hw : w ∈ π.dual.smoothVectors) :
    w (T v) = GeneralLinearGroup.zetaIntegral μ π Ψ v w := by
  rw [hT v w hw, GeneralLinearGroup.zetaIntegral]
  simp only [hΨ]

/-- Against `δ_{g₀}`, `T(s, Φ) = Φ(g₀)|det g₀|^{s+1/2} π(g₀)`. Catches the coefficient at `g⁻¹`
and an operator independent of `π`.
Catalogue: nt-con-the-operator-valued-zeta-integral-t-s. -/
theorem isOperatorZetaIntegral_dirac [MeasurableSingletonClass (GL (Fin 2) F)]
    (π : Representation ℂ (GL (Fin 2) F) V) (Φ : Matrix (Fin 2) (Fin 2) F → ℂ) (s : ℂ)
    (g₀ : GL (Fin 2) F) :
    GeneralLinearGroup.IsOperatorZetaIntegral (Measure.dirac g₀) π Φ s
      ((Φ g₀ * ((distribHaarChar F (GeneralLinearGroup.det g₀) : ℝ) : ℂ) ^ (s + 1 / 2)) •
        π g₀) := by
  intro v w _
  rw [integral_dirac, LinearMap.smul_apply, map_smul, smul_eq_mul]

end Operator

/-- The Gaussian `exp(-c Σ zᵢ z̄ᵢ)` itself lies in the space (`P = 1`). Catches the
Gaussian `exp(-c Σ zᵢ²)`.
Catalogue: nt-def-the-subspace-s1-a-of-gaussian-times-polynomial-schwartz-func. -/
theorem gaussian_mem {E ι : Type*} [Fintype ι] (c : ℝ) (z : ι → E → ℂ) :
    (fun e => Complex.exp (-(c : ℂ) * ∑ i, z i e * conj (z i e))) ∈
      gaussianPolynomialSpace c z :=
  LinearMap.mem_range.2 ⟨1, funext fun e => by simp⟩

/-- `z̄ᵢ · exp(-c Σ zⱼ z̄ⱼ)` lies in the space: the conjugate coordinates are variables.
Catches polynomials in the `zᵢ` alone.
Catalogue: nt-def-the-subspace-s1-a-of-gaussian-times-polynomial-schwartz-func. -/
theorem conj_mul_gaussian_mem {E ι : Type*} [Fintype ι] (c : ℝ) (z : ι → E → ℂ) (i : ι) :
    (fun e => Complex.exp (-(c : ℂ) * ∑ j, z j e * conj (z j e)) * conj (z i e)) ∈
      gaussianPolynomialSpace c z :=
  LinearMap.mem_range.2 ⟨MvPolynomial.X (Sum.inr i), funext fun e => by simp⟩

/-- `exp(-π(a² + b² + c² + d²)) · b ∈ S₁(M(2, ℝ))`. Catches rescaled coordinates
(Gaussian `exp(-4π Σ x²)`).
Catalogue: nt-def-the-subspace-s1-a-of-gaussian-times-polynomial-schwartz-func. -/
theorem schwartzOneReal_mem :
    (fun x : Matrix (Fin 2) (Fin 2) ℝ =>
      Complex.exp (-(Real.pi : ℂ) * ∑ ij : Fin 2 × Fin 2, ((x ij.1 ij.2 : ℝ) : ℂ) ^ 2) *
        (x 0 1 : ℂ)) ∈ Matrix.schwartzOneReal (Fin 2) (Fin 2) :=
  LinearMap.mem_range.2 ⟨MvPolynomial.X (Sum.inl (0, 1)), funext fun x => by simp [sq]⟩

/-- `exp(-2π(aā + bb̄ + cc̄ + dd̄)) · ā ∈ S₁(M(2, ℂ))`. Catches the real parts as
coordinates (no `z̄`, wrong Gaussian).
Catalogue: nt-def-the-subspace-s1-a-of-gaussian-times-polynomial-schwartz-func. -/
theorem schwartzOneComplex_mem :
    (fun x : Matrix (Fin 2) (Fin 2) ℂ => Complex.exp (-((2 * Real.pi : ℝ) : ℂ) *
      ∑ ij : Fin 2 × Fin 2, x ij.1 ij.2 * conj (x ij.1 ij.2)) * conj (x 0 0)) ∈
        Matrix.schwartzOneComplex (Fin 2) (Fin 2) :=
  conj_mul_gaussian_mem _ _ (0, 0)

/-- The Gaussian `exp(-b Σ x_{ij} x̄_{ij})` lies in `S₁(M(m × n, ℂ))` only for `b = 2π`.
Catalogue: nt-def-the-subspace-s1-a-of-gaussian-times-polynomial-schwartz-func. -/
theorem gaussian_mem_schwartzOneComplex_iff {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    [Nonempty n] {b : ℝ} :
    (fun x : Matrix m n ℂ => Complex.exp (-(b : ℂ) * ∑ ij : m × n, x ij.1 ij.2 *
      conj (x ij.1 ij.2))) ∈ Matrix.schwartzOneComplex m n ↔ b = 2 * Real.pi :=
  GaussianPolynomial.gaussian_mem_iff

/-- `S₁` is stable under the Fourier transform for `ψ(z) = exp(2πi(z + z̄))` and the trace.
Catalogue: nt-def-the-subspace-s1-a-of-gaussian-times-polynomial-schwartz-func. -/
theorem integral_mem_schwartzOneComplex {m n : Type*} [Fintype m] [Fintype n]
    {f : Matrix m n ℂ → ℂ} (hf : f ∈ Matrix.schwartzOneComplex m n) :
    (fun x : Matrix n m ℂ => ∫ y : m → n → ℂ, Complex.exp (2 * Real.pi * Complex.I *
      ((Matrix.of y * x).trace + conj (Matrix.of y * x).trace)) * f (Matrix.of y)) ∈
        Matrix.schwartzOneComplex n m :=
  GaussianPolynomial.integral_mem_schwartzOneComplex hf

/-- Gaussian times polynomial functions of another width are not stable: the transform of
`exp(-b z z̄)` is one of them only for `b = 2π`, so not for the width `b = π` of the real numbers.
Catalogue: nt-def-the-subspace-s1-a-of-gaussian-times-polynomial-schwartz-func. -/
theorem integral_gaussian_mem_iff {b : ℝ} (hb : 0 < b) :
    (fun x : Matrix (Fin 1) (Fin 1) ℂ => ∫ z : ℂ, Complex.exp (2 * Real.pi * Complex.I *
      (z * x 0 0 + conj (z * x 0 0))) * Complex.exp (-(b : ℂ) * (z * conj z))) ∈
        gaussianPolynomialSpace b (fun (ij : Fin 1 × Fin 1) (x : Matrix (Fin 1) (Fin 1) ℂ) =>
          x ij.1 ij.2) ↔ b = 2 * Real.pi := by
  simp only [GaussianPolynomial.integral_gaussian hb]
  have h0 : (Real.pi / b : ℂ) ≠ 0 := by exact_mod_cast (div_pos Real.pi_pos hb).ne'
  have h1 : (fun x : Matrix (Fin 1) (Fin 1) ℂ => (Real.pi / b : ℂ) *
      Complex.exp (-(4 * Real.pi ^ 2 / b : ℂ) * (x 0 0 * conj (x 0 0)))) = (Real.pi / b : ℂ) •
        fun x : Matrix (Fin 1) (Fin 1) ℂ => Complex.exp (-((4 * Real.pi ^ 2 / b : ℝ) : ℂ) *
          ∑ ij : Fin 1 × Fin 1, x ij.1 ij.2 * conj (x ij.1 ij.2)) := funext fun x => by
    simp [Fintype.sum_prod_type]
  rw [h1, Submodule.smul_mem_iff _ h0, GaussianPolynomial.gaussian_mem_iff, div_eq_iff hb.ne']
  constructor
  · intro h
    nlinarith [Real.pi_pos]
  · rintro rfl
    ring

variable {K : Type*} [Field K]

/-- With the test factor `L(s, μ) = μ(a)`: `L(s, ρ(μ₁, μ₂)) = μ₁(a) μ₂(a)`. Catches an
inverted or repeated character.
Catalogue: nt-def-l-s-l-s-e-and-s-for-the-possibly-reducible-induced-represent. -/
theorem principalSeriesLFactor_test (a : Kˣ) (μ₁ μ₂ : Kˣ →* ℂˣ) (s : ℂ) :
    GeneralLinearGroup.principalSeriesLFactor μ₁ μ₂ s (testL a) = μ₁ a * μ₂ a := rfl

/-- `L(s, ρ(μ₁, μ₂)) = L(s, ρ(μ₂, μ₁))`. Catches a factor treating `μ₁`, `μ₂`
asymmetrically.
Catalogue: nt-def-l-s-l-s-e-and-s-for-the-possibly-reducible-induced-represent. -/
theorem principalSeriesLFactor_comm (L : (Kˣ →* ℂˣ) → ℂ → ℂ) (μ₁ μ₂ : Kˣ →* ℂˣ) (s : ℂ) :
    GeneralLinearGroup.principalSeriesLFactor μ₁ μ₂ s L =
      GeneralLinearGroup.principalSeriesLFactor μ₂ μ₁ s L :=
  mul_comm _ _

/-- With the test factor: `L(s, τ̃) = μ₁(a)⁻¹ μ₂(a)⁻¹`. Catches
`L(s, τ̃) = L(s, τ)` (inverses dropped).
Catalogue: nt-def-l-s-l-s-e-and-s-for-the-possibly-reducible-induced-represent. -/
theorem principalSeriesLFactorContragredient_test (a : Kˣ) (μ₁ μ₂ : Kˣ →* ℂˣ) (s : ℂ) :
    GeneralLinearGroup.principalSeriesLFactorContragredient μ₁ μ₂ s (testL a) =
      (μ₁ a : ℂ)⁻¹ * (μ₂ a : ℂ)⁻¹ := by
  simp [GeneralLinearGroup.principalSeriesLFactorContragredient,
    GeneralLinearGroup.principalSeriesLFactor, testL]

/-- `L(s, τ̃)` for `τ = ρ(μ₁⁻¹, μ₂⁻¹)` is `L(s, ρ(μ₁, μ₂))`.
Catches `L(s, τ̃) = L(s, τ)`.
Catalogue: nt-def-l-s-l-s-e-and-s-for-the-possibly-reducible-induced-represent. -/
theorem principalSeriesLFactorContragredient_inv (L : (Kˣ →* ℂˣ) → ℂ → ℂ) (μ₁ μ₂ : Kˣ →* ℂˣ)
    (s : ℂ) :
    GeneralLinearGroup.principalSeriesLFactorContragredient μ₁⁻¹ μ₂⁻¹ s L =
      GeneralLinearGroup.principalSeriesLFactor μ₁ μ₂ s L := by
  simp only [GeneralLinearGroup.principalSeriesLFactorContragredient,
    GeneralLinearGroup.principalSeriesLFactor]
  congr

/-- With the test factor `ε(s, μ, ψ) = μ(a)`:
`ε(s, ρ(μ₁, μ₂), ψ) = μ₁(a) μ₂(a)`. Catches an inverted or repeated character.
Catalogue: nt-def-l-s-l-s-e-and-s-for-the-possibly-reducible-induced-represent. -/
theorem principalSeriesEpsilonFactor_test (a : Kˣ) (μ₁ μ₂ : Kˣ →* ℂˣ) (s : ℂ) (ψ : AddChar K ℂ) :
    GeneralLinearGroup.principalSeriesEpsilonFactor μ₁ μ₂ s (testε a) ψ = μ₁ a * μ₂ a := rfl

/-- `ε(s, ρ(μ₁, μ₂), ψ) = ε(s, ρ(μ₂, μ₁), ψ)`. Catches a factor treating
`μ₁`, `μ₂` asymmetrically.
Catalogue: nt-def-l-s-l-s-e-and-s-for-the-possibly-reducible-induced-represent. -/
theorem principalSeriesEpsilonFactor_comm (ε : (Kˣ →* ℂˣ) → AddChar K ℂ → ℂ → ℂ)
    (μ₁ μ₂ : Kˣ →* ℂˣ) (s : ℂ) (ψ : AddChar K ℂ) :
    GeneralLinearGroup.principalSeriesEpsilonFactor μ₁ μ₂ s ε ψ =
      GeneralLinearGroup.principalSeriesEpsilonFactor μ₂ μ₁ s ε ψ :=
  mul_comm _ _

section Matching

variable {F X X' : Type*} [Field F] [TopologicalSpace F] [AddCommGroup X] [Module ℂ X]

/-- The trivial character of `Fˣ` is continuous. -/
theorem continuous_one_char : Continuous fun a : Fˣ => ((1 : Fˣ →* ℂˣ) a : ℂ) := by
  simp only [MonoidHom.one_apply, Units.val_one]
  exact continuous_const

/-- Every representation of `GL(2, F)` matches itself (`G' = GL(2, F)`, `ν = det`, the same
factors). Catches a match twisting the two sides by different characters.
Catalogue: nt-con-jacquet-langlands-correspondence. -/
theorem factorsMatch_refl (L Lc ε : Representation ℂ (GL (Fin 2) F) X → ℂ → ℂ)
    (π : Representation ℂ (GL (Fin 2) F) X) :
    π.FactorsMatch GeneralLinearGroup.det L Lc ε L Lc ε π :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

/-- Different untwisted L-factors exclude a match. Catches a match that
omits the trivial twist or the L-factor.
Catalogue: nt-con-jacquet-langlands-correspondence. -/
theorem not_factorsMatch_of_lFactor_ne {G' : Type*} [Group G'] [AddCommGroup X'] [Module ℂ X']
    (ν : G' →* Fˣ) (L Lc ε : Representation ℂ (GL (Fin 2) F) X → ℂ → ℂ)
    (L' Lc' ε' : Representation ℂ G' X' → ℂ → ℂ) (π : Representation ℂ (GL (Fin 2) F) X)
    (π' : Representation ℂ G' X') (hne : L π ≠ L' π') :
    ¬ π.FactorsMatch ν L Lc ε L' Lc' ε' π' := fun h => hne <| by
  simpa [MonoidHom.one_comp, glTwoTwist_one, twist_one] using (h 1 continuous_one_char).1

end Matching

section Global

variable {F P : Type*} [Field F] (a b : F) (K : P → Type*) [∀ v, Field (K v)]
  [∀ v, Algebra F (K v)] [∀ v, TopologicalSpace (K v)] {X : P → Type*}
  [∀ v, AddCommGroup (X v)] [∀ v, Module ℂ (X v)]

/-- Test (`M' = ℍ[F, a, b]` split everywhere): given splittings
`θ_v : G'_v ≃ GL(2, F_v)` with `det ∘ θ_v = ν_v` the reduced norm, and factors transported along
`θ_v`, `π_v = π'_v ∘ θ_v⁻¹` is the Jacquet–Langlands transfer. Catches twisting through `ν_v⁻¹`
or `ω⁻¹` on one side.
Catalogue: nt-con-jacquet-langlands-correspondence. -/
theorem isJacquetLanglandsTransfer_of_split
    (θ : ∀ v, (ℍ[K v, algebraMap F (K v) a, algebraMap F (K v) b])ˣ ≃* GL (Fin 2) (K v))
    (hθ : ∀ v x, GeneralLinearGroup.det (θ v x) = Units.map QuaternionAlgebra.reducedNorm x)
    (L' Lc' ε' : ∀ v,
      Representation ℂ (ℍ[K v, algebraMap F (K v) a, algebraMap F (K v) b])ˣ (X v) → ℂ → ℂ)
    (π' : ∀ v, Representation ℂ (ℍ[K v, algebraMap F (K v) a, algebraMap F (K v) b])ˣ (X v)) :
    QuaternionAlgebra.IsJacquetLanglandsTransfer a b K
      (fun v ρ => L' v (ρ.comp (θ v).toMonoidHom)) (fun v ρ => Lc' v (ρ.comp (θ v).toMonoidHom))
      (fun v ρ => ε' v (ρ.comp (θ v).toMonoidHom)) L' Lc' ε' π'
      (fun v => (π' v).comp (θ v).symm.toMonoidHom) := by
  intro v ω _
  have key : (GLTwo.twist ω ((π' v).comp (θ v).symm.toMonoidHom)).comp (θ v).toMonoidHom =
      (π' v).twist (ω.comp (Units.map QuaternionAlgebra.reducedNorm)) := by
    ext g x
    simp [Representation.twist, hθ]
  dsimp only
  rw [key]
  exact ⟨rfl, rfl, rfl⟩

/-- A place with different untwisted L-factors excludes a
transfer. Catches a transfer checked at no place or without L-factors.
Catalogue: nt-con-jacquet-langlands-correspondence. -/
theorem not_isJacquetLanglandsTransfer_of_lFactor_ne {X' : P → Type*}
    [∀ v, AddCommGroup (X' v)] [∀ v, Module ℂ (X' v)]
    (L Lc ε : ∀ v, Representation ℂ (GL (Fin 2) (K v)) (X v) → ℂ → ℂ)
    (L' Lc' ε' : ∀ v,
      Representation ℂ (ℍ[K v, algebraMap F (K v) a, algebraMap F (K v) b])ˣ (X' v) → ℂ → ℂ)
    (π' : ∀ v, Representation ℂ (ℍ[K v, algebraMap F (K v) a, algebraMap F (K v) b])ˣ (X' v))
    (π : ∀ v, Representation ℂ (GL (Fin 2) (K v)) (X v)) (v₀ : P)
    (hne : L v₀ (π v₀) ≠ L' v₀ (π' v₀)) :
    ¬ QuaternionAlgebra.IsJacquetLanglandsTransfer a b K L Lc ε L' Lc' ε' π' π := fun h =>
  not_factorsMatch_of_lFactor_ne _ _ _ _ _ _ _ _ _ hne (h v₀)

end Global

section Local

variable {F W G V : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [Group G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (φ : W →* G) (U : Subgroup G) [U.Normal] (r : Fˣ ≃ₜ* φ.RelativeWeilGroup ⊤)
  (LW LcW εW : WeilRepresentation (φ.RelativeWeilGroup U) V → ℂ → ℂ)
  (σ : WeilRepresentation (φ.RelativeWeilGroup U) V)

/-- Non-instance: the zero representation is never `π(σ)` (it is not
irreducible). Catches a dropped irreducibility condition.
Catalogue: nt-con-local-jacquet-langlands-correspondence-for-two-dimensional-w. -/
theorem not_isLocalCorrespondent_zero (L Lc ε : Representation ℂ (GL (Fin 2) F) PUnit → ℂ → ℂ)
    (π : Representation ℂ (GL (Fin 2) F) PUnit) :
    ¬ WeilRepresentation.IsLocalCorrespondent φ U r LW LcW εW L Lc ε σ π := fun h => by
  have := h.isIrreducible
  apply (bot_ne_top : (⊥ : Subrepresentation π) ≠ ⊤)
  apply Subrepresentation.toSubmodule_injective
  rw [Submodule.eq_bot_of_subsingleton (p := (⊤ : Subrepresentation π).toSubmodule),
    Submodule.eq_bot_of_subsingleton (p := (⊥ : Subrepresentation π).toSubmodule)]

/-- Non-instance: when `det σ(α) ≠ 1` for some `α`, the trivial representation of `GL(2, F)`
(trivial on the scalars) is not `π(σ)`. Catches a dropped central-character condition.
Catalogue: nt-con-local-jacquet-langlands-correspondence-for-two-dimensional-w. -/
theorem not_isLocalCorrespondent_trivial_of_detCharacter_ne
    (L Lc ε : Representation ℂ (GL (Fin 2) F) ℂ → ℂ → ℂ) (α : Fˣ)
    (hα : (WeilRepresentation.detCharacter φ r σ α : ℂ) ≠ 1) :
    ¬ WeilRepresentation.IsLocalCorrespondent φ U r LW LcW εW L Lc ε σ
      (Representation.trivial ℂ (GL (Fin 2) F) ℂ) := fun h => hα <| by
  have h1 := LinearMap.congr_fun (h.central α) 1
  simp only [Representation.trivial_apply, Module.End.one_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_one] at h1
  exact h1.symm

/-- `π(σ)` and `σ` have the same untwisted L-factor `L(s, π) = L(s, σ)`.
Catches matching factors only for nontrivial twists.
Catalogue: nt-con-local-jacquet-langlands-correspondence-for-two-dimensional-w. -/
theorem IsLocalCorrespondent.lFactor_eq {X : Type*} [AddCommGroup X] [Module ℂ X]
    (L Lc ε : Representation ℂ (GL (Fin 2) F) X → ℂ → ℂ) (π : Representation ℂ (GL (Fin 2) F) X)
    (h : WeilRepresentation.IsLocalCorrespondent φ U r LW LcW εW L Lc ε σ π) :
    L π = LW ((WeilRepresentation.ofClassCharacter φ U r 1 continuous_one_char).twist σ) := by
  simpa [glTwoTwist_one] using (h.factors 1 continuous_one_char).1

end Local

end LocalZetaSanity
