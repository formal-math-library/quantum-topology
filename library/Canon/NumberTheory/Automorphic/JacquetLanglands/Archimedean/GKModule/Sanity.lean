import Canon.NumberTheory.Automorphic.JacquetLanglands.Archimedean.GKModule
import Canon.NumberTheory.Automorphic.JacquetLanglands.Archimedean.HeckeAlgebra.Sanity
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Finiteness.Cardinality

noncomputable section

open Matrix UniversalEnvelopingAlgebra Real.GLTwo
open scoped ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GKModuleRealSanity

/-- `X₊ = [[0, 1], [0, 0]]`. -/
def xPlus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- `X₋ = [[0, 0], [1, 0]]`. -/
def xMinus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- `Z = [[1, 0], [0, -1]]`. -/
def zH : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The entry `g ↦ g₀₁` on `G_R`, as a complex function. -/
def entry01 (g : GL (Fin 2) ℝ) : ℂ := ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ)

/-- `diag(2, 1) ∈ G_R`. -/
def dTwo : GL (Fin 2) ℝ :=
  ⟨!![2, 0; 0, 1], !![1 / 2, 0; 0, 1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

/-- The standard representation of `A` on `ℂ²`, as matrices. -/
def stdMat : EnvelopingAlgebra →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  lift ℂ (LieHom.id)

/-- The standard representation of `A` on `ℂ²`. -/
def stdRep : EnvelopingAlgebra →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
  lift ℂ (lieEquivMatrix' (R := ℂ) (n := Fin 2)).symm.toLieHom

/-- The trivial representation of `A` on `V`: `𝔤_ℂ` acts by `0`. -/
def trivRep (V : Type*) [AddCommGroup V] [Module ℂ V] :
    EnvelopingAlgebra →ₐ[ℂ] Module.End ℂ V :=
  lift ℂ 0

/-- Conjugation `T ↦ e T e` by an involution `e`, an algebra endomorphism. -/
def conjBy {V : Type*} [AddCommGroup V] [Module ℂ V] (e : Module.End ℂ V) (he : e * e = 1) :
    Module.End ℂ V →ₐ[ℂ] Module.End ℂ V where
  toFun T := e * T * e
  map_one' := by simp only [mul_one, he]
  map_mul' S T := by simp only [mul_assoc]; rw [← mul_assoc e e, he, one_mul]
  map_zero' := by simp only [mul_zero, zero_mul]
  map_add' S T := by simp only [mul_add, add_mul]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, he]

lemma stdRep_ι (X : Matrix (Fin 2) (Fin 2) ℂ) : stdRep (ι ℂ X) = Matrix.toLin' X := by
  rw [stdRep, lift_ι_apply, LieEquiv.coe_toLieHom, lieEquivMatrix'_symm_apply]

lemma exp_eq_real_exp (x : ℝ) : NormedSpace.exp x = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ]

/-- `X ∗ f = -f` for `X = diag(1, 0)` and `f(g) = g₀₁`: the derivative runs along `exp(-tX)`
acting on the left. -/
theorem lieConvLeft_diag_entry01 (g : GL (Fin 2) ℝ) :
    lieConvLeft (diagonal ![1, 0]) entry01 g = -entry01 g := by
  have h : (fun t : ℝ => entry01 (expGL (-t • diagonal ![1, 0]) * g)) =
      fun t => ((Real.exp (-t) * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) : ℂ) := by
    funext t
    simp [entry01, expGL, ← diagonal_smul, exp_diagonal, diagonal_mul, exp_eq_real_exp]
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-t) * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1)
      (-(g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) 0 := by
    simpa using ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0)).mul_const
      ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1)
  rw [lieConvLeft, h, hd.ofReal_comp.deriv, entry01, Complex.ofReal_neg]

/-- `f ∗ X = 0` for `X = diag(1, 0)` and `f(g) = g₀₁`: right translation by `diag(e^{-t}, 1)`
fixes the entry `g₀₁`. -/
theorem lieConvRight_diag_entry01 (g : GL (Fin 2) ℝ) :
    lieConvRight (diagonal ![1, 0]) entry01 g = 0 := by
  have h : (fun t : ℝ => entry01 (g * expGL (-t • diagonal ![1, 0]))) = fun _ => entry01 g := by
    funext t
    simp [entry01, expGL, ← diagonal_smul, exp_diagonal, mul_diagonal]
  rw [lieConvRight, h, deriv_const]

/-- `A` is not commutative: `X₊X₋ ≠ X₋X₊` in `A`. -/
theorem ι_xPlus_mul_ι_xMinus_ne : ι ℂ xPlus * ι ℂ xMinus ≠ ι ℂ xMinus * ι ℂ xPlus := by
  intro h
  have h00 := congrFun (congrFun (congrArg stdMat h) 0) 0
  simp [stdMat, xPlus, xMinus, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- `λ(gh) = λ(g)λ(h)`: `δ_g ∗ ·` is a left action. -/
theorem diracConv_mul (g h : GL (Fin 2) ℝ) (f : GL (Fin 2) ℝ → ℂ) :
    diracConv (g * h) f = diracConv g (diracConv h f) := by
  funext x
  simp [diracConv, mul_assoc]

/-- `Ad(g)X = gXg⁻¹`: `Ad(diag(2, 1))X₊ = 2X₊`. -/
theorem adjoint_dTwo_xPlus : adjoint dTwo (ι ℂ xPlus) = ι ℂ ((2 : ℂ) • xPlus) := by
  rw [adjoint, lift_ι_apply, LieHom.comp_apply]
  congr 1
  rw [LieEquiv.coe_toLieHom, Matrix.lieConj_apply, ← Matrix.coe_units_inv,
    ← Matrix.GeneralLinearGroup.map_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dTwo, xPlus, Matrix.mul_apply, Fin.sum_univ_two]

/-- When some representation of `H` satisfies `π(h)π(f) = π(δ_h ∗ f)`, the chosen one does. -/
theorem translationRep_isTranslationRep [MeasurableSpace (GL (Fin 2) ℝ)]
    [BorelSpace (GL (Fin 2) ℝ)] {μ : MeasureTheory.Measure (GL (Fin 2) ℝ)} [μ.IsHaarMeasure]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : HeckeRep μ V) (H : Subgroup (GL (Fin 2) ℝ))
    (h : ∃ σ, ρ.IsTranslationRep H σ) : ρ.IsTranslationRep H (ρ.translationRep H) := by
  rw [HeckeRep.translationRep, dif_pos h]
  exact h.choose_spec

/-- The squared Frobenius norm `Σ aᵢⱼ²` of a real `2 × 2` matrix. -/
def frobSq (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2

/-- The real bump `g ↦ s(4 - ‖g‖²) s(4 - ‖g⁻¹‖²)` on `G_R` (`s` Mathlib's smooth transition). -/
def bumpReal (g : GL (Fin 2) ℝ) : ℝ :=
  Real.smoothTransition (4 - frobSq g) *
    Real.smoothTransition (4 - frobSq ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))

/-- The complex bump `g ↦ s(4 - ‖g‖²) s(4 - ‖g⁻¹‖²)`, bi-`O(2, ℝ)`-invariant. -/
def bump (g : GL (Fin 2) ℝ) : ℂ := (bumpReal g : ℂ)

/-- The columns and the rows of `k ∈ O(2, ℝ)` are orthonormal. -/
lemma orthogonal_entries (k : orthogonal) :
    let K := ((k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
    K 0 0 ^ 2 + K 1 0 ^ 2 = 1 ∧ K 0 1 ^ 2 + K 1 1 ^ 2 = 1 ∧ K 0 0 * K 0 1 + K 1 0 * K 1 1 = 0 ∧
    K 0 0 ^ 2 + K 0 1 ^ 2 = 1 ∧ K 1 0 ^ 2 + K 1 1 ^ 2 = 1 ∧ K 0 0 * K 1 0 + K 0 1 * K 1 1 = 0 := by
  obtain ⟨_, ⟨u, rfl⟩⟩ := k
  have h1 := Unitary.star_mul_self_of_mem u.2
  have h2 := Unitary.mul_star_self_of_mem u.2
  have e : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) i j, M = 1 →
      M i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun M i j h => by rw [h]
  have a00 := e _ 0 0 h1
  have a01 := e _ 0 1 h1
  have a11 := e _ 1 1 h1
  have b00 := e _ 0 0 h2
  have b01 := e _ 0 1 h2
  have b11 := e _ 1 1 h2
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] at a00 a01 a11 b00 b01 b11
  simp only [Unitary.toUnits, MonoidHom.coe_mk, OneHom.coe_mk]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- `‖kA‖² = ‖A‖²` for `k ∈ O(2, ℝ)`. -/
lemma frobSq_orthogonal_mul (k : orthogonal) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobSq ((k : GL (Fin 2) ℝ) * A) = frobSq A := by
  obtain ⟨c1, c2, c3, -, -, -⟩ := orthogonal_entries k
  simp only [frobSq, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (A 0 0 ^ 2 + A 0 1 ^ 2) * c1 + (A 1 0 ^ 2 + A 1 1 ^ 2) * c2 +
    (2 * A 0 0 * A 1 0 + 2 * A 0 1 * A 1 1) * c3

/-- `‖Ak‖² = ‖A‖²` for `k ∈ O(2, ℝ)`. -/
lemma frobSq_mul_orthogonal (k : orthogonal) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobSq (A * (k : GL (Fin 2) ℝ)) = frobSq A := by
  obtain ⟨-, -, -, r1, r2, r3⟩ := orthogonal_entries k
  simp only [frobSq, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (A 0 0 ^ 2 + A 1 0 ^ 2) * r1 + (A 0 1 ^ 2 + A 1 1 ^ 2) * r2 +
    (2 * A 0 0 * A 0 1 + 2 * A 1 0 * A 1 1) * r3

/-- `bump(k₁ g k₂) = bump(g)` for `k₁, k₂ ∈ O(2, ℝ)`. -/
lemma bump_biInvariant (k₁ k₂ : orthogonal) (g : GL (Fin 2) ℝ) :
    bump ((k₁ : GL (Fin 2) ℝ) * g * k₂) = bump g := by
  have hinv : ((k₁ : GL (Fin 2) ℝ) * g * k₂)⁻¹ = ((k₂⁻¹ : orthogonal) : GL (Fin 2) ℝ) * g⁻¹ *
      ((k₁⁻¹ : orthogonal) : GL (Fin 2) ℝ) := by
    simp [mul_assoc]
  simp only [bump, bumpReal, hinv, Units.val_mul, frobSq_mul_orthogonal, frobSq_orthogonal_mul]

/-- `‖g⁻¹‖² = ‖g‖² / det(g)²` for `2 × 2` matrices. -/
lemma frobSq_inv (g : GL (Fin 2) ℝ) :
    frobSq ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      frobSq g / ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
        (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2 := by
  have hd : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 :=
    (Matrix.GeneralLinearGroup.det g).ne_zero
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two,
    Matrix.det_fin_two]
  simp only [frobSq, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  field_simp
  ring

/-- The box `[-2, 2]⁴ ⊆ M₂(ℝ)`. -/
def boxTwo : Set (Matrix (Fin 2) (Fin 2) ℝ) := {A | ∀ i j, A i j ∈ Set.Icc (-2 : ℝ) 2}

lemma isCompact_boxTwo : IsCompact boxTwo := by
  have h := isCompact_univ_pi fun _ : Fin 2 =>
    isCompact_univ_pi fun _ : Fin 2 => (isCompact_Icc : IsCompact (Set.Icc (-2 : ℝ) 2))
  have e : boxTwo =
      Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => Set.Icc (-2 : ℝ) 2 := by
    ext A; exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
  rw [e]; exact h

lemma mem_boxTwo_of_frobSq_lt {A : Matrix (Fin 2) (Fin 2) ℝ} (h : frobSq A < 4) : A ∈ boxTwo := by
  unfold frobSq at h
  have s00 := sq_nonneg (A 0 0)
  have s01 := sq_nonneg (A 0 1)
  have s10 := sq_nonneg (A 1 0)
  have s11 := sq_nonneg (A 1 1)
  intro i j
  fin_cases i <;> fin_cases j <;> constructor <;> simp <;> nlinarith

lemma frobSq_lt_of_smoothTransition_ne_zero {x : ℝ} (h : Real.smoothTransition (4 - x) ≠ 0) :
    x < 4 := by
  by_contra hx
  exact h (Real.smoothTransition.zero_of_nonpos (by linarith))

lemma hasCompactSupport_bump : HasCompactSupport bump := by
  refine HasCompactSupport.intro (K := Units.embedProduct (Matrix (Fin 2) (Fin 2) ℝ) ⁻¹'
    (boxTwo ×ˢ (MulOpposite.op '' boxTwo)))
    (Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (isCompact_boxTwo.prod (isCompact_boxTwo.image MulOpposite.continuous_op))) ?_
  intro g hg
  by_contra hne
  have hne' : bumpReal g ≠ 0 := fun h => hne (by simp [bump, h])
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne'
  apply hg
  refine ⟨mem_boxTwo_of_frobSq_lt (frobSq_lt_of_smoothTransition_ne_zero h1),
    ⟨_, mem_boxTwo_of_frobSq_lt (frobSq_lt_of_smoothTransition_ne_zero h2), rfl⟩⟩

lemma bump_mem_smoothFunctions : bump ∈ smoothFunctions := by
  refine ⟨fun A => ((Real.smoothTransition (4 - frobSq A) * Real.smoothTransition
    (4 - frobSq A / (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2) : ℝ) : ℂ), ?_, fun g => ?_⟩
  · have hfrob : ContDiff ℝ ∞ fun A : Fin 2 → Fin 2 → ℝ => frobSq A := by
      unfold frobSq; fun_prop
    have hdet : ContDiff ℝ ∞ fun A : Fin 2 → Fin 2 → ℝ => (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 := by
      fun_prop
    have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn (ContDiffOn.mul ?_ ?_)
    · exact (hst.comp (contDiff_const.sub hfrob)).contDiffOn
    · refine hst.comp_contDiffOn (contDiffOn_const.sub (hfrob.contDiffOn.div hdet.contDiffOn ?_))
      intro A hA
      have h : Matrix.det (A : Matrix (Fin 2) (Fin 2) ℝ) = A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
        Matrix.det_fin_two _
      exact pow_ne_zero 2 (h ▸ hA)
  · simp only [bump, bumpReal, frobSq_inv]

lemma bump_mem_orthogonalFinite : bump ∈ orthogonalFinite := by
  show FiniteDimensional ℂ (biTranslates bump)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {bump})
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => ?_))
  have : (fun g => bump (k.1 * g * k.2)) = bump := funext fun g => bump_biInvariant k.1 k.2 g
  rw [this]
  exact Submodule.subset_span rfl

/-- `bump ∈ H₁`: smooth, compactly supported, bi-`O(2, ℝ)`-invariant. -/
theorem bump_mem_hOne : bump ∈ hOne :=
  Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨bump_mem_smoothFunctions, hasCompactSupport_bump⟩,
    bump_mem_orthogonalFinite⟩

lemma continuous_bumpReal : Continuous bumpReal := by
  have hst : Continuous Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 0)).continuous
  have hv : Continuous fun g : GL (Fin 2) ℝ => ((g : Matrix (Fin 2) (Fin 2) ℝ) :
      Fin 2 → Fin 2 → ℝ) := Units.continuous_val
  have hf : Continuous fun A : Matrix (Fin 2) (Fin 2) ℝ => frobSq A := by
    unfold frobSq; fun_prop
  unfold bumpReal
  exact (hst.comp (continuous_const.sub (hf.comp hv))).mul
    (hst.comp (continuous_const.sub (hf.comp (hv.comp continuous_inv))))

/-- `ε = diag(-1, 1) ∈ O(2, ℝ)`. -/
lemma epsilon_mem_orthogonal : epsilon ∈ orthogonal := by
  have hu : (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ∈ unitary (Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Unitary.mem_iff]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨⟨_, hu⟩, Units.ext rfl⟩

/-- `δ_ε ∗ bump = bump`. -/
lemma diracConv_epsilon_bump : diracConv epsilon bump = bump := by
  funext x
  have h := bump_biInvariant (⟨epsilon, epsilon_mem_orthogonal⟩⁻¹ : orthogonal) 1 x
  simpa [diracConv] using h

/-- The determinant character `k ↦ det k = ±1` of `O(2, ℝ)` on `ℂ`. -/
def detRep : Representation ℂ orthogonal ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp ((Complex.ofRealHom.toMonoidHom.comp
    (Units.coeHom ℝ)).comp (Matrix.GeneralLinearGroup.det.comp orthogonal.subtype))

section Haar

open MeasureTheory

variable [MeasurableSpace (GL (Fin 2) ℝ)] [BorelSpace (GL (Fin 2) ℝ)]
  {μ : Measure (GL (Fin 2) ℝ)} [μ.IsHaarMeasure]

/-- Degenerate case: when `π = 0`, every representation `σ` of `H` satisfies
`σ(h)π(f) = π(δ_h ∗ f)`, so `translationRep` is junk there. -/
theorem isTranslationRep_of_act_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : HeckeRep μ V) (hρ : ρ.act = 0) (H : Subgroup (GL (Fin 2) ℝ))
    (σ : Representation ℂ H V) : ρ.IsTranslationRep H σ := by
  intro h f hf v
  simp [hρ]

/-- For the integrated trivial representation `π(f, ξ) = ∫ f dg + ∫ ξ du`, the trivial
representation `σ = 1` of any `H ≤ G_R` satisfies `σ(h)π(f) = π(δ_h ∗ f)`: left invariance of
`dg` against `δ_h ∗ f(x) = f(h⁻¹x)`. -/
theorem trivialHeckeRep_isTranslationRep_one (H : Subgroup (GL (Fin 2) ℝ)) :
    (HeckeAlgebraRealSanity.trivialHeckeRep μ).IsTranslationRep H 1 := by
  intro h f hf v
  change algebraMap ℂ (Module.End ℂ ℂ) ((∫ g, f.1 g ∂μ) +
      ∫ u, (0 : orthogonal → ℂ) u ∂orthogonalHaar) v =
    algebraMap ℂ (Module.End ℂ ℂ) ((∫ g, f.1 ((h : GL (Fin 2) ℝ)⁻¹ * g) ∂μ) +
      ∫ u, (0 : orthogonal → ℂ) u ∂orthogonalHaar) v
  rw [integral_mul_left_eq_self (fun g => f.1 g) (h : GL (Fin 2) ℝ)⁻¹]

/-- `∫ bump dg > 0`: `bump ≥ 0` is continuous, compactly supported, `bump(1) = 1`. -/
lemma integral_bump_ne_zero : ∫ g, bump g ∂μ ≠ 0 := by
  have hc : HasCompactSupport bumpReal := by
    have h := hasCompactSupport_bump
    rw [HasCompactSupport, tsupport] at h ⊢
    have : Function.support bump = Function.support bumpReal := by
      ext g; simp [bump]
    rwa [this] at h
  have hpos : 0 < ∫ g, bumpReal g ∂μ :=
    continuous_bumpReal.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) hc
      (fun g => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
      (by simp [bumpReal, frobSq]; norm_num)
  simp only [bump]
  exact_mod_cast hpos.ne'

/-- The determinant character of `O(2, ℝ)` is not the representation attached to the
integrated trivial representation: `π(ε)π(f) = -π(f) ≠ π(f) = π(δ_ε ∗ f)` for `f = bump`. -/
theorem not_isTranslationRep_detRep :
    ¬ (HeckeAlgebraRealSanity.trivialHeckeRep μ).IsTranslationRep orthogonal detRep := by
  intro hT
  have hf : diracConv epsilon bump ∈ hOne := by rw [diracConv_epsilon_bump]; exact bump_mem_hOne
  have h := hT ⟨epsilon, epsilon_mem_orthogonal⟩ ⟨bump, bump_mem_hOne⟩ hf 1
  change detRep ⟨epsilon, epsilon_mem_orthogonal⟩ (algebraMap ℂ (Module.End ℂ ℂ)
      ((∫ g, bump g ∂μ) + ∫ u, (0 : orthogonal → ℂ) u ∂orthogonalHaar) 1) =
    algebraMap ℂ (Module.End ℂ ℂ) ((∫ g, diracConv epsilon bump g ∂μ) +
      ∫ u, (0 : orthogonal → ℂ) u ∂orthogonalHaar) 1 at h
  rw [diracConv_epsilon_bump] at h
  have hdet : Matrix.det (epsilon : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
    simp [epsilon, Matrix.det_fin_two]
  simp [detRep, hdet] at h
  exact integral_bump_ne_zero (μ := μ) (by linear_combination -h / 2)

end Haar

/-- `Ad(ε)X₊ = -X₊` for `ε = diag(-1, 1)`. -/
theorem adjoint_epsilon_xPlus : adjoint epsilon (ι ℂ xPlus) = ι ℂ (-xPlus) := by
  rw [adjoint, lift_ι_apply, LieHom.comp_apply]
  congr 1
  rw [LieEquiv.coe_toLieHom, Matrix.lieConj_apply, ← Matrix.coe_units_inv,
    ← Matrix.GeneralLinearGroup.map_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [epsilon, xPlus, Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix `ε = diag(-1, 1)` of `𝔤_ℂ`, the image of `epsilon` in `GL(2, ℂ)`. -/
def epsMat : Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.GeneralLinearGroup.map Complex.ofRealHom epsilon : Matrix (Fin 2) (Fin 2) ℂ)

lemma epsMat_mul_epsMat : epsMat * epsMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [epsMat, epsilon, Matrix.mul_apply, Fin.sum_univ_two]

lemma toLin'_epsMat_mul_self : Matrix.toLin' epsMat * Matrix.toLin' epsMat = 1 := by
  rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, epsMat_mul_epsMat, Matrix.toLin'_one]
  rfl

lemma stdRep_comp_adjoint_epsilon :
    stdRep.comp (adjoint epsilon) = (conjBy _ toLin'_epsMat_mul_self).comp stdRep := by
  have hinv : epsilon⁻¹ = epsilon := Units.ext rfl
  refine UniversalEnvelopingAlgebra.hom_ext ℂ (LieHom.ext fun x => ?_)
  show stdRep (adjoint epsilon (ι ℂ x)) =
    Matrix.toLin' epsMat * stdRep (ι ℂ x) * Matrix.toLin' epsMat
  rw [adjoint, lift_ι_apply, LieHom.comp_apply, LieEquiv.coe_toLieHom, Matrix.lieConj_apply,
    ← Matrix.coe_units_inv, ← Matrix.GeneralLinearGroup.map_inv, hinv, stdRep_ι, stdRep_ι,
    Matrix.toLin'_mul, Matrix.toLin'_mul]
  rfl

/-- The standard representation of the system `{A, ε}` on `V = ℂ²`: `π₁` is the standard
representation of `A = U(𝔤𝔩(2, ℂ))` (`X ↦ X` on column vectors) and `π₁(ε)` is the matrix
`ε = diag(-1, 1)` (jacquet-langlands-gl2, §5, p. 80): the two-dimensional finite-dimensional
representation of Theorem 5.11 (p. 85), up to a twist by a character of the determinant. -/
def stdSystemRep : SystemRep (Fin 2 → ℂ) where
  act := stdRep
  eps := Matrix.toLin' epsMat
  eps_mul_eps := toLin'_epsMat_mul_self
  act_adjoint X := DFunLike.congr_fun stdRep_comp_adjoint_epsilon X

/-- The standard representation of `A` on `ℂ²`, with `π₁(ε)` the matrix `ε`, is a representation
of the system `{A, ε}`. -/
theorem exists_systemRep_stdRep : ∃ σ : SystemRep (Fin 2 → ℂ), σ.act = stdRep :=
  ⟨stdSystemRep, rfl⟩

/-- The standard representation of `A` on `ℂ²` with `π₁(ε) = 1` is not a representation of
`{A, ε}`: `π₁(Ad(ε)X₊) = -X₊ ≠ X₊ = π₁(ε)π₁(X₊)π₁(ε)`. -/
theorem not_exists_systemRep_stdRep_eps_one :
    ¬ ∃ σ : SystemRep (Fin 2 → ℂ), σ.act = stdRep ∧ σ.eps = 1 := by
  rintro ⟨σ, hact, heps⟩
  have h := σ.act_adjoint (ι ℂ xPlus)
  rw [adjoint_epsilon_xPlus, hact, heps, one_mul, mul_one, stdRep_ι, stdRep_ι] at h
  have h1 := congrFun (LinearMap.congr_fun h ![0, 1]) 0
  simp [xPlus, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
  norm_num at h1

/-- No representation of `{A, ε}` on `ℂ` has `π₁(ε) = 2`: `π₁(ε)² = 1` is imposed. -/
theorem not_exists_systemRep_eps_two : ¬ ∃ σ : SystemRep ℂ, σ.eps = (2 : ℂ) • 1 := by
  rintro ⟨σ, h⟩
  have h1 := LinearMap.congr_fun σ.eps_mul_eps 1
  rw [h] at h1
  norm_num [Module.End.mul_apply] at h1

/-- `(1, i) ∈ ℂ²` spans a `κ₁`-isotypic line of the standard representation: the rotation
generator `U = [[0, 1], [-1, 0]]` acts on it by `+i`. -/
theorem mem_circleIsotypic_stdRep : ![1, Complex.I] ∈ circleIsotypic stdRep 1 := by
  simp only [circleIsotypic, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  intro Y
  have hY := (LieAlgebra.Orthogonal.mem_so (Fin 2) ℝ (Y : Matrix (Fin 2) (Fin 2) ℝ)).1 Y.2
  have h00 := congrFun (congrFun hY 0) 0
  have h10 := congrFun (congrFun hY 1) 0
  have h11 := congrFun (congrFun hY 1) 1
  simp only [transpose_apply, Matrix.neg_apply] at h00 h10 h11
  have c00 : (((Y : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℝ) : ℂ) = 0 := by
    rw [show (Y : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 by linarith, Complex.ofReal_zero]
  have c11 : (((Y : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℝ) : ℂ) = 0 := by
    rw [show (Y : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 by linarith, Complex.ofReal_zero]
  have c10 : (((Y : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℝ) : ℂ) =
      -(((Y : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) : ℂ) := by
    rw [show (Y : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -(Y : Matrix (Fin 2) (Fin 2) ℝ) 0 1 by linarith,
      Complex.ofReal_neg]
  rw [stdRep_ι, Matrix.toLin'_apply]
  funext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, circleLieCharacter,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_one]
  · linear_combination c00
  · linear_combination c10 + Complex.I * c11 - (((Y : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) : ℂ) *
      Complex.I_sq

/-- The trivial representation on `ℂ` is admissible: `V = V(κ₀)`, one-dimensional. -/
theorem isAdmissibleRep_trivRep : IsAdmissibleRep (trivRep ℂ) := by
  refine ⟨eq_top_iff.2 fun v _ => Submodule.mem_iSup_of_mem 0 ?_, fun _ => inferInstance⟩
  simp only [circleIsotypic, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  intro Y
  simp [trivRep, circleLieCharacter]

/-- The trivial representation on the infinite-dimensional `ℂ^(ℕ)` is not admissible: `κ₀`
occurs with infinite multiplicity. -/
theorem not_isAdmissibleRep_trivRep : ¬ IsAdmissibleRep (trivRep (ℕ →₀ ℂ)) := by
  rintro ⟨-, hfin⟩
  have htop : circleIsotypic (trivRep (ℕ →₀ ℂ)) 0 = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    simp only [circleIsotypic, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    intro Y
    simp [trivRep, circleLieCharacter]
  have h := hfin 0
  rw [htop] at h
  exact Module.not_finite_of_infinite_basis (Finsupp.basisSingleOne (R := ℂ) (ι := ℕ))
    (Module.Finite.equiv Submodule.topEquiv)

/-- `D` acts on the standard representation `ℂ²` by `3/2 = (s² - 1)/2` at `s = 2`. -/
theorem stdMat_casimir : stdMat casimir = (3 / 2 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [casimir, stdMat] <;> norm_num

/-- `D` commutes with `X₊` (centrality, on one generator). -/
theorem commute_ι_xPlus_casimir : Commute (ι ℂ xPlus) casimir := by
  have hl : ∀ x y : Matrix (Fin 2) (Fin 2) ℂ,
      ι ℂ x * ι ℂ y - ι ℂ y * ι ℂ x = ι ℂ (x * y - y * x) := by
    intro x y
    rw [← Ring.lie_def, ← Ring.lie_def]
    exact (LieHom.map_lie (ι ℂ) x y).symm
  have hab : ι ℂ xPlus * ι ℂ xMinus - ι ℂ xMinus * ι ℂ xPlus = ι ℂ zH := by
    rw [hl]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [xPlus, xMinus, zH]
  have hac : ι ℂ xPlus * ι ℂ zH - ι ℂ zH * ι ℂ xPlus = (-2 : ℂ) • ι ℂ xPlus := by
    rw [hl, ← map_smul (ι ℂ) (-2 : ℂ) xPlus]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [xPlus, zH]
  have gen : ∀ a b c : EnvelopingAlgebra, a * b - b * a = c → a * c - c * a = (-2 : ℂ) • a →
      Commute a (a * b + b * a + (1 / 2 : ℂ) • (c * c)) := by
    intro a b c h1 h2
    rw [Commute, SemiconjBy, ← sub_eq_zero]
    have key : a * (a * b + b * a + (1 / 2 : ℂ) • (c * c)) -
        (a * b + b * a + (1 / 2 : ℂ) • (c * c)) * a =
        a * (a * b - b * a) + (a * b - b * a) * a +
          (1 / 2 : ℂ) • ((a * c - c * a) * c + c * (a * c - c * a)) := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_add,
        smul_sub, mul_assoc]
      abel
    rw [key, h1, h2]
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_add, smul_smul]
    norm_num
    abel
  exact gen _ _ _ hab hac

end GKModuleRealSanity
