/-
The signature of a hermitian matrix over a von Neumann algebra with a trace.
-/
import Canon.Lemmas.MeasureTheory.CompactMoments
import Canon.Lemmas.TopologicalFour.LTwoSignature.SpectralProjections
import Canon.Lemmas.TopologicalFour.LTwoSignature.VonNeumann.Blocks
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Signatures for a trace

For a trace `τ` on a star algebra the spectral measure of a hermitian matrix has as moments the
traces of its powers, and the signature of the matrix is the mass of the positive reals minus that
of the negative ones.  Over a von Neumann algebra with a tracial vector every hermitian matrix has
one signature, which is unchanged by congruences with injective operators.

## Main definitions

* `TopologicalFour.LTwo.IsTraceSignature τ h s`: the signature of `h` for the trace `τ` is `s`.

## Main results

* `TopologicalFour.LTwo.exists_isTraceSignature`, `TopologicalFour.LTwo.IsTraceSignature.unique`,
  `TopologicalFour.LTwo.IsTraceSignature.congr`.
* `TopologicalFour.LTwo.isTraceSignature_iff_positiveSubspace`: the signature by projections.
-/

open scoped InnerProductSpace
open Bicommutant MeasureTheory Set

noncomputable section

namespace TopologicalFour.LTwo

section Algebra

variable {S : Type*} [Ring S] [StarRing S] [Module ℂ S] {τ : S →ₗ[ℂ] ℂ}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {h : Matrix ι ι S} {s t : ℝ}

/-- The real number `s` is the **signature** of the hermitian matrix `h` for the trace `τ`: a finite
measure on the reals with compact support has the traces of the powers of `h` as moments, and `s` is
the mass of the positive reals minus that of the negative reals. -/
def IsTraceSignature (τ : S →ₗ[ℂ] ℂ) (h : Matrix ι ι S) (s : ℝ) : Prop :=
  h.IsHermitian ∧ ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∃ R : ℝ, μ (Icc (-R) R)ᶜ = 0) ∧
    (∀ n : ℕ, ((∫ x, x ^ n ∂μ : ℝ) : ℂ) = τ (h ^ n).trace) ∧
    s = μ.real (Ioi 0) - μ.real (Iio 0)

/-- A matrix has at most one signature. -/
theorem IsTraceSignature.unique (hs : IsTraceSignature τ h s) (ht : IsTraceSignature τ h t) :
    s = t := by
  obtain ⟨-, μ, hμ, ⟨R, hR⟩, hμn, rfl⟩ := hs
  obtain ⟨-, ν, hν, ⟨R', hR'⟩, hνn, rfl⟩ := ht
  rw [Measure.ext_of_moments hR hR' fun m => by exact_mod_cast (hμn m).trans (hνn m).symm]

/-- Renaming the indices keeps the signature. -/
theorem IsTraceSignature.reindex (hs : IsTraceSignature τ h s) (e : ι ≃ κ) :
    IsTraceSignature τ (h.reindex e e) s := by
  obtain ⟨hh, μ, hμ, hR, hm, rfl⟩ := hs
  refine ⟨hh.submatrix _, μ, hμ, hR, fun n => (hm n).trans ?_, rfl⟩
  rw [← Matrix.coe_reindexAlgEquiv ℤ S e, ← map_pow, Matrix.coe_reindexAlgEquiv, Matrix.trace,
    Matrix.trace, ← e.sum_comp]
  simp

/-- Zero rows and columns do not change the signature. -/
theorem IsTraceSignature.fromBlocks_zero (hs : IsTraceSignature τ h s) (hτ : τ 1 = 1) :
    IsTraceSignature τ (Matrix.fromBlocks h 0 0 (0 : Matrix κ κ S)) s := by
  obtain ⟨hh, μ, hμ, ⟨R, hR⟩, hm, rfl⟩ := hs
  have hR' : μ (Icc (-(max R 0)) (max R 0))ᶜ = 0 := measure_mono_null (compl_subset_compl.2
    (Icc_subset_Icc (neg_le_neg (le_max_left R 0)) (le_max_left R 0))) hR
  refine ⟨hh.fromBlocks (by simp) Matrix.isHermitian_zero,
    μ + (Fintype.card κ : ENNReal) • Measure.dirac 0, ⟨by simp⟩,
    ⟨max R 0, by simp [hR']⟩, fun n => ?_, ?_⟩
  · have hint : Integrable (fun x : ℝ => x ^ n) μ := by
      rw [← Measure.restrict_eq_self_of_ae_mem (μ := μ) (s := Icc (-R) R) (mem_ae_iff.2 hR)]
      exact (continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_add_measure hint ((integrable_dirac (by simp)).smul_measure (by simp)),
      Complex.ofReal_add, hm, integral_smul_measure, integral_dirac, Matrix.fromBlocks_diagonal_pow,
      Matrix.trace, Matrix.trace, Fintype.sum_sum_type, map_add]
    rcases n with - | n
    · have h1 : τ (Fintype.card κ : S) = Fintype.card κ := by
        rw [← nsmul_one, map_nsmul, hτ, nsmul_one]
      simp [h1]
    · simp
  · simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi,
      Measure.dirac_apply' _ measurableSet_Iio]

end Algebra

section VonNeumann

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {M : VonNeumannAlgebra K} {δ : K}
  {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ} {h : Matrix ι ι M.toStarSubalgebra} {s : ℝ}

/-- The operator of a matrix over a von Neumann algebra. -/
def matrixOperator (h : Matrix ι ι M.toStarSubalgebra) :
    PiLp 2 (fun _ : ι => K) →L[ℂ] PiLp 2 (fun _ : ι => K) :=
  blockOperator K ι (h.map M.toStarSubalgebra.subtype)

/-- The operator of a product. -/
theorem matrixOperator_mul (h h' : Matrix ι ι M.toStarSubalgebra) :
    matrixOperator (h * h') = matrixOperator h * matrixOperator h' := by
  rw [matrixOperator, Matrix.map_mul, map_mul]
  rfl

/-- The operator of the conjugate transpose is the adjoint. -/
theorem matrixOperator_star (h : Matrix ι ι M.toStarSubalgebra) :
    matrixOperator (star h) = star (matrixOperator h) := by
  rw [matrixOperator, matrixOperator, ← map_star]
  rfl

/-- The operators of matrices commute with the diagonal copies of the commutant. -/
theorem matrixOperator_mem (h : Matrix ι ι M.toStarSubalgebra) :
    matrixOperator h ∈ StarSubalgebra.centralizer ℂ (diagonalCommutant ι M) :=
  mem_centralizer_diagonalCommutant_iff.2 fun i j => by
    rw [matrixOperator, entry_blockOperator]
    exact (h i j).2

/-- The values of the powers at the copies of the tracial vector are the traces of the powers. -/
theorem sum_inner_matrixOperator_pow (hτ : ∀ x, τ x = ⟪δ, (x : K →L[ℂ] K) δ⟫_ℂ)
    (h : Matrix ι ι M.toStarSubalgebra) (n : ℕ) :
    ∑ i, ⟪inj ι i δ, (matrixOperator h ^ n) (inj ι i δ)⟫_ℂ = τ (h ^ n).trace := by
  have e : matrixOperator h ^ n = matrixOperator (h ^ n) := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, matrixOperator, Matrix.map_one _ rfl rfl, map_one]
    | succ n ih => rw [pow_succ, ih, pow_succ, matrixOperator_mul]
  rw [e, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hτ, PiLp.inner_apply,
    Finset.sum_eq_single i (fun j _ hj => by simp [inj_apply, hj]) (by simp)]
  have h1 := entry_blockOperator ((h ^ n).map M.toStarSubalgebra.subtype) i i
  have h2 := DFunLike.congr_fun h1 δ
  simp only [inj_apply, if_true]
  exact congrArg _ h2

/-- The operator of a hermitian matrix is self-adjoint. -/
theorem isSelfAdjoint_matrixOperator (hh : h.IsHermitian) : IsSelfAdjoint (matrixOperator h) := by
  rw [IsSelfAdjoint, ← matrixOperator_star]
  exact congrArg _ hh

/-- Every hermitian matrix over a von Neumann algebra has a signature. -/
theorem exists_isTraceSignature (hτ : ∀ x, τ x = ⟪δ, (x : K →L[ℂ] K) δ⟫_ℂ) (hh : h.IsHermitian) :
    ∃ s, IsTraceSignature τ h s := by
  obtain ⟨μ, hμ, hR, hm⟩ :=
    exists_moments_eq (isSelfAdjoint_matrixOperator hh) fun i => inj ι i δ
  exact ⟨_, hh, μ, hμ, hR, fun n => (hm n).trans (sum_inner_matrixOperator_pow hτ h n), rfl⟩

/-- **The signature by spectral projections**: it is the trace of the projection onto the positive
spectral subspace minus that of the projection onto the negative one. -/
theorem isTraceSignature_iff_positiveSubspace (hτ : ∀ x, τ x = ⟪δ, (x : K →L[ℂ] K) δ⟫_ℂ) :
    IsTraceSignature τ h s ↔ h.IsHermitian ∧
      s = ∑ i, ‖(positiveSubspace (matrixOperator h)).starProjection (inj ι i δ)‖ ^ 2 -
        ∑ i, ‖(positiveSubspace (-matrixOperator h)).starProjection (inj ι i δ)‖ ^ 2 := by
  have key : ∀ s, IsTraceSignature τ h s →
      s = ∑ i, ‖(positiveSubspace (matrixOperator h)).starProjection (inj ι i δ)‖ ^ 2 -
        ∑ i, ‖(positiveSubspace (-matrixOperator h)).starProjection (inj ι i δ)‖ ^ 2 := by
    rintro _ ⟨hh, μ, hμ, ⟨R, hR⟩, hm, rfl⟩
    exact real_Ioi_sub_real_Iio (isSelfAdjoint_matrixOperator hh) _ hR
      fun n => (hm n).trans (sum_inner_matrixOperator_pow hτ h n).symm
  refine ⟨fun hs => ⟨hs.1, key s hs⟩, fun ⟨hh, hs⟩ => ?_⟩
  obtain ⟨t, ht⟩ := exists_isTraceSignature hτ hh
  exact (hs.trans (key t ht).symm) ▸ ht

omit [DecidableEq ι] in
/-- A measure with the moments of an operator, reflected, has those of the opposite operator. -/
theorem moments_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H}
    {e : ι → H} {μ : Measure ℝ} {R : ℝ} (hR : μ (Icc (-R) R)ᶜ = 0)
    (hm : ∀ n : ℕ, ((∫ x, x ^ n ∂μ : ℝ) : ℂ) = ∑ i, ⟪e i, (T ^ n) (e i)⟫_ℂ) :
    μ.map (fun x => -x) (Icc (-R) R)ᶜ = 0 ∧ ∀ n : ℕ,
      ((∫ x, x ^ n ∂μ.map (fun x => -x) : ℝ) : ℂ) = ∑ i, ⟪e i, ((-T) ^ n) (e i)⟫_ℂ := by
  refine ⟨?_, fun n => ?_⟩
  · rw [Measure.map_apply measurable_neg measurableSet_Icc.compl]
    convert hR using 2
    ext x
    simp [and_comm]
  · rw [integral_map measurable_neg.aemeasurable (continuous_pow n).aestronglyMeasurable,
      show (fun x : ℝ => (-x) ^ n) = fun x => (-1) ^ n * x ^ n from funext fun x => neg_pow x n,
      integral_const_mul, Complex.ofReal_mul, hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.even_or_odd n with he | he
    · rw [he.neg_one_pow, he.neg_pow]
      simp
    · rw [he.neg_one_pow, he.neg_pow]
      simp [inner_neg_right]

/-- **A congruence** by a matrix whose conjugate transpose has an injective operator keeps the
signature. -/
theorem IsTraceSignature.congr (hs : IsTraceSignature τ h s)
    (hδ : ∀ a ∈ M, ∀ b ∈ M, ⟪δ, a (b δ)⟫_ℂ = ⟪δ, b (a δ)⟫_ℂ)
    (hτ : ∀ x, τ x = ⟪δ, (x : K →L[ℂ] K) δ⟫_ℂ) (D : Matrix ι ι M.toStarSubalgebra)
    (hD : Function.Injective (matrixOperator (star D))) :
    IsTraceSignature τ (D * h * star D) s := by
  obtain ⟨hh, μ, hμ, ⟨R, hR⟩, hm, rfl⟩ := hs
  have hh' : (D * h * star D).IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose D hh
  obtain ⟨μ', hμ', ⟨R', hR'⟩, hm'⟩ :=
    exists_moments_eq (isSelfAdjoint_matrixOperator hh') fun i => inj ι i δ
  have hop : matrixOperator (D * h * star D) =
      star (matrixOperator (star D)) * matrixOperator h * matrixOperator (star D) := by
    rw [matrixOperator_mul, matrixOperator_mul, ← matrixOperator_star, star_star]
  have hm₀ := fun n => (hm n).trans (sum_inner_matrixOperator_pow hτ h n).symm
  have hpos := real_Ioi_eq_of_congr_injective (isSelfAdjoint_matrixOperator hh)
    (matrixOperator_mem h) (matrixOperator_mem (star D)) hD (sum_inner_inj_mul_comm hδ) hR hR' hm₀
    fun n => by rw [hm', hop]
  obtain ⟨hRn, hn⟩ := moments_neg hR hm₀
  obtain ⟨hRn', hn'⟩ := moments_neg hR' hm'
  have hneg := real_Ioi_eq_of_congr_injective (isSelfAdjoint_matrixOperator hh).neg
    (neg_mem (matrixOperator_mem h)) (matrixOperator_mem (star D)) hD (sum_inner_inj_mul_comm hδ)
    hRn hRn' hn fun n => by rw [hn', hop, mul_neg, neg_mul]
  simp only [map_measureReal_apply measurable_neg measurableSet_Ioi,
    show (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 by ext x; simp] at hneg
  refine ⟨hh', μ', hμ', ⟨R', hR'⟩, fun n => (hm' n).trans (sum_inner_matrixOperator_pow hτ _ n), ?_⟩
  rw [hpos, hneg]

end VonNeumann

end TopologicalFour.LTwo

end
