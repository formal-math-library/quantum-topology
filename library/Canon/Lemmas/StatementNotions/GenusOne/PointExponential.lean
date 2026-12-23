/-
The exponential of a tangent vector of an affine group.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Translation
import Canon.Lemmas.StatementNotions.CommutingPairs.Logarithm
import Canon.Lemmas.StatementNotions.Transporter.Flow
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponentials of tangent vectors

Let the entries of a matrix of functions that multiply like those of a representation generate the
functions on an affine group over `ℂ`.  The exponential of the matrix of a tangent vector is the
matrix of a point: the functions are power series along the flow of the vector field, and those
whose coefficients are summable form an algebra that contains the entries.

## Main results

* `StatementNotions.GenusOne.exists_pointMatrix_eq_exp`: the exponential of a tangent vector.
* `StatementNotions.GenusOne.exists_pointMatrix_eq_exp_of_isNilpotent`: unipotent points are
  exponentials.
-/

noncomputable section

open AffineGroup HopfAlgebra PowerSeries StatementNotions.CommutingPairs

namespace StatementNotions.GenusOne

/-- An eigenvector of the bracket with an element is one of the conjugation by its exponential. -/
theorem exp_mul_eq_smul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {x b : A}
    {μ : ℂ} (h : x * b - b * x = μ • b) :
    NormedSpace.exp x * b = Complex.exp μ • (b * NormedSpace.exp x) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have h1 : SemiconjBy b (x + algebraMap ℂ A μ) x := by
    rw [SemiconjBy, mul_add, ← Algebra.commutes, ← Algebra.smul_def, ← h, add_sub_cancel]
  rw [← h1.exp_right.eq, NormedSpace.exp_add_of_commute (Algebra.commutes μ x).symm,
    ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, ← Algebra.commutes,
    ← Algebra.smul_def, mul_smul_comm]

/-- Homomorphisms to power series whose coefficients are summable have a value at one. -/
theorem exists_algHom_hasSum {H : Type*} [CommRing H] [Algebra ℂ H] (W : H →ₐ[ℂ] ℂ⟦X⟧) {s : Set H}
    (hs : Algebra.adjoin ℂ s = ⊤) (hW : ∀ f ∈ s, Summable fun n ↦ ‖coeff n (W f)‖) :
    ∃ g : H →ₐ[ℂ] ℂ, ∀ f, HasSum (fun n ↦ coeff n (W f)) (g f) := by
  have h (f : H) : Summable fun n ↦ ‖coeff n (W f)‖ := by
    have hf : f ∈ Algebra.adjoin ℂ s := hs ▸ trivial
    induction hf using Algebra.adjoin_induction with
    | mem f hf => exact hW f hf
    | algebraMap z =>
      refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      rw [AlgHom.commutes, PowerSeries.algebraMap_apply, coeff_C, if_neg (by simpa using hn),
        norm_zero]
    | add f g _ _ hf hg =>
      exact .of_nonneg_of_le (fun n ↦ norm_nonneg _)
        (fun n ↦ by rw [map_add, map_add]; exact norm_add_le _ _) (hf.add hg)
    | mul f g _ _ hf hg =>
      refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).congr fun n ↦ ?_
      rw [map_mul, coeff_mul]
  refine ⟨.ofLinearMap
    { toFun := fun f ↦ ∑' n, coeff n (W f)
      map_add' := fun f g ↦ by
        simp only [map_add]
        exact (h f).of_norm.tsum_add (h g).of_norm
      map_smul' := fun z f ↦ by
        simp only [map_smul]
        exact (h f).of_norm.tsum_const_smul z } ?_ fun f g ↦ ?_, fun f ↦ (h f).of_norm.hasSum⟩
  · change ∑' n, coeff n (W 1) = 1
    rw [map_one, tsum_eq_single 0 fun n hn ↦ by rw [coeff_one, if_neg hn], coeff_one, if_pos rfl]
  · change ∑' n, coeff n (W (f * g)) = (∑' n, coeff n (W f)) * ∑' n, coeff n (W g)
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (h f) (h g)]
    simp only [map_mul, coeff_mul]

variable {N : ℕ} {H : Type} [CommRing H] [HopfAlgebra ℂ H] {c : Fin N → Fin N → H}
  (hc : FDComod.IsComatrix (k := ℂ) c)

include hc in
/-- The conjugate of an exponential is the exponential of the conjugate. -/
theorem pointMatrix_conj_eq_exp {v : Points ℂ H ℂ} {b : PointDerivation ℂ H}
    (h : pointMatrix c v = NormedSpace.exp (derivationMatrix c b)) (w : Points ℂ H ℂ) :
    pointMatrix c (w * v * w⁻¹) =
      NormedSpace.exp (derivationMatrix c (PointDerivation.adjoint w.hom b)) := by
  have h1 : pointMatrix c w * pointMatrix c w⁻¹ = 1 := by
    rw [← pointMatrix_mul hc, mul_inv_cancel, pointMatrix_one hc]
  rw [pointMatrix_mul hc, pointMatrix_mul hc, h, derivationMatrix_adjoint hc]
  exact (Matrix.exp_units_conj ⟨_, _, h1, mul_eq_one_comm.1 h1⟩ _).symm

include hc in
/-- The exponential of a multiple of a tangent vector, as a point with values in power series. -/
theorem exists_pointMatrix_coeff (ξ : PointDerivation ℂ H) : ∃ W : Points ℂ H ℂ⟦X⟧,
    ∀ n, (pointMatrix c W).map (coeff n) = (n.factorial : ℂ)⁻¹ • derivationMatrix c ξ ^ n := by
  obtain ⟨W, hW⟩ := exists_flow (Bialgebra.counitAlgHom ℂ H)
    (fun _ : Unit ↦ invariantDerivation ℂ H ξ) fun _ ↦ 1
  have hD (i j) : invariantDerivation ℂ H ξ (c i j) = ∑ l, derivationMatrix c ξ l j • c i l := by
    change TensorProduct.rid ℂ H ((PointDerivation.toForm ℂ H ξ).lTensor H
      (Coalgebra.comul (c i j))) = _
    rw [hc.1, map_sum, map_sum]
    rfl
  refine ⟨.of W, fun n ↦ Matrix.ext ?_⟩
  change ∀ i j, coeff n (W (c i j)) = _
  induction n with
  | zero =>
    intro i j
    rw [coeff_zero_eq_constantCoeff_apply, (hW _).1]
    simpa [Matrix.one_apply] using hc.2 i j
  | succ n ih =>
    intro i j
    have h := congrArg (coeff n) (hW (c i j)).2
    have hn : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [coeff_derivative, ← eq_div_iff hn] at h
    rw [h, hD, div_eq_iff hn]
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one, map_sum, map_smul, ih,
      Matrix.smul_apply, pow_succ, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Nat.factorial_succ]
    push_cast
    field_simp

variable (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤)

include hc hgen

/-- **The exponential of a tangent vector** is a point of the group. -/
theorem exists_pointMatrix_eq_exp (ξ : PointDerivation ℂ H) :
    ∃ g : Points ℂ H ℂ, pointMatrix c g = NormedSpace.exp (derivationMatrix c ξ) := by
  obtain ⟨W, hW⟩ := exists_pointMatrix_coeff hc ξ
  have hWc (n i j) : coeff n (W.hom (c i j)) =
      ((n.factorial : ℂ)⁻¹ • derivationMatrix c ξ ^ n) i j := congrFun (congrFun (hW n) i) j
  have hsum (i j) := (open scoped Matrix.Norms.Operator in
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (derivationMatrix c ξ)).map
      (Matrix.entryAddHom ℂ i j) (continuous_id.matrix_elem i j)
  obtain ⟨g, hg⟩ := exists_algHom_hasSum W.hom hgen fun f hf ↦ by
    obtain ⟨⟨i, j⟩, rfl⟩ := hf
    simp only [hWc]
    exact (hsum i j).summable.norm
  refine ⟨.of g, Matrix.ext fun i j ↦ (hg (c i j)).unique ?_⟩
  simp only [hWc]
  exact hsum i j

/-- **The logarithm of a unipotent complex point.** -/
theorem exists_pointMatrix_eq_exp_of_isNilpotent {u : Points ℂ H ℂ}
    (hu : IsNilpotent (pointMatrix c u - 1)) :
    ∃ a : PointDerivation ℂ H, IsNilpotent (derivationMatrix c a) ∧
      pointMatrix c u = NormedSpace.exp (derivationMatrix c a) ∧
      ∀ M, Commute M (pointMatrix c u) → Commute M (derivationMatrix c a) := by
  obtain ⟨a, n, hn, h, h'⟩ := exists_logarithm hc hgen u hu
  have ha : tangentMatrix c a = derivationMatrix c (TensorProduct.lid ℂ _ a) := by
    conv_lhs => rw [← (TensorProduct.lid ℂ _).symm_apply_apply a]
    rw [TensorProduct.lid_symm_apply, tangentMatrix_tmul, one_smul]
    rfl
  rw [ha] at hn h h'
  refine ⟨_, ⟨n, hn⟩, h.trans ?_, h'⟩
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine (tsum_eq_sum fun i hi ↦ ?_).symm
  rw [pow_eq_zero_of_le (not_lt.1 (mt Finset.mem_range.2 hi)) hn, smul_zero]

end StatementNotions.GenusOne

end
