import Canon.Lemmas.Subfactor.CommutantTrace
import Canon.Lemmas.Subfactor.PimsnerPopaSum
import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Lemmas.VonNeumann.DiagonalOperators
import Canon.Lemmas.Subfactor.TraceBasic

/-!
# The two traces on the relative commutant, in standard form

Let `N ⊆ M` be factors on a Hilbert space `K`, with `Ω` a cyclic tracial unit vector for `M`, and
let `b` be a finite Pimsner–Popa basis of `M` over `N` for the expectation that preserves the
vector functional of `Ω`, with `∑ i, b i * star (b i) = r • 1`. The commutant of `N` on `K` has
exactly one trace, `y ↦ r⁻¹ * ∑ i, ⟪star (b i) Ω, y (star (b i) Ω)⟫`
(`TracialVector.isTrace_commutant_of_isQuasiBasis`).

* `TracialVector.sum_inner_star_apply_eq`: on the operators `x` of `M` that commute with
  `N`, this trace is `r⁻¹ * ⟪Ω, (∑ i, b i * x * star (b i)) Ω⟫`.
* `TracialVector.exists_isTrace_commutant_iff_sum_mul_mul_star`: a trace of the commutant of `N`
  agrees with the vector functional of `Ω` on these operators exactly when
  `∑ i, b i * x * star (b i) = ⟪Ω, x Ω⟫ • ∑ i, b i * star (b i)` for all of them.

The file also computes the Jones index of the scalars in the operators that are diagonal in an
orthonormal basis of `n` vectors: it is `n`
(`VonNeumannAlgebra.jonesIndex_scalarOperators_diagonalOperators`).
-/

open scoped InnerProductSpace

open Subfactor

namespace TracialVector

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra K} {Ω : K} {E : (K →L[ℂ] K) → (K →L[ℂ] K)}
  {ι : Type*} [Fintype ι] {b : ι → K →L[ℂ] K}

/-- The functional `∑ i, ⟪star (b i) Ω, · (star (b i) Ω)⟫` at `x` is the vector functional of `Ω`
at `∑ i, b i * x * star (b i)`. -/
theorem sum_inner_star_apply_eq (b : ι → K →L[ℂ] K) (x : K →L[ℂ] K) (Ω : K) :
    ∑ i, ⟪star (b i) Ω, x (star (b i) Ω)⟫_ℂ = ⟪Ω, (∑ i, b i * x * star (b i)) Ω⟫_ℂ := by
  rw [inner_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, inner_star_apply]

/-- For an operator `x` of the factor `M` that commutes with `N`, the sum
`∑ i, b i * x * star (b i)` over a Pimsner–Popa basis is the scalar `⟪Ω, (∑ ⋯) Ω⟫`. -/
theorem sum_mul_mul_star_eq_inner_smul_one (hM : M.IsFactorB) (hΩ : ‖Ω‖ = 1)
    (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b) {x : K →L[ℂ] K} (hx : x ∈ M)
    (hxN : x ∈ N.commutant) :
    ∑ i, b i * x * star (b i) =
      ⟪Ω, (∑ i, b i * x * star (b i)) Ω⟫_ℂ • (1 : K →L[ℂ] K) := by
  have hS : ∑ i, b i * x * star (b i) ∈ M :=
    sum_mem fun i _ => mul_mem (mul_mem (hb.mem i) hx) (star_mem (hb.mem i))
  obtain ⟨c, hc⟩ := hM _ hS (hb.sum_mul_mul_star_mem_commutant hE hxN)
  rw [hc, smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
  simp

/-- A trace of the commutant of `N` agrees with the vector functional of `Ω` on the operators of
`M` that commute with `N` exactly when, for these operators `x`,
`∑ i, b i * x * star (b i) = ⟪Ω, x Ω⟫ • ∑ i, b i * star (b i)`. -/
theorem exists_isTrace_commutant_iff_sum_mul_mul_star (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hΩ : ‖Ω‖ = 1) (hcyc : IsCyclic M Ω) (htr : IsTracial M Ω) (hE : IsExpectation N M E)
    (hEΩ : ∀ x ∈ M, ⟪Ω, E x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ) (hb : IsQuasiBasis M E b) {r : ℝ}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : K →L[ℂ] K)) (hr0 : 0 < r) :
    (∃ σ : (K →L[ℂ] K) → ℂ, N.commutant.IsTrace σ ∧
        ∀ x ∈ M, x ∈ N.commutant → σ x = ⟪Ω, x Ω⟫_ℂ) ↔
      ∀ x ∈ M, x ∈ N.commutant →
        ∑ i, b i * x * star (b i) = ⟪Ω, x Ω⟫_ℂ • ∑ i, b i * star (b i) := by
  have hσ₀ := isTrace_commutant_of_isQuasiBasis hΩ hcyc htr hE hEΩ hb hr hr0
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  constructor
  · rintro ⟨σ, hσ, hag⟩ x hx hxN
    have h1 : σ x = ((r⁻¹ : ℝ) : ℂ) * ∑ i, ⟪star (b i) Ω, x (star (b i) Ω)⟫_ℂ :=
      (hσ.eq_of_isFactor (isFactor_commutant hN) hσ₀ hxN).symm
    rw [hag x hx hxN, sum_inner_star_apply_eq] at h1
    rw [sum_mul_mul_star_eq_inner_smul_one hM hΩ hE hb hx hxN, hr, smul_smul, h1,
      Complex.ofReal_inv]
    congr 1
    field_simp
  · intro h
    refine ⟨_, hσ₀, fun x hx hxN => ?_⟩
    show ((r⁻¹ : ℝ) : ℂ) * ∑ i, ⟪star (b i) Ω, x (star (b i) Ω)⟫_ℂ = ⟪Ω, x Ω⟫_ℂ
    rw [sum_inner_star_apply_eq, h x hx hxN, hr, smul_smul, smul_apply, one_apply_eq_self,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ, Complex.ofReal_inv]
    rw [RCLike.ofReal_one, one_pow, mul_one, mul_comm ⟪Ω, x Ω⟫_ℂ, inv_mul_cancel_left₀ hrc]

end TracialVector

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The projections onto the lines of an orthonormal basis, with the diagonal coefficients as
coordinate maps, form a dual basis of the diagonal operators over the scalars. -/
theorem isDualBasis_scalarOperators_diagonalOperators {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ H) :
    IsDualBasis (scalarOperators H) (diagonalOperators b)
      (fun i => InnerProductSpace.rankOne ℂ (b i) (b i))
      (fun i x => ⟪b i, x (b i)⟫_ℂ • (1 : H →L[ℂ] H)) := by
  refine ⟨fun i => rankOne_mem_diagonalOperators b i,
    fun i x _ => mem_scalarOperators.mpr ⟨_, rfl⟩, fun i x _ y _ => ?_, fun i a ha x _ => ?_,
    fun x hx => ?_⟩
  · show ⟪b i, (x + y) (b i)⟫_ℂ • (1 : H →L[ℂ] H) = _
    rw [add_apply, inner_add_right, add_smul]
  · obtain ⟨c, rfl⟩ := mem_scalarOperators.mp ha
    show ⟪b i, (c • (1 : H →L[ℂ] H) * x) (b i)⟫_ℂ • (1 : H →L[ℂ] H) =
      c • (1 : H →L[ℂ] H) * ⟪b i, x (b i)⟫_ℂ • (1 : H →L[ℂ] H)
    rw [smul_mul_assoc, one_mul, smul_apply, inner_smul_right, smul_mul_assoc, one_mul,
      smul_smul]
  · refine ext_orthonormalBasis b fun j => ?_
    show (∑ i, ⟪b i, x (b i)⟫_ℂ • (1 : H →L[ℂ] H) *
      InnerProductSpace.rankOne ℂ (b i) (b i)) (b j) = x (b j)
    rw [sum_apply, Finset.sum_eq_single j]
    · rw [smul_mul_assoc, one_mul, smul_apply, InnerProductSpace.rankOne_apply, b.inner_eq_one,
        one_smul]
      exact (mem_diagonalOperators.mp hx j).symm
    · intro i _ hij
      rw [smul_mul_assoc, one_mul, smul_apply, InnerProductSpace.rankOne_apply,
        b.inner_eq_zero hij, zero_smul, smul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

/-- The Jones index of the scalars in the operators diagonal in an orthonormal basis of `n`
vectors, a copy of `ℂ ⊆ ℂ ⊕ ⋯ ⊕ ℂ`, is `n`. -/
theorem jonesIndex_scalarOperators_diagonalOperators {n : ℕ} [NeZero n]
    (b : OrthonormalBasis (Fin n) ℂ H) :
    jonesIndex (scalarOperators H) (diagonalOperators b) = n := by
  have hle : scalarOperators H ≤ diagonalOperators b := fun x hx => by
    obtain ⟨c, rfl⟩ := mem_scalarOperators.mp hx
    exact smul_one_mem _ c
  have h := jonesIndex_eq_of_isDualBasis hle
    ⟨_, isTrace_scalarOperators_inner (b.orthonormal.norm_eq_one 0)⟩
    (isDualBasis_scalarOperators_diagonalOperators b) n fun τ hτ => by
      have h1 : ∀ i : Fin n, τ (⟪b i, InnerProductSpace.rankOne ℂ (b i) (b i) (b i)⟫_ℂ •
          (1 : H →L[ℂ] H)) = 1 := fun i => by
        rw [InnerProductSpace.rankOne_apply, b.inner_eq_one, one_smul, b.inner_eq_one, one_smul,
          hτ.map_one]
      rw [Finset.sum_congr rfl fun i _ => h1 i]
      simp
  rw [h, ENNReal.ofReal_natCast]

end VonNeumannAlgebra
