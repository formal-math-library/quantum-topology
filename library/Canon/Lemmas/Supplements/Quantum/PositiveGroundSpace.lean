import Canon.Lemmas.Quantum.GroundSpace
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order

/-!
# The ground states of a positive matrix

If a positive matrix annihilates a vector that is not zero, its ground states are the vectors that
it annihilates. A sum of positive matrices annihilates those that each of them annihilates.
-/

open scoped Matrix ComplexOrder

namespace Supplements.Quantum

variable {κ : Type*} [Fintype κ]

/-- The ground states of a positive matrix with a kernel are the vectors of the kernel. -/
theorem mem_groundSpace_toEuclideanCLM_iff [DecidableEq κ] {A : Matrix κ κ ℂ} (hA : A.PosSemidef)
    (h0 : ∃ χ ≠ 0, A *ᵥ χ = 0) (ψ : EuclideanSpace ℂ κ) :
    ψ ∈ _root_.Quantum.groundSpace (Matrix.toEuclideanCLM (𝕜 := ℂ) A) ↔ A *ᵥ ψ = 0 := by
  obtain ⟨χ, hχ, hχ'⟩ := h0
  have hs : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) A) :=
    IsSelfAdjoint.map (show IsSelfAdjoint A from hA.isHermitian) _
  rw [_root_.Quantum.groundSpace_eq_of_isLeast _ hs 0 ⟨?_, fun μ hμ => ?_⟩,
    Module.End.mem_eigenspace_iff, Complex.ofReal_zero, zero_smul]
  · exact ⟨fun h => congrArg WithLp.ofLp h, fun h => congrArg (WithLp.toLp 2) h⟩
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 χ)
      ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h => hχ (congrArg WithLp.ofLp h)⟩
    rw [Complex.ofReal_zero, zero_smul]
    exact congrArg (WithLp.toLp 2) hχ'
  · obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    have h : A *ᵥ v = (μ : ℂ) • v := congrArg WithLp.ofLp hv.apply_eq_smul
    have h₁ := hA.re_dotProduct_nonneg v.ofLp
    have h₂ : 0 < star v.ofLp ⬝ᵥ v.ofLp :=
      Matrix.dotProduct_star_self_pos_iff.2 fun h => hv.2 (congrArg (WithLp.toLp 2) h)
    rw [h, dotProduct_smul, smul_eq_mul, RCLike.re_eq_complex_re, Complex.re_ofReal_mul] at h₁
    exact nonneg_of_mul_nonneg_left h₁ (Complex.pos_iff.1 h₂).1

/-- If a positive matrix annihilates exactly the multiples of a vector that is not zero, then this
vector spans the ground space. -/
theorem groundSpace_toEuclideanCLM_eq_span [DecidableEq κ] {A : Matrix κ κ ℂ} (hA : A.PosSemidef)
    {χ : EuclideanSpace ℂ κ} (hχ : χ ≠ 0)
    (h : ∀ ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) A ψ = 0 ↔ ∃ t : ℂ, t • χ = ψ) :
    _root_.Quantum.groundSpace (Matrix.toEuclideanCLM (𝕜 := ℂ) A) = ℂ ∙ χ := by
  have h0 (ψ : EuclideanSpace ℂ κ) : A *ᵥ ψ = 0 ↔ Matrix.toEuclideanCLM (𝕜 := ℂ) A ψ = 0 :=
    ⟨fun h => congrArg (WithLp.toLp 2) h, fun h => congrArg WithLp.ofLp h⟩
  ext ψ
  rw [mem_groundSpace_toEuclideanCLM_iff hA ⟨χ, fun h => hχ (congrArg (WithLp.toLp 2) h),
    (h0 χ).2 ((h χ).2 ⟨1, one_smul _ _⟩)⟩, h0, h, Submodule.mem_span_singleton]

/-- A sum of positive matrices annihilates the vectors that each of them annihilates. -/
theorem sum_mulVec_eq_zero_iff {ι : Type*} [Fintype ι] {A : ι → Matrix κ κ ℂ}
    (hA : ∀ i, (A i).PosSemidef) (ψ : κ → ℂ) : (∑ i, A i) *ᵥ ψ = 0 ↔ ∀ i, A i *ᵥ ψ = 0 := by
  rw [← (Matrix.posSemidef_sum _ fun i _ => hA i).dotProduct_mulVec_zero_iff, Matrix.sum_mulVec,
    dotProduct_sum, Finset.sum_eq_zero_iff_of_nonneg fun i _ => (hA i).dotProduct_mulVec_nonneg ψ]
  exact ⟨fun h i => ((hA i).dotProduct_mulVec_zero_iff ψ).1 (h i (Finset.mem_univ i)),
    fun h i _ => ((hA i).dotProduct_mulVec_zero_iff ψ).2 (h i)⟩

end Supplements.Quantum
