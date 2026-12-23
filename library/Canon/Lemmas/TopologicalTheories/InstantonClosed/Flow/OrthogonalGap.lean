/-
A lower bound off an eigenspace from a gap in the spectrum.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Flow
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# A lower bound off an eigenspace

Let `T` be self-adjoint with compact resolvent, `C` made of eigenvectors for one eigenvalue and
let every eigenvalue with an eigenvector orthogonal to `C` keep the distance `d` from `c`.  Then
`T - c` is bounded below by `d` on the orthogonal complement of `C`: the compression of the
resolvent to the complement is compact and self-adjoint, so its norm is its greatest eigenvalue.

## Main results

* `FarTopology.InstantonClosed.norm_le_of_forall_eigenvalue`: compact self-adjoint operators.
* `FarTopology.InstantonClosed.le_norm_sub_of_orthogonal`: the bound.
-/

open Module ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

open SpectralFlow SpectralFlow.CompactResolvent

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]

/-- The norm of a compact self-adjoint operator is at most a bound of its eigenvalues. -/
theorem norm_le_of_forall_eigenvalue {R : 𝓗 →L[ℝ] 𝓗} (hR : IsSelfAdjoint R)
    (hc : IsCompactOperator R) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ ν : ℝ, ν ≠ 0 → ∀ v, v ≠ 0 → R v = ν • v → |ν| ≤ r) : ‖R‖ ≤ r := by
  have hle : spectralRadius ℝ R ≤ ENNReal.ofReal r := by
    refine iSup₂_le fun ν hν => ?_
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_ne ν 0 with rfl | h0
    · simpa using hr
    · obtain ⟨v, hv, hv0⟩ := ((hc.hasEigenvalue_iff_mem_spectrum h0).2 hν).exists_hasEigenvector
      exact h ν h0 v hv0 (End.mem_eigenspace_iff.1 hv)
  have heq := ContinuousLinearMap.spectralRadius_eq_nnnorm (T := R) hR
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm] at heq
  replace hle := heq.symm.trans_le hle
  rw [ENNReal.ofReal_le_ofReal_iff hr] at hle
  exact hle

/-- **Off an eigenspace the shifted operator is bounded below by the gap.** -/
theorem le_norm_sub_of_orthogonal [CompleteSpace X] {j T : X →L[ℝ] 𝓗}
    (h : CompactResolvent j T) (C : Submodule ℝ 𝓗) [C.HasOrthogonalProjection] {κ c d : ℝ}
    (hd : 0 < d) (hκ : κ ≠ c) (hinj : Function.Injective (T - c • j))
    (hC : ∀ v ∈ C, ∃ b, j b = v ∧ T b = κ • v)
    (hgap : ∀ b μ, b ≠ 0 → T b = μ • j b → j b ∈ Cᗮ → d ≤ |μ - c|)
    (a : X) (ha : j a ∈ Cᗮ) : d * ‖j a‖ ≤ ‖T a - c • j a‖ := by
  have hbij := h.bijective_of_injective hinj
  set R := resolventMap j T c
  set P := Cᗮ.starProjection
  -- the shifted operator keeps the complement
  have hto : ∀ b, j b ∈ Cᗮ → (T - c • j) b ∈ Cᗮ := fun b hb v hv => by
    obtain ⟨b₀, hb₀, hTb₀⟩ := hC v hv
    rw [← hb₀, ← h.symm_sub_smul, _root_.sub_apply, _root_.smul_apply, hTb₀, hb₀, ← sub_smul,
      real_inner_smul_left, Submodule.mem_orthogonal C (j b) |>.1 hb v hv, mul_zero]
  -- and so does the resolvent
  have hR : ∀ w ∈ Cᗮ, R w ∈ Cᗮ := fun w hw => by
    obtain ⟨b, rfl⟩ := hbij.2 w
    rw [resolventMap_apply_sub hbij]
    intro v hv
    obtain ⟨b₀, hb₀, hTb₀⟩ := hC v hv
    have h1 := hw v hv
    rw [← hb₀, ← h.symm_sub_smul, _root_.sub_apply, _root_.smul_apply, hTb₀, hb₀, ← sub_smul,
      real_inner_smul_left] at h1
    exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hκ)
  have hnorm : ‖P ∘L R ∘L P‖ ≤ d⁻¹ := by
    refine norm_le_of_forall_eigenvalue ?_
      (((isCompactOperator_resolventMap h c).comp_clm P).clm_comp P) (inv_nonneg.2 hd.le)
      fun ν hν v hv0 hv => ?_
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro v w
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, P]
      rw [Submodule.inner_starProjection_left_eq_right,
        ← Submodule.inner_starProjection_left_eq_right Cᗮ v]
      exact (isSelfAdjoint_resolventMap h hbij).isSymmetric _ _
    · simp only [ContinuousLinearMap.comp_apply] at hv
      have hvC : v ∈ Cᗮ := by
        have h1 : v = ν⁻¹ • P (R (P v)) := by rw [hv, inv_smul_smul₀ hν]
        rw [h1]
        exact Cᗮ.smul_mem _ (Submodule.starProjection_apply_mem _ _)
      rw [show P v = v from Submodule.starProjection_eq_self_iff.2 hvC,
        show P (R v) = R v from Submodule.starProjection_eq_self_iff.2 (hR v hvC)] at hv
      obtain ⟨b, rfl⟩ := hbij.2 v
      rw [resolventMap_apply_sub hbij] at hv
      have hjb : j b ∈ Cᗮ := hv ▸ Cᗮ.smul_mem ν hvC
      have hb0 : b ≠ 0 := fun h0 => hv0 (by simp [h0])
      have heig : T b = (ν⁻¹ + c) • j b := by
        rw [add_smul, hv, inv_smul_smul₀ hν, ← hv]
        simp
      have h2 := hgap b _ hb0 heig hjb
      rw [add_sub_cancel_right, abs_inv] at h2
      exact le_inv_of_le_inv₀ hd h2
  have hw : P (R (P ((T - c • j) a))) = j a := by
    rw [show P ((T - c • j) a) = (T - c • j) a from
        Submodule.starProjection_eq_self_iff.2 (hto a ha), resolventMap_apply_sub hbij,
      show P (j a) = j a from Submodule.starProjection_eq_self_iff.2 ha]
  have h3 := (le_opNorm (P ∘L R ∘L P) ((T - c • j) a)).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hw, inv_mul_eq_div,
    le_div_iff₀ hd, mul_comm] at h3
  simpa using h3

end FarTopology.InstantonClosed
