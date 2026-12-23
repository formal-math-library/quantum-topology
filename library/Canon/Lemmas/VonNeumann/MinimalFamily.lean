import Canon.Lemmas.VonNeumann.NormalHom.Kernel
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Minimal elements over the blocks of a representation

Let a normal representation of `M` have as image all operators that commute with finitely many
orthogonal projections. For a unit vector in the range of each of them `M` has pairwise orthogonal
minimal projections that act as the projections on these vectors, and the orbit of each vector is
the whole range of its projection.

## Main results

* `VonNeumannAlgebra.IsNormalMap.exists_minimal_family`: the projections and their properties.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {κ : Type*}

/-- **Minimal projections over the blocks.** -/
theorem IsNormalMap.exists_minimal_family (π : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hπ : IsNormalMap fun x => π x) (z : κ → K →L[ℂ] K) (hz : ∀ j, IsStarProjection (z j))
    (hz₀ : ∀ i j, i ≠ j → z i * z j = 0)
    (hfull : ∀ T : K →L[ℂ] K, (∀ j, Commute (z j) T) → ∃ m, π m = T) (s : κ → K)
    (hs : ∀ j, ‖s j‖ = 1) (hzs : ∀ j, z j (s j) = s j) :
    ∃ e : κ → M.toStarSubalgebra,
      (∀ j v, π (e j) v = ⟪s j, v⟫_ℂ • s j) ∧ (∀ j v, z j v = v → ∃ m, π m (s j) = v) ∧
        (∀ j m, ∃ c : ℂ, e j * m * e j = c • e j) ∧ (∀ j, star (e j) = e j) ∧
          (∀ j, e j * e j = e j) ∧ ∀ i j, i ≠ j → e i * e j = 0 := by
  classical
  obtain ⟨p, hp, hpc, hp1, hker, -⟩ := IsNormalMap.exists_central_projection_ker π hπ
  have hzl : ∀ i j v, z j v = v → i ≠ j → z i v = 0 := fun i j v hv hij => by
    rw [← hv, ← mul_apply_eq_comp, hz₀ i j hij, zero_apply]
  have hzsa : ∀ i v w, ⟪z i v, w⟫_ℂ = ⟪v, z i w⟫_ℂ := fun i v w => by
    conv_lhs => rw [← (hz i).isSelfAdjoint.star_eq, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  have hcomm : ∀ j v, z j v = v → ∀ i, Commute (z i) (InnerProductSpace.rankOne ℂ v (s j)) := by
    intro j v hv i
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, map_smul]
    by_cases hij : i = j
    · subst hij
      rw [hv, ← hzsa, hzs]
    · rw [hzl i j v hv hij, ← hzsa, hzl i j (s j) (hzs j) hij, inner_zero_left, smul_zero,
        zero_smul]
  choose g hg using fun j => hfull _ (hcomm j (s j) (hzs j))
  have hpe : ∀ x, π (x * p) = π x := fun x => by rw [map_mul, hp1, mul_one]
  have hinj : ∀ x y, π x = π y → x * p = y * p := fun x y h =>
    sub_eq_zero.1 (by rw [← sub_mul, ← hker, map_sub, h, sub_self])
  have hsw : ∀ a b, a * p * b = a * b * p := fun a b => by
    rw [mul_assoc, ← (hpc b).eq, ← mul_assoc]
  refine ⟨fun j => g j * p, fun j v => ?_, fun j v hv => ?_, fun j m => ?_, fun j => ?_,
    fun j => ?_, fun i j hij => ?_⟩
  · rw [hpe, hg, InnerProductSpace.rankOne_apply]
  · obtain ⟨m, hm⟩ := hfull _ (hcomm j v hv)
    refine ⟨m, ?_⟩
    rw [hm, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hs]
    simp
  · refine ⟨⟪s j, π m (s j)⟫_ℂ, ?_⟩
    have e : g j * p * m * (g j * p) = g j * m * g j * p := by
      rw [hsw, hsw, ← mul_assoc, mul_assoc _ p p, hp.isIdempotentElem.eq]
    rw [e, ← smul_mul_assoc]
    refine hinj _ _ (ContinuousLinearMap.ext fun v => ?_)
    rw [map_mul, map_mul, map_smul, hg]
    simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, map_smul,
      smul_apply, smul_smul]
    congr 1
    ring
  · rw [star_mul, hp.isSelfAdjoint.star_eq, ← (hpc (star (g j))).eq]
    refine hinj _ _ ?_
    rw [map_star, hg, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  · rw [hsw, ← mul_assoc, mul_assoc _ p p, hp.isIdempotentElem.eq]
    refine hinj _ _ (ContinuousLinearMap.ext fun v => ?_)
    rw [map_mul, hg]
    simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, map_smul,
      inner_self_eq_norm_sq_to_K, hs]
    simp
  · rw [hsw, ← mul_assoc, mul_assoc _ p p, hp.isIdempotentElem.eq, ← hker, map_mul, hg, hg]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, map_smul, zero_apply]
    rw [← hzs i, hzsa, hzl i j (s j) (hzs j) hij, inner_zero_right, zero_smul, smul_zero]

end VonNeumannAlgebra
