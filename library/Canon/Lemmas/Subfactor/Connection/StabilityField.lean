/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.DefectBound
import Canon.Lemmas.Subfactor.Connection.DefectNorm
import Canon.Lemmas.Subfactor.Connection.FieldNorm
import Canon.Lemmas.Subfactor.Connection.StepField

/-!
# Stability for the matrices of fields

Let `γ`, `γ'` be two connections from a graph `K` to a graph `L`.  A field `c` on the pairs of
parallel vertical edges has a matrix at every level `n`.  If the matrix of `c` at the level `n`,
included in the level `n + 2`, is close to the matrix of a field `c₂` at the level `n + 2`, then
`c` is close to a flat field, with a constant that does not depend on the level.

Both weighted norms are sums over the paths of length `n` of `K`: of the norm of the field over
the vertical edges out of the end of the path, and of the norm of the two-cell defect at the end
of the path.  The sums over the paths are comparable, uniformly in `n`, to the sums over the
vertices of the parity of `n` weighted by the Perron-Frobenius weight, and for each of the two
classes of vertices the finite-dimensional estimate bounds the distance to the flat fields by
the defect.

## Main statements

* `Subfactor.Connection.sum_μ_mul_normSq_fieldMat`: the norm of the matrix of a field.
* `Subfactor.Connection.sum_μ_mul_normSq_inclMat_inclMat_fieldMat_sub`: the norm of the
  difference of the matrices of two fields, two levels apart.
* `Subfactor.Connection.exists_stability_fieldMat`: stability for the matrices of the fields.
-/

open Matrix
open scoped ComplexConjugate Kronecker

namespace Subfactor

namespace Connection

variable {K L : StringGraph} {γ γ' : Connection K L}

/-- The weighted norm of a field over the vertical edges out of a vertex is not negative. -/
private theorem fieldNorm_nonneg (d : Matrix γ'.E γ.E ℂ) (v : K.V) :
    0 ≤ fieldNorm γ γ' d v := by
  unfold fieldNorm
  refine Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun e _ => ?_
  split_ifs
  · exact mul_nonneg (L.μ_pos _).le (Complex.normSq_nonneg _)
  · exact le_rfl

/-- The weighted norm of the defect over the two-step paths from a vertex is not negative. -/
private theorem defectNorm_nonneg (c c₂ : Matrix γ'.E γ.E ℂ) (v : K.V) :
    0 ≤ defectNorm γ γ' c c₂ v := by
  unfold defectNorm
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ =>
    Finset.sum_nonneg fun u' _ => Finset.sum_nonneg fun w' _ => ?_
  split_ifs
  · exact Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun e _ =>
      mul_nonneg (L.μ_pos _).le (Complex.normSq_nonneg _)
  · exact le_rfl

/-- The weighted norm of the matrix of a field at the level `n` is the sum, over the paths of
length `n`, of the weighted norms of the field over the vertical edges out of their ends. -/
theorem sum_μ_mul_normSq_fieldMat (n : ℕ) (d : Matrix γ'.E γ.E ℂ) :
    ∑ q, ∑ q', L.μ q'.2.last * Complex.normSq (fieldMat γ γ' n d q q') =
      ∑ ξ₀ : K.Path n, fieldNorm γ γ' d ξ₀.last := by
  rw [fieldMat_eq, sum_μ_mul_normSq_ampMat_mul (endSupp_mul_cutField_mul_endSupp d),
    sum_normSq_cutField]

/-- The weighted norm of the difference between the matrix of a field `c` at the level `n`,
included in the level `n + 2`, and the matrix of a field `c₂` at the level `n + 2` is the sum,
over the paths of length `n`, of the weighted norms of the defect at their ends. -/
theorem sum_μ_mul_normSq_inclMat_inclMat_fieldMat_sub (n : ℕ) (c c₂ : Matrix γ'.E γ.E ℂ) :
    ∑ q, ∑ q', L.μ q'.2.last * Complex.normSq
        ((L.inclMat (L.inclMat (fieldMat γ γ' n c)) - fieldMat γ γ' (n + 2) c₂) q q') =
      ∑ ξ₀ : K.Path n, defectNorm γ γ' c c₂ ξ₀.last := by
  have h1 : L.inclMat (L.inclMat (fieldMat γ γ' n c)) =
      γ'.ampMat (n + 2) * stepMat (stepMat (cutField γ γ' n c)) * (γ.ampMat (n + 2))ᴴ := by
    rw [fieldMat_eq, inclMat_ampMat_mul (endSupp_mul_cutField_mul_endSupp c),
      inclMat_ampMat_mul (endSupp_mul_stepMat_mul_endSupp _)]
  have h2 : L.inclMat (L.inclMat (fieldMat γ γ' n c)) - fieldMat γ γ' (n + 2) c₂ =
      γ'.ampMat (n + 2) *
        (stepMat (stepMat (cutField γ γ' n c)) - cutField γ γ' (n + 2) c₂) *
          (γ.ampMat (n + 2))ᴴ := by
    rw [h1, fieldMat_eq, Matrix.mul_sub, Matrix.sub_mul]
  have h3 : γ'.endSupp (n + 2) *
      (stepMat (stepMat (cutField γ γ' n c)) - cutField γ γ' (n + 2) c₂) * γ.endSupp (n + 2) =
        stepMat (stepMat (cutField γ γ' n c)) - cutField γ γ' (n + 2) c₂ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, endSupp_mul_stepMat_mul_endSupp,
      endSupp_mul_cutField_mul_endSupp]
  rw [h2, sum_μ_mul_normSq_ampMat_mul h3, sum_normSq_stepMat_stepMat_sub]

/-- **Leaf M.** Stability for the matrices of the fields. -/
theorem exists_stability_fieldMat [Nonempty {v // K.start v}] (γ γ' : Connection K L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (c c₂ : Matrix γ'.E γ.E ℂ),
      (∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0) →
      (∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c₂ f e = 0) →
      ∃ g ∈ Flat γ γ',
        (L.β ^ n * L.mass)⁻¹ * (∑ q, ∑ q', L.μ q'.2.last *
            Complex.normSq (fieldMat γ γ' n (c - g) q q')) ≤
          C * ((L.β ^ (n + 2) * L.mass)⁻¹ * ∑ q, ∑ q', L.μ q'.2.last * Complex.normSq
            ((L.inclMat (L.inclMat (fieldMat γ γ' n c)) - fieldMat γ γ' (n + 2) c₂) q q')) := by
  obtain ⟨m, M, hm, hM, hU⟩ := K.exists_sum_path_bounds
  obtain ⟨C₁, hC₁, hF₁⟩ := exists_fieldNorm_le_defectNorm γ γ' True
  obtain ⟨C₀, -, hF₀⟩ := exists_fieldNorm_le_defectNorm γ γ' False
  have hβ : 0 < L.β := L.β_pos
  have hCmax : 0 ≤ max C₁ C₀ := le_max_of_le_left hC₁
  refine ⟨M * max C₁ C₀ * L.β ^ 2 / m,
    div_nonneg (mul_nonneg (mul_nonneg hM.le hCmax) (pow_nonneg hβ.le 2)) hm.le,
    fun n c c₂ hc hc₂ => ?_⟩
  -- the flat field, for the class of the vertices of the parity of `n`
  have hB0 : ∀ P : Prop, ∀ [Decidable P],
      0 ≤ ∑ v, (if (K.start v ↔ P) then K.μ v * defectNorm γ γ' c c₂ v else 0) := by
    intro P _
    refine Finset.sum_nonneg fun v _ => ?_
    split_ifs
    · exact mul_nonneg (K.μ_pos v).le (defectNorm_nonneg c c₂ v)
    · exact le_rfl
  have hflat : ∃ g ∈ Flat γ γ',
      ∑ v, (if (K.start v ↔ Even n) then K.μ v * fieldNorm γ γ' (c - g) v else 0) ≤
        max C₁ C₀ *
          ∑ v, (if (K.start v ↔ Even n) then K.μ v * defectNorm γ γ' c c₂ v else 0) := by
    by_cases hn : Even n
    · obtain ⟨g, hg, hle⟩ := hF₁ c c₂ hc hc₂
      have e : ∀ F : K.V → ℝ, ∑ v, (if (K.start v ↔ Even n) then F v else 0) =
          ∑ v, (if (K.start v ↔ True) then F v else 0) := fun F =>
        Finset.sum_congr rfl fun v _ =>
          if_congr (iff_congr Iff.rfl (iff_true_intro hn)) rfl rfl
      refine ⟨g, hg, ?_⟩
      rw [e, e]
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hB0 True))
    · obtain ⟨g, hg, hle⟩ := hF₀ c c₂ hc hc₂
      have e : ∀ F : K.V → ℝ, ∑ v, (if (K.start v ↔ Even n) then F v else 0) =
          ∑ v, (if (K.start v ↔ False) then F v else 0) := fun F =>
        Finset.sum_congr rfl fun v _ =>
          if_congr (iff_congr Iff.rfl (iff_false_intro hn)) rfl rfl
      refine ⟨g, hg, ?_⟩
      rw [e, e]
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hB0 False))
  obtain ⟨g, hg, hAB⟩ := hflat
  refine ⟨g, hg, ?_⟩
  rw [sum_μ_mul_normSq_fieldMat, sum_μ_mul_normSq_inclMat_inclMat_fieldMat_sub, ← γ.β_eq]
  have ha := (hU n (fun v => fieldNorm γ γ' (c - g) v) (fieldNorm_nonneg _)).2
  have hb := (hU n (fun v => defectNorm γ γ' c c₂ v) (defectNorm_nonneg c c₂)).1
  have hβK : 0 < K.β := K.β_pos
  have hmass : 0 ≤ L.mass⁻¹ := inv_nonneg.2 L.mass_nonneg
  have key : (K.β ^ n)⁻¹ * ∑ ξ₀ : K.Path n, fieldNorm γ γ' (c - g) ξ₀.last ≤
      M * max C₁ C₀ / m * ((K.β ^ n)⁻¹ * ∑ ξ₀ : K.Path n, defectNorm γ γ' c c₂ ξ₀.last) :=
    calc (K.β ^ n)⁻¹ * ∑ ξ₀ : K.Path n, fieldNorm γ γ' (c - g) ξ₀.last
        ≤ M * ∑ v, (if (K.start v ↔ Even n) then K.μ v * fieldNorm γ γ' (c - g) v else 0) := ha
      _ ≤ M * (max C₁ C₀ *
            ∑ v, (if (K.start v ↔ Even n) then K.μ v * defectNorm γ γ' c c₂ v else 0)) :=
          mul_le_mul_of_nonneg_left hAB hM.le
      _ = M * max C₁ C₀ / m *
            (m * ∑ v, (if (K.start v ↔ Even n) then K.μ v * defectNorm γ γ' c c₂ v else 0)) := by
          field_simp
      _ ≤ M * max C₁ C₀ / m *
            ((K.β ^ n)⁻¹ * ∑ ξ₀ : K.Path n, defectNorm γ γ' c c₂ ξ₀.last) :=
          mul_le_mul_of_nonneg_left hb (div_nonneg (mul_nonneg hM.le hCmax) hm.le)
  calc (K.β ^ n * L.mass)⁻¹ * ∑ ξ₀ : K.Path n, fieldNorm γ γ' (c - g) ξ₀.last
      = L.mass⁻¹ * ((K.β ^ n)⁻¹ * ∑ ξ₀ : K.Path n, fieldNorm γ γ' (c - g) ξ₀.last) := by
        rw [mul_inv]
        ring
    _ ≤ L.mass⁻¹ * (M * max C₁ C₀ / m *
          ((K.β ^ n)⁻¹ * ∑ ξ₀ : K.Path n, defectNorm γ γ' c c₂ ξ₀.last)) :=
        mul_le_mul_of_nonneg_left key hmass
    _ = M * max C₁ C₀ * K.β ^ 2 / m * ((K.β ^ (n + 2) * L.mass)⁻¹ *
          ∑ ξ₀ : K.Path n, defectNorm γ γ' c c₂ ξ₀.last) := by
        rw [mul_inv, pow_add]
        generalize L.mass⁻¹ = μ'
        field_simp

end Connection

end Subfactor
