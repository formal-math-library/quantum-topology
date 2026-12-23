/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.LevelMatSector
import Canon.Lemmas.Subfactor.Connection.StabilityField

/-!
# Stability of the intertwiners of the sectors of two connections

Let `γ`, `γ'` be two biunitary connections from a graph `K` to a graph `L`.  An intertwiner of
level `n` between their sectors, cut down by the units of the sectors, that is close in the
two-norm to such an intertwiner of level `n + 2` is close to the matrix of a flat field, with a
constant that does not depend on the level: `Subfactor.Connection.exists_stability`.  This is
the uniform estimate behind Ocneanu's compactness argument, which identifies the intertwiners of
the sectors in the closure of the string algebra with the flat fields.

The proof translates the statement through the dictionary between the matrices over the string
algebra and the matrices on the pairs of an index and a path
(`Subfactor.Connection.exists_field_of_sector_intertwiner`,
`Subfactor.StringGraph.normSq_ofLevelMat`) into the estimate for the matrices of the fields
(`Subfactor.Connection.exists_stability_fieldMat`).
-/

open Matrix
open scoped ComplexConjugate Kronecker

namespace Subfactor

namespace Connection

variable {K L : StringGraph}

/-- **Stability.** There is a constant `C` such that every intertwiner `ξ` of level `n` of the
sectors of two connections (cut down by the units of the sectors) lies, for every such
intertwiner `ζ` of level `n + 2`, within `C ‖ξ - ζ‖₂²` of the matrix of a flat field, in the
square of the two-norm. -/
theorem exists_stability [Nonempty {v // K.start v}] (γ γ' : Connection K L) :
    ∃ C : ℝ, ∀ n, ∀ ξ : Matrix γ'.E γ.E L.Alg, (∀ f e, ξ f e ∈ L.level n) →
      γ'.sector 1 * ξ * γ.sector 1 = ξ →
      (∀ b ∈ K.level n, γ'.sector b * ξ = ξ * γ.sector b) →
      ∀ ζ : Matrix γ'.E γ.E L.Alg, (∀ f e, ζ f e ∈ L.level (n + 2)) →
      γ'.sector 1 * ζ * γ.sector 1 = ζ →
      (∀ b ∈ K.level (n + 2), γ'.sector b * ζ = ζ * γ.sector b) →
      ∃ c ∈ Flat γ γ', L.normSq (ξ - flatMat γ γ' c) ≤ C * L.normSq (ξ - ζ) := by
  obtain ⟨C, -, hC⟩ := exists_stability_fieldMat γ γ'
  refine ⟨C, fun n ξ hξ hcut hint ζ hζ hcutζ hintζ => ?_⟩
  obtain ⟨c, hc, rfl⟩ := exists_field_of_sector_intertwiner hξ hcut hint
  obtain ⟨c₂, hc₂, rfl⟩ := exists_field_of_sector_intertwiner hζ hcutζ hintζ
  obtain ⟨g, hg, hle⟩ := hC n c c₂ hc hc₂
  refine ⟨g, hg, ?_⟩
  have hcg : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → (c - g) f e = 0 := fun f e h => by
    rw [Matrix.sub_apply, hc f e h, hg.1 f e h, sub_zero]
  have hkron : (1 : Matrix (K.Path n) (K.Path n) ℂ) ⊗ₖ (c - g) = 1 ⊗ₖ c - 1 ⊗ₖ g := by
    rw [sub_eq_add_neg, Matrix.kronecker_add, ← neg_one_smul ℂ g, Matrix.kronecker_smul,
      neg_one_smul, ← sub_eq_add_neg]
  have hsub : fieldMat γ γ' n (c - g) = fieldMat γ γ' n c - fieldMat γ γ' n g := by
    rw [fieldMat, fieldMat, fieldMat, hkron, Matrix.mul_sub, Matrix.sub_mul]
  have h1 : L.normSq (L.ofLevelMat n (fieldMat γ γ' n c) - flatMat γ γ' g) =
      (L.β ^ n * L.mass)⁻¹ * ∑ q, ∑ q', L.μ q'.2.last *
        Complex.normSq (fieldMat γ γ' n (c - g) q q') := by
    rw [flatMat_eq_ofLevelMat hg n, ← L.ofLevelMat_sub, ← hsub,
      L.normSq_ofLevelMat (isLevelMat_fieldMat hcg n)]
  have hlev : L.IsLevelMat (n + 2)
      (L.inclMat (L.inclMat (fieldMat γ γ' n c)) - fieldMat γ γ' (n + 2) c₂) := fun q q' h => by
    rw [Matrix.sub_apply, L.isLevelMat_inclMat _ q q' h,
      isLevelMat_fieldMat hc₂ (n + 2) q q' h, sub_zero]
  have h2 : L.normSq (L.ofLevelMat n (fieldMat γ γ' n c) -
        L.ofLevelMat (n + 2) (fieldMat γ γ' (n + 2) c₂)) =
      (L.β ^ (n + 2) * L.mass)⁻¹ * ∑ q, ∑ q', L.μ q'.2.last * Complex.normSq
        ((L.inclMat (L.inclMat (fieldMat γ γ' n c)) - fieldMat γ γ' (n + 2) c₂) q q') := by
    rw [← L.ofLevelMat_inclMat (isLevelMat_fieldMat hc n),
      ← L.ofLevelMat_inclMat (L.isLevelMat_inclMat _), ← L.ofLevelMat_sub,
      L.normSq_ofLevelMat hlev]
  rw [h1, h2]
  exact hle

end Connection

end Subfactor
