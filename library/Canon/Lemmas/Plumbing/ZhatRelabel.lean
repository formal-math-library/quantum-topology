import Canon.Lemmas.Plumbing.BlowUpGraph
import Canon.Lemmas.Plumbing.ZhatSeries
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The q-series does not depend on the numbering of the vertices

## Main statements

* `Plumbing.Graph.zhatCoeff_relabel`: renumbering the vertices carries the series along.
-/

open Matrix

namespace Plumbing

namespace Graph

variable {s t : ℕ}

/-- The linking matrix of a renumbered graph. -/
theorem linkingMatrix_relabel (Γ : Graph s) (σ : Fin s ≃ Fin t) :
    ({ graph := Γ.graph.map σ.toEmbedding, weight := Γ.weight ∘ σ.symm } : Graph t).linkingMatrix =
      Γ.linkingMatrix.submatrix σ.symm σ.symm := by
  classical
  ext i j
  obtain ⟨a, rfl⟩ := σ.surjective i
  obtain ⟨b, rfl⟩ := σ.surjective j
  have hadj : (Γ.graph.map σ.toEmbedding).Adj (σ a) (σ b) ↔ Γ.graph.Adj a b :=
    SimpleGraph.map_adj_apply (f := σ.toEmbedding)
  simp only [linkingMatrix, submatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply,
    Function.comp_apply, σ.injective.eq_iff, hadj]

/-- The degrees of a renumbered graph. -/
theorem degree_relabel (Γ : Graph s) (σ : Fin s ≃ Fin t) (i : Fin t) :
    ({ graph := Γ.graph.map σ.toEmbedding, weight := Γ.weight ∘ σ.symm } : Graph t).degree i =
      Γ.degree (σ.symm i) := by
  have h := degree_eq_sum_linkingMatrix
    ({ graph := Γ.graph.map σ.toEmbedding, weight := Γ.weight ∘ σ.symm } : Graph t) i
  have h' := degree_eq_sum_linkingMatrix Γ (σ.symm i)
  rw [linkingMatrix_relabel] at h
  simp only [submatrix_apply, Function.comp_apply,
    Equiv.sum_comp σ.symm (fun j => Γ.linkingMatrix (σ.symm i) j)] at h
  omega

/-- Renumbering the vertices carries the series along. -/
theorem zhatCoeff_relabel (Γ : Graph s) (σ : Fin s ≃ Fin t) (a : Fin s → ℤ) (e : ℚ) :
    ({ graph := Γ.graph.map σ.toEmbedding, weight := Γ.weight ∘ σ.symm } : Graph t).zhatCoeff
      (a ∘ σ.symm) e = Γ.zhatCoeff a e := by
  have hM := linkingMatrix_relabel Γ σ
  have hR : ((Γ.linkingMatrix.submatrix σ.symm σ.symm).map (Int.cast : ℤ → ℝ)).charpoly =
      (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).charpoly := by
    rw [← submatrix_map, ← charpoly_reindex σ (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)),
      reindex_apply]
  have hexp : ∀ l : Fin s → ℤ,
      ({ graph := Γ.graph.map σ.toEmbedding, weight := Γ.weight ∘ σ.symm } : Graph t).zhatExponent
        (l ∘ σ.symm) = Γ.zhatExponent l := by
    intro l
    have hl : (fun v => ((l ∘ σ.symm) v : ℚ)) = (fun v => (l v : ℚ)) ∘ σ.symm := rfl
    rw [zhatExponent, zhatExponent, hM, Matrix.signature, Matrix.signature, posInertia,
      posInertia, negInertia, negInertia, hR, hl, ← submatrix_map, inv_submatrix_equiv,
      submatrix_mulVec_equiv, comp_equiv_symm_dotProduct]
    simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Function.comp_apply,
      Equiv.symm_symm, Equiv.sum_comp σ.symm (fun v => (Γ.weight v : ℚ))]
  rw [zhatCoeff, zhatCoeff, hM, posInertia, posInertia, hR]
  congr 1
  refine (finsum_eq_of_bijective (fun n : Fin s → ℤ => n ∘ σ.symm)
    (Equiv.arrowCongr σ (Equiv.refl ℤ)).bijective fun n => ?_).symm
  have hvec : a ∘ σ.symm + 2 • (Γ.linkingMatrix.submatrix σ.symm σ.symm) *ᵥ (n ∘ σ.symm) =
      (a + 2 • Γ.linkingMatrix *ᵥ n) ∘ σ.symm := by
    rw [submatrix_mulVec_equiv]
    simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Equiv.symm_symm]
    rfl
  simp only [hvec, hexp, degree_relabel, Function.comp_apply]
  rw [Equiv.prod_comp σ.symm
    (fun v => vertexCoeff (Γ.degree v) ((a + 2 • Γ.linkingMatrix *ᵥ n) v))]

end Graph

end Plumbing
