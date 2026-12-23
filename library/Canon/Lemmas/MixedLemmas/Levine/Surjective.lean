import Canon.Knot.Solvable.Statements.LevineHomomorphism
import Canon.Lemmas.Knot.SeifertRealisation
import Canon.Lemmas.MixedLemmas.Levine.Homomorphism

/-!
# Levine's homomorphism is surjective

Every integer matrix with unimodular skew part is a Seifert matrix of a knot of the 3-sphere, so
the abstract Seifert forms are the Seifert forms of the knots.

## Main results

* `Knot.exists_isSphereSeifertMatrix_iff`: the Seifert matrices of the knots.
* `Knot.exists_isSphereSeifertMatrix_iff_isSeifertForm`: they are those of abstract Seifert forms.
* `MixedLemmas.IsLevineHomomorphism.surjective`: Levine's homomorphism is surjective.
-/

open Knot Matrix Metric
open scoped Manifold

namespace Knot

variable {r : ℕ} {V : Matrix (Fin r) (Fin r) ℤ}

/-- **Realisation.**  The Seifert matrices of the knots of the 3-sphere are the integer matrices
with unimodular skew part. -/
theorem exists_isSphereSeifertMatrix_iff :
    (∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsSphereSeifertMatrix K V) ↔
      IsUnit (V - Vᵀ).det := by
  refine ⟨fun ⟨K, hK⟩ => hK.isUnit_det_sub_transpose, fun hV => ?_⟩
  obtain ⟨g, rfl⟩ := (exists_transpose_mul_mul_eq_pairsMatrix_int (V - Vᵀ)
    (by rw [transpose_sub, transpose_transpose, neg_sub]) hV).1.two_dvd
  obtain ⟨K, hK⟩ := SeifertRealisation.exists_isSeifertMatrix_of_isUnit_det hV
  refine ⟨K.toSphere, ?_⟩
  simpa using MixedLemmas.Levine.isSphereSeifertMatrix_toSphere hK (P := 1) (by simp)

/-- **The abstract Seifert forms are the Seifert forms of the knots** of the 3-sphere. -/
theorem exists_isSphereSeifertMatrix_iff_isSeifertForm :
    (∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsSphereSeifertMatrix K V) ↔
      (Matrix.toBilin' V).IsSeifertForm := by
  refine ⟨fun ⟨K, hK⟩ => MixedLemmas.Levine.isSeifertForm_toBilin' hK, fun ⟨n, b, hb⟩ =>
    exists_isSphereSeifertMatrix_iff.2 ?_⟩
  obtain rfl : n = r := by simpa using (Module.finrank_eq_card_basis b).symm
  have e : V - Vᵀ = (b.toMatrix (Pi.basisFun ℤ (Fin n)))ᵀ *
      LinearMap.BilinForm.toMatrix b (Matrix.toBilin' V - (Matrix.toBilin' V).flip) *
        b.toMatrix (Pi.basisFun ℤ (Fin n)) := by
    rw [LinearMap.BilinForm.toMatrix_mul_basis_toMatrix]
    ext i j
    simp
  have hP : IsUnit (b.toMatrix (Pi.basisFun ℤ (Fin n))).det :=
    Matrix.isUnit_det_of_right_inverse (b.toMatrix_mul_toMatrix_flip (Pi.basisFun ℤ (Fin n)))
  rw [e, det_mul, det_mul, det_transpose]
  exact (hP.mul hb).mul hP

end Knot

/-- **Levine's homomorphism is surjective.** -/
theorem MixedLemmas.IsLevineHomomorphism.surjective {G : Type*} [AddCommGroup G]
    {c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G}
    {φ : G →+ AlgebraicConcordanceGroup} (h : MixedLemmas.IsLevineHomomorphism c φ) :
    Function.Surjective φ := by
  intro y
  obtain ⟨⟨r, B, hB⟩, rfl⟩ := Quotient.exists_rep y
  obtain ⟨K, hK⟩ := exists_isSphereSeifertMatrix_iff_isSeifertForm.2
    ((Matrix.toBilin'_toMatrix' B).symm ▸ hB)
  obtain ⟨h', e⟩ := h.2 K r _ hK
  refine ⟨c K, e.trans ?_⟩
  simp only [Matrix.toBilin'_toMatrix']
  rfl
