/-
Weight projections and the diagonal part of an R-matrix in a basis of weight vectors.
-/
import Canon.Lemmas.QuantumGroup.NaturalModule
import Canon.Lemmas.QuantumInvariant.TensorSquareBasis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.MatrixAlgebra

/-!
# Weight projections in a basis of weight vectors

Two lemmas of linear algebra for modules of a quantum group that are given by matrices in a
basis of weight vectors `e_a`, of weights `wt a`.  They are stated for any family of subspaces
and any family of matrices, so that they apply to the weight spaces and weight projections of a
module however these are named.

* `QuantumGroup.dite_isCompl_toMatrix'_projection_eq_diagonal`: if the subspace `W μ` consists
  of the vectors supported on the basis vectors of weight `μ`, the projection onto `W μ` along
  the sum of the other `W ν` exists and is the coordinate projection.
* `QuantumGroup.kroneckerAlgEquiv_finsum_smul_tmul_diagonal`: the diagonal part
  `∑ χ μ ν • P μ ⊗ P ν` built on coordinate projections is the diagonal matrix with the entries
  `χ (wt a) (wt b)`.
-/

namespace QuantumGroup

open scoped Kronecker TensorProduct

/-- The diagonal part of an R-matrix in a basis of weight vectors: if the weight projection
`P μ` is the coordinate projection onto the basis vectors `e_a` with `wt a = μ`, then
`∑ χ μ ν • P μ ⊗ P ν` acts on `e_a ⊗ e_b` by the scalar `χ (wt a) (wt b)`. -/
theorem kroneckerAlgEquiv_finsum_smul_tmul_diagonal {K : Type*} [Field K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {J : Type*} [DecidableEq J] (χ : J → J → K) (wt : ι → J)
    (P : J → Matrix ι ι K)
    (hP : ∀ μ, P μ = Matrix.diagonal fun a => if wt a = μ then (1 : K) else 0) :
    Matrix.kroneckerAlgEquiv ι ι K (∑ᶠ x : J × J, χ x.1 x.2 • (P x.1 ⊗ₜ[K] P x.2)) =
      Matrix.diagonal fun p : ι × ι => χ (wt p.1) (wt p.2) :=
  kroneckerAlgEquiv_finsum_smul_tmul_diagonal_pair χ wt wt P P hP hP

/-- Weight projections in a basis of weight vectors: if `W μ` consists of the vectors supported
on the basis vectors `e_b` with `wt b = μ`, then `W μ` is complementary to the sum of the other
`W ν` and the matrix of the projection onto `W μ` along that sum is the coordinate projection. -/
theorem dite_isCompl_toMatrix'_projection_eq_diagonal {K : Type*} [Field K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {J : Type*} [DecidableEq J] (W : J → Submodule K (ι → K))
    (wt : ι → J)
    (hmem : ∀ μ (x : ι → K), (∀ b, wt b ≠ μ → x b = 0) → x ∈ W μ)
    (hsupp : ∀ μ x, x ∈ W μ → ∀ b, wt b ≠ μ → x b = 0) (μ : J)
    [Decidable (IsCompl (W μ) (⨆ ν : {ν : J // ν ≠ μ}, W ν))] :
    (if h : IsCompl (W μ) (⨆ ν : {ν : J // ν ≠ μ}, W ν) then
        LinearMap.toMatrix' ((W μ).projection (⨆ ν : {ν : J // ν ≠ μ}, W ν) h)
      else 0) = Matrix.diagonal fun a => if wt a = μ then (1 : K) else 0 := by
  have hp : ∀ (y : J) (w : ι → K) (b : ι),
      Matrix.toLin' (Matrix.diagonal fun a => if wt a = y then (1 : K) else 0) w b =
        if wt b = y then w b else 0 := by
    intro y w b
    rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    split_ifs <;> simp
  have hmem' : ∀ y w, Matrix.toLin' (Matrix.diagonal fun a => if wt a = y then (1 : K) else 0) w
      ∈ W y := by
    intro y w
    refine hmem y _ fun b hb => ?_
    rw [hp, if_neg hb]
  have hid : ∀ y, ∀ w ∈ W y,
      Matrix.toLin' (Matrix.diagonal fun a => if wt a = y then (1 : K) else 0) w = w := by
    intro y w hw
    funext b
    rw [hp]
    split_ifs with hb
    · rfl
    · exact (hsupp y w hw b hb).symm
  have horth : ∀ y z, z ≠ y → ∀ w,
      Matrix.toLin' (Matrix.diagonal fun a => if wt a = y then (1 : K) else 0)
        (Matrix.toLin' (Matrix.diagonal fun a => if wt a = z then (1 : K) else 0) w) = 0 := by
    intro y z hzy w
    funext b
    rw [hp, hp]
    split_ifs with h1 h2
    · exact absurd (h2.symm.trans h1) hzy
    · rfl
    · rfl
  have hS : ∀ w, ∑ z ∈ Finset.univ.image wt,
      Matrix.toLin' (Matrix.diagonal fun a => if wt a = z then (1 : K) else 0) w = w := by
    intro w
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single (wt b)]
    · rw [hp, if_pos rfl]
    · intro z _ hz
      rw [hp, if_neg (Ne.symm hz)]
    · intro h
      exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ b)) h
  have hc := isCompl_iSup_of_projections W
    (fun y => Matrix.toLin' (Matrix.diagonal fun a => if wt a = y then (1 : K) else 0))
    (Finset.univ.image wt) hmem' hid horth hS μ
  rw [dif_pos hc, projection_eq_of_projections W
    (fun y => Matrix.toLin' (Matrix.diagonal fun a => if wt a = y then (1 : K) else 0))
    (Finset.univ.image wt) hmem' hid horth hS μ hc, LinearMap.toMatrix'_toLin']

end QuantumGroup
