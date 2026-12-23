/-
The cubic of a moment map for SL₃ and the inverse transpose.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CubicMoment
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearTwist

/-!
# The cubic of a moment map and the inverse transpose

The inverse transpose of `SL₃` changes the sign of the invariant cubic of a moment map.  The cubics
of the two moment maps of `T*SL₃` are opposite and do not vanish.

## Main results

* `StatementNotions.cubicMoment_comp_inverseTranspose`: the sign.
* `StatementNotions.cubicMoment_ne_zero`: the moment maps of `T*SL₃`.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup GarsideBaxter.MooreTachikawa
open GarsideBaxter.MooreTachikawa.SlThree
open SlThree (Lie mat mat_injective)

namespace StatementNotions

/-- The inverse transpose changes the sign of the cubic. -/
theorem cubicMoment_comp_inverseTranspose {A : Type*} [CommRing A] [Algebra ℂ A] (φ : Lie →ₗ[ℂ] A) :
    cubicMoment (φ ∘ₗ (GroupInvolution.inverseTranspose 3).lie) = -cubicMoment φ := by
  have h : ∀ i j, (GroupInvolution.inverseTranspose 3).lie (dualVector i j) = -dualVector j i :=
    fun i j ↦ mat_injective ((GroupInvolution.tangentMatrix_inverseTranspose _).trans (by
      rw [map_neg, neg_inj]
      change (mat (dualVector i j)).transpose = _
      rw [mat_dualVector, mat_dualVector, Matrix.transpose_sub, Matrix.transpose_single,
        Matrix.transpose_smul, Matrix.transpose_one]
      simp only [eq_comm]))
  rw [← cubicMoment_neg, cubicMoment, cubicMoment, ← Matrix.det_transpose]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp [h]

/-- The cubics of the moment maps of `T*SL₃` do not vanish. -/
theorem cubicMoment_ne_zero {α : Type} {X : HamiltonianAlgebra fun _ : α ↦ specialLinear 3}
    {u : Unit ⊕ Unit ≃ α} (hX : X.IsCotangentAlong u) (a : α) :
    cubicMoment (X.action a).comoment ≠ 0 := by
  intro h0
  obtain ⟨b, hb⟩ : ∃ b, a ≠ b := by
    obtain ⟨c | c, rfl⟩ := u.surjective a
    · exact ⟨u (.inr ()), u.injective.ne (by simp)⟩
    · exact ⟨u (.inl ()), u.injective.ne (by simp)⟩
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, -2]
  have hone : ∀ ν : Module.Dual ℂ Lie, ν ∘ₗ PointDerivation.adjoint (pointInv unitPoint) = ν :=
    fun ν ↦ LinearMap.ext fun ξ ↦ congrArg ν (by
      conv_lhs => rw [← PointDerivation.adjoint_one ξ]
      exact adjoint_pointInv_adjoint unitPoint ξ)
  obtain ⟨χ, hχ, -⟩ := exists_cotangent_point hX hb (s := traceDual M) (t := -traceDual M)
    (g := unitPoint) (hone _) ((hone _).trans (neg_neg _).symm)
  have h := map_cubicMoment χ (X.action a).comoment
  rw [h0, map_zero, hχ, cubicMoment_neg, cubicMoment_traceDual] at h
  · simp [M, Matrix.det_diagonal, Fin.prod_univ_three] at h
  · simp [M, Fin.sum_univ_three]
    norm_num

end StatementNotions
