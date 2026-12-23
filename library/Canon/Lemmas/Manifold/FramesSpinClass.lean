/-
The homomorphism from the fundamental group of the positive frames of four-space to the signs.
-/
import Canon.Lemmas.Manifold.PositiveFramesOrthonormal
import Canon.Lemmas.Manifold.QuaternionPair
import Canon.Lemmas.Manifold3.ProjectiveSpaceSign
import Canon.Lemmas.Quaternion.AdPair
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy

/-!
# The spin class of the positive frames of four-space

The space of positive frames of `ℝ⁴`, a copy of the group of real `4 × 4` matrices of positive
determinant, has a homomorphism from its fundamental group to `{1, -1}` whose value is `-1` on
every rotation loop.  It is induced by the map to real projective three-space that sends a
frame with orthonormalisation `(q₀, q₁, q₂, q₃)`, read as quaternions, to the class `±p` of
the unit quaternions with `(p i p̄, p j p̄) = (q₁ q̄₀, q₂ q̄₀)`.

## Main definitions and results

* `Manifold.ClosedBall.PositiveFrames.projectiveMap`: the map from the positive frames of `ℝ⁴`
  to real projective three-space.
* `Manifold.ClosedBall.PositiveFrames.exists_monoidHom_four`: the homomorphism to `{1, -1}`.
-/

open Metric
open scoped Quaternion

noncomputable section

namespace Manifold

namespace ClosedBall

namespace PositiveFrames

/-- The pair of quaternions `(q₁ q̄₀, q₂ q̄₀)` of an orthonormal tuple of four vectors of `ℝ⁴`
consists of two anticommuting square roots of `-1`. -/
theorem quatPair_mem_imPairs {w : Fin 4 → EuclideanSpace ℝ (Fin 4)} (hw : Orthonormal ℝ w) :
    quatPair w ∈ Quaternion.ImPairs :=
  ⟨quatPair_mul_self_fst hw, quatPair_mul_self_snd hw, quatPair_anticommute hw⟩

/-- The map from the positive frames of `ℝ⁴` to real projective three-space that sends a frame
with orthonormalisation `(q₀, q₁, q₂, q₃)` to the class `±p` of the unit quaternions `p` with
`(p i p̄, p j p̄) = (q₁ q̄₀, q₂ q̄₀)`. -/
def projectiveMap : C(PositiveFrames 4, Manifold3.SphereQuotient Quaternion.signSubgroup) where
  toFun w := Quaternion.adPairHomeomorph.symm
    ⟨quatPair (orthonormalize 4 w : Fin 4 → EuclideanSpace ℝ (Fin 4)),
      quatPair_mem_imPairs (orthonormal_orthonormalize w)⟩
  continuous_toFun :=
    Quaternion.adPairHomeomorph.symm.continuous.comp
      ((continuous_quatPair.comp
        (continuous_subtype_val.comp (orthonormalize 4).continuous)).subtype_mk _)

/-- The pair of conjugates of `i` and `j` that corresponds to the image of a positive frame in
projective space is the pair of quaternions of its orthonormalisation. -/
theorem coe_adPairHomeomorph_projectiveMap (w : PositiveFrames 4) :
    (Quaternion.adPairHomeomorph (projectiveMap w) : ℍ[ℝ] × ℍ[ℝ]) =
      quatPair (orthonormalize 4 w : Fin 4 → EuclideanSpace ℝ (Fin 4)) := by
  unfold projectiveMap
  simp

/-- There is a homomorphism from the fundamental group of the space of positive frames of `ℝ⁴`
to `{1, -1}` that takes the value `-1` on every element representing a rotation loop. -/
theorem exists_monoidHom_four (w₀ : PositiveFrames 4) :
    ∃ ξ : FundamentalGroup (PositiveFrames 4) w₀ →* ℤˣ,
      ∀ (w : PositiveFrames 4) (i j : Fin 4) (h : i ≠ j)
        (g : FundamentalGroup (PositiveFrames 4) w₀),
        FundamentalGroup.RepresentsLoop g (rotationLoop w i j h) → ξ g = -1 := by
  obtain ⟨ξ₀, hξ₀⟩ := Manifold3.SphereQuotient.exists_monoidHom_signSubgroup (projectiveMap w₀)
  refine ⟨ξ₀.comp (FundamentalGroup.map projectiveMap w₀), fun w i j h g hg => ?_⟩
  have hu : Orthonormal ℝ (orthonormalize 4 w : Fin 4 → EuclideanSpace ℝ (Fin 4)) :=
    orthonormal_orthonormalize w
  have hg' : FundamentalGroup.RepresentsLoop (FundamentalGroup.map projectiveMap w₀ g)
      (projectiveMap.comp (rotationLoop (orthonormalize 4 w) i j h)) :=
    (hg.of_homotopic (rotationLoop_homotopic_orthonormalize w i j h)).map projectiveMap
  obtain ⟨p₀, hp₀⟩ := Quaternion.exists_adPair_eq (quatPair_mem_imPairs hu)
  obtain ⟨c, hc0, hc1, hc⟩ := exists_lift_rotate hu i j h p₀ hp₀
  refine hξ₀ _ _ c hg' (fun t => ?_) (by rw [hc1, hc0])
  refine Quaternion.adPairHomeomorph.injective (Subtype.ext ?_)
  rw [Quaternion.coe_adPairHomeomorph_mk, ContinuousMap.comp_apply,
    coe_adPairHomeomorph_projectiveMap]
  have hrot : Orthonormal ℝ (rotationLoop (orthonormalize 4 w) i j h
      (Circle.exp (2 * Real.pi * t)) : Fin 4 → EuclideanSpace ℝ (Fin 4)) :=
    orthonormal_rotate hu i j h _
  rw [orthonormalize_eq_self hrot]
  exact hc t

end PositiveFrames

end ClosedBall

end Manifold
