/-
A twisted unknot in the thickened sphere.
-/
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Skein.Bracket.TwistedUnknot
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.HeightMirror
import Canon.Lemmas.WRT.SphereSplitting
import Canon.Lemmas.Skein.ProjectiveSpace.GeneralPosition

/-!
# A twisted unknot in the thickened sphere

In a small ball of the thickened sphere there is a trivial framed knot with one twist, whose
class in the skein algebra is the scalar `-A³ (-A² - A⁻²)`.

## Main results

* `WRT.Hemisphere.exists_twisted_unknot`: the knot.
-/

open scoped Manifold ContDiff
open Set Function Metric Skein

noncomputable section

namespace WRT.Hemisphere

local instance factThree : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- An orientation preserving embedding of space into the thickened sphere. -/
theorem exists_preserves_euclidean
    (oS : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
      ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f ∧ Injective f ∧
      (Manifold.Orientation.euclidean 3).Preserves (thickenedOrientation oS) f := by
  let w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let c : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • (w : EuclideanSpace ℝ (Fin 3))
  let P := polarDiffeomorph w
  let u := Manifold.partialDiffeomorphUnivBall c one_pos
  have hu : ∀ x, u x ≠ 0 := fun x h => by
    have h1 : u x ∈ ball c 1 := by
      have := u.map_source' (show x ∈ u.source by simp [u, Manifold.partialDiffeomorphUnivBall])
      rwa [show u.target = ball c 1 from OpenPartialHomeomorph.univBall_target c one_pos] at this
    rw [h, mem_ball, dist_zero_left, norm_smul, norm_eq_of_mem_sphere] at h1
    norm_num at h1
  let j : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ :=
    fun x => P.symm (u x)
  have hj : IsLocalDiffeomorph (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ j := fun x =>
    IsLocalDiffeomorphAt.comp _ _
      (u.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (by simp [u, Manifold.partialDiffeomorphUnivBall]))
      (P.symm.isLocalDiffeomorphAt _ _ ∞ (hu x))
  have hinj : Injective j := fun a b h =>
    (OpenPartialHomeomorph.univBall c 1).injOn (by simp) (by simp)
      (P.symm.toPartialEquiv.injOn (hu a) (hu b) h)
  have hd : ∀ x, Bijective (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) j x) :=
    fun x => (hj.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have hc1 : ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) 1 j := hj.contMDiff.of_le (by simp)
  rcases Manifold.Orientation.eq_or_eq_neg (Manifold.Orientation.euclidean 3)
    ((thickenedOrientation oS).comap j hc1 hd) with h | h
  · exact ⟨j, hj.contMDiff, hinj, (Manifold.Orientation.preserves_iff_eq_comap hc1 hd).2 h⟩
  · let n : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin 3))
        (Units.mk0 (-1 : ℝ) (by norm_num))).toDiffeomorph
    refine ⟨j ∘ n, hj.contMDiff.comp n.contMDiff, hinj.comp n.injective, fun x => ?_⟩
    have h1 : (-Manifold.Orientation.euclidean 3).PreservesAt (thickenedOrientation oS) j
        ((-1 : ℝ) • x) := by
      rw [show -Manifold.Orientation.euclidean 3 = (thickenedOrientation oS).comap j hc1 hd by
        rw [h]; exact Manifold.Orientation.neg_neg _]
      exact Manifold.Orientation.preserves_comap _ j hc1 hd _
    exact Manifold.Orientation.PreservesAt.comp h1 (preservesAt_neg_euclidean_neg_one_smul x)
      (hj.contMDiff.mdifferentiableAt (by simp))
      ((contDiff_const_smul (n := ∞) (-1 : ℝ)).contMDiff.mdifferentiableAt (by simp))

/-- **A twisted unknot** of the thickened sphere has the class `-A³ (-A² - A⁻²)`. -/
theorem exists_twisted_unknot
    (oS : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ),
      ∀ (R : Type) [CommRing R] (A : Rˣ),
        SkeinModule.mk (thickenedOrientation oS) R A L =
          (-(A : R) ^ 3 * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)) •
            (1 : SkeinAlgebra oS R A) := by
  obtain ⟨f, hf, hfi, hfo⟩ := exists_preserves_euclidean oS
  obtain ⟨L₀, L, htw, hbr⟩ := exists_isFramingTwist_bracket_eq
  refine ⟨⟨f '' (L : Set _), FramedLink.exists_bands_image_of_preserves hf hfi hfo L⟩,
    fun R _ A => ?_⟩
  have h : SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L =
      (L.bracket A : R) • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ :=
    SkeinModule.mk_eq_bracket_smul A L
  have h' := congrArg
    (SkeinModule.map (Manifold.Orientation.euclidean 3) (thickenedOrientation oS) R A f) h
  rw [map_smul, SkeinModule.map_mk_of_coe_eq hf hfi hfo
      (L' := ⟨f '' (L : Set _), FramedLink.exists_bands_image_of_preserves hf hfi hfo L⟩) rfl,
    SkeinModule.map_mk_of_coe_eq hf hfi hfo (L' := ∅)
      (by rw [FramedLink.coe_empty, FramedLink.coe_empty, image_empty]), (hbr R A).2] at h'
  exact h'.trans (by rw [← SkeinAlgebra.one_def])

end WRT.Hemisphere

end
