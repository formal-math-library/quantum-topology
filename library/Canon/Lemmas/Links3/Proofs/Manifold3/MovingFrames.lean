import Canon.Lemmas.Links3.Manifold.AngularVelocity
import Canon.Lemmas.Links3.Proofs.Manifold3.MaurerCartanFrame
import Canon.Lemmas.Manifold3.KKT.Anomaly.DataRate
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Connection
import Canon.Published3.Manifold.ChangeOfFraming

/-!
# Moving frames on a three-manifold

The axial vector of a map to the orthonormal frames of three-space is its angular velocity, and the
product of a framing with a map to the endomorphisms of three-space is the change of the framing.

## Main results

* `mapAxis_eq_angularVelocity`: the axial vector.
* `frameMul_eq_changeFraming`: the change of the framing.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Manifold3.KKT

noncomputable section

namespace Published3.Links.MovingFrames

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The endomorphism with three given vectors as its values on the standard basis. -/
def ofFrame : (Fin 3 → R3) →L[ℝ] EndThree :=
  ∑ i, (ContinuousLinearMap.smulRightL ℝ R3 R3 (EuclideanSpace.proj i)).comp
    (ContinuousLinearMap.proj i)

/-- An endomorphism is determined by its values on the standard basis. -/
theorem ofFrame_apply (a : EndThree) : ofFrame (fun i => a (EuclideanSpace.single i 1)) = a := by
  ext v : 1
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp [ofFrame]

/-- **The axial vector is the angular velocity**: for a map `g` to the orthogonal endomorphisms, the
images of the standard basis are a moving orthonormal frame. -/
theorem mapAxis_eq_angularVelocity (g : M → EndThreeˣ)
    (ho : ∀ y w w', ⟪(g y : EndThree) w, (g y : EndThree) w'⟫ = ⟪w, w'⟫) (x : M)
    (v : TangentSpace (𝓡 3) x) :
    mapAxis (fun y i => (g y : EndThree) (EuclideanSpace.single i 1)) x v =
      angularVelocity (𝓡 3) g x v := by
  set f : M → Fin 3 → R3 := fun y i => (g y : EndThree) (EuclideanSpace.single i 1)
  by_cases hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EndThree) g x
  · have hv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EndThree) (fun y => (g y : EndThree)) x :=
      (Units.hasMFDerivAt_val (𝕜 := ℝ) (g x)).mdifferentiableAt.comp x hg
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → R3) f x :=
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ R3
        (EuclideanSpace.single i (1 : ℝ))).differentiableAt.mdifferentiableAt.comp x hv
    have hi (i : Fin 3) : mapVelocity f x v i = mvfderiv (𝓡 3) (fun y => f y i) x v :=
      (congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] R3 => T v)
        (Manifold.mvfderiv_clm_comp
          (ContinuousLinearMap.proj i : (Fin 3 → R3) →L[ℝ] R3) hd)).symm
    rw [angularVelocity_eq_inner hg ho v]
    ext i
    rw [show mapAxis f x v = frameAxis (f x) (mapVelocity f x v) from rfl, frameAxis_coord, hi,
      real_inner_comm]
    fin_cases i <;> rfl
  · have h1 : angularVelocity (𝓡 3) g x v = 0 := by
      have h : pullbackMaurerCartan (𝓡 3) 𝓘(ℝ, EndThree) g x ![v] = 0 := by
        rw [← MaurerCartanFrame.maurerCartan_eq_pullbackMaurerCartan, maurerCartan_apply,
          show mvfderiv (𝓡 3) (fun y => (g y : EndThree)) x = 0 from
            mfderiv_zero_of_not_mdifferentiableAt fun h =>
              hg (MaurerCartanFrame.mdifferentiableAt_of_val h)]
        exact mul_zero _
      rw [angularVelocity, h]
      ext i
      fin_cases i <;> simp [axialVector]
    have h2 : mapVelocity f x = 0 := mfderiv_zero_of_not_mdifferentiableAt fun h => by
      refine hg (MaurerCartanFrame.mdifferentiableAt_of_val ?_)
      have h3 := (ofFrame.differentiableAt (x := f x)).mdifferentiableAt.comp x h
      exact h3.congr_of_eventuallyEq (.of_forall fun y => (ofFrame_apply (g y : EndThree)).symm)
    rw [h1, mapAxis, h2]
    exact (frameAxis (f x)).map_zero

open Classical in
/-- **The product is the change of the framing** by the map, read as the identity where it is not
invertible. -/
theorem frameMul_eq_changeFraming (τ : (x : M) → R3 ≃ₗ[ℝ] TangentSpace (𝓡 3) x)
    (g : M → R3 →L[ℝ] R3) :
    frameMul τ g = changeFraming τ fun x =>
      if h : Function.Bijective (g x) then LinearEquiv.ofBijective (g x : R3 →ₗ[ℝ] R3) h
      else LinearEquiv.refl ℝ R3 := by
  funext x
  by_cases h : Function.Bijective (g x)
  · simp only [frameMul, changeFraming, dif_pos h]
  · simp only [frameMul, changeFraming, dif_neg h]
    rfl

end Published3.Links.MovingFrames
