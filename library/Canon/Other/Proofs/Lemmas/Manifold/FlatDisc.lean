import Canon.Other.Proofs.Lemmas.Manifold.Disc.Morse
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Twist

/-!
# Flat discs spanning translated unit circles, and a linked pair of circles

The closed unit disc placed in a horizontal plane of `ℝ³` is a smoothly embedded compact surface
whose boundary is the translated unit circle. A meridian of the unit circle gives with it the
simplest linked pair.
-/

noncomputable section

open Module Topology
open scoped Manifold ContDiff

namespace Canon.UnknotTube

open Canon.Manifold (CollaredDisc)

/-- The horizontal plane, as a linear map. -/
def planeMap : ℂ →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z.re, z.im, 0]
      map_add' := fun z w => by ext i; fin_cases i <;> simp
      map_smul' := fun c z => by ext i; fin_cases i <;> simp }

theorem injective_planeMap : Function.Injective planeMap := fun z w h => by
  have h₀ := congrArg (fun v : V => v 0) h
  have h₁ := congrArg (fun v : V => v 1) h
  exact Complex.ext (by simpa [planeMap] using h₀) (by simpa [planeMap] using h₁)

/-- The flat unit disc about `b`. -/
def flatDisc (b : V) (z : CollaredDisc) : V := b + planeMap (CollaredDisc.val z)

theorem flatDisc_two (b : V) (z : CollaredDisc) : flatDisc b z 2 = b 2 := by
  simp [flatDisc, planeMap]

theorem isEmbedding_flatDisc (b : V) : IsEmbedding (flatDisc b) :=
  ((((Homeomorph.addLeft b).isEmbedding.comp
    (LinearMap.isClosedEmbedding_of_injective (f := planeMap.toLinearMap)
      (LinearMap.ker_eq_bot.2 injective_planeMap)).isEmbedding)).comp
    CollaredDisc.isEmbedding_val :)

theorem contMDiff_flatDisc (b : V) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) ∞ (flatDisc b) :=
  (contDiff_const.add planeMap.contDiff).contMDiff.comp CollaredDisc.contMDiff_val

theorem injective_differential_flatDisc (b : V) (z : CollaredDisc) :
    Function.Injective (differential ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) (flatDisc b) z) := by
  have hsmooth : ContDiff ℝ ∞ fun w : ℂ => b + planeMap w :=
    contDiff_const.add planeMap.contDiff
  rw [show flatDisc b = (fun w : ℂ => b + planeMap w) ∘ CollaredDisc.val from rfl,
    differential_comp (hsmooth.contMDiff.mdifferentiableAt (by simp))
      (CollaredDisc.contMDiff_val.mdifferentiableAt (by simp)),
    show differential 𝓘(ℝ, ℂ) (𝓡 3) (fun w : ℂ => b + planeMap w) (CollaredDisc.val z) =
      planeMap from (planeMap.hasFDerivAt.const_add _).hasMFDerivAt.mfderiv]
  exact injective_planeMap.comp (CollaredDisc.bijective_differential_val z).1

/-- The boundary of the flat disc is the translated unit circle. -/
theorem image_boundary_flatDisc (b : V) :
    flatDisc b '' ModelWithCorners.boundary (I := (𝓡 1).prod (𝓡∂ 1)) CollaredDisc =
      {p | p - b ∈ knot} := by
  rw [CollaredDisc.boundary_eq, ← CollaredDisc.setOf_norm_val_eq_one]
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : ‖CollaredDisc.val z‖ = 1 := hz
    refine ⟨by simp [flatDisc, planeMap], ?_⟩
    simp only [flatDisc, add_sub_cancel_left]
    rw [← hz', EuclideanSpace.norm_eq, Fin.sum_univ_three, Complex.norm_eq_sqrt_sq_add_sq]
    simp [planeMap]
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨horiz (p - b), ?_⟩, ?_, ?_⟩
    · rw [← h₂]
      have := norm_sq (p - b)
      rw [h₁] at this
      nlinarith [norm_nonneg (p - b), norm_nonneg (horiz (p - b))]
    · show ‖horiz (p - b)‖ = 1
      have := norm_sq (p - b)
      rw [h₁, h₂] at this
      nlinarith [norm_nonneg (horiz (p - b))]
    · show b + planeMap (horiz (p - b)) = p
      ext k
      fin_cases k
      · simp [planeMap, horiz]
      · simp [planeMap, horiz]
      · simp [planeMap] at h₁ ⊢
        linarith

theorem connectedSpace_collaredDisc : ConnectedSpace CollaredDisc := by
  have hball : IsConnected {z : ℂ | ‖z‖ ≤ 1} := by
    rw [show {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall (0 : ℂ) 1 by ext; simp]
    exact (convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩
  exact isConnected_iff_connectedSpace.1 hball

/-- A meridian circle of the unit circle, with that circle. -/
def linkedPair : Bool → Circle × ℂ → V
  | true, p => tube (1, (p.1 : ℂ))
  | false, p => tube p

end Canon.UnknotTube

end
