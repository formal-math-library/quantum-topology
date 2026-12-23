/-
Discs about the two poles of the round sphere.
-/
import Canon.Lemmas.Bordism.MarkedSphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.RoundSphere
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Discs about the poles of the round sphere

For a pole `(σ, 0, 0)` the plane is shrunk into the unit disc by `z ↦ z / √(1 + |z|²)` and read
by the stereographic coordinate centred at the pole: an embedding of the plane onto a hemisphere.
The sphere is marked at one or at both poles with the images of `1`, and conjugation between the
two discs gives a map of the rays at the two poles.

## Main definitions

* `FarTopology.PoleDiscs.poleDisc σ`: the disc about the pole.
* `FarTopology.PoleDiscs.oneSphere`, `FarTopology.PoleDiscs.twoSphere`: the marked spheres.
* `FarTopology.PoleDiscs.glueing`: the map of rays.
-/

open BordismB BordismB.MarkedSurface FarTopology.RoundSphere Metric OpenPartialHomeomorph Set
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.PoleDiscs

/-- The disc about the pole `(σ, 0, 0)`. -/
def poleDisc (σ : Sign) (z : ℂ) : (ClosedOrientedManifold.sphere 2).carrier :=
  poleInverse σ (univUnitBall z)

/-- The disc is a diffeomorphism onto a hemisphere. -/
theorem isLocalDiffeomorphAt_poleDisc (σ : Sign) (z : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (poleDisc σ) z :=
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ℂ (ClosedOrientedManifold.sphere 2).carrier ∞ :=
    { ((univUnitBall : OpenPartialHomeomorph ℂ ℂ) ≫ₕ (poleChart σ).symm).toPartialEquiv with
      open_source := ((univUnitBall : OpenPartialHomeomorph ℂ ℂ) ≫ₕ (poleChart σ).symm).open_source
      open_target := ((univUnitBall : OpenPartialHomeomorph ℂ ℂ) ≫ₕ (poleChart σ).symm).open_target
      contMDiffOn_toFun :=
        ((contMDiff_poleInverse σ).comp contDiff_univUnitBall.contMDiff).contMDiffOn
      contMDiffOn_invFun := contDiffOn_univUnitBall_symm.contMDiffOn.comp
        ((contMDiffOn_poleChart σ).mono fun _ hp => hp.1) fun _ hp => hp.2 }
  Φ.isLocalDiffeomorphAt _ _ _ ⟨mem_univ z, mem_univ _⟩

/-- The disc is injective. -/
theorem injective_poleDisc (σ : Sign) : Function.Injective (poleDisc σ) := fun _ _ h =>
  univUnitBall.injOn (mem_univ _) (mem_univ _)
    (Function.LeftInverse.injective
      (show Function.LeftInverse (poleChart σ) (poleInverse σ) from poleCoordinate_poleInverse σ) h)

/-- The disc lies on the side of its pole. -/
theorem mul_poleDisc_pos (σ : Sign) (z : ℂ) : 0 < (σ : ℝ) * (poleDisc σ z).1 0 := by
  have hw := univUnitBall.map_source (mem_univ z)
  rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff] at hw
  set w : ℂ := univUnitBall z
  have h1 : Complex.normSq w < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hp : 0 < (1 - Complex.normSq w) * (1 + Complex.normSq w)⁻¹ :=
    mul_pos (by linarith) (inv_pos.2 (one_add_normSq_pos w))
  show 0 < (σ : ℝ) * polePoint σ w 0
  simp only [polePoint, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  nlinarith [σ.mul_self]

/-- The two discs are disjoint. -/
theorem disjoint_range_poleDisc : Disjoint (range (poleDisc pos)) (range (poleDisc neg)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
  have h1 := mul_poleDisc_pos pos z
  have h2 := mul_poleDisc_pos neg w
  rw [hw] at h2
  simp only [pos, neg] at h1 h2
  linarith

/-- The differential of a disc at its pole, as an isomorphism. -/
def differential (σ : Sign) : ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((isLocalDiffeomorphAt_poleDisc σ 0).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv

/-- The image of `1` is not zero. -/
theorem mfderiv_poleDisc_ne_zero (σ : Sign) :
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc σ) 0 (1 : ℂ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
  (differential σ).map_ne_zero_iff.2 one_ne_zero

/-- The rays at the poles: the images of `1`. -/
def discRay (p : (ClosedOrientedManifold.sphere 2).carrier) :
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)) :=
  if 0 < p.1 0 then rayOfNeZero ℝ _ (mfderiv_poleDisc_ne_zero pos)
  else rayOfNeZero ℝ _ (mfderiv_poleDisc_ne_zero neg)

/-- The ray at a pole is the image of `1`. -/
theorem discRay_poleDisc (σ : Sign) :
    discRay (poleDisc σ 0) = rayOfNeZero ℝ _ (mfderiv_poleDisc_ne_zero σ) := by
  have h := mul_poleDisc_pos σ 0
  rcases σ with ⟨s, rfl | rfl⟩
  · exact if_pos (by simpa using h)
  · exact if_neg (by linarith)

/-- The sphere with the pole `(1, 0, 0)` marked. -/
def oneSphere : MarkedSurface :=
  markedSphere {poleDisc pos 0} fun x => discRay x

/-- The marked pole. -/
def onePoint : oneSphere.points :=
  ⟨poleDisc pos 0, Finset.mem_singleton_self _⟩

/-- The two poles differ. -/
theorem poleDisc_zero_notMem :
    poleDisc pos 0 ∉ ({poleDisc neg 0} : Finset (ClosedOrientedManifold.sphere 2).carrier) :=
  fun h =>
  Set.disjoint_left.1 disjoint_range_poleDisc ⟨0, rfl⟩ ⟨0, (Finset.mem_singleton.1 h).symm⟩

/-- The sphere with both poles marked. -/
def twoSphere : MarkedSurface :=
  markedSphere (Finset.cons (poleDisc pos 0) {poleDisc neg 0} poleDisc_zero_notMem) fun x =>
    discRay x

/-- The first pole. -/
def northPoint : twoSphere.points :=
  ⟨poleDisc pos 0, Finset.mem_cons_self (h := poleDisc_zero_notMem) _ _⟩

/-- The second pole. -/
def southPoint : twoSphere.points :=
  ⟨poleDisc neg 0, (Finset.mem_cons (h := poleDisc_zero_notMem)).2
    (Or.inr (Finset.mem_singleton_self _))⟩

/-- Each point of the twice marked sphere in the disc of a pole is that pole. -/
theorem eq_of_mem_range (σ : Sign) (y : twoSphere.points)
    (hy : (y : twoSphere.surface.carrier) ∈ range (poleDisc σ)) :
    (y : twoSphere.surface.carrier) = poleDisc σ 0 := by
  obtain ⟨z, hz⟩ := hy
  have h := mul_poleDisc_pos σ z
  rw [hz] at h
  have h' : (y : twoSphere.surface.carrier) = poleDisc pos 0 ∨
      (y : twoSphere.surface.carrier) = poleDisc neg 0 :=
    ((Finset.mem_cons (h := poleDisc_zero_notMem)).1 y.2).imp_right Finset.mem_singleton.1
  have hP := mul_poleDisc_pos pos 0
  have hN := mul_poleDisc_pos neg 0
  simp only [pos, neg] at hP hN
  rcases h' with e | e <;> rw [e] at h ⊢ <;> rcases σ with ⟨s, rfl | rfl⟩ <;>
    first | rfl | (simp only [pos, neg] at h; linarith)

/-- The conjugation between the two discs, as a map of rays. -/
def glueing (u : Module.RaySpace (EuclideanSpace ℝ (Fin 2))) :
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)) :=
  Module.Ray.map ((differential pos).symm.trans
    (Complex.conjAe.toLinearEquiv.trans (differential neg))) u

/-- The map of rays takes the image of `z` to the image of its conjugate. -/
theorem glueing_apply (z : ℂ)
    (hP : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc pos) 0 z : EuclideanSpace ℝ (Fin 2)) ≠ 0)
    (hQ : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc neg) 0 (starRingEnd ℂ z) :
      EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    glueing (rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc pos) 0 z) hP) =
      rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc neg) 0 (starRingEnd ℂ z)) hQ := by
  rw [glueing]
  erw [Module.Ray.map_apply]
  congr 1
  exact congrArg (fun w => differential neg (starRingEnd ℂ w))
    ((differential pos).symm_apply_apply z)

/-- The shrinking has the identity as differential at the centre. -/
theorem hasFDerivAt_univUnitBall_zero :
    HasFDerivAt (univUnitBall : ℂ → ℂ) (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hc : DifferentiableAt ℝ (fun z : ℂ => (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹) 0 :=
    ((contDiff_const (c := (1 : ℝ))).add (contDiff_norm_sq ℝ) |>.sqrt
      (fun z : ℂ => by positivity) |>.inv fun z => by positivity).differentiable
        (n := ∞) (by simp) 0
  have h := hc.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ))
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  · ext v
    simp
  · simp [univUnitBall_apply]

end FarTopology.PoleDiscs

end
