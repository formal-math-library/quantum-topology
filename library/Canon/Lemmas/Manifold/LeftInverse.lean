/-
Differentials of maps between manifolds that can be undone locally by a differentiable map.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Local left inverses and bijective differentials

* `Manifold.bijective_mfderiv_of_leftInverse`: between manifolds of the same finite dimension,
  a map with a differentiable left inverse near a point has bijective differential there.
* `Manifold.bijective_mfderiv_comp_diffeomorph`: following a map by a diffeomorphism keeps its
  differential bijective.
* `Manifold.contMDiffAt_of_leftInverse_of_isLocalDiffeomorph`: a left inverse of a local
  diffeomorphism is smooth at the points of the image.
-/

open Function Module
open scoped Topology Manifold ContDiff

namespace Manifold

variable
  {V₁ : Type*} [NormedAddCommGroup V₁]
  [NormedSpace ℝ V₁] {P₁ : Type*} [TopologicalSpace P₁]
  {I : ModelWithCorners ℝ V₁ P₁} {X₁ : Type*}
  [TopologicalSpace X₁] [ChartedSpace P₁ X₁]

variable
  {V₂ : Type*} [NormedAddCommGroup V₂]
  [NormedSpace ℝ V₂] {P₂ : Type*} [TopologicalSpace P₂]
  {I' : ModelWithCorners ℝ V₂ P₂} {X₂ : Type*}
  [TopologicalSpace X₂] [ChartedSpace P₂ X₂]

/-- A map `f` between manifolds of the same finite dimension has bijective differential at `p`
as soon as some `g`, differentiable at `f p`, satisfies `g (f q) = q` for all `q` near `p`. -/
theorem bijective_mfderiv_of_leftInverse
    [FiniteDimensional ℝ V₁]
    [FiniteDimensional ℝ V₂]
    {f : X₁ → X₂} {g : X₂ → X₁} {p : X₁}
    (hu : MDifferentiableAt I I' f p)
    (hr : MDifferentiableAt I' I g (f p))
    (hru : ∀ᶠ q in 𝓝 p, g (f q) = q)
    (hrank : finrank ℝ V₁ = finrank ℝ V₂) :
    Bijective (mfderiv I I' f p) := by
  have hid : (g ∘ f) =ᶠ[𝓝 p] id := hru
  -- Differentiate the identity `g ∘ f = id` at `p`.
  have hcomp : (mfderiv I' I g (f p)).comp (mfderiv I I' f p) =
      ContinuousLinearMap.id ℝ V₁ := by
    rw [← mfderiv_comp p hr hu, hid.mfderiv_eq, mfderiv_id]
    rfl
  let D : V₁ →L[ℝ] V₂ := mfderiv I I' f p
  let S : V₂ →L[ℝ] V₁ := mfderiv I' I g (f p)
  have hSD : LeftInverse S D := by
    intro w
    have hw := congrArg (fun T : V₁ →L[ℝ] V₁ => T w) hcomp
    exact hw
  -- An injective linear map between spaces of the same finite dimension is onto.
  have hsurj : Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D : V₁ →ₗ[ℝ] V₂)) hrank).mp hSD.injective
  exact ⟨hSD.injective, hsurj⟩

variable
  {V₃ : Type*} [NormedAddCommGroup V₃]
  [NormedSpace ℝ V₃] {P₃ : Type*} [TopologicalSpace P₃]
  {J₃ : ModelWithCorners ℝ V₃ P₃} {X₃ : Type*}
  [TopologicalSpace X₃] [ChartedSpace P₃ X₃]

/-- Composing `f` with a diffeomorphism `Φ` of its target preserves bijectivity of the
differential at a point. -/
theorem bijective_mfderiv_comp_diffeomorph
    {n : WithTop ℕ∞} (hk : n ≠ 0)
    (Φ : Diffeomorph I' J₃ X₂ X₃ n)
    {f : X₁ → X₂} {p : X₁}
    (hu : MDifferentiableAt I I' f p)
    (hbij : Bijective (mfderiv I I' f p)) :
    Bijective (mfderiv I J₃ (Φ ∘ f) p) := by
  have hΦ : MDifferentiableAt I' J₃ Φ (f p) := Φ.mdifferentiable hk (f p)
  have hsplit : mfderiv I J₃ (Φ ∘ f) p =
      (mfderiv I' J₃ Φ (f p)).comp (mfderiv I I' f p) := mfderiv_comp p hΦ hu
  have hboth := (Φ.mfderivToContinuousLinearEquiv hk (f p)).bijective.comp hbij
  rw [hsplit]
  exact hboth

/-- A left inverse `g` of a local diffeomorphism `c` is smooth at every point of the image of
`c`: near `c p` it is the local inverse of `c` at `p`. -/
theorem contMDiffAt_of_leftInverse_of_isLocalDiffeomorph
    {c : X₁ → X₂}
    (hc : IsLocalDiffeomorph I I' ∞ c)
    {g : X₂ → X₁}
    (hg : ∀ p, g (c p) = p) (p : X₁) :
    ContMDiffAt I' I ∞ g (c p) := by
  have hp := hc p
  refine hp.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hp.localInverse.open_source.mem_nhds hp.localInverse_mem_source] with y hy
  have h1 : c (hp.localInverse y) = y := hp.localInverse_right_inv hy
  calc g y = g (c (hp.localInverse y)) := by rw [h1]
    _ = hp.localInverse y := hg _

end Manifold
