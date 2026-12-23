import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Inverses of injective local diffeomorphisms of open sets

An injective map of an open set that is a local diffeomorphism at a point has a smooth inverse at
the image of that point, and takes neighbourhoods of the point onto neighbourhoods of the image.
An immersion of an open set into the interior of a manifold of the same dimension is such a map.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N} {U : Set M} {y : M}

/-- The inverse of an injective map of an open set is smooth at the images of the points where
the map is a local diffeomorphism. -/
theorem contMDiffAt_invFunOn_of_injOn [Nonempty M] (hU : IsOpen U)
    (hinj : InjOn f U) (hy : y ∈ U) (hf : IsLocalDiffeomorphAt I J ∞ f y) :
    ContMDiffAt J I ∞ (invFunOn f U) (f y) ∧ f '' U ∈ 𝓝 (f y) := by
  obtain ⟨Φ, hyΦ, hΦ⟩ := hf
  have hfy : f y ∈ Φ.target := hΦ hyΦ ▸ Φ.map_source hyΦ
  have hsymm : ContMDiffAt J I ∞ Φ.invFun (f y) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hfy)
  have hback : Φ.invFun (f y) = y := by rw [hΦ hyΦ]; exact Φ.left_inv hyΦ
  have hev : ∀ᶠ z in 𝓝 (f y), z ∈ Φ.target ∧ Φ.invFun z ∈ U :=
    (eventually_mem_set.2 (Φ.open_target.mem_nhds hfy)).and
      (hsymm.continuousAt.eventually_mem (hback.symm ▸ hU.mem_nhds hy))
  have hkey : ∀ z, z ∈ Φ.target → f (Φ.invFun z) = z := fun z hz =>
    (hΦ (Φ.map_target hz)).trans (Φ.right_inv hz)
  refine ⟨hsymm.congr_of_eventuallyEq (hev.mono fun z hz => ?_),
    mem_of_superset hev fun z hz => ⟨_, hz.2, hkey z hz.1⟩⟩
  conv_lhs => rw [← hkey z hz.1]
  exact hinj.leftInvOn_invFunOn hz.2

variable [IsManifold I ∞ M] [IsManifold J ∞ N] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- An injective immersion of an open set of interior points into the interior of a manifold of
the same dimension has a smooth inverse and an open image. -/
theorem contMDiffAt_invFunOn_of_immersion [Nonempty M]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (hU : IsOpen U) (hinj : InjOn f U)
    (hsm : ContMDiffOn I J ∞ f U) (hy : y ∈ U) (hd : Injective (mfderiv I J f y))
    (hi : I.IsInteriorPoint y) (hi' : J.IsInteriorPoint (f y)) :
    ContMDiffAt J I ∞ (invFunOn f U) (f y) ∧ f '' U ∈ 𝓝 (f y) :=
  contMDiffAt_invFunOn_of_injOn hU hinj hy
    (isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image hi hi' (hU.mem_nhds hy) hsm
      ⟨hd, ((mfderiv I J f y).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
        hdim).1 hd⟩)

end Canon
