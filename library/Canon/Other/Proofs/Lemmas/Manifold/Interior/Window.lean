import Canon.Other.Proofs.Lemmas.Manifold.Open.Immersion
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartCoord
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Windows at interior points

Around an interior point of a manifold with boundary there are arbitrarily small open copies of
Euclidean space, embedded by smooth maps with bijective differentials.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]

/-- An interior point is the centre of an open copy of Euclidean space inside any neighbourhood,
all of whose points are interior. -/
theorem exists_window {x : M} (hx : J.IsInteriorPoint x) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ φ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) J ∞ φ ∧
      Topology.IsOpenEmbedding φ ∧
      (∀ y, Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) J φ y)) ∧
      φ 0 = x ∧ range φ ⊆ U ∧ ∀ y, J.IsInteriorPoint (φ y) := by
  set F := EuclideanSpace ℝ (Fin (finrank ℝ E))
  set ι : F ≃L[ℝ] E := (toEuclidean (E := E)).symm with hι
  set κ := extChartAt J x
  have hmem : κ x ∈ interior κ.target :=
    (extChartAt_target_eventuallyEq_of_mem (mem_extChartAt_target x)).symm.mem_interior hx
  have hUt : κ.symm ⁻¹' U ∈ 𝓝 (κ x) := by
    refine (continuousAt_extChartAt_symm'' (mem_extChartAt_target x)).preimage_mem_nhds ?_
    rwa [extChartAt_to_inv]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    ((isOpen_interior.inter isOpen_interior).preimage
      (f := fun y : F => κ x + ι y) (continuous_const.add ι.continuous)) 0
    (show κ x + ι 0 ∈ interior κ.target ∩ interior (κ.symm ⁻¹' U) by
      simpa using ⟨hmem, mem_interior_iff_mem_nhds.2 hUt⟩)
  set b : F → F := ⇑(OpenPartialHomeomorph.univBall (0 : F) r)
  have hb : ∀ y, κ x + ι (b y) ∈ interior κ.target ∩ interior (κ.symm ⁻¹' U) := fun y =>
    hball (by
      rw [← OpenPartialHomeomorph.univBall_target (0 : F) hr]
      exact OpenPartialHomeomorph.map_source _ (by simp))
  have hbs : ContDiff ℝ ∞ b := OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))
  have hin : ContDiff ℝ ∞ fun y => κ x + ι (b y) := contDiff_const.add (ι.contDiff.comp hbs)
  set φ : F → M := fun y => κ.symm (κ x + ι (b y))
  have hφ : ContMDiff 𝓘(ℝ, F) J ∞ φ := fun y =>
    ((contMDiffOn_extChartAt_symm x).contMDiffAt
      (mem_interior_iff_mem_nhds.1 (hb y).1)).comp y (f := fun y =>
        κ x + ι (b y)) hin.contMDiff.contMDiffAt
  have hκφ : ∀ y, κ (φ y) = κ x + ι (b y) := fun y => κ.right_inv (interior_subset (hb y).1)
  have hsrc : ∀ y, φ y ∈ κ.source := fun y => κ.map_target (interior_subset (hb y).1)
  have hbinv : ∀ y, (OpenPartialHomeomorph.univBall (0 : F) r).symm (b y) = y := fun y =>
    OpenPartialHomeomorph.left_inv _ (by simp)
  have hinj : Injective φ := fun y y' h => by
    have := (hκφ y).symm.trans ((congrArg κ h).trans (hκφ y'))
    rw [← hbinv y, ← hbinv y', ι.injective (add_left_cancel this)]
  have hbij : ∀ y, Bijective (mfderiv 𝓘(ℝ, F) J φ y) := fun y => by
    set g : M → F := fun z =>
      (OpenPartialHomeomorph.univBall (0 : F) r).symm (ι.symm (κ z - κ x))
    have hg : MDifferentiableAt J 𝓘(ℝ, F) g (φ y) := by
      refine ((((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞))).contDiffAt
        (Metric.isOpen_ball.mem_nhds ?_)).contMDiffAt).comp (φ y)
          ((((ι.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff).contMDiffAt).comp
            (φ y) (contMDiffAt_extChartAt' (by simpa [κ] using hsrc y)))).mdifferentiableAt
          (by simp)
      show ι.symm (κ (φ y) - κ x) ∈ Metric.ball (0 : F) r
      rw [hκφ, add_sub_cancel_left, ι.symm_apply_apply,
        ← OpenPartialHomeomorph.univBall_target (0 : F) hr]
      exact OpenPartialHomeomorph.map_source _ (by simp)
    have hid : g ∘ φ = id := funext fun z => by simp [g, hκφ, hbinv]
    have hcomp : (mfderiv J 𝓘(ℝ, F) g (φ y)).comp (mfderiv 𝓘(ℝ, F) J φ y) =
        ContinuousLinearMap.id ℝ _ :=
      (mfderiv_comp y hg (hφ.mdifferentiableAt (by simp))).symm.trans
        (by rw [hid]; exact mfderiv_id)
    have hi : Injective (mfderiv 𝓘(ℝ, F) J φ y) := fun u v huv =>
      ((DFunLike.congr_fun hcomp u).symm.trans (congrArg (mfderiv J 𝓘(ℝ, F) g (φ y)) huv)).trans
        (DFunLike.congr_fun hcomp v)
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show finrank ℝ F = finrank ℝ E by simp [F])).1
        (show Injective (mfderiv 𝓘(ℝ, F) J φ y).toLinearMap from hi)⟩
  refine ⟨φ, hφ, .of_continuous_injective_isOpenMap hφ.continuous hinj
      (isOpenMap_of_bijective_mfderiv (hφ.of_le (by simp)) hbij), hbij, ?_,
    range_subset_iff.2 fun y =>
      (interior_subset (s := κ.symm ⁻¹' U) (hb y).2 : κ x + ι (b y) ∈ κ.symm ⁻¹' U), fun y => ?_⟩
  · simp [φ, b, κ]
  · rw [Skein.isInteriorPoint_iff_extChartAt (hsrc y)]
    show κ (φ y) ∈ interior (range J)
    rw [hκφ]
    exact interior_mono (extChartAt_target_subset_range x) (hb y).1

end Canon
