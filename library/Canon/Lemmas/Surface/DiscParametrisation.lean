/-
An immersed surface of the type of the disc is parametrised by the closed disc.
-/
import Canon.Lemmas.Analysis.Seeley.DiscExtension
import Canon.Lemmas.Kirby.DiscPoint
import Canon.Lemmas.Manifold.OrientationCover.SimplyConnected
import Canon.Lemmas.Surface.BorderedClassification
import Canon.Lemmas.Surface.DiscClassification
import Canon.Lemmas.Surface.DiscType

/-!
# Parametrised discs

The image of an injective
immersion of a surface of type `(0, 1, 0)` in a vector space is the image of the closed disc under
a smooth map of the plane that is an injective immersion there, the circle being the boundary.

## Main result

* `Surface.exists_param_closedBall`: the parametrisation.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

namespace Surface

open Kirby.UnknotZeroTrace in
/-- An injectively immersed surface of type `(0, 1, 0)` is parametrised by the closed disc. -/
theorem exists_param_closedBall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] (h : IsOfType F 0 1 0)
    {ι : F → E} (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ ι) (hi : Injective ι)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) ι x)) :
    ∃ d : ℂ → E, ContDiff ℝ ∞ d ∧ InjOn d (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ d z)) ∧
      d '' closedBall 0 1 = range ι ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (‖z‖ = 1 ↔ d z ∈ ι '' (𝓡∂ 2).boundary F) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_closedBall
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace F := e.contractibleSpace
  have : SimplyConnectedSpace F := e.toHomotopyEquiv.simplyConnectedSpace
  have : LocallyPathConnectedSpace F :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) F
  obtain ⟨o⟩ := Manifold.nonempty_orientation_of_simplyConnectedSpace (I := 𝓡∂ 2) (S := F)
  -- the disc has the type of the disc
  have hcl : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖(v : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := fun v => mem_closedBall_zero_iff.1 v.2
  let valH : Disc ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Continuous.homeoOfEquivCompactToT2
      (f := { toFun := fun x => ⟨x.val, mem_closedBall_zero_iff.2 x.norm_val_le⟩
              invFun := fun v => Disc.mk v (hcl v)
              left_inv := fun x => Disc.ext (Disc.val_mk _ _)
              right_inv := fun v => Subtype.ext (Disc.val_mk _ _) })
      (Disc.continuous_val.subtype_mk _)
  obtain ⟨Φ, -⟩ := exists_diffeomorph_of_isOfType_bordered Disc.orientation o
    (isOfType_closedBall_euclidean.of_homeomorph valH.symm) h
  set L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hLn : ∀ z : ℂ, ‖L z‖ = ‖z‖ := L.norm_map
  set S := closedBall (0 : ℂ) 1 with hS
  have hLS : ∀ z ∈ S, ‖L z‖ ≤ 1 := fun z hz => by rw [hLn]; exact mem_closedBall_zero_iff.1 hz
  have htd : ∀ z ∈ S, ContMDiffWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun z => toDisc (L z)) S z :=
    fun z hz => contMDiffWithinAt_toDisc_comp L.toContinuousLinearEquiv.contDiff.contDiffAt hLS hz
  have hg : ∀ z ∈ S, ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z => ι (Φ (toDisc (L z)))) S z :=
    fun z hz => (hι.comp Φ.contMDiff).contMDiffAt.comp_contMDiffWithinAt z (htd z hz)
  have hgS : ContDiffOn ℝ ∞ (fun z => ι (Φ (toDisc (L z)))) S :=
    contMDiffOn_iff_contDiffOn.1 hg
  obtain ⟨d, hdc, hdeq⟩ := hgS.exists_contDiff_eqOn_closedBall
  have hud : ∀ z ∈ S, UniqueMDiffWithinAt 𝓘(ℝ, ℂ) S z := fun z hz =>
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall]) z hz)
  refine ⟨d, hdc, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw hzw
    rw [hdeq hz, hdeq hw] at hzw
    have h1 := congrArg Disc.val (Φ.injective (hi hzw))
    rw [val_toDisc (hLS z hz), val_toDisc (hLS w hw)] at h1
    exact L.injective h1
  · intro z hz
    have hv : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Disc.val (toDisc (L z))
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Disc.val (toDisc (L z))) :=
      (Disc.contMDiff_val.mdifferentiableAt (by simp)).hasMFDerivAt
    have hA := ((htd z hz).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have hA1 := hv.comp_hasMFDerivWithinAt z hA
    have hA2 : HasMFDerivWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (Disc.val ∘ fun z => toDisc (L z)) S z
        (L.toContinuousLinearEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      L.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun y hy => val_toDisc (hLS y hy)) (val_toDisc (hLS z hz))
    have hAi : Injective (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (fun z => toDisc (L z)) S z) := by
      refine Injective.of_comp (f := mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Disc.val
        (toDisc (L z))) ?_
      have heq := (hud z hz).eq hA1 hA2
      intro v w hvw
      refine L.injective ?_
      have h1 := congrArg (fun M : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => M v) heq
      have h2 := congrArg (fun M : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => M w) heq
      exact h1.symm.trans (hvw.trans h2)
    have hB := (Φ.contMDiff.mdifferentiableAt (by simp) (x := toDisc (L z))).hasMFDerivAt
    have hC := (hι.mdifferentiableAt (by simp) (x := Φ (toDisc (L z)))).hasMFDerivAt
    have hcomp := hC.comp_hasMFDerivWithinAt z (hB.comp_hasMFDerivWithinAt z hA)
    obtain ⟨M, hM, hMw⟩ : ∃ M : ℂ →L[ℝ] E, HasMFDerivWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E)
        (fun z => ι (Φ (toDisc (L z)))) S z M ∧ ∀ v, M v =
          mfderiv (𝓡∂ 2) 𝓘(ℝ, E) ι (Φ (toDisc (L z)))
            (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ (toDisc (L z))
              (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (fun z => toDisc (L z)) S z v)) :=
      ⟨_, hcomp, fun _ => rfl⟩
    have hdz : fderiv ℝ d z = M :=
      (hud z hz).eq
        (((hdc.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
          (s := S)).congr_of_eventuallyEq
            (eventually_nhdsWithin_of_forall fun y hy => (hdeq hy).symm) (hdeq hz).symm) hM
    rw [hdz]
    intro v w hvw
    rw [hMw, hMw] at hvw
    exact hAi ((Φ.mfderivToContinuousLinearEquiv (by simp) _).injective
      ((hd _) hvw))
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, (hdeq hz).symm⟩
    · rintro _ ⟨x, rfl⟩
      have hz : L.symm (Φ.symm x).val ∈ S := by
        rw [hS, mem_closedBall_zero_iff, L.symm.norm_map]
        exact (Φ.symm x).norm_val_le
      refine ⟨_, hz, ?_⟩
      simp only [hdeq hz, L.apply_symm_apply]
      rw [
        show toDisc (Φ.symm x).val = Φ.symm x from Disc.ext (val_toDisc (Φ.symm x).norm_val_le),
        Φ.apply_symm_apply]
  · intro z hz
    rw [hdeq hz, hi.mem_set_image, ← mem_preimage, Φ.preimage_boundary (by simp),
      ← Disc.norm_val_eq_one_iff, val_toDisc (hLS z hz), hLn]

end Surface
