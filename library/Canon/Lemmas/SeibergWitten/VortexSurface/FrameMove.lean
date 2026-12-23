/-
Moves of the points of the product of the line with a three-manifold along a frame.
-/
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv

/-!
# Moves along a frame

On the product `ℝ × Y` with a closed three-manifold there are maps like the exponential map of a
metric. They move a point by a quaternion, with the frame as the first derivative.

## Main result

* `SeibergWitten.VortexSurface.exists_frameMove`: the maps.
-/

open Filter Manifold Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **Moves along a frame.** -/
theorem exists_frameMove [T2Space Y] [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ X : (ℝ × Y) × ℍ[ℝ] → ℝ × Y, (∀ q, ∀ᶠ p in 𝓝 (q, (0 : ℍ[ℝ])), ContMDiffAt
      ((𝓘(ℝ, ℝ).prod (𝓡 3)).prod 𝓘(ℝ, ℍ[ℝ])) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ X p) ∧ (∀ q, X (q, 0) = q) ∧
      ∀ q h, mfderiv 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun h => X (q, h)) 0 h =
        tangentVector e q h := by
  rcases isEmpty_or_nonempty Y with h | h
  · exact ⟨fun p => p.1, fun q => h.elim q.2, fun q => h.elim q.2, fun q => h.elim q.2⟩
  obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hrι⟩ := Manifold.exists_smooth_retraction (n := 3) (M := Y)
  set c : Fin 4 → ℍ[ℝ] →L[ℝ] ℝ := fun k => LinearMap.toContinuousLinearMap
    (![QuaternionAlgebra.reₗ (-1) 0 (-1), QuaternionAlgebra.imIₗ (-1) 0 (-1),
      QuaternionAlgebra.imJₗ (-1) 0 (-1), QuaternionAlgebra.imKₗ (-1) 0 (-1)] k)
  set D : Y → ℍ[ℝ] → EuclideanSpace ℝ (Fin N) := fun y h =>
    c 1 h • frameDeriv e 0 ι y + c 2 h • frameDeriv e 1 ι y + c 3 h • frameDeriv e 2 ι y
  have hD0 (y : Y) : ι y + D y 0 = ι y := by simp [D]
  have hD : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℍ[ℝ])) (𝓡 N) ∞ fun p : Y × ℍ[ℝ] => ι p.1 + D p.1 p.2 := by
    have h1 (j : Fin 4) (k : Fin 3) : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℍ[ℝ])) (𝓡 N) ∞
        fun p : Y × ℍ[ℝ] => c j p.2 • frameDeriv e k ι p.1 :=
      ((c j).contMDiff.comp contMDiff_snd).smul ((contMDiff_frameDeriv
        (contMDiffOn_univ.1 (he.contMDiffOn k)) hι).comp contMDiff_fst)
    exact (hι.comp contMDiff_fst).add (((h1 1 0).add (h1 2 1)).add (h1 3 2))
  refine ⟨fun p => (p.1.1 + c 0 p.2, r (ι p.1.2 + D p.1.2 p.2)), fun q => ?_, fun q => ?_,
    fun q h => ?_⟩
  · have h1 : ContMDiff ((𝓘(ℝ, ℝ).prod (𝓡 3)).prod 𝓘(ℝ, ℍ[ℝ])) (𝓡 N) ∞
        fun p : (ℝ × Y) × ℍ[ℝ] => ι p.1.2 + D p.1.2 p.2 :=
      hD.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
    filter_upwards [h1.continuous.continuousAt.eventually (hU.mem_nhds (x := ι q.2 + D q.2 0)
      ((hD0 q.2).symm ▸ hmem q.2))] with p hp
    exact ((contMDiff_fst.comp contMDiff_fst).add ((c 0).contMDiff.comp
      contMDiff_snd)).contMDiffAt.prodMk ((hr.contMDiffAt (hU.mem_nhds hp)).comp p h1.contMDiffAt)
  · simp only [hD0, hrι, map_zero, add_zero]
  · set L : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin N) := (c 1).smulRight (frameDeriv e 0 ι q.2) +
      (c 2).smulRight (frameDeriv e 1 ι q.2) + (c 3).smulRight (frameDeriv e 2 ι q.2)
    have h3 : HasMFDerivAt 𝓘(ℝ, ℍ[ℝ]) (𝓡 N) (fun h => ι q.2 + D q.2 h) 0 L :=
      (L.hasFDerivAt.const_add (ι q.2)).hasMFDerivAt
    set R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 N) (𝓡 3) r (ι q.2)
    have h4 (x) (hx : x = ι q.2) : HasMFDerivAt (𝓡 N) (𝓡 3) r x R := by
      subst hx
      exact ((hr.contMDiffAt (hU.mem_nhds (hmem q.2))).mdifferentiableAt (by simp)).hasMFDerivAt
    have h5 := ((h4 _ rfl).comp q.2 ((hι q.2).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [show r ∘ ι = id from funext hrι, mfderiv_id] at h5
    have h6 (k : Fin 3) : R (frameDeriv e k ι q.2) = e k q.2 :=
      (DFunLike.congr_fun h5 (e k q.2)).symm
    have h7 : HasMFDerivAt 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ) (fun h => q.1 + c 0 h) 0 (c 0) :=
      ((c 0).hasFDerivAt.const_add q.1).hasMFDerivAt
    refine (DFunLike.congr_fun (h7.prodMk ((h4 _ (hD0 q.2)).comp 0 h3)).mfderiv h).trans
      (Prod.ext rfl ?_)
    have h8 : R (L h) = c 1 h • R (frameDeriv e 0 ι q.2) + c 2 h • R (frameDeriv e 1 ι q.2) +
        c 3 h • R (frameDeriv e 2 ι q.2) :=
      (map_add R _ _).trans (congrArg₂ _ ((map_add R _ _).trans (congrArg₂ _ (map_smul R _ _)
        (map_smul R _ _))) (map_smul R _ _))
    refine h8.trans ?_
    rw [h6, h6, h6]
    rfl

end SeibergWitten.VortexSurface
