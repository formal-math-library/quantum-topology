/-
Framed curves in the thickened half-plane given by coordinates.
-/
import Canon.Skein.SLn.Pictures
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Curves with vertical framing in the thickened half-plane

A curve given by its coordinates `x ≥ 0`, `y` and its height `h` has the velocity
`(x', y', h')`; when the coordinates are smooth it is smooth with continuous framing, and its
framing is independent of the velocity as soon as `(x', y') ≠ 0`.
-/

open scoped Manifold ContDiff
open Set Bundle

noncomputable section

namespace Skein.WebPicture

/-- The point of the half-plane with the coordinates `(a, b)`, `a ≥ 0`, has these coordinates. -/
theorem coe_halfPoint {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    ((halfPoint a b).1 : EuclideanSpace ℝ (Fin 2)) = !₂[a, b] := by
  ext i
  fin_cases i <;> simp [halfPoint, modelWithCornersEuclideanHalfSpace, ha]

/-- A point of the half-plane is in the interior exactly when its first coordinate is positive. -/
theorem mem_interior_halfPlane (p : EuclideanHalfSpace 2) :
    p ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) ↔ 0 < p.1 0 := by
  change (𝓡∂ 2).IsInteriorPoint p ↔ _
  rw [ModelWithCorners.isInteriorPoint_iff, extChartAt, OpenPartialHomeomorph.extend]
  simp only [chartAt_self_eq, mfld_simps]
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  rfl

/-- A point of the half-plane is on the boundary exactly when its first coordinate vanishes. -/
theorem mem_boundary_halfPlane (p : EuclideanHalfSpace 2) :
    p ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ p.1 0 = 0 := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff, mem_interior_halfPlane, not_lt]
  exact ⟨fun h => le_antisymm h p.2, fun h => h.le⟩

variable {x y h : ℝ → ℝ} {s : Set ℝ}

/-- The base curve of a curve given by smooth coordinates is smooth. -/
theorem contMDiffOn_halfCurve (hx : ContDiffOn ℝ ∞ x s) (hy : ContDiffOn ℝ ∞ y s)
    (hh : ContDiffOn ℝ ∞ h s) (h0 : ∀ t ∈ s, 0 ≤ x t) :
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun t => (halfCurve x y h t).proj) s := by
  refine ContMDiffOn.prodMk ?_ hh.contMDiffOn
  have hp : ContDiffOn ℝ ∞ (fun t => (!₂[x t, y t] : EuclideanSpace ℝ (Fin 2))) s := by
    refine contDiffOn_euclidean.2 fun i => ?_
    fin_cases i
    · simpa using hx
    · simpa using hy
  refine ((contMDiffOn_extChartAt_symm (I := 𝓡∂ 2) (n := ∞) (halfPoint 0 0)).congr ?_).comp
    hp.contMDiffOn (t := (extChartAt (𝓡∂ 2) (halfPoint 0 0)).target) fun t ht => ?_
  · intro u _; simp [chartAt_self_eq]
  · simpa [chartAt_self_eq] using ⟨halfPoint (x t) (y t), coe_halfPoint (h0 t ht) _⟩

/-- In the thickened half-plane the trivialisations of the tangent bundle keep the vectors. -/
theorem trivialization_halfPlane (q : EuclideanHalfSpace 2 × ℝ)
    (z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :
    (trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) q z).2 = z.2 := by
  have hc : achart (ModelProd (EuclideanHalfSpace 2) ℝ) q =
      achart (ModelProd (EuclideanHalfSpace 2) ℝ) z.proj :=
    Subtype.ext (by simp [prodChartedSpace_chartAt, chartAt_self_eq])
  rw [TangentBundle.trivializationAt_eq_localTriv, hc]
  exact (tangentBundleCore _ _).coordChange_self _ _
    ((tangentBundleCore _ _).mem_baseSet_at z.proj) _

/-- A curve given by continuous coordinates has a continuous framing. -/
theorem continuousOn_halfCurve (hx : ContinuousOn x s) (hy : ContinuousOn y s)
    (hh : ContinuousOn h s) : ContinuousOn (halfCurve x y h) s := by
  intro t ht
  rw [FiberBundle.continuousWithinAt_totalSpace]
  refine ⟨?_, ?_⟩
  · refine ContinuousWithinAt.prodMk ?_ (hh t ht)
    have hp : ContinuousOn (fun t => (!₂[x t, y t] : EuclideanSpace ℝ (Fin 2))) s := by
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      fin_cases i
      · simpa using hx
      · simpa using hy
    exact (𝓡∂ 2).continuous_symm.continuousAt.comp_continuousWithinAt (hp t ht)
  · exact (continuousWithinAt_const (b := ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)))).congr
      (fun u _ => trivialization_halfPlane _ _) (trivialization_halfPlane _ _)

/-- The velocity of a curve given by coordinates is the vector of their derivatives. -/
theorem curveVelocity_halfCurve {x' y' h' t : ℝ} (hs : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s)
    (hx : HasDerivWithinAt x x' s t) (hy : HasDerivWithinAt y y' s t)
    (hh : HasDerivWithinAt h h' s t) (h0 : ∀ u ∈ s, 0 ≤ x u) :
    (curveVelocity (halfCurve x y h) s t : EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((!₂[x', y'] : EuclideanSpace ℝ (Fin 2)), h') := by
  have hp : HasDerivWithinAt (fun u => ((!₂[x u, y u] : EuclideanSpace ℝ (Fin 2)), h u))
      ((!₂[x', y'] : EuclideanSpace ℝ (Fin 2)), h') s t := by
    refine HasDerivWithinAt.prodMk ?_ hh
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
    intro i
    fin_cases i
    · simpa using hx.hasFDerivWithinAt.congr_fderiv (by ext; simp)
    · simpa using hy.hasFDerivWithinAt.congr_fderiv (by ext; simp)
  have hc : ContinuousWithinAt (fun u => (halfCurve x y h u).proj) s t := by
    refine ContinuousWithinAt.prodMk ?_ hh.continuousWithinAt
    exact (𝓡∂ 2).continuous_symm.continuousAt.comp_continuousWithinAt
      hp.continuousWithinAt.fst
  have hw : HasMFDerivWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun u => (halfCurve x y h u).proj) s t
      (ContinuousLinearMap.toSpanSingleton ℝ
        ((!₂[x', y'] : EuclideanSpace ℝ (Fin 2)), h')) := by
    refine ⟨hc, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend]
    simp only [mfld_simps]
    refine hp.hasFDerivWithinAt.congr (fun u hu => ?_) ?_
    · exact Prod.ext (coe_halfPoint (h0 u hu) _) rfl
    · exact Prod.ext (coe_halfPoint (h0 t ht) _) rfl
  rw [curveVelocity, hw.mfderivWithin hs.uniqueMDiffWithinAt]
  exact one_smul ℝ ((!₂[x', y'] : EuclideanSpace ℝ (Fin 2)), h')

end Skein.WebPicture
