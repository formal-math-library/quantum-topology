/-
Rational surgery on a knot of the 3-sphere as an oriented Dehn surgery.
-/
import Canon.DehnSurgery.Knot
import Canon.GukovManolescu.KnotSurgery
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgeryMoves
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumUnknot

/-!
# Surgery on a knot, read from the Seifert framing

The coefficients of `Manifold3.IsOrientedDehnSurgery` are read from the parallels of a tube, those
of `GukovManolescu.IsKnotSurgery` from the Seifert framing of a knot of the 3-sphere. Along a tube
whose parallel is a Seifert longitude both describe the same oriented manifolds. These manifolds,
without their orientation, are the Dehn fillings `DehnSurgery.IsKnotFilling` of the exterior.

## Main results

* `SharedLemmasB.isKnotSurgery_iff_exists_isZeroFramed`: the maps that exhibit `S³_{p/r}(K)` are the
  surgery maps with coefficient `p / r` along the zero-framed tubes.
* `SharedLemmasB.exists_isKnotSurgery_iff`: the oriented manifolds `S³_{p/r}(K)` are the oriented Dehn
  surgeries with coefficient `p / r` along any zero-framed tube.
* `SharedLemmasB.isKnotFilling_iff`: the Dehn fillings with slope `p / r` are the manifolds
  `S³_{p/r}(K)` for some orientation.
-/

open Manifold3 GukovManolescu
open scoped Manifold ContDiff

namespace SharedLemmasB

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p r : ℤ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **A map exhibits `(M, o)` as `S³_{p/r}(K)` exactly when it is a surgery map with `p` meridians
and `r` Seifert longitudes**: the parallel of the tube has linking number zero with `K`. -/
theorem isKnotSurgery_iff_exists_isZeroFramed
    {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} :
    IsKnotSurgery K p r o ψ ↔ ∃ T : Knot.Tube K, T.IsZeroFramed ∧
      IsSurgeryMap (Manifold.sphereOrientation 3) T (fun _ ↦ p) (fun _ ↦ r) o ψ := by
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun ⟨T, h0, hT⟩ ↦ ⟨T, ?_⟩⟩
  · have h := hU.twist fun _ ↦ -(U.corePair 0).sphereLinkingNumber 0 1
    rw [show (fun _ : Fin 1 ↦ p - r * (U.corePair 0).sphereLinkingNumber 0 1 -
      -(U.corePair 0).sphereLinkingNumber 0 1 * r) = fun _ ↦ p by funext; ring] at h
    refine ⟨_, (Knot.Tube.isZeroFramed_iff_corePair _).2 fun i ↦ ?_, h⟩
    rw [Fin.fin_one_eq_zero i,
      Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hU.2.1, add_neg_cancel]
  · rwa [T.isZeroFramed_iff_corePair.1 h0 0, mul_zero, sub_zero]

/-- Let the parallel of the tube `T` of `K` have linking number zero with `K`. A map exhibits
`(M, o)` as `S³_{p/r}(K)` exactly when `(M, o)` is obtained by surgery along `T` with coefficient
`p / r`. -/
theorem exists_isKnotSurgery_iff (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (h0 : T.IsZeroFramed) :
    (∃ ψ, IsKnotSurgery K p r o ψ) ↔
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ ↦ p) (fun _ ↦ r) o := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨U, hU, h⟩ := isKnotSurgery_iff_exists_isZeroFramed.1 hψ
    exact h.isOrientedDehnSurgery.of_isZeroFramed_sphere hU h0 hT
  · obtain ⟨ψ, hψ⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 h
    exact ⟨ψ, isKnotSurgery_iff_exists_isZeroFramed.2 ⟨T, h0, hψ⟩⟩

/-- Let the parallel of the tube `T` of `K` have linking number zero with `K`. The manifold `M` is
the Dehn filling of the exterior of `K` with slope `p / r` exactly when it is `S³_{p/r}(K)` for some
orientation. -/
theorem isKnotFilling_iff (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (h0 : T.IsZeroFramed) :
    DehnSurgery.IsKnotFilling T p r M ↔
      ∃ (o : Manifold.Orientation (𝓡 3) M) (ψ : _), IsKnotSurgery K p r o ψ :=
  (and_iff_right h0).trans (exists_congr fun _ ↦ (exists_isKnotSurgery_iff T hT h0).symm)

end SharedLemmasB
