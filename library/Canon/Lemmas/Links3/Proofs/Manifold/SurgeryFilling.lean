import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TrivialFilling

/-!
# Gluing data of oriented surgeries on a knot

The proofs on surgeries along a tube of a knot carry the gluing data in the structure `Filling`. An
oriented manifold has such data exactly if it is obtained by the official oriented Dehn surgery,
`Manifold3.IsOrientedDehnSurgery`, and then for every completion of the coefficient to a matrix of
determinant one. The data `Filling.meridian` are those of the surgery with coefficient `1 / 0`,
which gives the manifold back.

## Main results

* `Published3.Links.SurgeryFilling.isOrientedDehnSurgery_iff_nonempty_filling`: the data exist
  exactly for the surgeries.
* `Published3.Links.SurgeryFilling.isOrientedDehnSurgery_meridian`: the meridian filling.
-/

open scoped Manifold ContDiff
open FurtherProofs.RationalSurgery.FloerAnalysis.Surgery (Filling)

namespace Published3.Links.SurgeryFilling

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {p q r s : ℤ}

/-- A manifold with gluing data is obtained by oriented Dehn surgery. -/
theorem isOrientedDehnSurgery_of_filling [T2Space M] (hT : T.PreservesOrientation oY)
    (F : Filling oY T p q r s M oM) :
    Manifold3.IsOrientedDehnSurgery oY T (fun _ => p) (fun _ => q) oM :=
  ⟨inferInstance, hT, F.e, fun _ => F.h, fun _ => r, fun _ => s, F.isOpenEmbedding, F.contMDiff_e,
    F.orientation, fun _ => F.contMDiff_h, fun _ => F.preserves_h, by
      rw [Set.iUnion_const, F.cover], fun _ => F.det, F.glue'⟩

/-- **Gluing data are oriented Dehn surgeries.** For a positively oriented tube of a knot and
integers with `s p - q r = 1`, a Hausdorff manifold has gluing data exactly if it is obtained by the
oriented Dehn surgery with coefficient `p / q`. -/
theorem isOrientedDehnSurgery_iff_nonempty_filling [T2Space M] (hT : T.PreservesOrientation oY)
    (hdet : s * p - q * r = 1) :
    Manifold3.IsOrientedDehnSurgery oY T (fun _ => p) (fun _ => q) oM ↔
      Nonempty (Filling oY T p q r s M oM) :=
  ⟨fun h => Filling.nonempty_of_isOrientedDehnSurgery h hdet,
    fun ⟨F⟩ => isOrientedDehnSurgery_of_filling hT F⟩

/-- **The meridian filling**, made of the inclusion of the complement of the knot and of the tube,
shows that the surgery with coefficient `1 / 0` gives the manifold back. -/
theorem isOrientedDehnSurgery_meridian (hT : T.PreservesOrientation oY) :
    (Filling.meridian hT).e = Subtype.val ∧ (Filling.meridian hT).h = T 0 ∧
      Manifold3.IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => 0) oY :=
  ⟨rfl, rfl, isOrientedDehnSurgery_of_filling hT (Filling.meridian hT)⟩

end Published3.Links.SurgeryFilling
