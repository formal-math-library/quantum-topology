import Canon.Bridge.Proofs.Manifold.HomologySphereBundled
import Canon.Bridge.Proofs.Surgery.LickorishWallace
import Canon.Bridge.Proofs.WRT.HomologySphereValues
import Canon.Bridge.Proofs.WRT.LinkPresentation

/-!
# The Ohtsuki series of an integral homology sphere

`Canon.ClosedOrientedManifold.IsOhtsukiSeries` is about a series with rational coefficients and asks
that they be integers, `WRT.IsOhtsukiSeries` is about a series with integer coefficients. Otherwise
the two notions agree. Their families of values at a root of unity `ζ` are indexed by two different
fourth roots of `ζ`, the one being the negative of the other.

## Main results

* `Published3.Links.OhtsukiSeries.isWRTInvariant_iff_isValue`
* `Published3.Links.OhtsukiSeries.isOhtsukiSeries_iff`
* `Published3.Links.OhtsukiSeries.isOhtsukiSeries_map_iff`
-/

open scoped Manifold ContDiff

namespace Published3.Links.OhtsukiSeries

variable (M : Canon.ClosedOrientedManifold 3) (hM : Canon.IsIntegralHomologySphere M.carrier)
include hM

/-- The two invariants of Witten, Reshetikhin and Turaev of an integral homology sphere agree at
every root of unity: the value for the fourth root `A` is the other value for `-A`. -/
theorem isWRTInvariant_iff_isValue {r : ℕ} (hr : 0 < r) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (t : ℂ) :
    M.IsWRTInvariant r (-A) t ↔
      WRT.IsValue r A M.carrier (Manifold.Orientation.ofOther M.orientation) t :=
  (WRT.isValue_iff_isWRTInvariant_of_diffeomorph (T := M)
    (WRT.exists_isSurgery_and_isWRTInvariant_of_isLinkValue hr hA) hr
    (Kirby.exists_isSurgery_of_isIntegralHomologySphere _ _ (.ofOther hM))
    (Manifold.Orientation.preserves_diffeomorph_refl _)).symm

/-- A series with integer coefficients is an Ohtsuki series of an integral homology sphere in the
one sense exactly when it is one in the other. -/
theorem isOhtsukiSeries_map_iff (x : PowerSeries ℤ) :
    M.IsOhtsukiSeries hM (x.map (Int.castRingHom ℚ)) ↔
      WRT.IsOhtsukiSeries M.carrier (Manifold.Orientation.ofOther M.orientation) x := by
  have h := WRT.interpolates_iff_convergesAtOddPrimePowers
    (fun r A hr hA t => (isWRTInvariant_iff_isValue M hM hr hA t).symm)
  constructor
  · rintro ⟨y, hxy, hy⟩
    obtain rfl := PowerSeries.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) hxy
    exact ⟨.ofOther hM, (h x).2 hy⟩
  · exact fun hx => ⟨x, rfl, (h x).1 hx.2⟩

/-- **Ohtsuki series agree.** A series with rational coefficients is the Ohtsuki series of an
integral homology sphere exactly when it is the image of a series with integer coefficients that is
one in the sense of `WRT.IsOhtsukiSeries`. -/
theorem isOhtsukiSeries_iff (s : PowerSeries ℚ) :
    M.IsOhtsukiSeries hM s ↔ ∃ x : PowerSeries ℤ, x.map (Int.castRingHom ℚ) = s ∧
      WRT.IsOhtsukiSeries M.carrier (Manifold.Orientation.ofOther M.orientation) x := by
  constructor
  · rintro ⟨x, rfl, hx⟩
    exact ⟨x, rfl, (isOhtsukiSeries_map_iff M hM x).1 ⟨x, rfl, hx⟩⟩
  · rintro ⟨x, rfl, hx⟩
    exact (isOhtsukiSeries_map_iff M hM x).2 hx

end Published3.Links.OhtsukiSeries
