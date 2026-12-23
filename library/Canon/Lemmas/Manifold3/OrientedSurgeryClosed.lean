/-
Oriented Dehn surgery exists, and on a closed oriented 3-manifold its result is closed.
-/
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold3.OrientedSurgeryExists

/-!
# The result of an oriented Dehn surgery exists

For every tube which preserves orientation and all coprime coefficients there is an oriented
manifold obtained by the surgery (`Manifold3.exists_isOrientedDehnSurgery`).  For a closed
oriented 3-manifold the result is again a closed oriented 3-manifold
(`Manifold3.exists_closed_isOrientedDehnSurgery`).  The manifold is the one built in
`Manifold3.surgeryRegluing`.
-/

open scoped Manifold ContDiff
open Metric

namespace Manifold3

/-- Coprime integers `p`, `q` are the second column of an integral matrix of determinant one. -/
theorem exists_det_eq_one_of_isCoprime {n : ℕ} {p q : Fin n → ℤ}
    (hpq : ∀ i, IsCoprime (p i) (q i)) : ∃ r s : Fin n → ℤ, ∀ i, s i * p i - q i * r i = 1 := by
  choose a b hab using hpq
  exact ⟨fun i => -b i, a, fun i => by linear_combination hab i⟩

/-- Oriented Dehn surgery exists: for a tube which preserves orientation and coprime
coefficients `p i / q i` there is an oriented smooth 3-manifold obtained by the surgery, in the
universe of the given manifold; it is compact if the given manifold is. -/
theorem exists_isOrientedDehnSurgery {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (oY : Manifold.Orientation (𝓡 3) Y) {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L)
    (hT : T.PreservesOrientation oY) {p q r s : Fin n → ℤ}
    (hdet : ∀ i, s i * p i - q i * r i = 1) :
    ∃ oM : Manifold.Orientation (𝓡 3) (surgeryRegluing T p q r s hdet).Space,
      IsOrientedDehnSurgery oY T p q oM := by
  obtain ⟨oM, e, h, h1, h2, h3, h4, h5, h6, h7⟩ := exists_surgery_data T p q r s hdet oY hT
  exact ⟨oM, inferInstance, hT, e, h, r, s, h1, h2, h3, h4, h5, h6, hdet, h7⟩

/-- On a closed oriented 3-manifold, oriented Dehn surgery along a tube which preserves
orientation, with coprime coefficients, has a result which is a closed oriented 3-manifold. -/
theorem exists_closed_isOrientedDehnSurgery (Y : BordismB.ClosedOrientedManifold 3) {n : ℕ}
    {L : Knot.Link (𝓡 3) Y.carrier n} (T : Knot.Tube L)
    (hT : T.PreservesOrientation Y.orientation) {p q : Fin n → ℤ}
    (hpq : ∀ i, IsCoprime (p i) (q i)) :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      IsOrientedDehnSurgery Y.orientation T p q N.orientation := by
  obtain ⟨r, s, hdet⟩ := exists_det_eq_one_of_isCoprime hpq
  obtain ⟨oM, h⟩ := exists_isOrientedDehnSurgery Y.orientation T hT hdet
  exact ⟨{ carrier := (surgeryRegluing T p q r s hdet).Space, orientation := oM }, h⟩

/-- The oriented Dehn surgery on the 3-sphere along a tube that preserves the orientation, with
coprime coefficients `p i / q i`, exists. -/
theorem exists_isOrientedDehnSurgery_sphere {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {p q : Fin n → ℤ}
    (hpq : ∀ i, IsCoprime (p i) (q i)) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oN := by
  obtain ⟨r, s, hdet⟩ := exists_det_eq_one_of_isCoprime hpq
  obtain ⟨oN, hs⟩ := exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) T hT hdet
  exact ⟨_, inferInstance, inferInstance, inferInstance, oN, hs⟩

end Manifold3
