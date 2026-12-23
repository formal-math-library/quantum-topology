/-
The complement of a knot isotopic to a torus knot has volume zero.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TorusKnotNoFiniteVolume
import Canon.Lemmas.Manifold3.TorusKnotVolume
import Canon.Knot.Torus.Witnesses.Isotopies

/-!
# The volume of the complement of a torus knot

The complement of a torus knot `T(p, q)` in the 3-sphere has no hyperbolic piece. For `p`, `q`
non-zero it is a union of fibres of a Seifert fibration of the sphere, and the centre of its
group is not trivial, so that every complete hyperbolic structure on it has infinite volume;
otherwise the knot is isotopic to the unknot, which is the torus knot `T(1, 1)`. Hence the
complement of every knot isotopic to a torus knot has volume zero.

* `Manifold3.jsjVolume_complement_of_isotopic_torusKnot`: the volume of the complement
  of a knot of the 3-sphere that is isotopic to a torus knot is `0`.
-/

open scoped Manifold

namespace Manifold3

/-- The complement of a knot of the 3-sphere that is isotopic to a torus knot `T(p, q)` has
volume zero: the knot is isotopic to a torus knot `T(p', q')` with `p'` and `q'` non-zero, the
knot `T(p, q)` itself if `p` and `q` are non-zero and the unknot `T(1, 1)` otherwise, and the
complement of such a knot is connected and Seifert fibred and carries no complete hyperbolic
structure of finite volume. -/
theorem jsjVolume_complement_of_isotopic_torusKnot (p q : ℤ)
    (h : Int.gcd p q = 1)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB (Knot.torusKnot p q h)) :
    jsjVolume ↥K.complement = 0 := by
  have key : ∀ (p' q' : ℤ) (h' : Int.gcd p' q' = 1), p' ≠ 0 → q' ≠ 0 →
      K.IsotopicB (Knot.torusKnot p' q' h') → jsjVolume ↥K.complement = 0 :=
    fun p' q' h' hp hq hK' =>
      jsjVolume_complement_eq_zero_of_isotopic_of_seifertFibration hK'
        (Knot.Link.pathConnectedSpace_complement_knot (Knot.torusKnot p' q' h')).connectedSpace
        (Knot.nonempty_seifertFibration_complement_torusKnot p' q' h' hp hq)
        (Knot.volume_eq_top_of_completeStructure_complement_torusKnot p' q' h')
  by_cases hd : p ∣ q ∨ q ∣ p
  · have h11 : Int.gcd 1 1 = 1 := by decide
    exact key 1 1 h11 one_ne_zero one_ne_zero
      ((hK.trans (Knot.torusKnot_isotopic_unknot_of_dvd p q h hd)).trans
        (Knot.torusKnot_isotopic_unknot_of_dvd 1 1 h11 (Or.inl dvd_rfl)).symm)
  · exact key p q h (fun hp => hd (Or.inr (hp ▸ dvd_zero q)))
      (fun hq => hd (Or.inl (hq ▸ dvd_zero p))) hK

end Manifold3
