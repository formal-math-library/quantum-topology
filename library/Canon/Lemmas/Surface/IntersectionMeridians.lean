/-
The two parallel meridians `Circle × {1}` and `Circle × {-1}` of the torus.
-/
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.IntersectionValues

/-!
# Two parallel meridians of the torus

The rotation of the second factor of the torus `Circle × Circle` by a half turn carries the
meridian `Circle × {1}` onto the curve `Circle × {-1}`, so the two curves have the same geometric
intersection number with every subset of the torus.

## Main results

* `Surface.isotopicWithCompactSupport_torus_meridian_neg`: an isotopy of the torus carries the
  meridian `Circle × {1}` onto the curve `Circle × {-1}`.
* `Surface.geometricIntersection_torus_meridian_neg`: the two curves have the same intersection
  number with every subset of the torus.
-/

open Set

noncomputable section

namespace Surface

/-- The meridian `Circle × {1}` of the torus is carried onto the meridian `Circle × {-1}` by an
isotopy of the torus: the rotation of the second factor by a half turn. -/
theorem isotopicWithCompactSupport_torus_meridian_neg :
    IsotopicWithCompactSupport {p : Circle × Circle | p.2 = 1}
      {p : Circle × Circle | p.2 = -1} := by
  have hpi : Circle.exp Real.pi = -1 := by
    apply Circle.ext
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    simp
  have h := IsotopicWithCompactSupport.of_ambientIsotopic
    (ambientIsotopic_torus_rotate {p : Circle × Circle | p.2 = 1} Real.pi)
  have e : (fun p : Circle × Circle => (p.1, p.2 * Circle.exp Real.pi)) ''
      {p : Circle × Circle | p.2 = 1} = {p : Circle × Circle | p.2 = -1} := by
    ext ⟨z, w⟩
    constructor
    · rintro ⟨⟨z', w'⟩, hp, h⟩
      have hw' : w' = 1 := hp
      have hw : w' * Circle.exp Real.pi = w := congrArg Prod.snd h
      show w = -1
      rw [← hw, hw', one_mul, hpi]
    · intro hp
      have hw : w = -1 := hp
      refine ⟨(z, 1), rfl, ?_⟩
      show (z, (1 : Circle) * Circle.exp Real.pi) = (z, w)
      rw [one_mul, hpi, hw]
  rwa [e] at h

/-- The meridians `Circle × {-1}` and `Circle × {1}` of the torus have the same geometric
intersection number with every subset of the torus. -/
theorem geometricIntersection_torus_meridian_neg (α : Set (Circle × Circle)) :
    geometricIntersection α {p : Circle × Circle | p.2 = -1} =
      geometricIntersection α {p : Circle × Circle | p.2 = 1} :=
  (geometricIntersection_congr_right α isotopicWithCompactSupport_torus_meridian_neg).symm

end Surface

end
