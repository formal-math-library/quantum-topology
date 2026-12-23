/-
Tests for the distance between slopes.
-/
import Canon.Manifold3.SlopeDistance
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Torus.CircleCurve
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the distance between slopes

The distance is the number of points in which the straight curves of two different slopes meet;
it is zero exactly for one slope, it ignores signs, order and the basis of the torus, the
distance from the meridian is the number of times a slope runs along the longitude, and there
are three slopes at mutual distance one.
-/

namespace Manifold3

namespace SlopeDistanceSanity

/-- Values: meridian and longitude are at distance one, the slopes `5` and `7/2` at distance
three, and `(2, 1)`, `(1, 2)` at distance three. -/
theorem values :
    slopeDistance (1, 0) (0, 1) = 1 ∧ slopeDistance (5, 1) (7, 2) = 3 ∧
      slopeDistance (2, 1) (1, 2) = 3 ∧ slopeDistance (2, 1) (3, 1) = 1 := by
  decide

/-- The straight curves of two different slopes meet in as many points as their distance. -/
theorem ncard_inter_eq_slopeDistance {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s)
    (hd : slopeDistance (p, q) (r, s) ≠ 0) :
    (Set.range (fun z : Circle => (z ^ p, z ^ q)) ∩
      Set.range (fun z : Circle => (z ^ r, z ^ s))).ncard = slopeDistance (p, q) (r, s) :=
  Torus.ncard_range_slopeMap_inter hpq hrs fun h => hd (by simp [slopeDistance, h])

/-- The distance is the least number of meeting points of all curves isotopic to those of the two
slopes: their geometric intersection number. -/
theorem geometricIntersection_eq_slopeDistance {p q r s : ℤ} (hpq : IsCoprime p q)
    (hrs : IsCoprime r s) :
    Surface.geometricIntersection (Set.range fun z : Circle => (z ^ p, z ^ q))
      (Set.range fun z : Circle => (z ^ r, z ^ s)) = slopeDistance (p, q) (r, s) :=
  Surface.geometricIntersection_torus_slope hpq hrs

/-- Two coprime pairs are at distance zero exactly when they are one slope. -/
theorem slopeDistance_eq_zero_iff {u v : ℤ × ℤ} (hu : IsCoprime u.1 u.2)
    (hv : IsCoprime v.1 v.2) : slopeDistance u v = 0 ↔ v = u ∨ v = -u := by
  obtain ⟨p, q⟩ := u
  obtain ⟨r, s⟩ := v
  constructor
  · intro h
    have h0 : p * s - q * r = 0 := Int.natAbs_eq_zero.mp h
    obtain ⟨a, b, hab⟩ := hu
    obtain ⟨c, d, hcd⟩ := hv
    have h1 : r = (a * r + b * s) * p := by linear_combination (-r) * hab - b * h0
    have h2 : s = (a * r + b * s) * q := by linear_combination (-s) * hab + a * h0
    have hk : IsUnit (a * r + b * s) := by
      refine IsUnit.of_mul_eq_one (c * p + d * q) ?_
      linear_combination hcd - c * h1 - d * h2
    rcases Int.isUnit_iff.mp hk with e | e <;> rw [e] at h1 h2
    · exact Or.inl (by simp [h1, h2])
    · exact Or.inr (by simp [h1, h2])
  · rintro (h | h) <;> simp_all [slopeDistance, mul_comm]

/-- The distance is symmetric. -/
theorem slopeDistance_comm (u v : ℤ × ℤ) : slopeDistance u v = slopeDistance v u := by
  rw [slopeDistance, slopeDistance, ← Int.natAbs_neg]
  congr 1
  ring

/-- A slope and its opposite are at the same distance from every slope. -/
theorem slopeDistance_neg (u v : ℤ × ℤ) : slopeDistance (-u) v = slopeDistance u v := by
  rw [slopeDistance, slopeDistance, ← Int.natAbs_neg]
  congr 1
  simp
  ring

/-- The distance does not depend on the basis of the homology of the torus. -/
theorem slopeDistance_change_basis {a b c d : ℤ} (h : IsUnit (a * d - b * c)) (u v : ℤ × ℤ) :
    slopeDistance (a * u.1 + b * u.2, c * u.1 + d * u.2)
      (a * v.1 + b * v.2, c * v.1 + d * v.2) = slopeDistance u v := by
  have e : (a * u.1 + b * u.2) * (c * v.1 + d * v.2) -
      (c * u.1 + d * u.2) * (a * v.1 + b * v.2) =
      (a * d - b * c) * (u.1 * v.2 - u.2 * v.1) := by ring
  simp only [slopeDistance, e, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp h, one_mul]

/-- The distance from the meridian is the number of runs along the longitude. -/
theorem slopeDistance_meridian (p q : ℤ) : slopeDistance (1, 0) (p, q) = q.natAbs := by
  simp [slopeDistance]

/-- There are three slopes at mutual distance one, for example `∞`, `0` and `1`. -/
theorem exists_three_at_distance_one :
    slopeDistance (1, 0) (0, 1) = 1 ∧ slopeDistance (0, 1) (1, 1) = 1 ∧
      slopeDistance (1, 0) (1, 1) = 1 := by
  decide

end SlopeDistanceSanity

end Manifold3
