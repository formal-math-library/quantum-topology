/-
The untwisted tube of a torus knot is invariant under the circle action of which the knot is an
orbit.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Knot.TorusKnotTube
import Canon.Lemmas.Manifold3.TorusKnotSurgery.OrbitMap

/-!
# The invariant tube of a torus knot

The tube of the torus knot `T(p, q)` that is not twisted with respect to the Clifford torus is
carried to itself by the action `θ • (u, v) = (θ ^ q u, θ ^ p v)`: the action moves its point of
parameters `(t, w)` to the point `(t + τ, w)`. So the orbit map, restricted to the tube, factors
through the disc coordinate, injectively.

## Main results

* `Manifold3.TorusKnotSurgery.orbitMap_tube`: the orbit map on the tube.
* `Manifold3.TorusKnotSurgery.exists_tube_eq_of_orbitMap_eq`: a point with the same image as a
  point of the tube lies on the tube, with the same disc coordinate.
* `Manifold3.TorusKnotSurgery.discValue_injective`.
* `Manifold3.TorusKnotSurgery.tube_apply_eq_tube_zero`: the twisted tubes through the untwisted
  one.
-/

open scoped Manifold
open Real Knot Manifold3.WeightedAction

noncomputable section

namespace Manifold3.TorusKnotSurgery

variable {p q : ℤ} (hpq : Int.gcd p q = 1)

/-- A point of the untwisted tube in complex coordinates. -/
theorem coord_tube (t : ℝ) (w : ℂ) :
    fstCoord (TorusKnotTube.tube p q hpq 0 0 (t, w)) =
        ((cos (π / 4 - (TorusKnotTube.bend p q 0 (0, w)).im) : ℝ) : ℂ) *
          Circle.exp (q * t - p * (TorusKnotTube.bend p q 0 (0, w)).re) ∧
      sndCoord (TorusKnotTube.tube p q hpq 0 0 (t, w)) =
        ((sin (π / 4 - (TorusKnotTube.bend p q 0 (0, w)).im) : ℝ) : ℂ) *
          Circle.exp (p * t + q * (TorusKnotTube.bend p q 0 (0, w)).re) := by
  have hb : TorusKnotTube.bend p q 0 (t, w) = TorusKnotTube.bend p q 0 (0, w) := by
    simp [TorusKnotTube.bend, SphereTube.twist, SphereTube.rho]
  constructor <;>
  · simp only [fstCoord, sndCoord, TorusKnotTube.coe_tube, TorusKnotTube.tubeFun, hb,
      torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two, torusPoint.apply_three,
      Circle.coe_exp]
    refine Complex.ext ?_ ?_ <;>
      simp [Complex.exp_re, Complex.exp_im, -Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_sub]

/-- The action moves the points of the untwisted tube along its circle coordinate. -/
theorem isOrbit_tube (t τ : ℝ) (w : ℂ) :
    IsOrbit q p (TorusKnotTube.tube p q hpq 0 0 (t, w))
      (TorusKnotTube.tube p q hpq 0 0 (t + τ, w)) := by
  refine ⟨Circle.exp τ, ?_, ?_⟩
  · rw [(coord_tube hpq t w).1, (coord_tube hpq (t + τ) w).1, ← Circle.exp_zsmul,
      mul_left_comm, ← Circle.coe_mul, ← Circle.exp_add]
    congr 3
    rw [zsmul_eq_mul]
    ring
  · rw [(coord_tube hpq t w).2, (coord_tube hpq (t + τ) w).2, ← Circle.exp_zsmul,
      mul_left_comm, ← Circle.coe_mul, ← Circle.exp_add]
    congr 3
    rw [zsmul_eq_mul]
    ring

/-- The value of the orbit map at the points of disc coordinate `w` of the untwisted tube. -/
def discValue (w : ℂ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  orbitMap q p (TorusKnotTube.tube p q hpq 0 0 (0, w))

/-- The value of the orbit map on a disc coordinate depends continuously on it. -/
theorem continuous_discValue : Continuous (discValue hpq) :=
  (continuous_orbitMap q p).comp (((TorusKnotTube.tube p q hpq 0).contMDiff 0).continuous.comp
    (continuous_const.prodMk continuous_id))

variable (hp : p ≠ 0) (hq : q ≠ 0)

include hp hq in
/-- The orbit map on the untwisted tube depends on the disc coordinate only. -/
theorem orbitMap_tube (t : ℝ) (w : ℂ) :
    orbitMap q p (TorusKnotTube.tube p q hpq 0 0 (t, w)) = discValue hpq w := by
  have h := isOrbit_tube hpq 0 t w
  rw [zero_add] at h
  exact ((orbitMap_eq_iff (Int.isCoprime_iff_gcd_eq_one.2 hpq).symm hq hp).2 h).symm

include hp hq in
/-- A point with the same image as a disc coordinate is the point of the tube with that disc
coordinate, for some circle coordinate. -/
theorem exists_tube_eq_of_orbitMap_eq {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {w : ℂ} (h : orbitMap q p y = discValue hpq w) :
    ∃ t : ℝ, y = TorusKnotTube.tube p q hpq 0 0 (t, w) := by
  obtain ⟨θ, h₁, h₂⟩ :=
    (orbitMap_eq_iff (Int.isCoprime_iff_gcd_eq_one.2 hpq).symm hq hp).1 h.symm
  refine ⟨Complex.arg (θ : ℂ), ?_⟩
  obtain ⟨η, g₁, g₂⟩ := isOrbit_tube hpq 0 (Complex.arg (θ : ℂ)) w
  rw [zero_add] at g₁ g₂
  have hθ : Circle.exp (Complex.arg (θ : ℂ)) = θ := Circle.exp_arg θ
  have e₁ := (coord_tube hpq 0 w).1
  have e₂ := (coord_tube hpq 0 w).2
  refine ext_coord ?_ ?_
  · rw [h₁, (coord_tube hpq (Complex.arg (θ : ℂ)) w).1, e₁, mul_left_comm, ← Circle.coe_mul]
    congr 2
    conv_lhs => rw [← hθ, ← Circle.exp_zsmul, ← Circle.exp_add]
    congr 1
    rw [zsmul_eq_mul]
    ring
  · rw [h₂, (coord_tube hpq (Complex.arg (θ : ℂ)) w).2, e₂, mul_left_comm, ← Circle.coe_mul]
    congr 2
    conv_lhs => rw [← hθ, ← Circle.exp_zsmul, ← Circle.exp_add]
    congr 1
    rw [zsmul_eq_mul]
    ring

include hp hq in
/-- Different disc coordinates have different values. -/
theorem discValue_injective : Function.Injective (discValue hpq) := by
  intro w w' h
  obtain ⟨t, ht⟩ := exists_tube_eq_of_orbitMap_eq hpq hp hq
    (show orbitMap q p (TorusKnotTube.tube p q hpq 0 0 (0, w)) = discValue hpq w' from h)
  exact (TorusKnotTube.tube p q hpq 0).disc_eq_of_apply_eq ht

include hp hq in
/-- The point of the core gives the value of the knot: a point of the sphere has that value
exactly if it lies on the knot. -/
theorem orbitMap_eq_discValue_zero_iff (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    orbitMap q p y = discValue hpq 0 ↔ y ∉ (torusKnot p q hpq).complement := by
  rw [Link.mem_complement]
  constructor
  · intro h hy
    obtain ⟨t, rfl⟩ := exists_tube_eq_of_orbitMap_eq hpq hp hq h
    exact hy 0 t ((TorusKnotTube.tube p q hpq 0).core 0 t).symm
  · intro h
    push Not at h
    obtain ⟨i, t, ht⟩ := h
    rw [← ht, Subsingleton.elim i 0, ← (TorusKnotTube.tube p q hpq 0).core 0 t,
      orbitMap_tube hpq hp hq]

/-- The twisted tubes are the untwisted one precomposed with the twist of the disc coordinate. -/
theorem tube_apply_eq_tube_zero (k : ℤ) (i : Fin 1) (t : ℝ) (w : ℂ) :
    TorusKnotTube.tube p q hpq k i (t, w) =
      TorusKnotTube.tube p q hpq 0 i (t, Complex.exp ((k : ℂ) * t * Complex.I) * w) := by
  refine Subtype.ext ?_
  have h : ‖Complex.exp ((k : ℂ) * t * Complex.I) * w‖ = ‖w‖ :=
    SphereTube.norm_twist k (t, w)
  rw [TorusKnotTube.coe_tube, TorusKnotTube.coe_tube]
  simp only [TorusKnotTube.tubeFun, TorusKnotTube.bend, SphereTube.rho, SphereTube.twist,
    Int.cast_zero, zero_mul, Complex.exp_zero, one_mul, h]

end Manifold3.TorusKnotSurgery
