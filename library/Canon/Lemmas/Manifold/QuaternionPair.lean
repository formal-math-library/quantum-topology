/-
Orthonormal frames of four-space read as quaternions, and the lifts of their rotation loops.
-/
import Canon.Lemmas.Manifold.PositiveFrames
import Mathlib.Analysis.Quaternion
import Mathlib.Topology.UnitInterval

/-!
# Orthonormal frames of four-space as quaternions

A vector of `ℝ⁴` is read as a quaternion through its coordinates.  For an orthonormal tuple
`(q₀, q₁, q₂, q₃)` of quaternions the pair `(q₁ q̄₀, q₂ q̄₀)` consists of two anticommuting
square roots of `-1`.  Turning the plane of `q_a` and `q_b` by the angle `θ` is the map
`x ↦ μ x ν` with `μ = cos (θ/2) + sin (θ/2) q_b q̄_a` and `ν = cos (θ/2) + sin (θ/2) q̄_a q_b`,
so it conjugates the pair by `μ`.  As `μ` runs from `1` to `-1` while `θ` runs from `0` to `2π`,
the pair of the rotation loop of an orthonormal frame is covered by a path of unit quaternions
from a point to its opposite.

## Main definitions and results

* `Manifold.ClosedBall.PositiveFrames.quatPair w`: the pair `(q₁ q̄₀, q₂ q̄₀)` of a tuple `w`
  of four vectors of `ℝ⁴`.
* `Manifold.ClosedBall.PositiveFrames.quatPair_mul_self_fst` and the two lemmas after it: for an
  orthonormal tuple the pair consists of anticommuting square roots of `-1`.
* `Manifold.ClosedBall.PositiveFrames.exists_lift_rotate`: the lift of the rotation loop.
-/

open Metric
open scoped Quaternion

noncomputable section

namespace Quaternion

/-- The real part of `a b̄`, the inner product of two quaternions, is symmetric. -/
theorem re_mul_star_comm (a b : ℍ[ℝ]) : (a * star b).re = (b * star a).re := by
  simp
  ring

/-- For quaternions `w` and `x`: `w x̄ w = 2 ⟨w, x⟩ w - |w|² x`. -/
theorem mul_star_mul_self (w x : ℍ[ℝ]) :
    w * star x * w = (2 * (w * star x).re) • w - (w * star w).re • x := by
  ext <;> simp <;> ring

/-- For quaternions `a` and `x`: `ā x ā = 2 ⟨x, a⟩ ā - |a|² x̄`. -/
theorem star_mul_mul_star (a x : ℍ[ℝ]) :
    star a * x * star a = (2 * (x * star a).re) • star a - (a * star a).re • star x := by
  ext <;> simp <;> ring

/-- For quaternions `x`, `y`, `z`:
`y x̄ z + z x̄ y = 2 ⟨y, x⟩ z + 2 ⟨z, x⟩ y - 2 ⟨y, z⟩ x`. -/
theorem mul_star_mul_add (y x z : ℍ[ℝ]) :
    y * star x * z + z * star x * y =
      (2 * (y * star x).re) • z + (2 * (z * star x).re) • y - (2 * (y * star z).re) • x := by
  ext <;> simp <;> ring

/-- A quaternion `a` with `Re (a ā) = 1` has `a ā = 1`. -/
theorem mul_star_self_eq_one {a : ℍ[ℝ]} (ha : (a * star a).re = 1) : a * star a = 1 := by
  rw [self_mul_star] at ha ⊢
  rw [re_coe] at ha
  rw [ha, coe_one]

/-- A quaternion `a` with `a ā = 1` has norm one. -/
theorem norm_eq_one_of_mul_star_self {a : ℍ[ℝ]} (ha : a * star a = 1) : ‖a‖ = 1 := by
  have h1 : normSq a = 1 := by
    have h2 := congrArg (fun q : ℍ[ℝ] => q.re) ha
    simpa only [self_mul_star, re_coe, re_one] using h2
  rw [normSq_eq_norm_mul_self] at h1
  nlinarith [norm_nonneg a]

/-- For orthogonal unit quaternions `a`, `b` the quaternion `b ā` is a square root of `-1`. -/
theorem mul_star_mul_mul_star_self {a b : ℍ[ℝ]} (ha : (a * star a).re = 1)
    (hb : (b * star b).re = 1) (hab : (a * star b).re = 0) :
    b * star a * (b * star a) = -1 := by
  have e : b * star a * (b * star a) = b * star a * b * star a := by
    simp only [mul_assoc]
  rw [e, mul_star_mul_self, re_mul_star_comm b a, hab, hb, mul_zero, zero_smul, one_smul,
    zero_sub, neg_mul, mul_star_self_eq_one ha]

/-- For pairwise orthogonal quaternions `a`, `b`, `c` the quaternions `b ā` and `c ā`
anticommute. -/
theorem mul_star_anticommute {a b c : ℍ[ℝ]} (hba : (b * star a).re = 0)
    (hca : (c * star a).re = 0) (hbc : (b * star c).re = 0) :
    b * star a * (c * star a) = -(c * star a * (b * star a)) := by
  have e : b * star a * (c * star a) + c * star a * (b * star a) =
      (b * star a * c + c * star a * b) * star a := by
    simp only [mul_assoc, add_mul]
  rw [eq_neg_iff_add_eq_zero, e, mul_star_mul_add, hba, hca, hbc]
  simp

/-- **Turning a plane by quaternions.**  For orthogonal unit quaternions `a`, `b` and real
numbers `C`, `S`, the map `x ↦ (C + S b ā) x (C + S ā b)` sends `x` to
`(C² + S²) x + 2 C S (⟨x, a⟩ b - ⟨x, b⟩ a) - 2 S² (⟨x, a⟩ a + ⟨x, b⟩ b)`. -/
theorem smul_one_add_mul_mul (a b x : ℍ[ℝ]) (ha : (a * star a).re = 1)
    (hb : (b * star b).re = 1) (hab : (a * star b).re = 0) (C S : ℝ) :
    (C • (1 : ℍ[ℝ]) + S • (b * star a)) * x * (C • (1 : ℍ[ℝ]) + S • (star a * b)) =
      (C ^ 2 + S ^ 2) • x + (2 * C * S) • ((x * star a).re • b - (x * star b).re • a) -
        (2 * S ^ 2) • ((x * star a).re • a + (x * star b).re • b) := by
  have h1 : x * (star a * b) + b * (star a * x) =
      (2 * (x * star a).re) • b - (2 * (x * star b).re) • a := by
    have h := mul_star_mul_add x a b
    rw [re_mul_star_comm b a, hab, mul_zero, zero_smul, add_zero] at h
    rw [← mul_assoc, ← mul_assoc]
    exact h
  have h2 : b * (star a * (x * (star a * b))) =
      x - (2 * (x * star a).re) • a - (2 * (x * star b).re) • b := by
    have e1 : b * (star a * (x * (star a * b))) = b * (star a * x * star a) * b := by
      simp only [mul_assoc]
    rw [e1, star_mul_mul_star, ha, one_smul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_star_mul_self b a, mul_star_mul_self b x, re_mul_star_comm b a, hab, hb,
      re_mul_star_comm b x]
    module
  have e : (C • (1 : ℍ[ℝ]) + S • (b * star a)) * x * (C • (1 : ℍ[ℝ]) + S • (star a * b)) =
      (C * C) • x + (C * S) • (x * (star a * b) + b * (star a * x)) +
        (S * S) • (b * (star a * (x * (star a * b)))) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul, mul_assoc]
    module
  rw [e, h1, h2]
  module

/-- For an imaginary quaternion `u` of norm one and `C² + S² = 1` the quaternion `C + S u` has
norm one: its product with its conjugate is `1`. -/
theorem smul_one_add_mul_star_self {u : ℍ[ℝ]} (hu : u * star u = 1) (hu' : u.re = 0) {C S : ℝ}
    (hCS : C ^ 2 + S ^ 2 = 1) :
    (C • (1 : ℍ[ℝ]) + S • u) * star (C • (1 : ℍ[ℝ]) + S • u) = 1 := by
  have h1 : u + star u = 0 := by
    rw [self_add_star, hu', coe_zero, mul_zero]
  have h2 : star u = -u := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h1
  have e : (C • (1 : ℍ[ℝ]) + S • u) * star (C • (1 : ℍ[ℝ]) + S • u) =
      (C * C) • (1 : ℍ[ℝ]) + (C * S) • (u + star u) + (S * S) • (u * star u) := by
    simp only [star_add, star_smul, star_one, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, smul_add, smul_smul]
    module
  rw [e, h1, hu, smul_zero, add_zero, ← add_smul]
  have h3 : C * C + S * S = 1 := by nlinarith
  rw [h3, one_smul]

/-- The real part of `ā b` is the real part of `a b̄`. -/
theorem re_star_mul (a b : ℍ[ℝ]) : (star a * b).re = (a * star b).re := by
  simp

/-- A quaternion `a` with `Re (a ā) = 1` has `ā a = 1`. -/
theorem star_mul_self_eq_one {a : ℍ[ℝ]} (ha : (a * star a).re = 1) : star a * a = 1 := by
  rw [self_mul_star, re_coe] at ha
  rw [star_mul_self, ha, coe_one]

/-- Conjugating by `μ` on both sides of a product `x ȳ`, when `ν` has norm one. -/
theorem mul_mul_mul_star_mul_mul (μ ν x y : ℍ[ℝ]) (hν : ν * star ν = 1) :
    μ * x * ν * star (μ * y * ν) = μ * (x * star y) * star μ := by
  have e : μ * x * ν * star (μ * y * ν) = μ * x * (ν * star ν) * star y * star μ := by
    simp only [star_mul, mul_assoc]
  rw [e, hν, mul_one, mul_assoc μ x]

end Quaternion

namespace Manifold

namespace ClosedBall

namespace PositiveFrames

/-- The quaternion with the coordinates of the vector `v` of `ℝ⁴`. -/
def toQuat (v : EuclideanSpace ℝ (Fin 4)) : ℍ[ℝ] :=
  ⟨v 0, v 1, v 2, v 3⟩

/-- The pair of quaternions `(q₁ q̄₀, q₂ q̄₀)` of a tuple `w` of four vectors of `ℝ⁴`, where
`q_a` is the quaternion with the coordinates of `w a`. -/
def quatPair (w : Fin 4 → EuclideanSpace ℝ (Fin 4)) : ℍ[ℝ] × ℍ[ℝ] :=
  (toQuat (w 1) * star (toQuat (w 0)), toQuat (w 2) * star (toQuat (w 0)))

/-- Reading a vector as a quaternion is the inverse of Mathlib's isometry from the quaternions
to `ℝ⁴`. -/
theorem toQuat_eq (v : EuclideanSpace ℝ (Fin 4)) :
    toQuat v = Quaternion.linearIsometryEquivTuple.symm v :=
  rfl

/-- Reading a vector of `ℝ⁴` as a quaternion is continuous. -/
theorem continuous_toQuat : Continuous toQuat :=
  Quaternion.linearIsometryEquivTuple.symm.continuous

/-- The inner product of two vectors is the real part of `q q̄'` for their quaternions. -/
theorem re_toQuat_mul_star (v v' : EuclideanSpace ℝ (Fin 4)) :
    (toQuat v * star (toQuat v')).re = inner ℝ v v' := by
  rw [← Quaternion.inner_def, toQuat_eq, toQuat_eq, LinearIsometryEquiv.inner_map_map]

/-- The quaternions of an orthonormal tuple are orthonormal. -/
theorem re_toQuat_mul_star_of_orthonormal {w : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hw : Orthonormal ℝ w) (a b : Fin 4) :
    (toQuat (w a) * star (toQuat (w b))).re = if a = b then 1 else 0 := by
  rw [re_toQuat_mul_star]
  exact orthonormal_iff_ite.1 hw a b

/-- The pair of quaternions of a frame depends continuously on the frame. -/
theorem continuous_quatPair : Continuous quatPair := by
  unfold quatPair
  have h : ∀ a : Fin 4, Continuous fun w : Fin 4 → EuclideanSpace ℝ (Fin 4) => toQuat (w a) :=
    fun a => continuous_toQuat.comp (continuous_apply a)
  exact ((h 1).mul (continuous_star.comp (h 0))).prodMk ((h 2).mul (continuous_star.comp (h 0)))

/-- The first quaternion of the pair of an orthonormal frame squares to `-1`. -/
theorem quatPair_mul_self_fst {w : Fin 4 → EuclideanSpace ℝ (Fin 4)} (hw : Orthonormal ℝ w) :
    (quatPair w).1 * (quatPair w).1 = -1 := by
  have h := re_toQuat_mul_star_of_orthonormal hw
  exact Quaternion.mul_star_mul_mul_star_self (by simpa using h 0 0) (by simpa using h 1 1)
    (by simpa using h 0 1)

/-- The second quaternion of the pair of an orthonormal frame squares to `-1`. -/
theorem quatPair_mul_self_snd {w : Fin 4 → EuclideanSpace ℝ (Fin 4)} (hw : Orthonormal ℝ w) :
    (quatPair w).2 * (quatPair w).2 = -1 := by
  have h := re_toQuat_mul_star_of_orthonormal hw
  exact Quaternion.mul_star_mul_mul_star_self (by simpa using h 0 0) (by simpa using h 2 2)
    (by simpa using h 0 2)

/-- The two quaternions of the pair of an orthonormal frame anticommute. -/
theorem quatPair_anticommute {w : Fin 4 → EuclideanSpace ℝ (Fin 4)} (hw : Orthonormal ℝ w) :
    (quatPair w).1 * (quatPair w).2 = -((quatPair w).2 * (quatPair w).1) := by
  have h := re_toQuat_mul_star_of_orthonormal hw
  exact Quaternion.mul_star_anticommute (by simpa using h 1 0) (by simpa using h 2 0)
    (by simpa using h 1 2)

/-- Reading a vector as a quaternion is additive. -/
theorem toQuat_add (v v' : EuclideanSpace ℝ (Fin 4)) :
    toQuat (v + v') = toQuat v + toQuat v' := by
  rw [toQuat_eq, toQuat_eq, toQuat_eq, map_add]

/-- Reading a vector as a quaternion commutes with multiplication by a real number. -/
theorem toQuat_smul (r : ℝ) (v : EuclideanSpace ℝ (Fin 4)) : toQuat (r • v) = r • toQuat v := by
  rw [toQuat_eq, toQuat_eq, map_smul]

/-- **Turning a plane of an orthonormal frame, in quaternions.**  Turning the plane of the
`i`-th and `j`-th vectors of an orthonormal tuple by the angle `2x` multiplies the quaternion
of every vector by `μ = cos x + sin x q_j q̄_i` on the left and by `ν = cos x + sin x q̄_i q_j`
on the right. -/
theorem toQuat_rotate {w : Fin 4 → EuclideanSpace ℝ (Fin 4)} (hw : Orthonormal ℝ w)
    (i j : Fin 4) (h : i ≠ j) (x : ℝ) (c : Fin 4) :
    toQuat (rotate w i j (Circle.exp (2 * x)) c) =
      (Real.cos x • (1 : ℍ[ℝ]) + Real.sin x • (toQuat (w j) * star (toQuat (w i)))) *
          toQuat (w c) *
        (Real.cos x • (1 : ℍ[ℝ]) + Real.sin x • (star (toQuat (w i)) * toQuat (w j))) := by
  have ho := re_toQuat_mul_star_of_orthonormal hw
  have hre : ((Circle.exp (2 * x) : Circle) : ℂ).re = Real.cos x ^ 2 - Real.sin x ^ 2 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul]
    linarith [Real.cos_sq_add_sin_sq x]
  have him : ((Circle.exp (2 * x) : Circle) : ℂ).im = 2 * Real.cos x * Real.sin x := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_two_mul]
    ring
  have hcs : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := Real.cos_sq_add_sin_sq x
  rw [Quaternion.smul_one_add_mul_mul _ _ _ (by simpa using ho i i) (by simpa using ho j j)
    (by simpa [h] using ho i j), ho c i, ho c j]
  by_cases h1 : c = i
  · subst h1
    have e : rotate w c j (Circle.exp (2 * x)) c =
        ((Circle.exp (2 * x) : Circle) : ℂ).re • w c +
          ((Circle.exp (2 * x) : Circle) : ℂ).im • w j := by
      simp [rotate]
    rw [e, toQuat_add, toQuat_smul, toQuat_smul, hre, him, if_pos rfl, if_neg h]
    module
  · by_cases h2 : c = j
    · subst h2
      have e : rotate w i c (Circle.exp (2 * x)) c =
          -((Circle.exp (2 * x) : Circle) : ℂ).im • w i +
            ((Circle.exp (2 * x) : Circle) : ℂ).re • w c := by
        simp [rotate, h1]
      rw [e, toQuat_add, toQuat_smul, toQuat_smul, hre, him, if_neg h1, if_pos rfl]
      module
    · have e : rotate w i j (Circle.exp (2 * x)) c = w c := by
        simp [rotate, h1, h2]
      rw [e, if_neg h1, if_neg h2, hcs]
      module

/-- The pair of quaternions of the rotation loop of an orthonormal frame `w` is covered by a
path of unit quaternions from a point to its opposite: if the unit quaternion `p₀` conjugates
`(i, j)` to the pair of `w`, there is a path `c` from `p₀` to `-p₀` such that `c t` conjugates
`(i, j)` to the pair of the frame `w` turned by `exp (2πit)`. -/
theorem exists_lift_rotate {w : Fin 4 → EuclideanSpace ℝ (Fin 4)} (hw : Orthonormal ℝ w)
    (i j : Fin 4) (h : i ≠ j) (p₀ : sphere (0 : ℍ[ℝ]) 1)
    (hp₀ : ((p₀ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ * star (p₀ : ℍ[ℝ]),
      (p₀ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ * star (p₀ : ℍ[ℝ])) = quatPair w) :
    ∃ c : C(unitInterval, sphere (0 : ℍ[ℝ]) 1), c 0 = p₀ ∧ c 1 = -p₀ ∧
      ∀ t : unitInterval,
        ((c t : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ * star (c t : ℍ[ℝ]),
          (c t : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ * star (c t : ℍ[ℝ])) =
        quatPair (rotate w i j (Circle.exp (2 * Real.pi * t))) := by
  have ho := re_toQuat_mul_star_of_orthonormal hw
  have hi : (toQuat (w i) * star (toQuat (w i))).re = 1 := by simpa using ho i i
  have hj : (toQuat (w j) * star (toQuat (w j))).re = 1 := by simpa using ho j j
  have hij : (toQuat (w i) * star (toQuat (w j))).re = 0 := by simpa [h] using ho i j
  -- the two quaternions `q_j q̄_i` and `q̄_i q_j` are imaginary of norm one
  have hu : toQuat (w j) * star (toQuat (w i)) * star (toQuat (w j) * star (toQuat (w i))) = 1 := by
    have e : toQuat (w j) * star (toQuat (w i)) * star (toQuat (w j) * star (toQuat (w i))) =
        toQuat (w j) * (star (toQuat (w i)) * toQuat (w i)) * star (toQuat (w j)) := by
      simp only [star_mul, star_star, mul_assoc]
    rw [e, Quaternion.star_mul_self_eq_one hi, mul_one, Quaternion.mul_star_self_eq_one hj]
  have hu' : (toQuat (w j) * star (toQuat (w i))).re = 0 := by
    rw [Quaternion.re_mul_star_comm]
    exact hij
  have hv : star (toQuat (w i)) * toQuat (w j) * star (star (toQuat (w i)) * toQuat (w j)) = 1 := by
    have e : star (toQuat (w i)) * toQuat (w j) * star (star (toQuat (w i)) * toQuat (w j)) =
        star (toQuat (w i)) * (toQuat (w j) * star (toQuat (w j))) * toQuat (w i) := by
      simp only [star_mul, star_star, mul_assoc]
    rw [e, Quaternion.mul_star_self_eq_one hj, mul_one, Quaternion.star_mul_self_eq_one hi]
  have hv' : (star (toQuat (w i)) * toQuat (w j)).re = 0 := by
    rw [Quaternion.re_star_mul]
    exact hij
  have hp : (p₀ : ℍ[ℝ]) * star (p₀ : ℍ[ℝ]) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
      mem_sphere_zero_iff_norm.1 p₀.2, mul_one, Quaternion.coe_one]
  -- the path of left factors
  let μ : ℝ → ℍ[ℝ] := fun x =>
    Real.cos x • (1 : ℍ[ℝ]) + Real.sin x • (toQuat (w j) * star (toQuat (w i)))
  have hμ : ∀ x, μ x * star (μ x) = 1 := fun x =>
    Quaternion.smul_one_add_mul_star_self hu hu' (Real.cos_sq_add_sin_sq x)
  have hμc : Continuous μ := by fun_prop
  have hconj : ∀ (x : ℝ) (X : ℍ[ℝ]), μ x * p₀ * X * star (μ x * p₀) =
      μ x * ((p₀ : ℍ[ℝ]) * X * star (p₀ : ℍ[ℝ])) * star (μ x) := by
    intro x X
    simp only [star_mul, mul_assoc]
  have hmem : ∀ t : unitInterval, μ (Real.pi * t) * p₀ ∈ sphere (0 : ℍ[ℝ]) 1 := by
    intro t
    rw [mem_sphere_zero_iff_norm]
    refine Quaternion.norm_eq_one_of_mul_star_self ?_
    have h1 := hconj (Real.pi * t) 1
    rw [mul_one, mul_one] at h1
    rw [h1, hp, mul_one, hμ]
  let c : C(unitInterval, sphere (0 : ℍ[ℝ]) 1) :=
    ⟨fun t => ⟨μ (Real.pi * t) * p₀, hmem t⟩,
      Continuous.subtype_mk
        ((hμc.comp (continuous_const.mul continuous_subtype_val)).mul continuous_const) hmem⟩
  refine ⟨c, ?_, ?_, fun t => ?_⟩
  · refine Subtype.ext ?_
    show μ (Real.pi * ((0 : unitInterval) : ℝ)) * p₀ = p₀
    simp [μ]
  · refine Subtype.ext ?_
    show μ (Real.pi * ((1 : unitInterval) : ℝ)) * p₀ = -p₀
    simp [μ]
  · have hν := Quaternion.smul_one_add_mul_star_self hv hv'
      (Real.cos_sq_add_sin_sq (Real.pi * t))
    have hR := toQuat_rotate hw i j h (Real.pi * t)
    have hang : 2 * Real.pi * (t : ℝ) = 2 * (Real.pi * t) := by ring
    have h1 := congrArg Prod.fst hp₀
    have h2 := congrArg Prod.snd hp₀
    rw [hang]
    refine Prod.ext ?_ ?_
    · show μ (Real.pi * t) * p₀ * _ * star (μ (Real.pi * t) * p₀) =
        toQuat (rotate w i j (Circle.exp (2 * (Real.pi * t))) 1) *
          star (toQuat (rotate w i j (Circle.exp (2 * (Real.pi * t))) 0))
      refine (hconj _ _).trans
        ((congrArg (fun X => μ (Real.pi * t) * X * star (μ (Real.pi * t))) h1).trans ?_)
      rw [hR 1, hR 0, Quaternion.mul_mul_mul_star_mul_mul _ _ _ _ hν]
      rfl
    · show μ (Real.pi * t) * p₀ * _ * star (μ (Real.pi * t) * p₀) =
        toQuat (rotate w i j (Circle.exp (2 * (Real.pi * t))) 2) *
          star (toQuat (rotate w i j (Circle.exp (2 * (Real.pi * t))) 0))
      refine (hconj _ _).trans
        ((congrArg (fun X => μ (Real.pi * t) * X * star (μ (Real.pi * t))) h2).trans ?_)
      rw [hR 2, hR 0, Quaternion.mul_mul_mul_star_mul_mul _ _ _ _ hν]
      rfl

end PositiveFrames

end ClosedBall

end Manifold
