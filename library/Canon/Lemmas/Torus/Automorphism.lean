/-
Linear endomorphisms of the torus `Circle × Circle` given by integer matrices.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Integer matrices acting on the torus `Circle × Circle`

An integer matrix with rows `(a, b)` and `(c, d)` acts on the torus `Circle × Circle` by the
group endomorphism `x ↦ (x.1 ^ a * x.2 ^ b, x.1 ^ c * x.2 ^ d)`.  It carries the curve
`z ↦ (z ^ p, z ^ q)` of slope `(p, q)` to the curve of slope `(a * p + b * q, c * p + d * q)`,
the image of the column vector `(p, q)` under the matrix.  When the determinant is `1` it is a
diffeomorphism.

## Main definitions and results

* `Torus.linMap a b c d`: the endomorphism.
* `Torus.linMap_comp`, `Torus.linMap_one`: composition is matrix multiplication.
* `Torus.linMap_image_range_slopeMap`: the image of a slope curve.
* `Torus.contMDiff_linMap`: smoothness.
* `Torus.linDiffeomorph`: the diffeomorphism for determinant `1`.
-/

open scoped Manifold ContDiff

namespace Torus

/-- The endomorphism of the torus attached to the integer matrix with rows `(a, b)` and
`(c, d)`: it sends `x` to `(x.1 ^ a * x.2 ^ b, x.1 ^ c * x.2 ^ d)`. -/
noncomputable def linMap (a b c d : ℤ) (x : Circle × Circle) : Circle × Circle :=
  (x.1 ^ a * x.2 ^ b, x.1 ^ c * x.2 ^ d)

/-- The identity matrix acts as the identity. -/
theorem linMap_one : linMap 1 0 0 1 = id := by
  funext x
  simp [linMap]

/-- Composition of the endomorphisms is multiplication of the matrices. -/
theorem linMap_comp (a b c d a' b' c' d' : ℤ) (x : Circle × Circle) :
    linMap a b c d (linMap a' b' c' d' x) =
      linMap (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') x := by
  obtain ⟨z, w⟩ := x
  simp only [linMap, mul_zpow, ← zpow_mul, Prod.mk.injEq]
  constructor
  · rw [zpow_add, zpow_add, mul_comm a' a, mul_comm c' b, mul_comm b' a, mul_comm d' b]
    exact mul_mul_mul_comm _ _ _ _
  · rw [zpow_add, zpow_add, mul_comm a' c, mul_comm c' d, mul_comm b' c, mul_comm d' d]
    exact mul_mul_mul_comm _ _ _ _

/-- The point `(z ^ p, z ^ q)` of the curve of slope `(p, q)` goes to the point with the same
parameter `z` on the curve of slope `(a * p + b * q, c * p + d * q)`. -/
theorem linMap_slopeMap (a b c d p q : ℤ) (z : Circle) :
    linMap a b c d (z ^ p, z ^ q) = (z ^ (a * p + b * q), z ^ (c * p + d * q)) := by
  simp only [linMap, ← zpow_mul, ← zpow_add, Prod.mk.injEq]
  constructor
  · congr 1
    ring
  · congr 1
    ring

/-- The image of the curve of slope `(p, q)` is the curve of slope
`(a * p + b * q, c * p + d * q)`. -/
theorem linMap_image_range_slopeMap (a b c d p q : ℤ) :
    linMap a b c d '' Set.range (fun z : Circle => (z ^ p, z ^ q)) =
      Set.range fun z : Circle => (z ^ (a * p + b * q), z ^ (c * p + d * q)) := by
  rw [← Set.range_comp]
  congr 1
  funext z
  exact linMap_slopeMap a b c d p q z

/-- Integer powers are smooth on the circle. -/
theorem contMDiff_circle_zpow (n : ℤ) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ fun z : Circle => z ^ n := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact contMDiff_pow k
  | negSucc k =>
    simp only [zpow_negSucc]
    exact (contMDiff_pow (k + 1)).inv

/-- The endomorphism of the torus attached to an integer matrix is smooth. -/
theorem contMDiff_linMap (a b c d : ℤ) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (linMap a b c d) := by
  have h1 : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ fun x : Circle × Circle => x.1 ^ a * x.2 ^ b :=
    ((contMDiff_circle_zpow a).comp contMDiff_fst).mul ((contMDiff_circle_zpow b).comp contMDiff_snd)
  have h2 : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ fun x : Circle × Circle => x.1 ^ c * x.2 ^ d :=
    ((contMDiff_circle_zpow c).comp contMDiff_fst).mul ((contMDiff_circle_zpow d).comp contMDiff_snd)
  exact h1.prodMk h2

/-- For a matrix of determinant `1` the endomorphism of the inverse matrix, with rows `(d, -b)`
and `(-c, a)`, is a left inverse. -/
theorem linMap_inverse_left {a b c d : ℤ} (h : a * d - b * c = 1) (x : Circle × Circle) :
    linMap d (-b) (-c) a (linMap a b c d x) = x := by
  rw [linMap_comp]
  have e1 : d * a + -b * c = 1 := by linarith
  have e2 : d * b + -b * d = 0 := by ring
  have e3 : -c * a + a * c = 0 := by ring
  have e4 : -c * b + a * d = 1 := by linarith
  rw [e1, e2, e3, e4, linMap_one]
  rfl

/-- For a matrix of determinant `1` the endomorphism of the inverse matrix is a right inverse. -/
theorem linMap_inverse_right {a b c d : ℤ} (h : a * d - b * c = 1) (x : Circle × Circle) :
    linMap a b c d (linMap d (-b) (-c) a x) = x := by
  rw [linMap_comp]
  have e1 : a * d + b * -c = 1 := by linarith
  have e2 : a * -b + b * a = 0 := by ring
  have e3 : c * d + d * -c = 0 := by ring
  have e4 : c * -b + d * a = 1 := by linarith
  rw [e1, e2, e3, e4, linMap_one]
  rfl

/-- The diffeomorphism of the torus attached to an integer matrix of determinant `1` with rows
`(a, b)` and `(c, d)`. -/
noncomputable def linDiffeomorph {a b c d : ℤ} (h : a * d - b * c = 1) :
    Diffeomorph ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) (Circle × Circle) (Circle × Circle) ∞ where
  toFun := linMap a b c d
  invFun := linMap d (-b) (-c) a
  left_inv := linMap_inverse_left h
  right_inv := linMap_inverse_right h
  contMDiff_toFun := contMDiff_linMap a b c d
  contMDiff_invFun := contMDiff_linMap d (-b) (-c) a

end Torus
