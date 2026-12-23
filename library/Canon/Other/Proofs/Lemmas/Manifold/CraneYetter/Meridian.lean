import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.SimplexSide

/-!
# The meridional angle round a triangle

The three coordinates of a point on a triangle, less a common constant, are a vector in the plane
spanned by the directions at `0`, `2π/3` and `4π/3` of the three vertices. Its direction does not
change when the coordinates are moved along a segment from a barycentre, so it is the same in the
part over the triangle and in the projected parts inside the simplices that hold the triangle.

## Main definitions

* `Canon.CraneYetter.triangleVector`: that vector;
* `Canon.CraneYetter.meridian`: its direction.

## Main results

* `Canon.CraneYetter.triangleVector_eq_zero_iff`;
* `Canon.CraneYetter.coe_meridian`;
* `Canon.CraneYetter.meridian_simplexProj`: the projection keeps the direction.
-/

noncomputable section

namespace Canon.CraneYetter

variable {V : Type*} (p : Fin 3 → V) (x : V → ℝ)

/-- The coordinates on three vertices as a vector in the plane, the vertices lying at the cube
roots of unity. -/
def triangleVector : ℂ :=
  ⟨x (p 0) - (x (p 1) + x (p 2)) / 2, √3 / 2 * (x (p 1) - x (p 2))⟩

/-- The direction of the coordinates on three vertices. Where they are equal it is `1`. -/
def meridian : Circle := Circle.exp (triangleVector p x).arg

variable {p x}

/-- The vector vanishes exactly where the three coordinates are equal. -/
theorem triangleVector_eq_zero_iff :
    triangleVector p x = 0 ↔ x (p 0) = x (p 1) ∧ x (p 1) = x (p 2) := by
  simp only [triangleVector, Complex.ext_iff, Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨h0, h1⟩
    have h : x (p 1) - x (p 2) = 0 := (mul_eq_zero.1 h1).resolve_left (by positivity)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨by linarith, by rw [h1, sub_self, mul_zero]⟩

/-- An affine change of all coordinates scales the vector. -/
theorem triangleVector_smul_add (r t : ℝ) :
    triangleVector p (fun v => r * x v + t) = r • triangleVector p x := by
  simp only [triangleVector, Complex.ext_iff, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  constructor <;> ring

/-- The direction is the vector over its length. -/
theorem coe_meridian (h : triangleVector p x ≠ 0) :
    (meridian p x : ℂ) = triangleVector p x / ‖triangleVector p x‖ := by
  rw [meridian, Circle.coe_exp, eq_div_iff (by simpa using h), mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I _

/-- An affine change of all coordinates with positive factor keeps the direction. -/
theorem meridian_smul_add {r : ℝ} (hr : 0 < r) (t : ℝ) :
    meridian p (fun v => r * x v + t) = meridian p x := by
  rw [meridian, meridian, triangleVector_smul_add, Complex.real_smul, Complex.arg_real_mul _ hr]

variable {ι : Type*} [Fintype ι]

/-- The projection onto the boundary of a simplex keeps the direction. -/
theorem meridian_simplexProj {z : ι → ℝ} (hz : (Fintype.card ι : ℝ) * least z < 1)
    (q : Fin 3 → ι) : meridian q (simplexProj z) = meridian q z := by
  have h : simplexProj z = fun i => (1 - Fintype.card ι * least z)⁻¹ * z i +
      -(least z / (1 - Fintype.card ι * least z)) := funext fun i => by
    rw [simplexProj, sub_div]; ring
  rw [h, meridian_smul_add (inv_pos.2 (by linarith))]

end Canon.CraneYetter
