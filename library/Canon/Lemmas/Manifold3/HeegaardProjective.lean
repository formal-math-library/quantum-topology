/-
The standard Heegaard diagram of genus one of real projective three-space and its code.
-/
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.Manifold3.ProjectiveChart
import Canon.Lemmas.Manifold3.ProjectiveCircles
import Canon.Lemmas.Manifold3.ProjectiveSplitting

/-!
# The standard Heegaard diagram of real projective three-space

The Clifford torus of the 3-sphere is invariant under the antipodal map, and so are the two
solid tori that it bounds. Their images in real projective three-space form a Heegaard
splitting of genus one. The image of a lower circle `u ↦ (u, 1) / √2` and the image of an upper
circle `u ↦ (1, u) / √2` of the Clifford torus meet in two points, the images of `(1, 1) / √2`
and of `(-1, 1) / √2`, and cross there with the same sign.

## Main results

* `Manifold3.projectiveCover_cliffordLower_eq_cliffordUpper_iff`: the two points where the
  images of a lower and an upper circle meet.
* `Manifold3.isHeegaardDiagram_projectiveCover`: the images of the two solid tori, of a lower
  circle and of an upper circle form a Heegaard diagram of genus one.
* `Manifold3.isHeegaardCode_projectiveCover`: the code of the diagram: one lower and one upper
  circle, both reading the two crossings in the same order, both signs `1`.
-/

open scoped Manifold Real ContDiff
open Metric Set

noncomputable section

namespace Manifold3

/-- The square of the point `Circle.exp π` of the circle is `1`. -/
theorem circle_exp_pi_mul_self : Circle.exp π * Circle.exp π = 1 := by
  rw [← Circle.exp_add]
  apply Circle.ext
  rw [Circle.coe_exp]
  push_cast
  rw [show ((π : ℂ) + π) * Complex.I = 2 * π * Complex.I by ring, Complex.exp_two_pi_mul_I]

/-- The image of the point `(u, a) / √2` and the image of the point `(b, v) / √2` in real
projective three-space agree exactly when the points are equal or opposite. -/
theorem projectiveCover_cliffordLower_eq_cliffordUpper_iff (a b u v : Circle) :
    projectiveCover (cliffordLower a u) = projectiveCover (cliffordUpper b v) ↔
      (u = b ∧ v = a) ∨ (u = b * Circle.exp π ∧ v = a * Circle.exp π) := by
  have h1 := clifford_sphere_lower_eq_upper_iff a b (coe_cliffordLower a) (coe_cliffordUpper b)
    u v
  have h2 := clifford_sphere_lower_eq_upper_iff a (b * Circle.exp π) (coe_cliffordLower a)
    (coe_cliffordUpper (b * Circle.exp π)) u (v * Circle.exp π)
  have h3 : v * Circle.exp π = a ↔ v = a * Circle.exp π := by
    constructor
    · rintro rfl
      rw [mul_assoc, circle_exp_pi_mul_self, mul_one]
    · rintro rfl
      rw [mul_assoc, circle_exp_pi_mul_self, mul_one]
  rw [projectiveCover_eq_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (h1.1 h.symm)
    · right
      have h4 : cliffordLower a u = cliffordUpper (b * Circle.exp π) (v * Circle.exp π) := by
        rw [← neg_cliffordUpper, h, neg_neg]
      obtain ⟨h5, h6⟩ := h2.1 h4
      exact ⟨h5, h3.1 h6⟩
  · rintro (h | ⟨h5, h6⟩)
    · exact Or.inl (h1.2 h).symm
    · right
      have h4 := h2.2 ⟨h5, h3.2 h6⟩
      rw [h4, ← neg_cliffordUpper, neg_neg]

/-- The inverse of the point `Circle.exp (-(π / 2))` of the circle is `Circle.exp (π / 2)`. -/
theorem circle_exp_neg_pi_div_two_inv : (Circle.exp (-(π / 2)))⁻¹ = Circle.exp (π / 2) := by
  rw [← Circle.exp_neg, neg_neg]

/-- The points `Circle.exp (π / 2)` and `Circle.exp (3 * π / 2)` of the circle are different. -/
theorem circle_exp_pi_div_two_ne : Circle.exp (π / 2) ≠ Circle.exp (3 * π / 2) := by
  intro h
  have h2 := congrArg (fun u : Circle => (u : ℂ).im) h
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h2
  rw [Real.sin_pi_div_two, show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi,
    Real.sin_pi_div_two] at h2
  norm_num at h2

/-- The standard Heegaard diagram of genus one of real projective three-space: the images of
the two solid tori bounded by the Clifford torus, with the image of the lower circle
`u ↦ (-i u, 1) / √2` and the image of the upper circle `u ↦ (1, -i u) / √2`. -/
theorem isHeegaardDiagram_projectiveCover :
    IsHeegaardDiagram 1
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2})
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
      (fun (_ : Fin 1) (u : Circle) =>
        projectiveCover (cliffordLower 1 (Circle.exp (-(π / 2)) * u)))
      (fun (_ : Fin 1) (u : Circle) =>
        projectiveCover (cliffordUpper 1 (Circle.exp (-(π / 2)) * u))) :=
  isHeegaardDiagram_iff.2 ⟨isHeegaardSplitting_projectiveCover,
    isAttachingCircles_projectiveCover_lower 1 (Circle.exp (-(π / 2))),
    isAttachingCircles_projectiveCover_upper 1 (Circle.exp (-(π / 2)))⟩

/-- The code of the standard Heegaard diagram of genus one of real projective three-space. The
lower circle is the image of `u ↦ (-i u, 1) / √2` and the upper circle the image of
`u ↦ (1, -i u) / √2`. They cross at the parameters `i` and `-i` of both circles, in this order
from their base points, with sign `1` both times, for the orientation coming from the standard
orientation of the sphere. -/
theorem isHeegaardCode_projectiveCover :
    IsHeegaardCode projectiveOrientation
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2})
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
      (fun (_ : Fin 1) (u : Circle) =>
        projectiveCover (cliffordLower 1 (Circle.exp (-(π / 2)) * u)))
      (fun (_ : Fin 1) (u : Circle) =>
        projectiveCover (cliffordUpper 1 (Circle.exp (-(π / 2)) * u)))
      (fun _ => [(0 : Fin 2), 1]) (fun _ => [(0 : Fin 2), 1]) (fun _ => 1) := by
  have hd := isHeegaardDiagram_projectiveCover
  have hπ := Real.pi_pos
  have hone : ((1 : Circle) : ℂ).im = 0 := by simp
  have hc := circle_exp_neg_pi_div_two_inv
  have h32 : Circle.exp (π / 2) * Circle.exp π = Circle.exp (3 * π / 2) := by
    rw [← Circle.exp_add]
    congr 1
    ring
  have hcr0 := isHeegaardCrossing_projectiveCover 1 1 (Circle.exp (-(π / 2)))
    (Circle.exp (-(π / 2))) hone hone ⟨1, hd.isHeegaardSplitting⟩ (hd.lower_isEmbedding 0)
    (hd.upper_isEmbedding 0) (hd.lower_subset 0) (hd.upper_subset 0)
  have hcr1 := isHeegaardCrossing_projectiveCover_exp_pi 1 1 (Circle.exp (-(π / 2)))
    (Circle.exp (-(π / 2))) hone hone ⟨1, hd.isHeegaardSplitting⟩ (hd.lower_isEmbedding 0)
    (hd.upper_isEmbedding 0) (hd.lower_subset 0) (hd.upper_subset 0)
  rw [hc, mul_one] at hcr0
  rw [hc, one_mul, h32] at hcr1
  refine ⟨hd, fun _ => 0, fun _ => 0, ![π / 2, 3 * π / 2], ![π / 2, 3 * π / 2], fun x => ?_,
    fun x => ?_, fun x y hxy => ?_, fun i₀ j₀ u v huv => ?_, fun i₀ => ⟨?_, fun x => ?_⟩,
    fun j₀ => ⟨?_, fun x => ?_⟩⟩
  · fin_cases x
    · exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
    · exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  · fin_cases x
    · exact hcr0
    · exact hcr1
  · have hinj := (hd.lower_isEmbedding 0).injective hxy
    fin_cases x <;> fin_cases y
    · rfl
    · exact absurd hinj circle_exp_pi_div_two_ne
    · exact absurd hinj.symm circle_exp_pi_div_two_ne
    · rfl
  · rcases (projectiveCover_cliffordLower_eq_cliffordUpper_iff 1 1 _ _).1 huv with h | h
    · refine ⟨0, ?_⟩
      have hu : u = Circle.exp (π / 2) := by
        rw [← hc]
        exact eq_inv_of_mul_eq_one_right h.1
      rw [hu]
      rfl
    · refine ⟨1, ?_⟩
      have hu : u = Circle.exp (3 * π / 2) := by
        have h5 := eq_inv_mul_of_mul_eq h.1
        rwa [one_mul, hc, h32] at h5
      rw [hu]
      rfl
  · simp
    linarith
  · fin_cases x <;> simp [Subsingleton.elim i₀ 0]
  · simp
    linarith
  · fin_cases x <;> simp [Subsingleton.elim j₀ 0]

end Manifold3

end
