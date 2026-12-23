/-
The angle and height maps from the standard closed surfaces to the circle, and the cup products
of these maps on the surface of genus two.
-/
import Canon.Surface.Basic
import Canon.Lemmas.ContinuousLog.Double
import Canon.Lemmas.SingularHomology.CircleCupCycles
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.BoundaryCount

/-!
# Maps from the standard surfaces to the circle and their cup products

The standard closed surface of genus `g` is the double of a disc with `g` holes.  Around each
hole it carries two maps to the circle: the angle around the hole, and a map that winds once
along a loop through the hole.  Their classes form a basis of the first cohomology.  This file
defines these maps and studies the cup products of the two maps of the first hole of the
surface of genus two.

## Main definitions and results

* `Surface.isHoleData_standard`: the holes of the standard surface satisfy the conditions of
  `ContinuousLog.IsHoleData`.
* `Surface.angleDir g i`, `Surface.heightDir g j`: the angle map and the height map of a hole.
* `Surface.exists_circle_generators_of_homeomorph_standard`: on a sphere or a torus every map
  to the circle is a product of powers of two fixed maps and of a map with a logarithm.
* `Surface.IsOfType.homeomorph_standard_of_isPlanarAt`: a compact surface without boundary
  points is homeomorphic to a standard surface.
-/

open AlgebraicTopology CategoryTheory

namespace Surface

/-- The centres `-1 + (2 i + 1) / g` and the radius `1 / (3 g)` of the holes of the standard
surface satisfy the conditions `ContinuousLog.IsHoleData`: the closed holes lie in the open unit
disc and their projections to the real axis are disjoint and ordered. -/
theorem isHoleData_standard (g : ℕ) :
    ContinuousLog.IsHoleData (fun i : Fin g => -1 + (2 * (i : ℝ) + 1) / g)
      (fun _ : Fin g => 1 / (3 * (g : ℝ))) := by
  have hg : ∀ i : Fin g, 0 < (g : ℝ) := fun i => by
    have := i.pos
    exact_mod_cast this
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · have := hg i
    show 0 < 1 / (3 * (g : ℝ))
    positivity
  · show |-1 + (2 * (i : ℝ) + 1) / g| + 1 / (3 * (g : ℝ)) < 1
    have hg0 := hg i
    have hi : (i : ℝ) + 1 ≤ g := by
      have := i.isLt
      exact_mod_cast this
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := by positivity
    have h1 : -1 + (2 * (i : ℝ) + 1) / g = (2 * (i : ℝ) + 1 - g) / g := by
      field_simp
      ring
    have h2 : 1 / (3 * (g : ℝ)) = 1 / 3 / g := by
      field_simp
    have h3 : |2 * (i : ℝ) + 1 - g| ≤ g - 1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [h1, h2, abs_div, abs_of_pos hg0, ← add_div, div_lt_one hg0]
    linarith
  · show -1 + (2 * (i : ℝ) + 1) / g + 1 / (3 * (g : ℝ))
      < -1 + (2 * (j : ℝ) + 1) / g - 1 / (3 * (g : ℝ))
    have hg0 := hg i
    have hij' : (i : ℝ) + 1 ≤ j := by
      have : (i : ℕ) + 1 ≤ j := hij
      exact_mod_cast this
    have h2 : 1 / (3 * (g : ℝ)) = 1 / 3 / g := by
      field_simp
    rw [h2, add_assoc, add_sub_assoc, add_lt_add_iff_left, ← add_div, ← sub_div,
      div_lt_div_iff_of_pos_right hg0]
    linarith

/-- The angle map around the `i`-th hole of the standard surface of genus `g`: the direction of
the complex number `x + i y - cᵢ`, where `cᵢ` is the centre of the hole, as a map from the
surface to the circle. -/
noncomputable def angleDir (g : ℕ) (i : Fin g) : C(standard g, Circle) :=
  circleDir
    (fun q : standard g =>
      ContinuousLog.doubleAngle (fun i : Fin g => -1 + (2 * (i : ℝ) + 1) / g) i q.1)
    ((ContinuousLog.continuous_doubleAngle _ i).comp continuous_subtype_val)
    (fun q => ContinuousLog.doubleAngle_ne_zero (isHoleData_standard g) i q.2)

/-- The height map of the `j`-th hole of the standard surface of genus `g`: the direction of
the complex number `ψⱼ (x, y) + i z`, where `ψⱼ = ContinuousLog.holeHeight` is the factor of the
`j`-th hole minus the product of the other factors, as a map from the surface to the circle.
It winds once around the circle along a loop through the `j`-th hole. -/
noncomputable def heightDir (g : ℕ) (j : Fin g) : C(standard g, Circle) :=
  circleDir
    (fun q : standard g =>
      ContinuousLog.doubleHeight (fun i : Fin g => -1 + (2 * (i : ℝ) + 1) / g)
        (fun _ : Fin g => 1 / (3 * (g : ℝ))) j q.1)
    ((ContinuousLog.continuous_doubleHeight _ _ j).comp continuous_subtype_val)
    (fun q => ContinuousLog.doubleHeight_ne_zero (isHoleData_standard g) j q.2)

/-- On a space homeomorphic to the standard surface of genus at most one, every map to the
circle is a product of integer powers of two fixed maps and of a map with a continuous
logarithm. -/
theorem exists_circle_generators_of_homeomorph_standard {Y : Type} [TopologicalSpace Y] {g : ℕ}
    (hg : g ≤ 1) (e : Y ≃ₜ standard g) :
    ∃ v₁ v₂ : C(Y, Circle), ∀ f : C(Y, Circle), ∃ (a b : ℤ) (w : C(Y, ℝ)),
      ∀ x, f x = v₁ x ^ a * v₂ x ^ b * Circle.exp (w x) :=
  exists_circle_generators_of_isLogBasis hg
    ((ContinuousLog.isLogBasis_double (isHoleData_standard g)).comp_homeomorph e)

/-- A space of type `(g, n, 0)` all of whose points have a neighbourhood homeomorphic to an
open subset of the plane is closed: `n = 0`, and the space is homeomorphic to the standard
surface of genus `g`. -/
theorem IsOfType.homeomorph_standard_of_isPlanarAt {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (h : IsOfType S g n 0) (hS : ∀ s : S, IsPlanarAt s) : n = 0 ∧ Nonempty (S ≃ₜ standard g) := by
  obtain ⟨D, P, hD, hdisj, hDP, hP, ⟨e⟩⟩ := h
  have hP' : P = ∅ := Finset.card_eq_zero.1 hP
  subst hP'
  have h1 := forall_isPlanarAt_iff_of_homeomorph (M := standard g) D
    ((∅ : Finset (standard g)) : Set (standard g))
    (fun x => StandardModel.exists_chart g x) (fun j => (hD j).continuous)
    (fun j => (hD j).injective) hdisj (Finset.finite_toSet _) hDP e
  have hn : n = 0 := h1.1 hS
  subst hn
  have hset : ((⋃ j : Fin 0, D j '' Metric.ball 0 1) ∪
      ((∅ : Finset (standard g)) : Set (standard g)))ᶜ = Set.univ := by
    simp
  exact ⟨rfl, ⟨e.trans ((Homeomorph.setCongr hset).trans (Homeomorph.Set.univ (standard g)))⟩⟩

end Surface
