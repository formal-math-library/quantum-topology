/-
Figures for the tests of the data of Wajnryb's presentation.
-/
import Canon.Lemmas.Skein.AnnulusStandard
import Canon.Lemmas.Skein.DiscHolesType
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Surface.IntersectionValues
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Surface.Torus

/-!
# A disc with three holes and a shear of the torus

* `Surface.WajnrybExamples.disc3`: the unit disc with three holes, with the circle `cutCircle`
  around two of them, and the types of round discs with holes.
* `Surface.WajnrybExamples.shear`: the shear `(z, w) ↦ (z, z w)` in the group of homeomorphisms of
  the oriented torus, and its action on the coordinate circles.
-/

open Function Set Topology Metric Skein
open scoped Manifold ContDiff

namespace Surface.WajnrybExamples

/-- The centres of three holes in the unit disc. -/
noncomputable def centres : Fin 3 → ℂ := ![-1 / 2, -1 / 6, 1 / 2]

/-- The radius of the three holes. -/
noncomputable def radii : Fin 3 → ℝ := fun _ => 1 / 10

/-- The unit disc with three holes. -/
noncomputable def disc3 : Set ℂ := discWithHoles centres radii

/-- The four boundary circles of the disc with three holes. -/
noncomputable def circles : Fin 4 → Set ℂ :=
  Fin.cases (sphere 0 1) fun i => sphere (centres i) (radii i)

/-- The circle of centre `-1/3` and radius `1/2`, around the first two holes. -/
noncomputable def cutCircle : Set ℂ := sphere (-1 / 3) (1 / 2)

/-- The three holes form a configuration. -/
theorem isHoleConfiguration_centres : IsHoleConfiguration centres radii := by
  refine ⟨fun i => ⟨by norm_num [radii], closedBall_subset_ball' ?_⟩,
    fun i j hij => closedBall_disjoint_closedBall ?_⟩
  · fin_cases i <;> norm_num [centres, radii]
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | norm_num [centres, radii, dist_eq_norm]

/-- A disc of any centre and radius with holes is the image of the unit disc with holes. -/
theorem isOfType_disc_holes {n : ℕ} (a : ℂ) {R : ℝ} (hR : 0 < R) {c : Fin n → ℂ} {r : Fin n → ℝ}
    (h : IsHoleConfiguration c r) {A : Set ℂ}
    (hA : ∀ z, z ∈ A ↔ dist z a ≤ R ∧ ∀ i, R * r i ≤ dist z (a + (R : ℂ) * c i)) :
    IsOfType A 0 (n + 1) 0 := by
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  refine (isOfType_discWithHoles h).of_homeomorph
    (((Homeomorph.mulLeft₀ (R : ℂ) hR').trans (Homeomorph.addLeft a)).sets ?_)
  ext z
  rw [mem_preimage, hA]
  have hd : ∀ u, dist (a + (R : ℂ) * z) (a + (R : ℂ) * u) = R * dist z u := fun u => by
    rw [dist_add_left, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR.le, ← dist_eq_norm]
  have h0 : dist (a + (R : ℂ) * z) a = R * dist z 0 := by simpa using hd 0
  simp [discWithHoles, mem_closedBall, mem_ball, hd, h0, mul_le_iff_le_one_right hR,
    mul_le_mul_iff_right₀ hR]

/-- A round annulus is a surface with two boundary circles. -/
theorem isOfType_round_annulus {ρ R : ℝ} (hρ : 0 < ρ) (h : ρ < R) :
    IsOfType {z : ℂ | ρ ≤ ‖z‖ ∧ ‖z‖ ≤ R} 0 2 0 := by
  have hR : 0 < R := hρ.trans h
  refine isOfType_disc_holes 0 hR (c := fun _ : Fin 1 => 0) (r := fun _ => ρ / R)
    ⟨fun _ => ⟨div_pos hρ hR, closedBall_subset_ball' ?_⟩, fun i j hij => ?_⟩ fun z => ?_
  · simpa [div_lt_one hR] using h
  · exact absurd (Subsingleton.elim i j) hij
  · simp [mul_div_cancel₀ _ hR.ne', and_comm]

/-! ### The torus -/

/-- The circle `w = 1` of the torus. -/
abbrev horizontal : Set (Circle × Circle) := {p | p.2 = 1}

/-- The circle `z = 1` of the torus. -/
abbrev vertical : Set (Circle × Circle) := {p | p.1 = 1}

/-- The shear `(z, w) ↦ (z, z w)` as an element of the group of the oriented torus. -/
noncomputable def shear : homeoGroup torusOrientation (∅ : Set (Circle × Circle)) :=
  Subgroup.inclusion (diffeoGroup_le_homeoGroup (∅ : Set (Circle × Circle)))
    (Torus.slDiffeo torusOrientation ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩)

/-- The shear in coordinates. -/
theorem shear_apply (x : Circle × Circle) :
    (shear : Circle × Circle ≃ₜ Circle × Circle) x = (x.1, x.1 * x.2) := by
  refine (Torus.slDiffeo_apply torusOrientation _ x).trans ?_
  simp

/-- The shear carries the horizontal circle onto the diagonal and the vertical one onto itself. -/
theorem shear_image :
    (shear : Circle × Circle ≃ₜ Circle × Circle) '' horizontal =
        range (fun z : Circle => (z ^ (1 : ℤ), z ^ (1 : ℤ))) ∧
      (shear : Circle × Circle ≃ₜ Circle × Circle) '' vertical = vertical := by
  refine ⟨?_, ?_⟩ <;> ext x
  · constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.1, by simp_all [shear_apply]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z, 1), rfl, by simp [shear_apply]⟩
  · constructor
    · rintro ⟨y, hy, rfl⟩
      simp_all [shear_apply]
    · intro hx
      exact ⟨x, hx, by rw [shear_apply, show x.1 = 1 from hx, one_mul, ← show x.1 = 1 from hx]⟩

/-- The horizontal circle is isotopic neither to the vertical one nor to the diagonal. -/
theorem not_isotopic_horizontal :
    ¬ IsotopicWithCompactSupport vertical horizontal ∧
      ¬ IsotopicWithCompactSupport (range fun z : Circle => (z ^ (1 : ℤ), z ^ (1 : ℤ)))
        horizontal := by
  have hh : horizontal = range fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ)) := by
    ext x
    constructor
    · intro hx
      exact ⟨x.1, Prod.ext (by simp) (by simpa using (show x.2 = 1 from hx).symm)⟩
    · rintro ⟨z, rfl⟩
      simp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := geometricIntersection_congr_right horizontal h
    rw [geometricIntersection_torus_meridian_longitude,
      geometricIntersection_torus_meridian_self] at this
    exact one_ne_zero this
  · have := geometricIntersection_congr_right horizontal h
    rw [geometricIntersection_torus_meridian_self, hh,
      geometricIntersection_torus_slope isCoprime_one_left isCoprime_one_left] at this
    exact absurd this (by decide)

end Surface.WajnrybExamples
