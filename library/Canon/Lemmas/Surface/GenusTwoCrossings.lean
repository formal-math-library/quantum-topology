/-
Intersection numbers of the curves of Humphries on the standard surface of genus two.
-/
import Canon.Lemmas.Surface.IntersectionLift

/-!
# Curves of genus two that cannot be pulled apart

A circle-valued map that omits a value off a curve `β` and is essential along a loop `γ` shows
that `γ` cannot be isotoped off `β`.  The angles about the centres of the holes of
`Surface.standard 2` give in this way the intersection number one for the neighbours in the
chain of sections `y = 0` and boundary circles of holes.

## Main results

* `Surface.one_le_geometricIntersection_of_ne_neg_one`: the criterion, for the omitted value `-1`.
* `Surface.GenusTwo.geometricIntersection_hole_middle`,
  `Surface.GenusTwo.geometricIntersection_hole_right`,
  `Surface.GenusTwo.geometricIntersection_rightHole_middle`: three values `1`.
-/

noncomputable section

open Topology Set

namespace Surface

/-- If a map to the circle omits `-1` off `β` and is not null-homotopic along the loop `γ`, then
every isotopic copy of the loop meets every isotopic copy of `β`. -/
theorem one_le_geometricIntersection_of_ne_neg_one {X : Type*} [TopologicalSpace X]
    (f : C(X, Circle)) (γ : C(Circle, X)) {β : Set X}
    (hβ : ∀ x, x ∉ β → f x ≠ -1) (hγ : ¬ (f.comp γ).Nullhomotopic) :
    1 ≤ geometricIntersection (range γ) β :=
  one_le_geometricIntersection_of_lift γ β f hγ
    ⟨fun x => Complex.arg (f x.1 : ℂ), continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (f := fun y : (βᶜ : Set X) => (f y.1 : ℂ))
        (Complex.continuousAt_arg <| Complex.mem_slitPlane_iff_arg.2
          ⟨fun h => hβ x.1 x.2 <| by
            rw [← Circle.exp_arg (f x.1), h]; exact Circle.ext (by simp), Circle.coe_ne_zero _⟩)
        (continuous_subtype_val.comp (f.continuous.comp continuous_subtype_val)).continuousAt⟩
    fun x => Circle.exp_arg _

namespace GenusTwo

/-- Crossing once and not being separable give the intersection number one. -/
theorem geometricIntersection_eq_one {X : Type*} [TopologicalSpace X] {α β : Set X}
    (h : CrossOnce α β) (h1 : 1 ≤ geometricIntersection α β) :
    geometricIntersection α β = 1 :=
  le_antisymm ((geometricIntersection_le_encard_inter_self α β).trans_eq h.encard_inter) h1

/-- The angle about the left centre less the angle about the right centre. -/
def middleAngle : C(standard 2, Circle) :=
  ⟨fun q => holeAngle 2 0 q * (holeAngle 2 1 q)⁻¹, by fun_prop⟩

/-- The left hole cannot be pulled off the middle section. -/
theorem geometricIntersection_hole_middle :
    geometricIntersection (range (holeLoop 2 0)) (axisSection (-1 / 3) (1 / 3)) = 1 := by
  refine geometricIntersection_eq_one (crossOnce_hole_axisSection (σ := 1) (by norm_num)
    (fun r h1 h2 => ⟨by linarith, by linarith⟩) (by norm_num))
    (one_le_geometricIntersection_of_ne_neg_one middleAngle (holeLoop 2 0) ?_ ?_)
  · intro q hq ha
    have hv0 := holeVector_ne_zero 2 0 q
    have hv1 := holeVector_ne_zero 2 1 q
    have h' : holeAngle 2 0 q = -holeAngle 2 1 q := by
      have := mul_inv_eq_iff_eq_mul.1 ha
      rwa [neg_one_mul] at this
    have h'' : holeVector 2 0 q / (‖holeVector 2 0 q‖ : ℂ) =
        -(holeVector 2 1 q / (‖holeVector 2 1 q‖ : ℂ)) := congrArg Subtype.val h'
    have n0 := norm_pos_iff.2 hv0
    have n1 := norm_pos_iff.2 hv1
    rw [← neg_div, div_eq_div_iff (by exact_mod_cast n0.ne') (by exact_mod_cast n1.ne')] at h''
    set a := ‖holeVector 2 0 q‖
    set b := ‖holeVector 2 1 q‖
    set x := (q : EuclideanSpace ℝ (Fin 3)) 0
    set y := (q : EuclideanSpace ℝ (Fin 3)) 1
    have hre : (x + 1 / 2) * b = -(x - 1 / 2) * a := by
      have := congrArg Complex.re h''
      simp [holeVector, holeCentre_zero, holeCentre_one] at this
      linarith
    have him : y * b = -(y * a) := by
      have := congrArg Complex.im h''
      simpa [holeVector] using this
    have hy : y = 0 := by
      have : y * (a + b) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · linarith
    obtain ⟨-, h2, h3⟩ := sheet_bounds q
    rw [show (q : EuclideanSpace ℝ (Fin 3)) 1 = 0 from hy] at h2 h3
    have hlo : -(1 / 2) < x := by nlinarith
    have hhi : x < 1 / 2 := by nlinarith
    exact hq ⟨hy, by nlinarith, by nlinarith⟩
  · intro hn
    obtain ⟨c, hc⟩ := hn
    obtain ⟨d, hd⟩ := nullhomotopic_holeAngle_comp_holeLoop
      (show (1 : Fin 2) ≠ 0 by decide)
    obtain ⟨H⟩ := hc
    obtain ⟨K⟩ := hd
    refine Circle.not_nullhomotopic_id ⟨c * d, ⟨⟨⟨fun p => H p * K p, by fun_prop⟩, ?_, ?_⟩⟩⟩
    · intro z
      show H (0, z) * K (0, z) = z
      rw [H.apply_zero, K.apply_zero]
      simp [middleAngle, holeAngle_holeLoop]
    · intro z
      simp

/-- The reflection fixes the middle section. -/
theorem reflect_image_middle :
    reflect '' axisSection (-1 / 3) (1 / 3) = axisSection (-1 / 3) (1 / 3) := by
  rw [reflect_image_axisSection]
  norm_num

/-- The right hole cannot be pulled off the right section. -/
theorem geometricIntersection_hole_right :
    geometricIntersection (range (holeLoop 2 1)) (axisSection (2 / 3) 1) = 1 := by
  have h := geometricIntersection_image reflect (range (holeLoop 2 0))
    (axisSection (-1) (-2 / 3))
  rw [reflect_image_range_holeLoop, reflect_image_axisSection,
    geometricIntersection_holeLoop_axisSection] at h
  norm_num at h
  exact h

/-- The right hole cannot be pulled off the middle section. -/
theorem geometricIntersection_rightHole_middle :
    geometricIntersection (range (holeLoop 2 1)) (axisSection (-1 / 3) (1 / 3)) = 1 := by
  have h := geometricIntersection_image reflect (range (holeLoop 2 0))
    (axisSection (-1 / 3) (1 / 3))
  rw [reflect_image_range_holeLoop, reflect_image_middle,
    geometricIntersection_hole_middle] at h
  exact h

end GenusTwo

end Surface
