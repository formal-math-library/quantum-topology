/-
Curves on the torus and on the surface of genus two.
-/
import Canon.Lemmas.Surface.GenusTwoFifthCurve
import Canon.Lemmas.Surface.GenusTwoHolePush
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Surface.TorusSeparation
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Topology.Separating
import Canon.Surface.CurveClass

/-!
# Curves on the torus and on the surface of genus two

The circles of each slope on the torus, and on the standard surface of genus two the sections by the
plane `y = 0`, the boundary circles of the holes and one more curve, with their intersection
numbers.  These are the curves of the cut systems in `Canon.Lemmas.FurtherNotions.CutSystemExamples`.

## Main definitions

* `Surface.CutSystemSanity.slopeClass n`: the circle of slope `n`.
* `Surface.CutSystemSanity.leftClass`, `Surface.CutSystemSanity.middleClass`,
  `Surface.CutSystemSanity.rightClass`, `Surface.CutSystemSanity.holeClass i`,
  `Surface.CutSystemSanity.fifthClass`: the curves of the surface of genus two.
-/

namespace Surface.CutSystemSanity

open Topology Set Function

noncomputable section

/-! ### The torus -/

/-- The shear `(z, w) ↦ (z, w z ^ n)`. -/
def shear (n : ℤ) : Circle × Circle ≃ₜ Circle × Circle where
  toFun x := (x.1, x.2 * x.1 ^ n)
  invFun x := (x.1, x.2 * (x.1 ^ n)⁻¹)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The circle of slope `n`. -/
def slopeCircle (n : ℤ) : Set (Circle × Circle) := range fun z : Circle => (z ^ (1 : ℤ), z ^ n)

/-- The circle of infinite slope. -/
def longitude : Set (Circle × Circle) := range fun z : Circle => (z ^ (0 : ℤ), z ^ (1 : ℤ))

theorem isSimpleClosedCurve_slopeCircle (n : ℤ) : IsSimpleClosedCurve (slopeCircle n) :=
  ⟨_, Torus.isEmbedding_slopeMap isCoprime_one_left, rfl⟩

theorem isSimpleClosedCurve_longitude : IsSimpleClosedCurve longitude :=
  ⟨_, Torus.isEmbedding_slopeMap isCoprime_one_right, rfl⟩

theorem isConnected_compl_slopeCircle (n : ℤ) : IsConnected (slopeCircle n)ᶜ := by
  have h : slopeCircle n = shear n '' {p : Circle × Circle | p.2 = 1} := by
    ext ⟨a, b⟩
    simp only [slopeCircle, zpow_one, mem_range, Prod.mk.injEq, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨z, rfl, rfl⟩
      exact ⟨(z, 1), rfl, by simp [shear]⟩
    · rintro ⟨⟨z, w⟩, rfl, he⟩
      exact ⟨z, by simpa [shear] using he⟩
  rw [h, ← (shear n).image_compl]
  exact isConnected_compl_torus_meridian.image _ (shear n).continuous.continuousOn

theorem isConnected_compl_longitude : IsConnected longitudeᶜ := by
  rw [longitude, Torus.range_slopeMap_zero_one]
  convert Circle.isConnected_compl_singleton_prod_univ Circle 1 using 1
  ext ⟨a, b⟩
  simp

/-- The class of the circle of slope `n`. -/
def slopeClass (n : ℤ) : CurveClass (Circle × Circle) :=
  CurveClass.mk _ (isSimpleClosedCurve_slopeCircle n)

theorem intersection_slope_slope (m n : ℤ) :
    (slopeClass m).intersection (slopeClass n) = (n - m).natAbs := by
  rw [slopeClass, slopeClass, CurveClass.intersection_mk, slopeCircle, slopeCircle,
    geometricIntersection_torus_slope isCoprime_one_left isCoprime_one_left]
  simp

/-! ### The surface of genus two -/

open GenusTwo

theorem isOfType_standard_two : IsOfType (standard 2) 2 0 0 :=
  isOfType_of_homeomorph_standard (Homeomorph.refl _)

/-- The left section of the plane `y = 0`. -/
def leftSection : Set (standard 2) := axisSection (-1) (-2 / 3)

/-- The right section of the plane `y = 0`. -/
def rightSection : Set (standard 2) := axisSection (2 / 3) 1

theorem isSimpleClosedCurve_leftSection : IsSimpleClosedCurve leftSection := by
  have h := isSimpleClosedCurve_axisSection (m := -5 / 6) (h := 1 / 6) (by norm_num)
    (R := fun x => (1 - x) * (2 / 3 - x) * (1 / 3 - x) * (-(x + 1 / 3))) (by fun_prop)
    (fun x h1 h2 => by
      have : 0 < 1 - x := by linarith
      have : 0 < 2 / 3 - x := by linarith
      have : 0 < 1 / 3 - x := by linarith
      have : 0 < -(x + 1 / 3) := by linarith
      positivity)
    (fun x => by simp only [prof]; ring)
  norm_num at h
  rw [leftSection]
  convert h using 2; norm_num

theorem isSimpleClosedCurve_rightSection : IsSimpleClosedCurve rightSection := by
  have h := isSimpleClosedCurve_leftSection.image reflect.isEmbedding
  rw [leftSection, reflect_image_axisSection] at h
  norm_num at h
  exact h

/-- The class of the left section. -/
def leftClass : CurveClass (standard 2) := CurveClass.mk _ isSimpleClosedCurve_leftSection

/-- The class of the right section. -/
def rightClass : CurveClass (standard 2) := CurveClass.mk _ isSimpleClosedCurve_rightSection

/-- The class of the boundary circle of a hole. -/
def holeClass (i : Fin 2) : CurveClass (standard 2) :=
  CurveClass.mk _ (isSimpleClosedCurve_range_holeLoop i)

theorem disjoint_left_right : Disjoint leftSection rightSection :=
  disjoint_axisSection (by norm_num)

theorem disjoint_left_hole : Disjoint leftSection (range (holeLoop 2 1)) :=
  (disjoint_holeLoop_axisSection 1 (Or.inl (by rw [holeCentre_one]; norm_num))).symm

theorem disjoint_hole_right : Disjoint (range (holeLoop 2 0)) rightSection :=
  disjoint_holeLoop_axisSection 0 (Or.inr (by rw [holeCentre_zero]; norm_num))

/-- Curves in the plane `y = 0` or on the holes that miss the middle section do not separate. -/
theorem isConnected_compl_handles {C : Set (standard 2)}
    (h : C ⊆ leftSection ∪ rightSection ∪ range (holeLoop 2 0) ∪ range (holeLoop 2 1))
    (hcl : IsClosed C) : IsConnected Cᶜ := by
  have hmid : (!₂[(0 : ℝ), 0, 2 / 9] : EuclideanSpace ℝ (Fin 3)) ∈ standard 2 := by
    rw [mem_iff]
    show (2 / 9 : ℝ) ^ 2 = (1 - 0 ^ 2 - 0 ^ 2) *
      (((0 + 1 / 2) ^ 2 + 0 ^ 2 - 1 / 36) * ((0 - 1 / 2) ^ 2 + 0 ^ 2 - 1 / 36))
    norm_num
  refine isConnected_compl_of_subset_axis_or_holes hcl (fun p hp hy => ?_) (q₀ := ⟨_, hmid⟩) rfl ?_
  · rcases h hp with ((hp | hp) | hp) | hp
    · exact absurd hp.1 hy
    · exact absurd hp.1 hy
    · have h2 := ((mem_range_holeLoop_iff 0 p).1 hp).2
      rw [holeCentre_zero] at h2
      left
      rw [← h2]
      ring
    · have h2 := ((mem_range_holeLoop_iff 1 p).1 hp).2
      rw [holeCentre_one] at h2
      right
      exact h2
  · intro hp
    rcases h hp with ((hp | hp) | hp) | hp
    · exact absurd hp.2.2 (by norm_num)
    · exact absurd hp.2.1 (by norm_num)
    · exact absurd ((mem_range_holeLoop_iff 0 _).1 hp).1 (by
        show ¬ ((2 : ℝ) / 9 = 0)
        norm_num)
    · exact absurd ((mem_range_holeLoop_iff 1 _).1 hp).1 (by
        show ¬ ((2 : ℝ) / 9 = 0)
        norm_num)

theorem left_hole : leftClass.intersection (holeClass 0) = 1 := by
  rw [leftClass, holeClass, CurveClass.intersection_mk, geometricIntersection_comm]
  exact geometricIntersection_holeLoop_axisSection

theorem right_hole : rightClass.intersection (holeClass 1) = 1 := by
  rw [rightClass, holeClass, CurveClass.intersection_mk, geometricIntersection_comm]
  exact geometricIntersection_hole_right

theorem left_right_zero : leftClass.intersection rightClass = 0 :=
  geometricIntersection_eq_zero_of_disjoint_self disjoint_left_right

theorem left_hole_zero : leftClass.intersection (holeClass 1) = 0 :=
  geometricIntersection_eq_zero_of_disjoint_self disjoint_left_hole

theorem hole_right_zero : (holeClass 0).intersection rightClass = 0 :=
  geometricIntersection_eq_zero_of_disjoint_self disjoint_hole_right

theorem hole_hole_zero : (holeClass 0).intersection (holeClass 1) = 0 :=
  geometricIntersection_eq_zero_of_disjoint_self (disjoint_range_holeLoop (by decide))

theorem hole_ne_hole : holeClass 0 ≠ holeClass 1 := fun h => by
  have h1 := left_hole
  rw [h, left_hole_zero] at h1
  exact zero_ne_one h1

theorem left_ne_right : leftClass ≠ rightClass := fun h => by
  have h1 := left_hole_zero
  rw [h, right_hole] at h1
  exact one_ne_zero h1

theorem left_ne_hole : leftClass ≠ holeClass 1 := fun h => by
  have h1 := left_hole
  rw [h, holeClass, holeClass, CurveClass.intersection_mk, geometricIntersection_comm] at h1
  rw [← CurveClass.intersection_mk (hC := isSimpleClosedCurve_range_holeLoop 0)
    (hD := isSimpleClosedCurve_range_holeLoop 1)] at h1
  exact zero_ne_one (hole_hole_zero.symm.trans h1)

theorem hole_ne_right : holeClass 0 ≠ rightClass := fun h => by
  have h1 := left_hole
  rw [h, left_right_zero] at h1
  exact zero_ne_one h1

theorem insert_insert_empty (a b : CurveClass (standard 2)) :
    ({a, b} : Set (CurveClass (standard 2))) = insert a (insert b ∅) := by simp

theorem isSimpleClosedCurve_middleSection :
    IsSimpleClosedCurve (axisSection (-1 / 3) (1 / 3)) := by
  have h := isSimpleClosedCurve_axisSection (m := 0) (h := 1 / 3) (by norm_num)
    (R := fun x => (1 - x ^ 2) * (4 / 9 - x ^ 2)) (by fun_prop)
    (fun x h1 h2 => mul_pos (by nlinarith) (by nlinarith))
    (fun x => by simp only [prof]; ring)
  norm_num at h ⊢
  exact h

/-- The middle section tells each outer section from the boundary circle of its hole. -/
theorem section_ne_hole : leftClass ≠ holeClass 0 ∧ rightClass ≠ holeClass 1 := by
  constructor <;> intro h
  · have h1 := geometricIntersection_hole_middle
    rw [← geometricIntersection_congr_left (CurveClass.mk_eq_mk_iff.1 h),
      geometricIntersection_eq_zero_of_disjoint_self
        (show Disjoint leftSection _ from disjoint_axisSection (by norm_num))] at h1
    exact zero_ne_one h1
  · have h1 := geometricIntersection_rightHole_middle
    rw [← geometricIntersection_congr_left (CurveClass.mk_eq_mk_iff.1 h),
      geometricIntersection_eq_zero_of_disjoint_self
        (show Disjoint rightSection _ from (disjoint_axisSection (by norm_num)).symm)] at h1
    exact zero_ne_one h1

/-- The class of the middle section. -/
def middleClass : CurveClass (standard 2) := CurveClass.mk _ isSimpleClosedCurve_middleSection

/-- The class of the curve that closes the chain. -/
def fifthClass : CurveClass (standard 2) :=
  CurveClass.mk _ isSimpleClosedCurve_range_fifthLoop

theorem left_middle_zero : leftClass.intersection middleClass = 0 :=
  geometricIntersection_eq_zero_of_disjoint_self (disjoint_axisSection (by norm_num))

theorem middle_hole : middleClass.intersection (holeClass 1) = 1 := by
  rw [middleClass, holeClass, CurveClass.intersection_mk, geometricIntersection_comm]
  exact geometricIntersection_rightHole_middle

theorem hole_middle : (holeClass 0).intersection middleClass = 1 := by
  rw [middleClass, holeClass, CurveClass.intersection_mk]
  exact geometricIntersection_hole_middle

theorem hole_fifth_zero : (holeClass 0).intersection fifthClass = 0 :=
  geometricIntersection_eq_zero_of_disjoint_self disjoint_fifthLoop_leftHole.symm

theorem left_ne_middle : leftClass ≠ middleClass := fun h => by
  have h1 := middle_hole
  rw [← h, left_hole_zero] at h1
  exact zero_ne_one h1

theorem hole_ne_fifth : holeClass 0 ≠ fifthClass := fun h => by
  have h1 := hole_middle
  rw [h, fifthClass, middleClass, CurveClass.intersection_mk,
    geometricIntersection_eq_zero_of_disjoint_self disjoint_fifthLoop_middleSection] at h1
  exact zero_ne_one h1

theorem middle_ne_fifth : middleClass ≠ fifthClass := fun h => by
  have h1 := hole_middle
  rw [h, hole_fifth_zero] at h1
  exact zero_ne_one h1

theorem middle_ne_hole : middleClass ≠ holeClass 0 ∧ middleClass ≠ holeClass 1 := by
  constructor <;> intro h
  · have h1 := left_hole
    rw [← h, left_middle_zero] at h1
    exact zero_ne_one h1
  · have h1 := hole_middle
    rw [h, hole_hole_zero] at h1
    exact zero_ne_one h1

theorem isConnected_compl_left_pair {B : Set (standard 2)} (hB : IsClosed B)
    (h : ∀ p ∈ B, (p : EuclideanSpace ℝ (Fin 3)) 1 ≠ 0 →
      ((p : EuclideanSpace ℝ (Fin 3)) 0 - 1 / 2) ^ 2 +
        (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 1 / 36)
    (h1 : outerLoop 1 ∉ B) : IsConnected (leftSection ∪ B)ᶜ := by
  refine isConnected_compl_of_subset_axis_or_holes ((isClosed_axisSection _ _).union hB)
    (fun p hp hy => Or.inr ?_) (q₀ := outerLoop 1) ?_ ?_
  · exact hp.elim (fun hl => absurd hl.1 hy) fun hb => h p hb hy
  · show ((1 : Circle) : ℂ).im = 0
    simp
  · rintro (hl | hb)
    · have := hl.2.2
      norm_num [outerLoop, outerParam] at this
    · exact h1 hb

end

end Surface.CutSystemSanity
