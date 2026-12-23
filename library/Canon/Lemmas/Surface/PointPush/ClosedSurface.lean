/-
Two loops of the closed surface of genus at least two that do not commute, and a point push of
that surface that is not trivial.
-/
import Canon.Lemmas.Surface.PointPush.Centre
import Canon.Lemmas.Surface.StandardHole
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.StandardSmooth

/-!
# Loops on the closed surface of genus at least two

The standard surface of genus `g` is a double of the unit disc with `g` round holes along the
`x`-axis.  For `g ≥ 2` the projection to the disc, rescaled so that the centres of the first two
holes go to `0` and `1`, maps the surface to the plane without `0` and `1`, and the circles of
radius `1 / g` about these two centres lift to loops on the upper sheet.

* `Surface.PointPush.standardBase`, `Surface.PointPush.standardLoopZero`,
  `Surface.PointPush.standardLoopOne`: the base point and the two loops;
  `Surface.PointPush.standardCircleZero` is the embedded circle run through by the first loop
  (`Surface.PointPush.isEmbedding_standardCircleZero`, `Surface.PointPush.standardLoopZero_apply`).
* `Surface.PointPush.standardToPants`: the projection to the plane without `0` and `1`; it sends
  the two loops to the loop around `0` and the loop around `1`
  (`Surface.PointPush.mapOfEq_standardLoopZero`, `Surface.PointPush.mapOfEq_standardLoopOne`).
* `Surface.PointPush.not_commute_standardLoop`, `Surface.PointPush.standardLoop_conj_ne_conj_inv`,
  `Surface.PointPush.not_commute_commutator_standardLoop`,
  `Surface.PointPush.fromPath_standardLoopZero_notMem_center`: the classes of the two loops do
  not commute, and neither of them, nor their commutator, is central.
* `Surface.PointPush.not_smoothIsotopicThrough_of_homotopic_standardLoopZero`: the end of an
  isotopy of the standard surface of genus `g ≥ 2` that drags the base point once around the
  first hole is not isotopic to the identity relative to the base point.
-/

open Set
open scoped Manifold ContDiff

namespace Surface.PointPush

section Circles

variable {g : ℕ}

/-- The centres of two different holes of the standard surface of genus `g` are at least `2 / g`
apart. -/
theorem two_div_le_abs_holeCentre_sub {i j : Fin g} (hij : i ≠ j) :
    2 / (g : ℝ) ≤ |holeCentre g i - holeCentre g j| := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
  have e : holeCentre g i - holeCentre g j = 2 * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / g := by
    unfold holeCentre
    field_simp
    ring
  have hne : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by
    intro h
    exact hij (Fin.ext (by omega))
  have h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
    have h2 : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| := Int.one_le_abs hne
    have h3 : ((|((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| : ℤ) : ℝ) = |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
      push_cast
      rfl
    rw [← h3]
    exact_mod_cast h2
  rw [e, abs_div, abs_mul, abs_of_pos hg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (by linarith) hg.le

/-- Over a circle of radius `1 / g` about the centre of a hole that is at distance at most
`1 - 1 / g` from the origin, the profile of the standard surface of genus `g` is not negative:
the circle lies in the closed unit disc and meets no open hole. -/
theorem profile_nonneg_of_circle {j : Fin g} (hj : |holeCentre g j| ≤ 1 - 1 / (g : ℝ)) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) :
    0 ≤ StandardModel.profile g (holeCentre g j + 1 / (g : ℝ) * a) (1 / (g : ℝ) * b) := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos j)
  have hq : 0 < 1 / (g : ℝ) := by positivity
  have ha : |a| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg b]
  rw [StandardModel.profile_nonneg_iff]
  refine ⟨?_, fun i => ?_⟩
  · have h1 : |holeCentre g j * a| ≤ |holeCentre g j| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ha
    have h2 := (abs_le.1 h1).2
    have h3 := abs_nonneg (holeCentre g j)
    have h4 : holeCentre g j ^ 2 = |holeCentre g j| ^ 2 := (sq_abs _).symm
    have e : 1 - (holeCentre g j + 1 / (g : ℝ) * a) ^ 2 - (1 / (g : ℝ) * b) ^ 2 =
        1 - holeCentre g j ^ 2 - 2 * (1 / (g : ℝ)) * (holeCentre g j * a) -
          (1 / (g : ℝ)) ^ 2 * (a ^ 2 + b ^ 2) := by
      ring
    rw [e, hab, h4]
    nlinarith
  · show 0 ≤ (holeCentre g j + 1 / (g : ℝ) * a - holeCentre g i) ^ 2 + (1 / (g : ℝ) * b) ^ 2 -
      holeRadius g ^ 2
    have hr : holeRadius g = 1 / 3 * (1 / (g : ℝ)) := by
      unfold holeRadius
      field_simp
    have e : (holeCentre g j + 1 / (g : ℝ) * a - holeCentre g i) ^ 2 + (1 / (g : ℝ) * b) ^ 2 -
        holeRadius g ^ 2 = (holeCentre g j - holeCentre g i) ^ 2 +
          2 * (1 / (g : ℝ)) * ((holeCentre g j - holeCentre g i) * a) +
          (1 / (g : ℝ)) ^ 2 * (a ^ 2 + b ^ 2) - (1 / 3 * (1 / (g : ℝ))) ^ 2 := by
      rw [hr]
      ring
    rw [e, hab]
    by_cases hji : j = i
    · rw [hji, sub_self]
      nlinarith
    · have h5 := two_div_le_abs_holeCentre_sub hji
      have h6 : |(holeCentre g j - holeCentre g i) * a| ≤ |holeCentre g j - holeCentre g i| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) ha
      have h7 := (abs_le.1 h6).1
      have h8 : (holeCentre g j - holeCentre g i) ^ 2 = |holeCentre g j - holeCentre g i| ^ 2 :=
        (sq_abs _).symm
      have h9 : 2 / (g : ℝ) = 2 * (1 / (g : ℝ)) := by ring
      rw [h9] at h5
      rw [h8]
      nlinarith

/-- The circle of radius `1 / g` about the centre of the `j`-th hole, lifted to the upper sheet
of the standard surface of genus `g`. -/
noncomputable def sheetCircle (g : ℕ) (j : Fin g) (hj : |holeCentre g j| ≤ 1 - 1 / (g : ℝ)) :
    C(Circle, ↥(standard g)) where
  toFun u := ⟨StandardModel.sheet g 1
    (⟨holeCentre g j + 1 / (g : ℝ) * (u : ℂ).re, 1 / (g : ℝ) * (u : ℂ).im⟩ : ℂ),
    StandardModel.sheet_mem_carrier (by norm_num) (profile_nonneg_of_circle hj (by
      have h := Circle.normSq_coe u
      rw [Complex.normSq_apply] at h
      nlinarith [h]))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((StandardModel.continuous_sheet g 1).comp ?_) _
    have h1 : Continuous fun u : Circle => ((holeCentre g j + 1 / (g : ℝ) * (u : ℂ).re : ℝ) : ℂ) +
        ((1 / (g : ℝ) * (u : ℂ).im : ℝ) : ℂ) * Complex.I := by fun_prop
    refine h1.congr fun u => ?_
    apply Complex.ext <;> simp

/-- The first coordinate of a point of the lifted circle. -/
theorem sheetCircle_apply_zero (j : Fin g) (hj : |holeCentre g j| ≤ 1 - 1 / (g : ℝ))
    (u : Circle) : (sheetCircle g j hj u : EuclideanSpace ℝ (Fin 3)) 0 =
      holeCentre g j + 1 / (g : ℝ) * (u : ℂ).re :=
  rfl

/-- The second coordinate of a point of the lifted circle. -/
theorem sheetCircle_apply_one (j : Fin g) (hj : |holeCentre g j| ≤ 1 - 1 / (g : ℝ))
    (u : Circle) : (sheetCircle g j hj u : EuclideanSpace ℝ (Fin 3)) 1 =
      1 / (g : ℝ) * (u : ℂ).im :=
  rfl

/-- The lifted circle is an embedded circle of the standard surface. -/
theorem isEmbedding_sheetCircle (j : Fin g) (hj : |holeCentre g j| ≤ 1 - 1 / (g : ℝ)) :
    Topology.IsEmbedding (sheetCircle g j hj) := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos j)
  refine ((sheetCircle g j hj).continuous.isClosedEmbedding fun u v huv => ?_).isEmbedding
  have h0 : (sheetCircle g j hj u : EuclideanSpace ℝ (Fin 3)) 0 =
      (sheetCircle g j hj v : EuclideanSpace ℝ (Fin 3)) 0 := by rw [huv]
  have h1 : (sheetCircle g j hj u : EuclideanSpace ℝ (Fin 3)) 1 =
      (sheetCircle g j hj v : EuclideanSpace ℝ (Fin 3)) 1 := by rw [huv]
  rw [sheetCircle_apply_zero, sheetCircle_apply_zero] at h0
  rw [sheetCircle_apply_one, sheetCircle_apply_one] at h1
  have hq : (1 / (g : ℝ)) ≠ 0 := by positivity
  apply Circle.ext
  apply Complex.ext
  · have := add_left_cancel h0
    exact mul_left_cancel₀ hq this
  · exact mul_left_cancel₀ hq h1

end Circles

section Genus

variable (g : ℕ) (hg : 2 ≤ g)

/-- The centre of the first hole of the standard surface of genus `g ≥ 2` is `-1 + 1 / g`. -/
theorem holeCentre_zero : holeCentre g ⟨0, by omega⟩ = -1 + 1 / (g : ℝ) := by
  unfold holeCentre
  simp

/-- The centre of the second hole of the standard surface of genus `g ≥ 2` is `-1 + 3 / g`. -/
theorem holeCentre_one : holeCentre g ⟨1, by omega⟩ = -1 + 3 / (g : ℝ) := by
  unfold holeCentre
  norm_num

include hg in
/-- The centre of the first hole is at distance at most `1 - 1 / g` from the origin. -/
theorem abs_holeCentre_zero_le : |holeCentre g ⟨0, by omega⟩| ≤ 1 - 1 / (g : ℝ) := by
  have h2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have h1 : 1 / (g : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  rw [holeCentre_zero g hg, abs_le]
  constructor <;> linarith

include hg in
/-- The centre of the second hole is at distance at most `1 - 1 / g` from the origin. -/
theorem abs_holeCentre_one_le : |holeCentre g ⟨1, by omega⟩| ≤ 1 - 1 / (g : ℝ) := by
  have h2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have h1 : 1 / (g : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  have h3 : 0 < 1 / (g : ℝ) := by positivity
  have e : 3 / (g : ℝ) = 3 * (1 / (g : ℝ)) := by ring
  rw [holeCentre_one g hg, abs_le, e]
  constructor <;> linarith

/-- The circle of radius `1 / g` about the centre of the first hole, on the upper sheet of the
standard surface of genus `g ≥ 2`. -/
noncomputable def standardCircleZero : C(Circle, ↥(standard g)) :=
  sheetCircle g ⟨0, by omega⟩ (abs_holeCentre_zero_le g hg)

/-- The circle of radius `1 / g` about the centre of the second hole, on the upper sheet of the
standard surface of genus `g ≥ 2`. -/
noncomputable def standardCircleOne : C(Circle, ↥(standard g)) :=
  sheetCircle g ⟨1, by omega⟩ (abs_holeCentre_one_le g hg)

/-- The circle about the first hole is an embedded circle of the standard surface. -/
theorem isEmbedding_standardCircleZero : Topology.IsEmbedding (standardCircleZero g hg) :=
  isEmbedding_sheetCircle _ _

/-- The circle about the second hole is an embedded circle of the standard surface. -/
theorem isEmbedding_standardCircleOne : Topology.IsEmbedding (standardCircleOne g hg) :=
  isEmbedding_sheetCircle _ _

/-- The base point of the two loops of the standard surface of genus `g ≥ 2`: the point of the
upper sheet over the midpoint between the centres of the first two holes. -/
noncomputable def standardBase : ↥(standard g) :=
  standardCircleZero g hg 1

/-- The circle about the second hole passes through the base point. -/
theorem standardCircleOne_exp_pi :
    standardCircleOne g hg (Circle.exp Real.pi) = standardBase g hg := by
  apply Subtype.ext
  show StandardModel.sheet g 1 _ = StandardModel.sheet g 1 _
  congr 1
  apply Complex.ext
  · show holeCentre g ⟨1, by omega⟩ + 1 / (g : ℝ) * (Circle.exp Real.pi : ℂ).re =
      holeCentre g ⟨0, by omega⟩ + 1 / (g : ℝ) * ((1 : Circle) : ℂ).re
    rw [holeCentre_zero g hg, holeCentre_one g hg, Circle.coe_exp]
    simp
    ring
  · show 1 / (g : ℝ) * (Circle.exp Real.pi : ℂ).im = 1 / (g : ℝ) * ((1 : Circle) : ℂ).im
    rw [Circle.coe_exp]
    simp

/-- The loop on the upper sheet of the standard surface of genus `g ≥ 2` that runs once around
the first hole, along the circle of radius `1 / g` about its centre. -/
noncomputable def standardLoopZero : Path (standardBase g hg) (standardBase g hg) where
  toFun t := standardCircleZero g hg (Circle.loop 0 1 t)
  continuous_toFun := (standardCircleZero g hg).continuous.comp (Circle.loop 0 1).continuous
  source' := by
    rw [(Circle.loop 0 1).source, Circle.exp_zero]
    rfl
  target' := by
    rw [(Circle.loop 0 1).target, Circle.exp_zero]
    rfl

/-- The loop on the upper sheet of the standard surface of genus `g ≥ 2` that runs once around
the second hole, along the circle of radius `1 / g` about its centre. -/
noncomputable def standardLoopOne : Path (standardBase g hg) (standardBase g hg) where
  toFun t := standardCircleOne g hg (Circle.loop Real.pi 1 t)
  continuous_toFun := (standardCircleOne g hg).continuous.comp (Circle.loop Real.pi 1).continuous
  source' := by
    rw [(Circle.loop Real.pi 1).source]
    exact standardCircleOne_exp_pi g hg
  target' := by
    rw [(Circle.loop Real.pi 1).target]
    exact standardCircleOne_exp_pi g hg

/-- The projection of the standard surface of genus `g ≥ 2` to the plane without `0` and `1`:
the point `(x, y, z)` goes to `g (x + i y - c) / 2`, for `(c, 0)` the centre of the first hole.
The centres of the first two holes would go to `0` and `1`; no point of the surface lies over
them. -/
noncomputable def standardToPants : C(↥(standard g), ↥twicePuncturedPlane) where
  toFun q := ⟨(⟨(g : ℝ) / 2 * ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g ⟨0, by omega⟩),
      (g : ℝ) / 2 * (q : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ), by
    have h2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
    have hg2 : (g : ℝ) / 2 ≠ 0 := by positivity
    refine mem_twicePuncturedPlane.2 ⟨fun h => ?_, fun h => ?_⟩
    · have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp only [Complex.zero_re, Complex.zero_im] at hre him
      refine standard_ne_holeCentre ⟨0, by omega⟩ q.2 ⟨?_, ?_⟩
      · exact sub_eq_zero.1 ((mul_eq_zero.1 hre).resolve_left hg2)
      · exact (mul_eq_zero.1 him).resolve_left hg2
    · have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp only [Complex.one_re, Complex.one_im] at hre him
      refine standard_ne_holeCentre ⟨1, by omega⟩ q.2 ⟨?_, ?_⟩
      · rw [holeCentre_zero g hg] at hre
        rw [holeCentre_one g hg]
        field_simp at hre ⊢
        linarith
      · exact (mul_eq_zero.1 him).resolve_left hg2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun q : ↥(standard g) =>
        (((g : ℝ) / 2 * ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g ⟨0, by omega⟩) : ℝ) : ℂ) +
          (((g : ℝ) / 2 * (q : EuclideanSpace ℝ (Fin 3)) 1 : ℝ) : ℂ) * Complex.I := by fun_prop
    refine h1.congr fun q => ?_
    apply Complex.ext <;> simp

/-- The projection sends the circle about the first hole to the circle of radius `1/2` about
`0`. -/
theorem standardToPants_standardCircleZero (u : Circle) :
    (standardToPants g hg (standardCircleZero g hg u) : ℂ) = (1 / 2 : ℂ) * (u : ℂ) := by
  have h2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (g : ℝ) ≠ 0 := by positivity
  apply Complex.ext
  · show (g : ℝ) / 2 * (holeCentre g ⟨0, by omega⟩ + 1 / (g : ℝ) * (u : ℂ).re -
      holeCentre g ⟨0, by omega⟩) = ((1 / 2 : ℂ) * (u : ℂ)).re
    simp
    field_simp
  · show (g : ℝ) / 2 * (1 / (g : ℝ) * (u : ℂ).im) = ((1 / 2 : ℂ) * (u : ℂ)).im
    simp
    field_simp

/-- The projection sends the circle about the second hole to the circle of radius `1/2` about
`1`. -/
theorem standardToPants_standardCircleOne (u : Circle) :
    (standardToPants g hg (standardCircleOne g hg u) : ℂ) = 1 + (1 / 2 : ℂ) * (u : ℂ) := by
  have h2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (g : ℝ) ≠ 0 := by positivity
  apply Complex.ext
  · show (g : ℝ) / 2 * (holeCentre g ⟨1, by omega⟩ + 1 / (g : ℝ) * (u : ℂ).re -
      holeCentre g ⟨0, by omega⟩) = (1 + (1 / 2 : ℂ) * (u : ℂ)).re
    rw [holeCentre_zero g hg, holeCentre_one g hg]
    simp
    field_simp
    ring
  · show (g : ℝ) / 2 * (1 / (g : ℝ) * (u : ℂ).im) = (1 + (1 / 2 : ℂ) * (u : ℂ)).im
    simp
    field_simp

/-- The projection sends the base point of the standard surface to the base point `1/2`. -/
theorem standardToPants_standardBase : standardToPants g hg (standardBase g hg) = pantsBase := by
  apply Subtype.ext
  rw [standardBase, standardToPants_standardCircleZero]
  simp [pantsBase]

/-- The projection sends the loop around the first hole to the loop around `0`. -/
theorem standardToPants_standardLoopZero (t : unitInterval) :
    standardToPants g hg (standardLoopZero g hg t) = pantsLoopZero t :=
  Subtype.ext (standardToPants_standardCircleZero g hg _)

/-- The projection sends the loop around the second hole to the loop around `1`. -/
theorem standardToPants_standardLoopOne (t : unitInterval) :
    standardToPants g hg (standardLoopOne g hg t) = pantsLoopOne t :=
  Subtype.ext (standardToPants_standardCircleOne g hg _)

/-- On fundamental groups, the projection sends the class of the loop around the first hole to
the class of the loop around `0`. -/
theorem mapOfEq_standardLoopZero :
    FundamentalGroup.mapOfEq (standardToPants g hg) (standardToPants_standardBase g hg)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopZero g hg))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero) := by
  rw [FundamentalGroup.mapOfEq_apply]
  exact congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun t => standardToPants_standardLoopZero g hg t))

/-- On fundamental groups, the projection sends the class of the loop around the second hole to
the class of the loop around `1`. -/
theorem mapOfEq_standardLoopOne :
    FundamentalGroup.mapOfEq (standardToPants g hg) (standardToPants_standardBase g hg)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopOne g hg))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne) := by
  rw [FundamentalGroup.mapOfEq_apply]
  exact congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun t => standardToPants_standardLoopOne g hg t))

/-- **Two loops of the closed surface of genus at least two that do not commute.**  The classes
of the loops around the first and the second hole of the standard surface of genus `g ≥ 2` do
not commute in its fundamental group. -/
theorem not_commute_standardLoop :
    ¬ Commute (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopZero g hg)))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopOne g hg))) := by
  intro h
  have h2 := h.map
    (FundamentalGroup.mapOfEq (standardToPants g hg) (standardToPants_standardBase g hg))
  rw [mapOfEq_standardLoopZero, mapOfEq_standardLoopOne] at h2
  exact not_commute_pantsLoop h2

/-- In the fundamental group of the standard surface of genus `g ≥ 2`, the conjugate of the
class of the loop around the second hole by the class of the loop around the first hole differs
from its conjugate by the inverse class. -/
theorem standardLoop_conj_ne_conj_inv :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopZero g hg)) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopOne g hg)) *
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopZero g hg)))⁻¹ ≠
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopZero g hg)))⁻¹ *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopOne g hg)) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopZero g hg)) := by
  intro h
  have h2 := congrArg
    (FundamentalGroup.mapOfEq (standardToPants g hg) (standardToPants_standardBase g hg)) h
  rw [map_mul, map_mul, map_mul, map_mul, map_inv, mapOfEq_standardLoopZero,
    mapOfEq_standardLoopOne] at h2
  exact pantsLoop_conj_ne_conj_inv h2

/-- The class of the loop around the first hole of the standard surface of genus `g ≥ 2` is not
in the centre of the fundamental group. -/
theorem fromPath_standardLoopZero_notMem_center :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopZero g hg)) ∉
      Subgroup.center (FundamentalGroup ↥(standard g) (standardBase g hg)) := fun h =>
  not_commute_standardLoop g hg (Subgroup.mem_center_iff.1 h _).symm

/-- The class of the loop around the first hole of the standard surface of genus `g ≥ 2` is not
trivial. -/
theorem fromPath_standardLoopZero_ne_one :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopZero g hg)) ≠ 1 := fun h =>
  fromPath_standardLoopZero_notMem_center g hg (h ▸ Subgroup.one_mem _)

/-- The loop around the first hole runs once around the embedded circle about that hole. -/
theorem standardLoopZero_apply (t : unitInterval) :
    standardLoopZero g hg t = standardCircleZero g hg (Circle.exp (2 * Real.pi * t)) := by
  show standardCircleZero g hg (Circle.exp (0 + ((1 : ℤ) : ℝ) * t * (2 * Real.pi))) = _
  congr 2
  push_cast
  ring

/-- In the fundamental group of the plane without `0` and `1`, the commutator of the classes of
the two loops does not commute with the class of the loop around `0`. -/
theorem not_commute_commutator_pantsLoop :
    ¬ Commute (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne) *
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero))⁻¹ *
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne))⁻¹)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero)) := by
  intro h
  obtain ⟨φ, ha, hb⟩ :=
    exists_monoidHom_pantsLoop (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
  have h2 := h.map φ
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, ha, hb] at h2
  exact absurd h2.eq (by decide)

/-- In the fundamental group of the standard surface of genus `g ≥ 2`, the commutator of the
classes of the loops around the first two holes does not commute with the class of the loop
around the first hole; in particular the commutator is not central. -/
theorem not_commute_commutator_standardLoop :
    ¬ Commute (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopZero g hg)) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopOne g hg)) *
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopZero g hg)))⁻¹ *
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopOne g hg)))⁻¹)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopZero g hg))) := by
  intro h
  have h2 := h.map
    (FundamentalGroup.mapOfEq (standardToPants g hg) (standardToPants_standardBase g hg))
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mapOfEq_standardLoopZero,
    mapOfEq_standardLoopOne] at h2
  exact not_commute_commutator_pantsLoop h2

/-- **A point push of the closed surface of genus at least two that is not trivial.**  Let `F`
be a smooth isotopy, starting at the identity, of the standard surface of genus `g ≥ 2`, and
suppose that the loop along which it moves the base point is homotopic to the loop around the
first hole.  Then the end `F 1` is not smoothly isotopic to the identity through diffeomorphisms
that fix the base point, whatever the orientation. -/
theorem not_smoothIsotopicThrough_of_homotopic_standardLoopZero
    (o : Manifold.Orientation (𝓡 2) ↥(standard g)) {F : ℝ → ↥(standard g) ≃ₜ ↥(standard g)}
    (hFs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × ↥(standard g) => F q.1 q.2))
    (hF0 : F 0 = 1) {p : Path (standardBase g hg) (standardBase g hg)}
    (hp : ∀ t : unitInterval, p t = F t (standardBase g hg))
    (hpa : p.Homotopic (standardLoopZero g hg)) :
    ¬ SmoothIsotopicThrough (𝓡 2) (diffeoGroup o {standardBase g hg}) (F 1) 1 := by
  intro h1
  have h2 := fromPath_mem_center_of_isotopy o hFs hF0 hp h1
  rw [Path.Homotopic.Quotient.eq.2 hpa] at h2
  exact fromPath_standardLoopZero_notMem_center g hg h2

end Genus

end Surface.PointPush
