/-
The two circles of the torus with no point removed, and the class of its first angle.
-/
import Canon.Lemmas.AlgebraicTopology.WindingClass
import Canon.Lemmas.Bordism.TorusIntersectionForm

/-!
# The circles of the torus with no point removed

The torus `ℝ² / ℤ²`, as the complement of the empty set of removed points in the closed oriented
surface `BordismB.flatTorus`, with the loops around its two circles and its first angle.  The
class of the first angle with the value `a` takes the value `a` on the first circle and the
value `0` on the second.

## Main definitions

* `CGP.TorusFull`: the complement of the empty set in the torus.
* `CGP.torusLoopOne`, `CGP.torusLoopTwo`: the loops `t ↦ (t, 0)` and `t ↦ (0, t)`.
* `CGP.torusFullAngle`: the first angle, a map to the unit circle.
-/

namespace CGP

open AlgebraicTopology BordismB

/-- The torus with no point removed: the complement of the empty set. -/
abbrev TorusFull : Type := ↥(∅ : Set flatTorus.carrier)ᶜ

/-- The point `(s, t)` of the torus `ℝ² / ℤ²`, as a point of the complement of the empty set. -/
noncomputable def torusFullPt (s t : ℝ) : TorusFull :=
  ⟨(![(s : AddCircle (1 : ℝ)), (t : AddCircle (1 : ℝ))] : UnitAddTorus (Fin 2)), fun h => h⟩

/-- The point `(f t, g t)` of the torus depends continuously on `t` when `f` and `g` do. -/
theorem continuous_torusFullPt {f g : unitInterval → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => torusFullPt (f t) (g t) := by
  refine Continuous.subtype_mk ?_ _
  show Continuous fun t : unitInterval =>
    (![((f t : ℝ) : AddCircle (1 : ℝ)), ((g t : ℝ) : AddCircle (1 : ℝ))] : UnitAddTorus (Fin 2))
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp hf
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp hg

/-- The points `(1, 0)` and `(0, 0)` of the torus are equal. -/
theorem torusFullPt_one_zero : torusFullPt 1 0 = torusFullPt 0 0 := by
  refine Subtype.ext ?_
  show (![((1 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ))] : UnitAddTorus (Fin 2)) =
    ![((0 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ))]
  rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]

/-- The points `(0, 1)` and `(0, 0)` of the torus are equal. -/
theorem torusFullPt_zero_one : torusFullPt 0 1 = torusFullPt 0 0 := by
  refine Subtype.ext ?_
  show (![((0 : ℝ) : AddCircle (1 : ℝ)), ((1 : ℝ) : AddCircle (1 : ℝ))] : UnitAddTorus (Fin 2)) =
    ![((0 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ))]
  rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]

/-- The loop `t ↦ (t, 0)` of the torus, which runs once around the first circle. -/
noncomputable def torusLoopOne : Path (torusFullPt 0 0) (torusFullPt 0 0) where
  toFun t := torusFullPt t 0
  continuous_toFun := continuous_torusFullPt continuous_subtype_val continuous_const
  source' := rfl
  target' := torusFullPt_one_zero

/-- The loop `t ↦ (0, t)` of the torus, which runs once around the second circle. -/
noncomputable def torusLoopTwo : Path (torusFullPt 0 0) (torusFullPt 0 0) where
  toFun t := torusFullPt 0 t
  continuous_toFun := continuous_torusFullPt continuous_const continuous_subtype_val
  source' := rfl
  target' := torusFullPt_zero_one

/-- The first angle of a point of the torus, as a point of the unit circle: the point `(s, t)`
goes to `exp(2π i s)`. -/
noncomputable def torusFullAngle : C(TorusFull, Circle) :=
  ⟨fun x => AddCircle.toCircle ((x.1 : UnitAddTorus (Fin 2)) 0),
    AddCircle.continuous_toCircle.comp
      ((show Continuous fun q : UnitAddTorus (Fin 2) => q 0 from continuous_apply 0).comp
        (continuous_subtype_val (p := fun x : flatTorus.carrier =>
          x ∈ (∅ : Set flatTorus.carrier)ᶜ)))⟩

/-- The first angle of the point `(s, t)` of the torus is `exp(2π i s)`. -/
theorem torusFullAngle_torusFullPt (s t : ℝ) :
    torusFullAngle (torusFullPt s t) = Circle.exp (2 * Real.pi * s) := by
  change AddCircle.toCircle (s : AddCircle (1 : ℝ)) = _
  rw [AddCircle.toCircle_apply_mk, div_one]

variable {A : Type*} [AddCommGroup A]

/-- The class of the first angle of the torus with the value `a` takes the value `a` on the loop
around the first circle. -/
theorem evalLoop_windingClass_torusLoopOne (T : Set TorusFull) (hT : T.Subsingleton) (a : A) :
    relativeCohomology.evalLoop ℤ A T torusLoopOne (windingClass ℤ torusFullAngle T hT a) = a := by
  refine (evalLoop_windingClass ℤ torusFullAngle T hT a torusLoopOne).trans ?_
  have h : Circle.fundamentalGroupEquiv (torusFullAngle (torusFullPt 0 0))
      (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (torusLoopOne.map torusFullAngle.continuous))) =
      Multiplicative.ofAdd 1 := by
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff _
      ⟨fun t : unitInterval => 2 * Real.pi * t, by fun_prop⟩ (fun t => ?_) 1).2 ?_
    · exact (torusFullAngle_torusFullPt t 0).symm
    · simp
  rw [h]
  simp

/-- The class of the first angle of the torus takes the value `0` on the loop around the second
circle. -/
theorem evalLoop_windingClass_torusLoopTwo (T : Set TorusFull) (hT : T.Subsingleton) (a : A) :
    relativeCohomology.evalLoop ℤ A T torusLoopTwo (windingClass ℤ torusFullAngle T hT a) = 0 := by
  refine (evalLoop_windingClass ℤ torusFullAngle T hT a torusLoopTwo).trans ?_
  have h : Circle.fundamentalGroupEquiv (torusFullAngle (torusFullPt 0 0))
      (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (torusLoopTwo.map torusFullAngle.continuous))) =
      Multiplicative.ofAdd 0 := by
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff _
      ⟨fun _ : unitInterval => 0, continuous_const⟩ (fun t => ?_) 0).2 ?_
    · exact ((torusFullAngle_torusFullPt 0 t).trans (by rw [mul_zero]; rfl)).symm
    · simp
  rw [h]
  simp

/-- The base points of the torus with one base point form a set with at most one point. -/
theorem subsingleton_preimage_range_fin_one (base : Fin 1 → flatTorus.carrier) :
    (Subtype.val ⁻¹' Set.range base : Set TorusFull).Subsingleton := by
  rintro x ⟨i, hi⟩ y ⟨j, hj⟩
  exact Subtype.ext (by rw [← hi, ← hj, Subsingleton.elim i j])

end CGP
