import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.Tube
import Canon.Other.Proofs.Lemmas.Knot.TorusClass

/-!
# The meridian of the model of `T(2, 2n + 1)`

The meridian circle of the model tube at its base point has one half in each of the two solid
tori. Closed up by an arc where the tori meet, the halves turn once about the first core and
`-n` times about the second, so the meridian is `β ^ (-n) α`. The orbit through the base point
is `4n + 2` meridians and one longitude and has the class `α ^ 2`.

## Main results

* `Canon.TwoStrandTorusKnot.meridianClass_eq`
* `Canon.TwoStrandTorusKnot.orbitClass_eq`
-/

noncomputable section

open Set Topology Real Complex
open scoped unitInterval ComplexConjugate

namespace Canon.TwoStrandTorusKnot

open SphereThree

variable (n : ℕ)

/-- The boundary torus of the model tube in the complement of the knot. -/
def modelTorus : C(Torus, Complement n) :=
  (ofTube (tubeCore_modelTube n)).comp (isTube_modelTube n).torusInCompl

/-- The second coordinate of a point of the meridian circle in the standard tube. -/
def meridianVec (w : Circle) : ℂ := (radius : ℂ) + (tubeWidth : ℂ) * (Complex.I * w)

lemma val_modelTorus (u w : Circle) :
    (modelTorus n (u, w)).1 = modelTube n (SolidTorus.boundaryMap (u, w)) := rfl

lemma val_modelTorus_one (w : Circle) :
    (modelTorus n (1, w)).1 = standardTubeMap (1, meridianVec w) := by
  rw [val_modelTorus, modelTube_boundaryMap]
  simp [meridianVec]

lemma re_meridianVec_pos (w : Circle) : 0 < (meridianVec w).re := by
  have h : |(w : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe w)
  simp only [meridianVec, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]
  nlinarith [tubeWidth_pos, tubeWidth_lt_radius, abs_le.1 h]

/-- A point of the meridian circle is off one wall or the other, by the height of the parameter. -/
lemma meridian_mem (w : Circle) :
    (0 ≤ (w : ℂ).im → (modelTorus n (1, w)).1 ∈ innerSet n) ∧
      ((w : ℂ).im ≤ 0 → (modelTorus n (1, w)).1 ∈ outerSet n) := by
  rw [val_modelTorus_one]
  set v := meridianVec w with hv
  have hs : 0 < √(1 + normSq v) := Real.sqrt_pos.2 (by linarith [normSq_nonneg v])
  have hc : 0 < (√(1 + normSq v))⁻¹ ^ (2 * n + 3) := by positivity
  have hre := re_meridianVec_pos w
  rw [← hv] at hre
  have hwre : (knotForm n (standardTubeMap (1, v))).im = 0 → (w : ℂ).re = 0 := fun h => by
    rw [knotForm_standardTubeMap, im_ofReal_mul, mul_eq_zero, or_iff_right hc.ne'] at h
    simp [pow_two] at h
    have him : v.im = tubeWidth * (w : ℂ).re := by simp [hv, meridianVec]
    rw [show v.re * v.im + v.im * v.re = 2 * v.re * v.im by ring, him] at h
    simpa [hre.ne', tubeWidth_pos.ne'] using h
  have hval : (w : ℂ).re = 0 → ‖v‖ = radius - tubeWidth * (w : ℂ).im := fun h => by
    have hvr : v = ((radius - tubeWidth * (w : ℂ).im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hv, meridianVec, h, sub_eq_add_neg]
    rw [hvr, ofReal_re] at hre
    rw [hvr, norm_real, Real.norm_of_nonneg hre.le]
  have him2 : (w : ℂ).re = 0 → (w : ℂ).im ^ 2 = 1 := fun h => by
    have := Circle.normSq_coe w
    rw [normSq_apply, h] at this
    linarith
  have hn : ‖firstCoord (standardTubeMap (1, v))‖ = (√(1 + normSq v))⁻¹ ∧
      ‖secondCoord (standardTubeMap (1, v))‖ = ‖v‖ * (√(1 + normSq v))⁻¹ := by
    simp [firstCoord_standardTubeMap, secondCoord_standardTubeMap, abs_of_pos hs,
      div_eq_mul_inv]
  refine ⟨fun h ⟨h1, _, h3⟩ => ?_, fun h ⟨h1, _, h3⟩ => ?_⟩ <;>
    rw [hn.1, hn.2, mul_le_mul_iff_left₀ (inv_pos.2 hs), hval (hwre h1)] at h3 <;>
    nlinarith [him2 (hwre h1), tubeWidth_pos]

lemma circlePart_firstCoord (s : Circle) (v : ℂ) :
    circlePart (firstCoord (standardTubeMap (s, v))) = s := by
  rw [firstCoord_standardTubeMap, div_eq_inv_mul, ← ofReal_inv, circlePart_ofReal_mul]
  exact inv_pos.2 (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (normSq_nonneg _)))

lemma circlePart_secondCoord (s : Circle) {v : ℂ} (hv : v ≠ 0) :
    circlePart (secondCoord (standardTubeMap (s, v))) = circlePart v := by
  rw [secondCoord_standardTubeMap, div_eq_inv_mul, ← ofReal_inv]
  conv_lhs => rw [← norm_mul_circlePart v, ← mul_assoc, ← ofReal_mul]
  exact circlePart_ofReal_mul (mul_pos (inv_pos.2 (Real.sqrt_pos.2
    (add_pos_of_pos_of_nonneg one_pos (normSq_nonneg _)))) (norm_pos_iff.2 hv)) _

lemma meridianVec_ne_zero (w : Circle) : meridianVec w ≠ 0 := fun h =>
  (re_meridianVec_pos w).ne' (by rw [h, zero_re])

/-- The base point, `τ (1, 1)`. -/
abbrev modelBase : Complement n := modelTorus n (1, 1)

theorem modelBase_mem : (modelBase n).1 ∈ innerSet n ∩ outerSet n :=
  ⟨(meridian_mem n 1).1 (by simp), (meridian_mem n 1).2 (by simp)⟩

/-- The angle of the base point above the axis. -/
def baseAngle : ℝ := (meridianVec 1).arg

lemma baseAngle_mem : baseAngle ∈ Ioo 0 π := by
  have him : 0 < (meridianVec 1).im := by simpa [meridianVec] using tubeWidth_pos
  exact ⟨(arg_nonneg_iff.2 him.le).lt_of_ne fun h => him.ne' (arg_eq_zero_iff.1 h.symm).2,
    arg_lt_pi_iff.2 (Or.inr him.ne')⟩

/-- The height of the arc back to the base point at time `t`. -/
def arcAngle (t : ℝ) : ℝ := (1 - t) * (π - baseAngle) + t * baseAngle

lemma arcAngle_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : arcAngle t ∈ Ioo 0 π :=
  (convex_Ioo 0 π) ⟨by linarith [baseAngle_mem.2], by linarith [baseAngle_mem.1]⟩ baseAngle_mem
    (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

lemma meridianVec_neg_one (w : Circle) (hw : (w : ℂ) = -1) :
    meridianVec w = conj (meridianVec 1) := by
  simp [meridianVec, hw]

/-- The arc back to the base point, where the tori meet. -/
def arcPoint (t : I) : SphereThree :=
  sectorPoint n (Circle.exp (π + π * t), ‖meridianVec 1‖, arcAngle t)

lemma arcPoint_mem (t : I) : arcPoint n t ∈ innerSet n ∩ outerSet n := by
  rw [← sectorPoint_image]
  exact mem_image_of_mem _ ⟨trivial, norm_pos_iff.2 fun h =>
    (re_meridianVec_pos 1).ne' (by rw [h, zero_re]), arcAngle_mem t.2⟩

lemma continuous_arcPoint : Continuous (arcPoint n) := by
  unfold arcPoint sectorPoint arcAngle
  exact continuous_standardTubeMap.comp (by fun_prop)

lemma val_exp_pi : ((Circle.exp π : Circle) : ℂ) = -1 := by
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]

lemma circle_exp_two_pi : Circle.exp (π + π) = 1 := by
  rw [← two_mul]; exact Circle.exp_two_pi

lemma circle_exp_pi_mul_self : Circle.exp π * Circle.exp π = 1 := by
  rw [← Circle.exp_add, circle_exp_two_pi]

lemma arcPoint_zero : arcPoint n 0 = (modelTorus n (1, Circle.exp π)).1 := by
  rw [val_modelTorus_one, arcPoint, sectorPoint, meridianVec_neg_one _ val_exp_pi]
  simp only [Icc.coe_zero, mul_zero, add_zero, arcAngle, sub_zero, one_mul, zero_mul]
  refine congrArg standardTubeMap (Prod.ext ?_ ?_)
  · rw [pow_two, ← Circle.exp_add, circle_exp_two_pi]
  · show (((Circle.exp π : Circle) : ℂ)) ^ (2 * n + 1) * _ = _
    rw [val_exp_pi, (odd_two_mul_add_one n).neg_one_pow, Circle.exp_sub, Circle.coe_div,
      val_exp_pi, baseAngle]
    conv_rhs => rw [← norm_mul_circlePart (meridianVec 1)]
    rw [circlePart, map_mul, conj_ofReal, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    ring

lemma arcPoint_one : arcPoint n 1 = (modelBase n).1 := by
  rw [val_modelTorus_one, arcPoint, sectorPoint]
  simp only [Icc.coe_one, mul_one, arcAngle, sub_self, zero_mul, zero_add, one_mul,
    circle_exp_two_pi]
  refine congrArg standardTubeMap (Prod.ext (one_pow 2) ?_)
  simp only [Circle.coe_one, one_pow, one_mul, baseAngle]
  exact norm_mul_circlePart _

/-- The meridian circle through the base point, in halves. -/
def meridianHalf (a : ℝ) : C(I, Complement n) :=
  (modelTorus n).comp ⟨fun t => (1, Circle.exp (a + π * t)), by fun_prop⟩

/-- The first half, from the base point to the opposite point. -/
def firstHalf : Path (modelBase n) (modelTorus n (1, Circle.exp π)) where
  toContinuousMap := meridianHalf n 0
  source' := by simp [meridianHalf]
  target' := by simp [meridianHalf]

/-- The second half, back to the base point. -/
def secondHalf : Path (modelTorus n (1, Circle.exp π)) (modelBase n) where
  toContinuousMap := meridianHalf n π
  source' := by simp [meridianHalf]
  target' := by simp [meridianHalf, circle_exp_pi_mul_self]

lemma firstHalf_mem (t : I) : (firstHalf n t).1 ∈ innerSet n := by
  refine (meridian_mem n (Circle.exp (0 + π * t))).1 ?_
  simp only [Circle.coe_exp, exp_ofReal_mul_I_im, zero_add]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := t.2.1; positivity)
    (by nlinarith [t.2.2, pi_pos])

lemma secondHalf_mem (t : I) : (secondHalf n t).1 ∈ outerSet n := by
  refine (meridian_mem n (Circle.exp (π + π * t))).2 ?_
  simp only [Circle.coe_exp, exp_ofReal_mul_I_im]
  rw [add_comm, Real.sin_add_pi]
  exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by have := t.2.1; positivity)
    (by nlinarith [t.2.2, pi_pos]))

/-- The arc as a path in the complement. -/
def backArc : Path (modelTorus n (1, Circle.exp π)) (modelBase n) where
  toFun t := ⟨arcPoint n t,
    (innerSet_union_outerSet n).subset (mem_union_left _ (arcPoint_mem n t).1)⟩
  continuous_toFun := (continuous_arcPoint n).subtype_mk _
  source' := Subtype.ext (arcPoint_zero n)
  target' := Subtype.ext (arcPoint_one n)

/-- The class of the closed up first half is `α`. -/
theorem class_firstHalf_backArc :
    FundamentalGroup.fromPath (.mk ((firstHalf n).trans (backArc n))) =
      innerGen (modelBase_mem n) := by
  have hmem : ∀ t, (((firstHalf n).trans (backArc n)) t).1 ∈ innerSet n := fun t => by
    rw [Path.trans_apply]; split_ifs
    exacts [firstHalf_mem n _, (arcPoint_mem n _).1]
  let l : Path (⟨(modelBase n).1, (modelBase_mem n).1⟩ : innerSet n) ⟨_, (modelBase_mem n).1⟩ :=
    { toFun := fun t => ⟨_, hmem t⟩
      continuous_toFun := (continuous_subtype_val.comp (Path.continuous _)).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let turn : Path (0 : ℝ) (2 * π) :=
    ⟨⟨fun t => 2 * π * t, by fun_prop⟩, by simp, by simp⟩
  have h1 : innerDegree _ (FundamentalGroup.fromPath (.mk l)) = Multiplicative.ofAdd 1 := by
    refine circleDegreeHom_of_lift _ ((Path.refl (0 : ℝ)).trans turn).toContinuousMap
      (fun t => ?_) (by simp)
    show Circle.exp (((Path.refl (0 : ℝ)).trans turn) t) =
      circlePart (firstCoord (((firstHalf n).trans (backArc n)) t).1)
    simp only [Path.trans_apply]
    split_ifs
    · rw [show (firstHalf n _).1 = _ from val_modelTorus_one n _, circlePart_firstCoord]
      simp
    · set s : ℝ := 2 * (t : ℝ) - 1
      show Circle.exp (2 * π * s) = circlePart (firstCoord (standardTubeMap
        (Circle.exp (π + π * s) ^ 2, _)))
      rw [circlePart_firstCoord, pow_two, ← Circle.exp_add,
        show π + π * s + (π + π * s) = 2 * π + 2 * π * s by ring, Circle.exp_add,
        Circle.exp_two_pi, one_mul]
  have h := map_innerIncl (modelBase_mem n) (FundamentalGroup.fromPath (.mk l))
  rw [h1, toAdd_ofAdd, zpow_one] at h
  exact (congrArg _ (Path.ext (funext fun t => rfl))).trans h

/-- The class of the closed up second half is `β ^ (-n)`. -/
theorem class_backArc_secondHalf :
    FundamentalGroup.fromPath (.mk ((backArc n).symm.trans (secondHalf n))) =
      (outerGen (modelBase_mem n) ^ n)⁻¹ := by
  have hmem : ∀ t, (((backArc n).symm.trans (secondHalf n)) t).1 ∈ outerSet n := fun t => by
    rw [Path.trans_apply]; split_ifs
    exacts [(arcPoint_mem n _).2, secondHalf_mem n _]
  let l : Path (⟨(modelBase n).1, (modelBase_mem n).2⟩ : outerSet n) ⟨_, (modelBase_mem n).2⟩ :=
    { toFun := fun t => ⟨_, hmem t⟩
      continuous_toFun := (continuous_subtype_val.comp (Path.continuous _)).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let A : ℝ → ℝ := fun t => (2 * n + 1) * (π + π * t) + arcAngle t
  have harg : Continuous fun t : I => (meridianVec (Circle.exp (π + π * t))).arg :=
    continuous_iff_continuousAt.2 fun t =>
      (continuousAt_arg (mem_slitPlane_iff.2 (Or.inl (re_meridianVec_pos _)))).comp
        (f := fun s : I => meridianVec (Circle.exp (π + π * s)))
        (by unfold meridianVec; fun_prop)
  have hconj : (meridianVec (Circle.exp π)).arg = -baseAngle := by
    rw [meridianVec_neg_one _ val_exp_pi, arg_conj,
      if_neg (show (meridianVec 1).arg ≠ π from baseAngle_mem.2.ne)]
    rfl
  let back : Path (A 1) (A 0) :=
    ⟨⟨fun t => A (1 - t), by simp only [A, arcAngle]; fun_prop⟩, by simp, by simp⟩
  let half : Path (A 0) (A 0 + baseAngle + baseAngle) :=
    ⟨⟨fun t => A 0 + baseAngle + (meridianVec (Circle.exp (π + π * t))).arg,
        continuous_const.add harg⟩,
      by simp [hconj], by simp [circle_exp_pi_mul_self, baseAngle]⟩
  have h1 : outerDegree _ (FundamentalGroup.fromPath (.mk l)) =
      Multiplicative.ofAdd (-(n : ℤ)) := by
    refine circleDegreeHom_of_lift _ (back.trans half).toContinuousMap (fun t => ?_) ?_
    · show Circle.exp ((back.trans half) t) =
        circlePart (secondCoord (((backArc n).symm.trans (secondHalf n)) t).1)
      simp only [Path.trans_apply]
      split_ifs
      · set s : ℝ := 1 - 2 * (t : ℝ)
        show Circle.exp (A s) = circlePart (secondCoord (sectorPoint n
          (Circle.exp (π + π * s), ‖meridianVec 1‖, arcAngle s)))
        rw [sectorPoint, circlePart_secondCoord _ (mul_ne_zero (pow_ne_zero _ (Circle.coe_ne_zero _))
            (mul_ne_zero (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (meridianVec_ne_zero 1)))
              (Circle.coe_ne_zero _))), mul_left_comm, ← Circle.coe_pow, ← Circle.coe_mul,
          circlePart_ofReal_mul (norm_pos_iff.2 (meridianVec_ne_zero 1)), ← Circle.exp_nsmul,
          ← Circle.exp_add, nsmul_eq_mul]
        simp [A]
      · rw [show (secondHalf n _).1 = _ from val_modelTorus_one n _]
        set s : ℝ := 2 * (t : ℝ) - 1
        show Circle.exp (A 0 + baseAngle + (meridianVec (Circle.exp (π + π * s))).arg) =
          circlePart (secondCoord (standardTubeMap (1, meridianVec (Circle.exp (π + π * s)))))
        rw [circlePart_secondCoord _ (meridianVec_ne_zero _), Circle.exp_add,
          show A 0 + baseAngle = ((n + 1 : ℤ) : ℝ) * (2 * π) by simp [A, arcAngle]; ring,
          Circle.exp_int_mul_two_pi, one_mul]
        rfl
    · simp [A, arcAngle]; ring
  have h := map_outerIncl (modelBase_mem n) (FundamentalGroup.fromPath (.mk l))
  rw [h1, toAdd_ofAdd, zpow_neg, zpow_natCast] at h
  exact (congrArg _ (Path.ext (funext fun t => rfl))).trans h

/-- The meridian through the base point is `β ^ (-n) α`. -/
theorem meridianClass_eq :
    FundamentalGroup.mapOfEq (modelTorus n) rfl (torusBaseClass 1 0) =
      (outerGen (modelBase_mem n) ^ n)⁻¹ * innerGen (modelBase_mem n) := by
  have hγ : (modelTorus n).comp (torusCurve 1 0) 1 = modelBase n := by simp [torusCurve]
  rw [torusBaseClass, mapOfEq_comp _ _ _ _ hγ]
  erw [mapOfEq_fromPath]
  rw [
    ← class_firstHalf_backArc, ← class_backArc_secondHalf]
  have h : ((circlePath.map ((modelTorus n).comp (torusCurve 1 0)).continuous).cast hγ.symm
      hγ.symm) = (firstHalf n).trans (secondHalf n) := Path.ext (funext fun t => by
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs <;>
      simp [circlePath, torusCurve, firstHalf, secondHalf, meridianHalf] <;> ring_nf
    rw [← Circle.exp_add, add_neg_cancel_left])
  rw [h]
  show _ = FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk _).trans
    (Path.Homotopic.Quotient.mk _))
  refine congrArg _ ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (.mk (backArc n)),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- The orbit through the base point has class `α ^ 2`. -/
theorem orbitClass_eq :
    FundamentalGroup.mapOfEq (modelTorus n) rfl (torusBaseClass (4 * n + 2 : ℕ) 1) =
      innerGen (modelBase_mem n) ^ 2 := by
  rw [← mapOfEq_orbit (modelBase_mem n), torusBaseClass,
    mapOfEq_comp _ _ _ _ (by simp [torusCurve, show ((1, 1) : Torus) = 1 from rfl])]
  refine mapOfEq_congr (ContinuousMap.ext fun u => Subtype.ext ?_) _ _ _
  show modelTube n (SolidTorus.boundaryMap (u ^ (1 : ℤ), u ^ ((4 * n + 2 : ℕ) : ℤ))) = _
  rw [zpow_one, zpow_natCast, modelTube_orbit]
  rfl

end Canon.TwoStrandTorusKnot

end
