/-
The collapse of the circle onto an arc and the cocycle of the collapse.
-/
import Canon.Lemmas.Duality.Oriented.EndExtension
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.TopologicalTheories.Rank.Linking.LoopCocycle
import Canon.Lemmas.GordonLitherland.Branched.CupNormalisationWinding
import Canon.Lemmas.Knot.HalfSolvable.Slice.BoundaryModel
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Nondegenerate

/-!
# The collapse of the circle and its cocycle

The arc of the points `exp (i arctan s)`, `|s| ≤ 1`, is collapsed to `1` by a map `q` of degree
one.  The winding cochain about `0`, pulled back by `q`, is a cocycle with values in the infinite
cyclic group; on the simplices that avoid `1` it is the coboundary of the level that is `1` below
and `0` above.

## Main definitions and results

* `FarTopology.Rank.Base.collapse`: the map `q`.
* `FarTopology.Rank.Base.collapse_homotopic_id`: it has degree one.
* `FarTopology.Rank.Base.circleCochain`, `FarTopology.Rank.Base.collapseCochain`: the winding
  cocycle and its pull back by the collapse.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology SingularSimplex
open Knot.SliceBoundary (arcPoint)
open Knot.GordonLitherland TopManifold TopManifold.IsEquivariantL2Signature
open TopologicalFour.InfiniteRank (pullCochain)

noncomputable section

namespace FarTopology.Rank.Base

/-- The circle point `z` with its height squeezed to zero over the arc `re z ≥ 1/√2`. -/
def squeezedPoint (z : Circle) : ℂ :=
  ⟨(z : ℂ).re, (z : ℂ).im * max 0 (1 / √2 - (z : ℂ).re)⟩

/-- The squeezed point stays off the origin. -/
theorem squeezedPoint_ne_zero (z : Circle) : squeezedPoint z ≠ 0 := by
  intro h
  obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
  simp only [squeezedPoint, Complex.zero_re, Complex.zero_im] at h1 h2
  rw [h1, sub_zero, max_eq_right (by positivity)] at h2
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, h1] at hn
  nlinarith [(mul_eq_zero.1 h2).resolve_right (by positivity)]

/-- The squeezed point depends continuously on the point. -/
theorem continuous_squeezedPoint : Continuous squeezedPoint := by
  have : Continuous fun z : Circle =>
      Complex.equivRealProdCLM.symm ((z : ℂ).re, (z : ℂ).im * max 0 (1 / √2 - (z : ℂ).re)) := by
    fun_prop
  refine this.congr fun z => Complex.equivRealProdCLM.injective ?_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- A unit complex number as a point of the circle. -/
def toUnit (u : ℂ) (hu : u ≠ 0) : Circle :=
  ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)])⟩

/-- **The collapse**: a map of the circle that is `1` on the arc `re z ≥ 1/√2`. -/
def collapse : C(Circle, Circle) where
  toFun z := toUnit (squeezedPoint z) (squeezedPoint_ne_zero z)
  continuous_toFun := Continuous.subtype_mk
    ((continuous_squeezedPoint.norm.inv₀ fun z =>
      norm_ne_zero_iff.2 (squeezedPoint_ne_zero z)).smul continuous_squeezedPoint) _

/-- The value of the collapse in the plane. -/
theorem coe_collapse (z : Circle) :
    (collapse z : ℂ) = ‖squeezedPoint z‖⁻¹ • squeezedPoint z :=
  rfl

/-- The collapse is `1` on the arc. -/
theorem collapse_eq_one {z : Circle} (hz : 1 / √2 ≤ (z : ℂ).re) : collapse z = 1 := by
  have hre : 0 < (z : ℂ).re := lt_of_lt_of_le (by positivity) hz
  have h : squeezedPoint z = ((z : ℂ).re : ℂ) := Complex.ext rfl (by
    rw [Complex.ofReal_im, squeezedPoint, max_eq_left (sub_nonpos.2 hz), mul_zero])
  refine Circle.ext ?_
  rw [coe_collapse, h, Complex.norm_real, Real.norm_of_nonneg hre.le, Complex.real_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hre.ne', Complex.ofReal_one, Circle.coe_one]

/-- The collapse is `1` at the points of the band. -/
theorem collapse_arcPoint {s : ℝ} (hs : |s| ≤ 1) : collapse (arcPoint s) = 1 :=
  collapse_eq_one (Knot.SliceBoundary.re_arcPoint_ge ⟨s, abs_le.1 hs⟩)

/-- **The collapse has degree one.** -/
theorem collapse_homotopic_id : collapse.Homotopic (ContinuousMap.id Circle) := by
  let V : unitInterval × Circle → ℂ := fun p =>
    (1 - (p.1 : ℝ)) • squeezedPoint p.2 + (p.1 : ℝ) • (p.2 : ℂ)
  have hV : ∀ p, V p ≠ 0 := by
    rintro ⟨t, z⟩ h
    obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
    simp [V, squeezedPoint] at h1 h2
    have hre : (z : ℂ).re = 0 := by linear_combination h1
    have hmax : max 0 ((√2)⁻¹ - (z : ℂ).re) = (√2)⁻¹ := by
      rw [hre, sub_zero, max_eq_right (by positivity)]
    rw [hmax] at h2
    have h3 : (z : ℂ).im * ((1 - (t : ℝ)) * (√2)⁻¹ + t) = 0 := by linarith
    have hpos : 0 < (1 - (t : ℝ)) * (√2)⁻¹ + (t : ℝ) := by
      have hc : (0 : ℝ) < (√2)⁻¹ := by positivity
      rcases eq_or_lt_of_le t.2.1 with h | h
      · rw [← h]
        simp [hc]
      · nlinarith [t.2.2]
    have hn := Circle.normSq_coe z
    rw [Complex.normSq_apply, hre, (mul_eq_zero.1 h3).resolve_right hpos.ne'] at hn
    norm_num at hn
  have hc : Continuous V := by
    have := continuous_squeezedPoint
    fun_prop
  exact ⟨{
    toFun := fun p => toUnit (V p) (hV p)
    continuous_toFun := Continuous.subtype_mk
      ((hc.norm.inv₀ fun p => norm_ne_zero_iff.2 (hV p)).smul hc) _
    map_zero_left := fun z => Circle.ext (by simp [toUnit, V, coe_collapse])
    map_one_left := fun z => Circle.ext (by simp [toUnit, V, Circle.norm_coe]) }⟩

/-- The inclusion of the circle in the plane. -/
def circlePlane : C(Circle, ℂ) := ⟨fun z => (z : ℂ), continuous_subtype_val⟩

/-- The collapse as a map into the plane. -/
def collapsePlane : C(Circle, ℂ) := circlePlane.comp collapse

/-- The winding about the origin, as a cochain of the circle. -/
def circleCochain : singularCochain Circle (Multiplicative ℤ) 1 := fun σ =>
  Multiplicative.ofAdd (pullCochain circlePlane (argCochain 0) σ)

/-- **The cocycle of the collapse**: the winding about the origin after collapsing. -/
def collapseCochain : singularCochain Circle (Multiplicative ℤ) 1 :=
  pullCochain collapse circleCochain

/-- The winding cochain of the circle is a cocycle. -/
theorem isGroupCocycle_circleCochain : IsGroupCocycle circleCochain := by
  refine Rho.isGroupCocycle_of_isCocycle fun s => ?_
  have h : singularCoboundary ℤ Circle ℤ 1 (pullCochain circlePlane (argCochain 0)) s = 0 :=
    isVanishingOn_coboundary_argCochain 0
      ((TopCat.toSSet.map (TopCat.ofHom circlePlane)).app (op ⦋2⦌) s) fun t => by
        rw [toMap_toSSet_map]
        exact Circle.coe_ne_zero _
  rw [singularCoboundary_apply, Fin.sum_univ_three] at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq, one_smul,
    neg_one_smul] at h
  simp only [circleCochain, ← ofAdd_add]
  exact congrArg _ (by linarith)

/-- The cocycle of the collapse is a cocycle. -/
theorem isGroupCocycle_collapseCochain : IsGroupCocycle collapseCochain := fun σ =>
  isGroupCocycle_circleCochain ((TopCat.toSSet.map (TopCat.ofHom collapse)).app (op ⦋2⦌) σ)

/-- The level of a point: one below the axis and zero on and above it. -/
def level (z : Circle) : ℤ := if (z : ℂ).im < 0 then 1 else 0

/-- The level is zero above. -/
theorem level_exp_of_pos {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi) : level (Circle.exp t) = 0 := by
  rw [level, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, if_neg
    (not_lt.2 (Real.sin_pos_of_pos_of_lt_pi h0 h1).le)]

/-- The level is one below. -/
theorem level_exp_of_neg {t : ℝ} (h0 : t < 0) (h1 : -Real.pi < t) : level (Circle.exp t) = 1 := by
  rw [level, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, if_pos
    (Real.sin_neg_of_neg_of_neg_pi_lt h0 h1)]

/-- The level above the middle of the band. -/
theorem level_arcPoint_of_pos {s : ℝ} (hs : 0 < s) : level (arcPoint s) = 0 :=
  level_exp_of_pos (by simpa using Real.arctan_strictMono hs)
    ((Real.arctan_lt_pi_div_two s).trans (by linarith [Real.pi_pos]))

/-- The level below the middle of the band. -/
theorem level_arcPoint_of_neg {s : ℝ} (hs : s < 0) : level (arcPoint s) = 1 :=
  level_exp_of_neg (by simpa using Real.arctan_strictMono hs)
    (lt_trans (by linarith [Real.pi_pos]) (Real.neg_pi_div_two_lt_arctan s))

/-- The angle of the collapse, continued across the cut. -/
def collapseAngle (z : Circle) : ℝ := Complex.arg (collapse z : ℂ) + 2 * Real.pi * level z

/-- The angle of the collapse is continuous off `1`. -/
theorem continuousOn_collapseAngle : ContinuousOn collapseAngle {1}ᶜ := by
  intro z (hz : z ≠ 1)
  refine ContinuousAt.continuousWithinAt ?_
  have hq : Continuous fun w : Circle => (collapse w : ℂ) :=
    continuous_subtype_val.comp collapse.continuous
  have him : ∀ w : Circle, (collapse w : ℂ).im =
      ‖squeezedPoint w‖⁻¹ * ((w : ℂ).im * max 0 (1 / √2 - (w : ℂ).re)) := fun w => by
    rw [coe_collapse, Complex.smul_im]
    rfl
  have hre : ∀ w : Circle, (collapse w : ℂ).re = ‖squeezedPoint w‖⁻¹ * (w : ℂ).re := fun w => by
    rw [coe_collapse, Complex.smul_re]
    rfl
  have hpos : ∀ w : Circle, 0 < ‖squeezedPoint w‖⁻¹ := fun w =>
    inv_pos.2 (norm_pos_iff.2 (squeezedPoint_ne_zero w))
  by_cases hz0 : (z : ℂ).im = 0
  · -- the point `-1`
    have hzre : (z : ℂ).re < 0 := by
      have hn := Circle.normSq_coe z
      rw [Complex.normSq_apply, hz0] at hn
      rcases mul_self_eq_one_iff.1 (show (z : ℂ).re * (z : ℂ).re = 1 by linarith) with h | h
      · exact absurd (Circle.ext (Complex.ext (by simpa using h) (by simpa using hz0))) hz
      · linarith
    have hev : ∀ᶠ w : Circle in nhds z, (w : ℂ).re < 0 :=
      (show Continuous fun w : Circle => (w : ℂ).re by fun_prop).continuousAt.eventually_lt
        continuousAt_const hzre
    have hg : ContinuousAt (fun w => Complex.arg (-(collapse w : ℂ)) + Real.pi) z :=
      ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (by
        rw [Complex.neg_re, hre]
        nlinarith [hpos z])))).comp (f := fun w => -(collapse w : ℂ)) hq.neg.continuousAt).add
          continuousAt_const
    refine hg.congr ?_
    filter_upwards [hev] with w hw
    have hm : (0 : ℝ) < max 0 (1 / √2 - (w : ℂ).re) :=
      lt_max_of_lt_right (by linarith [show (0 : ℝ) < 1 / √2 by positivity])
    rw [collapseAngle, level]
    rcases lt_trichotomy (w : ℂ).im 0 with h | h | h
    · have hi : (collapse w : ℂ).im < 0 := by
        rw [him]
        exact mul_neg_of_pos_of_neg (hpos w) (mul_neg_of_neg_of_pos h hm)
      rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hi, if_pos h]
      push_cast
      ring
    · have hi : (collapse w : ℂ).im = 0 := by rw [him, h]; ring
      have hr : (collapse w : ℂ).re < 0 := by
        rw [hre]
        exact mul_neg_of_pos_of_neg (hpos w) hw
      rw [if_neg (by linarith), Complex.arg_eq_pi_iff.2 ⟨hr, hi⟩,
        Complex.arg_eq_zero_iff.2 ⟨(by rw [Complex.neg_re]; linarith),
          (by rw [Complex.neg_im, hi, neg_zero])⟩]
      push_cast
      ring
    · have hi : 0 < (collapse w : ℂ).im := by
        rw [him]
        exact mul_pos (hpos w) (mul_pos h hm)
      rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hi, if_neg (by linarith)]
      push_cast
      ring
  · -- away from the axis the level is constant
    have hslit : (collapse z : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      rcases le_or_gt (1 / √2) (z : ℂ).re with h | h
      · exact Or.inl (by rw [hre]; exact mul_pos (hpos z) (lt_of_lt_of_le (by positivity) h))
      · exact Or.inr (by
          rw [him]
          exact mul_ne_zero (hpos z).ne' (mul_ne_zero hz0 (lt_max_of_lt_right (by linarith)).ne'))
    have hlev : ∀ᶠ w in nhds z, level w = level z := by
      have hc : Continuous fun w : Circle => (w : ℂ).im := by fun_prop
      rcases lt_or_gt_of_ne hz0 with h | h
      · filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with w hw
        rw [level, level, if_pos hw, if_pos h]
      · filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h] with w hw
        rw [level, level, if_neg (not_lt.2 hw.le), if_neg (not_lt.2 h.le)]
    refine ((((Complex.continuousAt_arg hslit).comp (f := fun w => (collapse w : ℂ))
      hq.continuousAt).add (continuousAt_const (y := 2 * Real.pi * level z)))).congr ?_
    filter_upwards [hlev] with w hw
    rw [collapseAngle, hw]
    rfl

variable {X : Type} [TopologicalSpace X] (f : C(X, Circle))

/-- Off `1` the cocycle of the collapse is the change of the level. -/
theorem pullCochain_collapseCochain {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌}
    (hσ : ∀ t, f (toMap σ t) ≠ 1) :
    pullCochain f collapseCochain σ = Multiplicative.ofAdd
      (level (f (toMap σ (stdSimplex.vertex 1))) - level (f (toMap σ (stdSimplex.vertex 0)))) := by
  show Multiplicative.ofAdd (pullCochain (collapsePlane.comp f) (argCochain 0) σ) = _
  congr 1
  let Φ : X → AddCircle (2 * Real.pi) := fun x => angleOf (collapsePlane (f x) - 0)
  have hval : pullCochain (collapsePlane.comp f) (argCochain 0) σ =
      AddCircle.windingCochain Φ angleSection (ofPath (edgePath σ)) := by
    conv_lhs => rw [← ofPath_edgePath σ]
    show argCochain 0 ((TopCat.toSSet.map (TopCat.ofHom (collapsePlane.comp f))).app _
      (ofPath (edgePath σ))) = _
    rw [SingularSimplex.toSSet_map_ofPath, argCochain, AddCircle.windingCochain_ofPath,
      AddCircle.windingCochain_ofPath]
    rfl
  have hΦ : Continuous Φ := continuous_iff_continuousAt.2 fun x => by
    refine (continuousAt_angleOf ?_).comp (f := fun x => collapsePlane (f x) - 0)
      ((collapsePlane.continuous.comp f.continuous).sub continuous_const).continuousAt
    rw [sub_zero]
    exact Circle.coe_ne_zero _
  have h := AddCircle.mul_windingCochain_ofPath_eq_of_lift (Φ := Φ) (D := f ⁻¹' {1}ᶜ)
    Real.two_pi_pos.ne' coe_angleSection (θ := fun x => collapseAngle (f x))
    (continuousOn_collapseAngle.comp f.continuous.continuousOn fun x hx => hx)
    (fun x _ => by
      show ((Complex.arg _ + 2 * Real.pi * level (f x) : ℝ) : AddCircle (2 * Real.pi)) = Φ x
      rw [mul_comm (2 * Real.pi), ← zsmul_eq_mul, AddCircle.coe_add, AddCircle.coe_zsmul,
        AddCircle.coe_period, smul_zero, add_zero]
      simp only [Φ, angleOf, sub_zero]
      rfl)
    hΦ.continuousOn (edgePath σ) fun t => hσ _
  simp only [Φ, angleSection_angleOf] at h
  rw [hval]
  refine Int.cast_injective (α := ℝ) (mul_left_cancel₀ Real.two_pi_pos.ne' (h.trans ?_))
  have hcp : ∀ z : Circle, collapsePlane z = (collapse z : ℂ) := fun _ => rfl
  simp only [collapseAngle, hcp, sub_zero]
  push_cast
  ring

/-- The cocycle is trivial where the collapse is constant. -/
theorem pullCochain_collapseCochain_eq_one {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌}
    (hσ : ∀ t, collapse (f (toMap σ t)) = 1) : pullCochain f collapseCochain σ = 1 := by
  show Multiplicative.ofAdd (argCochain 0 ((TopCat.toSSet.map
    (TopCat.ofHom (collapsePlane.comp f))).app (op ⦋1⦌) σ)) = 1
  rw [← ofPath_edgePath σ, SingularSimplex.toSSet_map_ofPath, argCochain]
  rw [AddCircle.windingCochain_ofPath_eq_zero Real.two_pi_pos.ne' coe_angleSection
    (D := Complex.slitPlane)]
  · rfl
  · simp only [angleSection_angleOf, sub_zero]
    exact fun z hz => (Complex.continuousAt_arg hz).continuousWithinAt
  · simp only [sub_zero]
    exact fun z hz => (continuousAt_angleOf (Complex.slitPlane_ne_zero hz)).continuousWithinAt
  · intro t
    show (collapse (f ((edgePath σ) t)) : ℂ) ∈ Complex.slitPlane
    rw [show collapse (f ((edgePath σ) t)) = 1 from hσ _, Circle.coe_one]
    exact Complex.one_mem_slitPlane

end FarTopology.Rank.Base

end
