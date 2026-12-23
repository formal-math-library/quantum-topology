/-
Axis parallel boxes of aspect two to one to one in the thickened plane, for the value of skein
relations over the square.
-/
import Canon.Lemmas.RibbonGraph.Surface.SqueezedDrawing
import Canon.Lemmas.RibbonGraph.Surface.Category

/-!
# Affine boxes

The affine box of centre `c` and size `s` sends the cube to the axis parallel box with centre `c`
and sides `2 * s`, `s` and `s`. Its composites with homotheties are again affine boxes, and a
cube with an affine box for a chart sees a map of the square as upward exactly when it is.

## Main definitions

* `RibbonGraphB.affineBox`

## Main statements

* `RibbonGraphB.affineBox_injective`
* `RibbonGraphB.affineBox_comp_homothetyMap`
-/

open Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace RibbonGraphB

/-- The affine map of the cube onto the box with centre `c` and sides `2 * s`, `s`, `s`. -/
def affineBox (c : (ℝ × ℝ) × ℝ) (s : ℝ) (x : ℝ × ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((c.1.1 + 2 * s * (x.1 - 1 / 2), c.1.2 + s * (x.2.1 - 1 / 2)), c.2 + s * (x.2.2 - 1 / 2))

variable {c : (ℝ × ℝ) × ℝ} {s : ℝ}

/-- An affine box is smooth in coordinates. -/
theorem contDiff_affineBox (c : (ℝ × ℝ) × ℝ) (s : ℝ) : ContDiff ℝ ∞ (affineBox c s) := by
  unfold affineBox
  fun_prop

/-- The differential of an affine box. -/
theorem spaceDeriv_affineBox (c : (ℝ × ℝ) × ℝ) (s : ℝ) (x v : ℝ × ℝ × ℝ) :
    spaceDeriv (affineBox c s) x v = (2 * s * v.1, s * v.2.1, s * v.2.2) := by
  set f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x =>
    (c.1.1 + 2 * s * (x.1 - 1 / 2), c.1.2 + s * (x.2.1 - 1 / 2), c.2 + s * (x.2.2 - 1 / 2))
    with hf
  have hd : HasFDerivAt f
      (((2 * s) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((s • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (s • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) x :=
    (((hasFDerivAt_fst.sub_const _).const_mul (2 * s)).const_add _).prodMk
      (((((hasFDerivAt_fst (p := x.2)).comp x hasFDerivAt_snd).sub_const _).const_mul s).const_add _
        |>.prodMk (((((hasFDerivAt_snd (p := x.2)).comp x hasFDerivAt_snd).sub_const _).const_mul
          s).const_add _))
  show spaceDeriv (M := ℝ × ℝ) (fun y => (((f y).1, (f y).2.1), (f y).2.2)) x v = _
  rw [spaceDeriv_plane hd.differentiableAt, hd.fderiv]
  rfl

/-- The covector of the height along an affine box. -/
theorem heightCovector_affineBox (c : (ℝ × ℝ) × ℝ) (s : ℝ) (x : ℝ × ℝ × ℝ) :
    heightCovector (affineBox c s) x = (0, 0, s) := by
  have h : ∀ v : ℝ × ℝ × ℝ, fderiv ℝ (fun y => (affineBox c s y).2) x v = s * v.2.2 := fun v => by
    have := congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) (spaceDeriv_affineBox c s x v)
    simpa [spaceDeriv] using this
  simp [heightCovector, h]

/-- A positive affine box is injective. -/
theorem affineBox_injective (hs : 0 < s) : Function.Injective (affineBox c s) := fun x y h => by
  simp only [affineBox, Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, sub_left_inj, hs.ne',
    or_false, (mul_pos two_pos hs).ne'] at h
  exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)

/-- An affine box after a homothety is an affine box. -/
theorem affineBox_comp_homothetyMap (c : (ℝ × ℝ) × ℝ) (s : ℝ) (x₀ : ℝ × ℝ × ℝ) (sf : ℝ) :
    affineBox c s ∘ homothetyMap x₀ sf =
      affineBox ((c.1.1 + 2 * s * (sf * (x₀.1 - 1 / 2)), c.1.2 + s * (sf * (x₀.2.1 - 1 / 2))),
        c.2 + s * (sf * (x₀.2.2 - 1 / 2))) (s * (1 - sf)) := by
  funext x
  simp only [affineBox, homothetyMap, Function.comp_apply, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ext <;> ring

end RibbonGraphB

end
