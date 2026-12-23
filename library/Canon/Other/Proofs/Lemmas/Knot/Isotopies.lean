import Canon.Other.Proofs.Knot.Link.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Order.IntermediateValue

/-!
# Translations, local rotations and orientation

Explicit ambient isotopies of space, and the fact that the final map of an ambient isotopy
cannot be a reflection.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- The isotopy that slides space along a vector. -/
def AmbientIsotopy.translation (v : EuclideanSpace ℝ (Fin 3)) : AmbientIsotopy where
  toFun t x := x + t • v
  invFun t x := x - t • v
  smooth := contDiff_snd.add (contDiff_fst.smul contDiff_const)
  smooth_inv := contDiff_snd.sub (contDiff_fst.smul contDiff_const)
  left_inv _ _ := add_sub_cancel_right _ _
  right_inv _ _ := sub_add_cancel _ _
  map_zero _ := by simp

/-- The rotation by `a` about the first coordinate axis. -/
def rotateFirstAxis (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, Real.cos a * q 1 - Real.sin a * q 2, Real.sin a * q 1 + Real.cos a * q 2]

lemma rotateFirstAxis_neg (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    rotateFirstAxis (-a) (rotateFirstAxis a q) = q := by
  have h := Real.sin_sq_add_cos_sq a
  ext i; fin_cases i <;> simp [rotateFirstAxis]
  · linear_combination q 1 * h
  · linear_combination q 2 * h

lemma norm_rotateFirstAxis (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    ‖rotateFirstAxis a q‖ ^ 2 = ‖q‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, rotateFirstAxis]
  linear_combination (q 1 ^ 2 + q 2 ^ 2) * Real.sin_sq_add_cos_sq a

/-- Space turned about an axis parallel to the first one through `c`, each sphere round `c` by
its own angle. -/
def twistMap (c : EuclideanSpace ℝ (Fin 3)) (θ : ℝ → ℝ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  c + rotateFirstAxis (t * θ (‖p - c‖ ^ 2)) (p - c)

lemma twistMap_neg (c : EuclideanSpace ℝ (Fin 3)) (θ : ℝ → ℝ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : twistMap c θ (-t) (twistMap c θ t p) = p := by
  simp [twistMap, norm_rotateFirstAxis, neg_mul, rotateFirstAxis_neg]

lemma contDiff_twistMap (c : EuclideanSpace ℝ (Fin 3)) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (Function.uncurry (twistMap c θ)) := by
  have hq : ContDiff ℝ ∞ fun x : ℝ × EuclideanSpace ℝ (Fin 3) => x.2 - c :=
    contDiff_snd.sub contDiff_const
  have ha : ContDiff ℝ ∞ fun x : ℝ × EuclideanSpace ℝ (Fin 3) => x.1 * θ (‖x.2 - c‖ ^ 2) :=
    contDiff_fst.mul (hθ.comp (hq.norm_sq ℝ))
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun x : ℝ × EuclideanSpace ℝ (Fin 3) => (x.2 - c) j :=
    fun j => (contDiff_euclidean.1 hq) j
  refine contDiff_const.add (contDiff_euclidean.2 fun j => ?_)
  fin_cases j
  · simpa [rotateFirstAxis] using hc 0
  · simpa [rotateFirstAxis] using (ha.cos.mul (hc 1)).sub (ha.sin.mul (hc 2))
  · simpa [rotateFirstAxis] using (ha.sin.mul (hc 1)).add (ha.cos.mul (hc 2))

/-- The isotopy that turns the spheres round `c` by the angles `θ`. -/
def AmbientIsotopy.twist (c : EuclideanSpace ℝ (Fin 3)) (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) :
    AmbientIsotopy where
  toFun := twistMap c θ
  invFun t := twistMap c θ (-t)
  smooth := contDiff_twistMap c hθ
  smooth_inv := (contDiff_twistMap c hθ).comp (contDiff_fst.neg.prodMk contDiff_snd)
  left_inv := twistMap_neg c θ
  right_inv t x := by simpa using twistMap_neg c θ (-t) x
  map_zero x := by
    ext i; fin_cases i <;> simp [twistMap, rotateFirstAxis]

/-- Half a turn near zero and none from radius two onwards. -/
def halfTurnProfile (r : ℝ) : ℝ := Real.pi * Real.smoothTransition (3 - r)

lemma contDiff_halfTurnProfile : ContDiff ℝ ∞ halfTurnProfile :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

lemma AmbientIsotopy.det_fderiv_pos (ψ : AmbientIsotopy) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : 0 < (fderiv ℝ (ψ.toFun t) x).det := by
  have hs : ∀ {F : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ ∞ (Function.uncurry F) → ∀ s, ContDiff ℝ ∞ (F s) :=
    fun hF s => hF.comp (contDiff_prodMk_right s)
  have hne : ∀ s, (fderiv ℝ (ψ.toFun s) x).det ≠ 0 := by
    intro s h0
    have h1 := ((hs ψ.smooth_inv s).differentiable (by simp) (ψ.toFun s x)).hasFDerivAt.comp x
      ((hs ψ.smooth s).differentiable (by simp) x).hasFDerivAt
    rw [show ψ.invFun s ∘ ψ.toFun s = id from funext (ψ.left_inv s)] at h1
    have h2 := congrArg ContinuousLinearMap.det (h1.unique (hasFDerivAt_id x))
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] at h2
    simp only [ContinuousLinearMap.det] at h0
    rw [h0, mul_zero] at h2
    exact zero_ne_one (h2.trans LinearMap.det_id)
  have hcont : Continuous fun s => (fderiv ℝ (ψ.toFun s) x).det :=
    ContinuousLinearMap.continuous_det.comp
      (ContDiff.continuous (𝕜 := ℝ) (n := ∞) (ψ.smooth.fderiv contDiff_const (by simp)))
  have h0 : (fderiv ℝ (ψ.toFun 0) x).det = 1 := by
    rw [show ψ.toFun 0 = id from funext ψ.map_zero, fderiv_id]
    exact LinearMap.det_id
  by_contra h
  obtain ⟨s, hs0⟩ := intermediate_value_univ t 0 hcont
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨not_lt.1 h, by rw [h0]; exact zero_le_one⟩)
  exact hne s hs0

end Canon
