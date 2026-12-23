/-
The inequalities of the squared velocity of a solution in moving frames.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathComponents
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBochner
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingMeanValue
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.WeightedEnergy

/-!
# The squared velocity of a solution in moving frames

A bounded path of frames is comparable to a fixed one.  At the times of the equation of a path of
frames and gradients the velocity in the moving frame is coclosed and solves the first order
system with the defect, so its squared norm, with the squared defect as error, satisfies the
inequalities from which the weighted estimates start, with one constant for all solutions.

## Main results

* `FarTopology.InstantonClosed.IsFramePathBounded.isFrameComparable`: bounded paths of frames.
* `FarTopology.InstantonClosed.exists_isFrameBochnerFamily_moving`: the family of a solution.
* `FarTopology.InstantonClosed.isMovingSolutionOn_pathMatrix`: solutions in fixed components.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o}

/-- A bounded path of frames is comparable to the fixed frame at all times. -/
theorem IsFramePathBounded.isFrameComparable {C₀ : ℝ} (hC : 0 ≤ C₀)
    (hF : IsFramePathBounded e F C₀) (S : Set ℝ) :
    IsFrameComparable e F (1 + C₀ + 6 * C₀ ^ 3 + 9 * C₀ ^ 2) S := by
  set R := 1 + C₀ + 6 * C₀ ^ 3 + 9 * C₀ ^ 2
  have hR : 1 ≤ R := by simp only [R]; nlinarith [pow_nonneg hC 3, sq_nonneg C₀]
  have hdet : ∀ T : Matrix (Fin 3) (Fin 3) ℝ, (∀ a b, |T a b| ≤ C₀) → |T.det| ≤ 6 * C₀ ^ 3 :=
    fun T hT => by
      have h : ∀ a b c i j k, |T a i * T b j * T c k| ≤ C₀ ^ 3 := fun a b c i j k => by
        rw [abs_mul, abs_mul, show C₀ ^ 3 = C₀ * C₀ * C₀ by ring]
        gcongr
        exacts [hT a i, hT b j, hT c k]
      rw [Matrix.det_fin_three, abs_le]
      obtain ⟨a1, a2⟩ := abs_le.1 (h 0 1 2 0 1 2)
      obtain ⟨b1, b2⟩ := abs_le.1 (h 0 1 2 0 2 1)
      obtain ⟨c1, c2⟩ := abs_le.1 (h 0 1 2 1 0 2)
      obtain ⟨d1, d2⟩ := abs_le.1 (h 0 1 2 1 2 0)
      obtain ⟨g1, g2⟩ := abs_le.1 (h 0 1 2 2 0 1)
      obtain ⟨k1, k2⟩ := abs_le.1 (h 0 1 2 2 1 0)
      constructor <;> linarith
  refine ⟨hF.smooth, hR, fun t _ x => ?_, fun t _ x a b => ?_, fun t _ x v => ?_⟩
  · have h1 : |(symmMatrix e F t x).det| * |(pathMatrix e F t x).det| = 1 := by
      rw [← abs_mul, ← Matrix.det_mul, transition_mul_transition_eq_one e (F t) x,
        Matrix.det_one, abs_one]
    have hP := hdet _ fun a b => (hF.entries t x a b).1
    have hS := hdet _ fun a b => (hF.entries t x a b).2.1
    have hpos : 0 < |(pathMatrix e F t x).det| := (abs_nonneg _).lt_of_ne' fun h => by
      simp [h] at h1
    have hρ : frameRatio e.isFrame (F t).toFun x = |(symmMatrix e F t x).det| :=
      (eq_inv_of_mul_eq_one_left h1).symm
    rw [hρ]
    refine ⟨hS.trans (by simp only [R]; nlinarith [sq_nonneg C₀]), ?_⟩
    rw [← h1, mul_comm R]
    exact mul_le_mul_of_nonneg_left (hP.trans (by simp only [R]; nlinarith [sq_nonneg C₀]))
      (abs_nonneg _)
  · exact (hF.entries t x a b).1.trans (by simp only [R]; nlinarith [pow_nonneg hC 3])
  · set w : Fin 3 → ℝ := fun i => ∑ j, frameMatrix e.isFrame (F t).toFun x i j * v j
    have hv : ∀ j, v j = ∑ i, symmMatrix e F t x j i * w i := fun j => by
      have h := congrFun (congrArg (fun T => Matrix.mulVec T v)
        (transition_mul_transition_eq_one e (F t) x)) j
      rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h
      exact h.symm
    have hle : ∀ j, v j ^ 2 ≤ 3 * C₀ ^ 2 * ∑ i, w i ^ 2 := fun j => by
      rw [hv j]
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun i _ => sq_nonneg _))
      refine (Finset.sum_le_sum (g := fun _ => C₀ ^ 2) fun i _ => ?_).trans_eq (by simp)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hF.entries t x j i).2.1 2
    refine (Finset.sum_le_sum fun j _ => hle j).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)
    simp only [R]
    nlinarith [pow_nonneg hC 3]

/-- The squared covariant derivative of a smooth path in moving frames is continuous. -/
theorem continuous_gradientDensity_moving (hF : IsSmoothFramePath e F) {A v : ℝ → Form M}
    (hA : IsSmoothPath A) (hv : IsSmoothPath v) :
    Continuous fun z : ℝ × M =>
      gradientDensity (F z.1) (A z.1) (v z.1) (formVelocity v z.1) z.2 := by
  have hA' : ∀ a, Continuous fun z : ℝ × M => A z.1 a z.2 := fun a => (hA a).continuous
  have hv' : ∀ a, Continuous fun z : ℝ × M => v z.1 a z.2 := fun a => (hv a).continuous
  have hw' : ∀ a, Continuous fun z : ℝ × M => formVelocity v z.1 a z.2 := fun a =>
    (isSmoothPath_formVelocity hv a).continuous
  have hd : ∀ a b, Continuous fun z : ℝ × M => (F z.1).deriv b (v z.1 a) z.2 := fun a b =>
    (isSmoothFamily_frameDeriv hF.smooth (hv a) b).continuous
  simp only [gradientDensity, velocityDensity, covDeriv, Ring.lie_def]
  fun_prop

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- **The squared velocity of a solution of a path of frames and gradients satisfies the
inequalities of a velocity in the moving frames** at the times of the equation. -/
theorem exists_isFrameBochnerFamily_moving {C₀ L : ℝ} (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧
      ∀ (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M) (A : ℝ → Form M),
      IsFramePathBounded e F C₀ → IsBoundedGradient e G L →
      (∀ t x, |volumeRate e F t x| ≤ C₀) → ∀ {S : Set ℝ}, IsMovingSolutionOn e F G A S →
      let v := movingVelocity e F A
      let w := movingDefect e F A
      IsFrameBochnerFamily e F R C S (fun t x => velocityDensity (v t) x)
        (fun t x => fluxTime (v t) (w t) x)
        (fun t x => gradientDensity (F t) (A t) (v t) (formVelocity v t) x)
        (fun t x => velocityDensity (w t) x) (fun i t x => fluxSpace (v t) (w t) i x) := by
  obtain ⟨C₁, hC₁, hB⟩ :=
    exists_bochner_moving_le (e := e) (by norm_num : (0 : ℝ) < 1 / 25) hC₀ hL
  set C₂ := (1 + (1 / 25 : ℝ)) / (6 * (1 / 25)) * (2 + 63 * C₀ ^ 2) with hC₂def
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨1 + C₀ + 6 * C₀ ^ 3 + 9 * C₀ ^ 2, C₁ + C₂ + 13,
    by nlinarith [pow_nonneg hC₀ 3, sq_nonneg C₀], by positivity,
    fun F G A hF hG hκ S h => ?_⟩
  intro v w
  have hs := hF.toIsSmoothFramePath
  have hv : IsSmoothPath v := isSmoothPath_movingVelocity hs h.smooth
  have hw : IsSmoothPath w := isSmoothPath_movingDefect hs h.smooth
  have hn : ∀ (z : Form M) x, 0 ≤ velocityDensity z x := fun z x =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨hF.isFrameComparable hC₀ S,
    ⟨isSmoothFamily_velocityDensity hv, isSmoothFamily_fluxTime hv hw,
      isSmoothFamily_fluxSpace hv hw, continuous_gradientDensity_moving hs h.smooth hv,
      (isSmoothFamily_velocityDensity hw).continuous⟩,
    fun t x => ⟨hn _ _, add_nonneg (hn _ _) (by positivity), hn _ _⟩, fun t _ x => ?_,
    fun t _ x => ?_, fun t ht x => ?_, fun t ht x => ?_⟩
  · exact sq_deriv_velocityDensity_le (h.conn t) hv
      (isConnection_movingVelocity hs h.smooth h.conn t) x
  · nlinarith [sq_fluxTime_add_le (v t) (w t) x, mul_nonneg (add_nonneg hC₁ hC₂)
      (mul_nonneg (hn (v t) x) (hn (w t) x))]
  · have := improved_kato_le_of_firstOrder (e := F t) (by norm_num : (0 : ℝ) < 1 / 25) (hF.frame t)
      (h.conn t) hv (isConnection_movingVelocity hs h.smooth h.conn t)
      (h.covAdjoint_movingVelocity hs hG ht) (w := w t)
      (show formVelocity v t = starCovCurl (F t) (A t) (v t) + movingDefect e F A t by
        rw [movingDefect, add_sub_cancel]) x
    rw [← hC₂def] at this
    nlinarith [mul_nonneg (add_nonneg hC₁ (by norm_num : (0 : ℝ) ≤ 13))
      (mul_nonneg (hn (v t) x) (add_nonneg (hn (v t) x) (hn (w t) x)))]
  · have := hB F G A hF hG h t ht x _ (hκ t x)
    nlinarith [mul_nonneg (add_nonneg hC₂ (by norm_num : (0 : ℝ) ≤ 13))
      (add_nonneg (mul_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg
        (velocityDensity (v t) x))) (hn (v t) x)) (hn (w t) x))]

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Turning to the moving frame and back. -/
theorem fixedComponents_pathMatrix (B : ℝ → Form M) :
    fixedComponents e F (fun t => matForm (pathMatrix e F t) (B t)) = B :=
  funext fun t => matForm_transition_symm e (F t) (B t)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A solution of the field of a path of frames and gradients, in the components of the moving
frame, solves the moving equation. -/
theorem isMovingSolutionOn_pathMatrix (hF : IsSmoothFramePath e F) {G : ℝ → Form M → Form M}
    {B : ℝ → Form M} (hB : IsSmoothPath B) (hB' : ∀ t, IsConnection (B t)) {S : Set ℝ}
    (hflow : ∀ t ∈ S, formVelocity B t = componentsField e F G t (B t)) :
    IsMovingSolutionOn e F G (fun t => matForm (pathMatrix e F t) (B t)) S where
  conn t := isConnection_matForm e (F t) (hB' t)
  smooth := isSmoothPath_matForm hF.smooth hB
  flow t ht := by
    rw [movingVelocity, fixedComponents_pathMatrix, hflow t ht, componentsField,
      matForm_transition_symm]

end FarTopology.InstantonClosed
