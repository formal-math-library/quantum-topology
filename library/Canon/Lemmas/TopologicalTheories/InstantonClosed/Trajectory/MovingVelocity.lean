import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingFrame
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.VelocityBochner

/-!
# The velocity of a solution of a path of frames and gradients

Let `F` be a smooth path of frames and `G` a path of gradients given in the components of a fixed
frame `e`.  A solution `A`, in the components of the moving frame, has in the components `B` of
`e` the velocity `b`; the velocity `v = T b` in the moving frame is `* F_A` plus the gradient and
is coclosed for the metric of each time.  Hence it solves `∂v = * d_A v + w` with `w` bounded by
the supremum of `v` on the slice, and the Bochner inequality in divergence form holds on the
cylinder with the moving metric.

## Main definitions

* `FarTopology.InstantonClosed.movingVelocity`, `FarTopology.InstantonClosed.movingDefect`: the
  velocity `v` and the term `w`.
* `FarTopology.InstantonClosed.IsFramePathBounded`,
  `FarTopology.InstantonClosed.IsBoundedGradient`: the bounds the constants depend on.
* `FarTopology.InstantonClosed.IsMovingSolutionOn`: the equation at a set of times;
  `FarTopology.InstantonClosed.IsMovingSolution` at all times.

## Main results

* `FarTopology.InstantonClosed.IsMovingSolution.covAdjoint_movingVelocity`: coclosedness.
* `FarTopology.InstantonClosed.exists_norm_movingDefect_le`: the size of `w`.
* `FarTopology.InstantonClosed.exists_bochner_moving_le`: the inequality.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  (F : ℝ → OrientedFrame o)

/-- The entries of a moving field of matrices differentiated in time. -/
def matrixVelocity (T : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (x : M) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => deriv (fun s => T s x a b) t

/-- The matrix from the moving frame to the fixed one. -/
abbrev symmMatrix (t : ℝ) : M → Matrix (Fin 3) (Fin 3) ℝ :=
  (F t).transition e

/-- The matrix from the fixed frame to the moving one. -/
abbrev pathMatrix (t : ℝ) : M → Matrix (Fin 3) (Fin 3) ℝ :=
  e.transition (F t)

/-- The components in the fixed frame. -/
def fixedComponents (A : ℝ → Form M) (t : ℝ) : Form M :=
  matForm (symmMatrix e F t) (A t)

/-- The velocity in the moving frame: that of the components in the fixed frame, turned. -/
def movingVelocity (A : ℝ → Form M) (t : ℝ) : Form M :=
  matForm (pathMatrix e F t) (formVelocity (fixedComponents e F A) t)

/-- The derivative of the velocity less its rotation. -/
def movingDefect (A : ℝ → Form M) (t : ℝ) : Form M :=
  formVelocity (movingVelocity e F A) t - starCovCurl (F t) (A t) (movingVelocity e F A t)

/-- The path of frames is smooth. -/
structure IsSmoothFramePath : Prop where
  /-- The matrices to the moving frame are smooth. -/
  smooth : ∀ a b, IsSmoothFamily fun t x => pathMatrix e F t x a b
  /-- The matrices back are smooth. -/
  smooth_symm : ∀ a b, IsSmoothFamily fun t x => symmMatrix e F t x a b

/-- The coefficients of the path of frames which enter the Bochner inequality are bounded. -/
structure IsFramePathBounded (C₀ : ℝ) : Prop extends IsSmoothFramePath e F where
  /-- The frames are bounded. -/
  frame : ∀ t, IsFrameBounded (F t) C₀
  /-- So are the matrices, their cofactors and their derivatives in time. -/
  entries : ∀ t x a b, |pathMatrix e F t x a b| ≤ C₀ ∧ |symmMatrix e F t x a b| ≤ C₀ ∧
    |cofactorField e (F t) x a b| ≤ C₀ ∧ |cofactorField (F t) e x a b| ≤ C₀ ∧
    |matrixVelocity (fun s => cofactorField e (F s)) t x a b| ≤ C₀
  /-- So is the velocity of the frame, with its derivatives along the frame. -/
  velocity : ∀ t x a b, |(pathMatrix e F t x * matrixVelocity (symmMatrix e F) t x) a b| ≤ C₀ ∧
    ∀ l, |Manifold.frameDeriv (F t).toFun l
      (fun y => (pathMatrix e F t y * matrixVelocity (symmMatrix e F) t y) a b) x| ≤ C₀

/-- The path of gradients, in the components of the fixed frame, is bounded and Lipschitz, and
with the curvature orthogonal to the gauge orbits. -/
structure IsBoundedGradient [MeasurableSpace M] [BorelSpace M] (G : ℝ → Form M → Form M) (L : ℝ) :
    Prop where
  /-- The gradients are bounded. -/
  bound : ∀ t B, IsConnection B → ∀ a x, ‖G t B a x‖ ≤ L
  /-- They are Lipschitz in time and in the supremum. -/
  lipschitz : ∀ s t B b (R : ℝ), IsConnection B → IsConnection b → 0 < R →
    (∀ a x, ‖b a x‖ ≤ R) → ∀ a x, ‖G s (B + b) a x - G t B a x‖ ≤ L * (|s - t| + R)
  /-- The field is orthogonal to the gauge orbits. -/
  orth : ∀ t B, IsConnection B → IsGaugeOrthogonal e B (starCurvature e B + G t B)

/-- The path solves the equation of the paths of frames and of gradients at the times in `S`. -/
structure IsMovingSolutionOn (G : ℝ → Form M → Form M) (A : ℝ → Form M) (S : Set ℝ) : Prop where
  /-- The values are connections. -/
  conn : ∀ t, IsConnection (A t)
  /-- The path is smooth. -/
  smooth : IsSmoothPath A
  /-- The equation. -/
  flow : ∀ t ∈ S, movingVelocity e F A t = matForm (cofactorField e (F t))
    (starCurvature e (fixedComponents e F A t) + G t (fixedComponents e F A t))

/-- The path solves the equation at all times. -/
abbrev IsMovingSolution (G : ℝ → Form M → Form M) (A : ℝ → Form M) : Prop :=
  IsMovingSolutionOn e F G A univ

variable {e F}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A moving field of matrices applied to a smooth path is smooth. -/
theorem isSmoothPath_matForm {T : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ a b, IsSmoothFamily fun t x => T t x a b) {B : ℝ → Form M} (hB : IsSmoothPath B) :
    IsSmoothPath fun t => matForm (T t) (B t) := fun a =>
  show ContMDiff _ _ _ fun p : ℝ × M => ∑ b, T p.1 p.2 a b • B p.1 b p.2 from
    contMDiff_finsetSum fun b _ => (hT a b).smul (hB b)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The product rule for a moving field of matrices. -/
theorem hasDerivAt_matForm {T : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ a b, IsSmoothFamily fun t x => T t x a b) {B : ℝ → Form M} (hB : IsSmoothPath B)
    (t : ℝ) (a : Fin 3) (x : M) :
    HasDerivAt (fun s => matForm (T s) (B s) a x)
      (matForm (matrixVelocity T t) (B t) a x + matForm (T t) (formVelocity B t) a x) t := by
  refine (HasDerivAt.fun_sum fun b _ => (((contDiff_time (hT a b) x).differentiable (by simp)
    t).hasDerivAt.smul (hasDerivAt_formVelocity hB t b x))).congr_deriv ?_
  rw [Finset.sum_add_distrib, add_comm]
  rfl

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The size of a field of matrices applied to a form. -/
theorem norm_matForm_le {T : M → Matrix (Fin 3) (Fin 3) ℝ} {C : ℝ} {x : M}
    (hT : ∀ a b, |T x a b| ≤ C) (V : Form M) (a : Fin 3) :
    ‖matForm T V a x‖ ≤ C * ∑ b, ‖V b x‖ := by
  rw [Finset.mul_sum]
  refine norm_sum_le_of_le _ fun b _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hT a b) (norm_nonneg _)

/-- The entries of the cofactors of a smooth path of frames are smooth. -/
theorem IsSmoothFramePath.smooth_cofactor (hF : IsSmoothFramePath e F) (a b : Fin 3) :
    IsSmoothFamily fun t x => cofactorField e (F t) x a b := by
  show ContMDiff _ _ _ fun p : ℝ × M => cofactorField e (F p.1) p.2 a b
  simp only [cofactorField_apply]
  exact ((hF.smooth _ _).mul (hF.smooth _ _)).sub ((hF.smooth _ _).mul (hF.smooth _ _))

/-- So are those of the other direction. -/
theorem IsSmoothFramePath.smooth_cofactor_symm (hF : IsSmoothFramePath e F) (a b : Fin 3) :
    IsSmoothFamily fun t x => cofactorField (F t) e x a b := by
  show ContMDiff _ _ _ fun p : ℝ × M => cofactorField (F p.1) e p.2 a b
  simp only [cofactorField_apply]
  exact ((hF.smooth_symm _ _).mul (hF.smooth_symm _ _)).sub
    ((hF.smooth_symm _ _).mul (hF.smooth_symm _ _))

variable {A : ℝ → Form M}

theorem isConnection_fixedComponents (hA : ∀ t, IsConnection (A t)) (t : ℝ) :
    IsConnection (fixedComponents e F A t) :=
  isConnection_matForm (F t) e (hA t)

theorem fixedComponents_symm (A : ℝ → Form M) (t : ℝ) :
    matForm (pathMatrix e F t) (fixedComponents e F A t) = A t :=
  matForm_transition_symm (F t) e (A t)

/-- The velocity in the fixed frame from that in the moving one. -/
theorem formVelocity_fixedComponents (A : ℝ → Form M) (t : ℝ) :
    formVelocity (fixedComponents e F A) t =
      matForm (symmMatrix e F t) (movingVelocity e F A t) :=
  (matForm_transition_symm e (F t) _).symm

variable (hF : IsSmoothFramePath e F) (hA : IsSmoothPath A) (hAc : ∀ t, IsConnection (A t))
include hF hA

theorem isSmoothPath_fixedComponents : IsSmoothPath (fixedComponents e F A) :=
  isSmoothPath_matForm hF.smooth_symm hA

theorem isSmoothPath_movingVelocity : IsSmoothPath (movingVelocity e F A) :=
  isSmoothPath_matForm hF.smooth (isSmoothPath_formVelocity (isSmoothPath_fixedComponents hF hA))

include hAc in
theorem isConnection_movingVelocity (t : ℝ) : IsConnection (movingVelocity e F A t) :=
  isConnection_matForm e (F t) (isConnection_formVelocity (isSmoothPath_fixedComponents hF hA)
    (isConnection_fixedComponents hAc) t)

/-- The rotation of the velocity is the derivative of the curvature of the fixed components, moved
by the cofactors. -/
theorem starCovCurl_movingVelocity (t : ℝ) :
    starCovCurl (F t) (A t) (movingVelocity e F A t) = matForm (cofactorField e (F t))
      (formVelocity (fun s => starCurvature e (fixedComponents e F A s)) t) := by
  have hB := isSmoothPath_fixedComponents hF hA
  have h : formVelocity (fun s => starCurvature e (fixedComponents e F A s)) t =
      starCovCurl e (fixedComponents e F A t) (formVelocity (fixedComponents e F A) t) :=
    funext fun a => funext fun x => (hasDerivAt_starCurvature e hB t a x).deriv
  rw [h, ← starCovCurl_matForm_transition e (F t) _
    fun l => contMDiff_slice (isSmoothPath_formVelocity hB l) t, fixedComponents_symm]
  rfl

theorem isSmoothPath_movingDefect : IsSmoothPath (movingDefect e F A) := fun a => by
  have h := (isSmoothPath_formVelocity (isSmoothPath_movingVelocity hF hA) a).sub
    (isSmoothPath_matForm hF.smooth_cofactor (isSmoothPath_formVelocity
      (isSmoothPath_starCurvature e (isSmoothPath_fixedComponents hF hA))) a)
  refine h.congr fun p => ?_
  show movingDefect e F A p.1 a p.2 = _
  simp only [movingDefect, starCovCurl_movingVelocity hF hA, Pi.sub_apply]

include hAc in
theorem isConnection_movingDefect (t : ℝ) : IsConnection (movingDefect e F A t) := by
  have hB := isSmoothPath_fixedComponents hF hA
  have h1 := isConnection_formVelocity (isSmoothPath_movingVelocity hF hA)
    (isConnection_movingVelocity hF hA hAc) t
  have h2 := isConnection_matForm_cofactor e (F t) (isConnection_formVelocity
    (isSmoothPath_starCurvature e hB)
    (fun s => isConnection_starCurvature (isConnection_fixedComponents hAc s)) t)
  rw [movingDefect, starCovCurl_movingVelocity hF hA]
  intro a
  exact ⟨(h1 a).1.sub (h2 a).1, fun x => by simp [(h1 a).2 x, (h2 a).2 x]⟩

omit hA
variable [MeasurableSpace M] [BorelSpace M] {G : ℝ → Form M → Form M}

variable {S : Set ℝ}

/-- The velocity of a solution is coclosed at each time of the equation. -/
theorem IsMovingSolutionOn.covAdjoint_movingVelocity [T2Space M] [CompactSpace M] {L : ℝ}
    (hG : IsBoundedGradient e G L) (h : IsMovingSolutionOn e F G A S) {t : ℝ} (ht : t ∈ S) :
    covAdjoint (F t) (A t) (movingVelocity e F A t) = 0 := by
  have hc := isConnection_fixedComponents (e := e) (F := F) h.conn t
  have ho := (hG.orth t _ hc).matForm_cofactor e (F t)
  rw [← h.flow t ht, fixedComponents_symm] at ho
  exact ho.covAdjoint_eq_zero (h.conn t) (isConnection_movingVelocity hF h.smooth h.conn t)

omit hF [MeasurableSpace M] [BorelSpace M] in
/-- The field of a solution in the fixed frame is the velocity moved back. -/
theorem IsMovingSolutionOn.field_eq (h : IsMovingSolutionOn e F G A S) {t : ℝ} (ht : t ∈ S) :
    starCurvature e (fixedComponents e F A t) + G t (fixedComponents e F A t) =
      matForm (cofactorField (F t) e) (movingVelocity e F A t) := by
  rw [h.flow t ht, matForm_cofactorField_symm]

omit [MeasurableSpace M] [BorelSpace M] in
/-- Near a time with the equation about it the gradients along a solution have derivatives in
time. -/
theorem IsMovingSolutionOn.hasDerivAt_gradient (h : IsMovingSolutionOn e F G A S) {t : ℝ}
    (hS : S ∈ 𝓝 t) (a : Fin 3) (x : M) :
    HasDerivAt (fun s => G s (fixedComponents e F A s) a x)
      (formVelocity (fun s => G s (fixedComponents e F A s)) t a x) t := by
  have hg : IsSmoothPath fun s => matForm (cofactorField (F s) e) (movingVelocity e F A s) -
      starCurvature e (fixedComponents e F A s) := fun i =>
    (isSmoothPath_matForm hF.smooth_cofactor_symm (isSmoothPath_movingVelocity hF h.smooth) i).sub
      (isSmoothPath_starCurvature e (isSmoothPath_fixedComponents hF h.smooth) i)
  have hd : DifferentiableAt ℝ (fun s => G s (fixedComponents e F A s) a x) t :=
    ((hasDerivAt_formVelocity hg t a x).congr_of_eventuallyEq (eventually_of_mem hS fun s hs =>
      congrFun (congrFun (eq_sub_of_add_eq' (h.field_eq hs)) a) x)).differentiableAt
  exact hd.hasDerivAt

omit [MeasurableSpace M] [BorelSpace M] in
/-- The defect of a solution. -/
theorem IsMovingSolutionOn.movingDefect_eq (h : IsMovingSolutionOn e F G A S) {t : ℝ}
    (hS : S ∈ 𝓝 t) :
    movingDefect e F A t =
      matForm (matrixVelocity (fun s => cofactorField e (F s)) t)
          (matForm (cofactorField (F t) e) (movingVelocity e F A t)) +
        matForm (cofactorField e (F t))
          (formVelocity (fun s => G s (fixedComponents e F A s)) t) := by
  have hB := isSmoothPath_fixedComponents hF h.smooth
  have hΦ := isSmoothPath_starCurvature e hB
  set B := fixedComponents e F A
  set z : ℝ → Form M := fun s => matForm (cofactorField (F s) e) (movingVelocity e F A s)
  have hz : IsSmoothPath z :=
    isSmoothPath_matForm hF.smooth_cofactor_symm (isSmoothPath_movingVelocity hF h.smooth)
  have hv : formVelocity z t =
      formVelocity (fun s => starCurvature e (B s)) t + formVelocity (fun s => G s (B s)) t :=
    funext fun a => funext fun x =>
      (((hasDerivAt_formVelocity hΦ t a x).fun_add (h.hasDerivAt_gradient hF hS a x)
        ).congr_of_eventuallyEq (eventually_of_mem hS fun s hs =>
          (congrFun (congrFun (h.field_eq hs) a) x).symm)).deriv
  funext a x
  rw [movingDefect, starCovCurl_movingVelocity hF h.smooth,
    show movingVelocity e F A = fun s => matForm (cofactorField e (F s)) (z s) from
      funext fun s => (matForm_cofactorField_symm (F s) e _).symm]
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [show formVelocity (fun s => matForm (cofactorField e (F s)) (z s)) t a x = _ from
    (hasDerivAt_matForm hF.smooth_cofactor hz t a x).deriv, hv]
  simp only [B, z, matForm_add, Pi.add_apply, matForm_cofactorField_symm]
  abel

variable [T2Space M] [CompactSpace M]

omit hF [T2Space M] in
/-- The derivative of the gradients along a path is bounded by the supremum of its velocity. -/
theorem IsBoundedGradient.norm_formVelocity_le {L : ℝ} (hG : IsBoundedGradient e G L) (hL : 0 ≤ L)
    {B : ℝ → Form M} (hB : IsSmoothPath B) (hB' : ∀ t, IsConnection (B t))
    {t R : ℝ} (hR : 0 ≤ R)
    (hg : ∀ a x, HasDerivAt (fun s => G s (B s) a x) (formVelocity (fun s => G s (B s)) t a x) t)
    (hbR : ∀ a x, ‖formVelocity B t a x‖ ≤ R) (a : Fin 3) (x : M) :
    ‖formVelocity (fun s => G s (B s)) t a x‖ ≤ L * (1 + R) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, hLη⟩ : ∃ η > 0, L * η ≤ ε := ⟨ε / (L + 1), by positivity, by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith⟩
  have hnear : ∀ᶠ s in 𝓝 t, ∀ y ∈ (univ : Set M), ∀ b, ‖formVelocity B s b y‖ < R + η := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => eventually_all.2
      fun b => ?_
    have hc : Continuous fun p : ℝ × M => ‖formVelocity B p.1 b p.2‖ :=
      (isSmoothPath_formVelocity hB b).continuous.norm
    have hlt : ‖formVelocity B t b y‖ < R + η := (hbR b y).trans_lt (lt_add_of_pos_right R hη)
    exact (hc.continuousAt (x := (t, y))).eventually_lt_const hlt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  refine ((hg a x).le_of_lip' (C := L * (1 + (R + η))) (by positivity)
    ?_).trans (by linarith [mul_add L (1 : ℝ) R])
  filter_upwards [Metric.ball_mem_nhds t hr] with s hs
  rcases eq_or_ne s t with rfl | hne
  · simp
  have hd : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hne)
  have hdiff : ∀ b y, ‖(B s + (-1 : ℝ) • B t) b y‖ ≤ (R + η) * |s - t| := fun b y => by
    simpa [← sub_eq_add_neg] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun q => B q b y) (fun q _ => (hasDerivAt_formVelocity hB q b y).hasDerivWithinAt)
      (fun q hq => (hball q hq y trivial b).le) (convex_ball t r) (Metric.mem_ball_self hr) hs
  have hl := hG.lipschitz s t (B t) (B s + (-1 : ℝ) • B t) ((R + η) * |s - t|) (hB' t)
    ((hB' s).add ((hB' t).smul _)) (by positivity) hdiff a x
  rw [show B t + (B s + (-1 : ℝ) • B t) = B s by module] at hl
  rw [Real.norm_eq_abs]
  linarith

omit hF [T2Space M] in
/-- **The defect of a solution is bounded by the supremum of the velocity on the slice.** -/
theorem exists_norm_movingDefect_le {C₀ L : ℝ} (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M) (A : ℝ → Form M),
      IsFramePathBounded e F C₀ → IsBoundedGradient e G L → ∀ {S : Set ℝ},
      IsMovingSolutionOn e F G A S → ∀ {t : ℝ}, S ∈ 𝓝 t →
      ∀ R : ℝ, 0 ≤ R → (∀ a x, ‖movingVelocity e F A t a x‖ ≤ R) → ∀ a x,
        ‖movingDefect e F A t a x‖ ≤ C * (1 + R) := by
  refine ⟨9 * C₀ ^ 2 + 3 * C₀ * L * (1 + 3 * C₀), by positivity,
    fun F G A hF hG S h t hS R hR hvR a x => ?_⟩
  have hs := hF.toIsSmoothFramePath
  have hB := isSmoothPath_fixedComponents hs h.smooth
  have hsum : ∀ (T : M → Matrix (Fin 3) (Fin 3) ℝ) (V : Form M) (r : ℝ),
      (∀ y a b, |T y a b| ≤ C₀) → (∀ a y, ‖V a y‖ ≤ r) → ∀ a y, ‖matForm T V a y‖ ≤ 3 * C₀ * r :=
    fun T V r hT hV a y => ((norm_matForm_le (hT y) V a).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun b _ => hV b y) hC₀)).trans_eq (by simp; ring)
  have hb : ∀ a y, ‖formVelocity (fixedComponents e F A) t a y‖ ≤ 3 * C₀ * R := fun a y => by
    rw [formVelocity_fixedComponents]
    exact hsum _ _ R (fun y a b => (hF.entries t y a b).2.1) hvR a y
  have hg := hG.norm_formVelocity_le hL hB (isConnection_fixedComponents h.conn)
    (by positivity) (h.hasDerivAt_gradient hs hS) hb
  rw [h.movingDefect_eq hs hS, Pi.add_apply, Pi.add_apply]
  refine (norm_add_le_of_le (hsum _ _ (3 * C₀ * R) (fun y a b => (hF.entries t y a b).2.2.2.2)
    (hsum _ _ R (fun y a b => (hF.entries t y a b).2.2.2.1) hvR) a x)
    (hsum _ _ _ (fun y a b => (hF.entries t y a b).2.2.1) hg a x)).trans ?_
  nlinarith [mul_nonneg (sq_nonneg C₀) hR, mul_nonneg (mul_nonneg hC₀ hL) hR,
    mul_nonneg (mul_nonneg hC₀ hL) hC₀, mul_nonneg hC₀ hL]

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **The second derivative of the velocity.** -/
theorem IsMovingSolutionOn.formVelocity_formVelocity_movingVelocity
    (h : IsMovingSolutionOn e F G A S)
    (t : ℝ) (a : Fin 3) (x : M) :
    formVelocity (formVelocity (movingVelocity e F A)) t a x =
      starCovCurl (F t) (A t) (starCovCurl (F t) (A t) (movingVelocity e F A t)) a x +
        starCovCurl (F t) (A t) (movingDefect e F A t) a x +
        formVelocity (movingDefect e F A) t a x +
        (matForm (matrixVelocity (fun s => cofactorField e (F s)) t)
          (matForm (cofactorField (F t) e)
            (starCovCurl (F t) (A t) (movingVelocity e F A t))) a x +
        starCovCurl (F t) (A t) (matForm
          (fun y => pathMatrix e F t y * matrixVelocity (symmMatrix e F) t y)
          (movingVelocity e F A t)) a x +
        matForm (cofactorField e (F t)) (fun i y =>
          ⁅formVelocity (fixedComponents e F A) t (i + 1) y,
            formVelocity (fixedComponents e F A) t (i + 2) y⁆ -
          ⁅formVelocity (fixedComponents e F A) t (i + 2) y,
            formVelocity (fixedComponents e F A) t (i + 1) y⁆) a x) := by
  have hv := isSmoothPath_movingVelocity hF h.smooth
  have hv1 := isSmoothPath_formVelocity hv
  have hw := isSmoothPath_movingDefect hF h.smooth
  have hB := isSmoothPath_fixedComponents hF h.smooth
  have hb := isSmoothPath_formVelocity hB
  set v := movingVelocity e F A
  set B := fixedComponents e F A
  set b := formVelocity B
  set c : ℝ → Form M := fun s => starCovCurl e (B s) (b s)
  set M₁ := matrixVelocity (symmMatrix e F) t
  -- the rotation as a moved rotation of the fixed components
  have hc : ∀ s, starCovCurl (F s) (A s) (v s) = matForm (cofactorField e (F s)) (c s) :=
      fun s => by
    rw [starCovCurl_movingVelocity hF h.smooth]
    exact congrArg _ (funext fun i => funext fun y => (hasDerivAt_starCurvature e hB s i y).deriv)
  have hcs : IsSmoothPath c := fun i => by
    refine (isSmoothPath_formVelocity (isSmoothPath_starCurvature e hB) i).congr fun p => ?_
    exact (hasDerivAt_starCurvature e hB p.1 i p.2).deriv.symm
  have hcd : ∀ i y, formVelocity c t i y = starCovCurl e (B t) (formVelocity b t) i y +
      (⁅b t (i + 1) y, b t (i + 2) y⁆ - ⁅b t (i + 2) y, b t (i + 1) y⁆) :=
    fun i y => (hasDerivAt_starCovCurl e hB hb t i y).deriv
  have h1 : formVelocity (formVelocity v) t a x =
      matForm (matrixVelocity (fun s => cofactorField e (F s)) t) (c t) a x +
        matForm (cofactorField e (F t)) (formVelocity c t) a x +
          formVelocity (movingDefect e F A) t a x := by
    refine ((hasDerivAt_matForm hF.smooth_cofactor hcs t a x).fun_add
      (hasDerivAt_formVelocity hw t a x)).congr_of_eventuallyEq (.of_forall fun s => ?_) |>.deriv
    show formVelocity v s a x =
      matForm (cofactorField e (F s)) (c s) a x + movingDefect e F A s a x
    rw [← hc s, movingDefect, Pi.sub_apply, Pi.sub_apply, add_sub_cancel]
  -- the acceleration of the fixed components
  have hbd : formVelocity b t = matForm M₁ (v t) + matForm (symmMatrix e F t) (formVelocity v t) :=
    funext fun i => funext fun y => by
      rw [show b = fun s => matForm (symmMatrix e F s) (v s) from
        funext (formVelocity_fixedComponents A)]
      exact (hasDerivAt_matForm hF.smooth_symm hv t i y).deriv
  have hm : ∀ (T : M → Matrix (Fin 3) (Fin 3) ℝ), (∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      fun y => T y i j) → ∀ {V : Form M}, (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (V j)) →
        ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (matForm T V i) := fun T hT V hV i =>
    contMDiff_finsetSum fun j _ => (hT i j).smul (hV j)
  have hM₁ : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => M₁ y i j := fun i j =>
    contMDiff_slice (contMDiff_timeDeriv (hF.smooth_symm i j)) t
  have hs₁ := hm M₁ hM₁ fun j => contMDiff_slice (hv j) t
  have hs₂ := hm (symmMatrix e F t) (fun i j => contMDiff_slice (hF.smooth_symm i j) t)
    fun j => contMDiff_slice (hv1 j) t
  have h2 : matForm (cofactorField e (F t)) (starCovCurl e (B t) (formVelocity b t)) =
      starCovCurl (F t) (A t) (matForm (fun y => pathMatrix e F t y * M₁ y) (v t)) +
        starCovCurl (F t) (A t) (formVelocity v t) := by
    have h0 : starCovCurl e (B t) (formVelocity b t) = starCovCurl e (B t) (matForm M₁ (v t)) +
        starCovCurl e (B t) (matForm (symmMatrix e F t) (formVelocity v t)) := by
      rw [hbd]
      exact funext fun i => funext fun y => starCovCurl_add_apply e (B t)
        (fun j => (hs₁ j y).mdifferentiableAt (by simp))
        (fun j => (hs₂ j y).mdifferentiableAt (by simp)) i
    rw [h0, matForm_add, ← starCovCurl_matForm_transition e (F t) _ hs₁,
      ← starCovCurl_matForm_transition e (F t) _ hs₂, matForm_matForm,
      matForm_transition_symm (F t) e, fixedComponents_symm]
  have h3 : starCovCurl (F t) (A t) (formVelocity v t) a x =
      starCovCurl (F t) (A t) (starCovCurl (F t) (A t) (v t)) a x +
        starCovCurl (F t) (A t) (movingDefect e F A t) a x := by
    have hd : formVelocity v t = starCovCurl (F t) (A t) (v t) + movingDefect e F A t := by
      rw [movingDefect, add_sub_cancel]
    conv_lhs => rw [hd]
    refine starCovCurl_add_apply (F t) (A t) (fun j => ?_)
      (fun j => ((contMDiff_slice (hw j) t) x).mdifferentiableAt (by simp)) a
    rw [hc t]
    exact ((hm _ (fun i k => contMDiff_slice (hF.smooth_cofactor i k) t)
      (fun k => contMDiff_slice (hcs k) t) j) x).mdifferentiableAt (by simp)
  have h4 : formVelocity c t = starCovCurl e (B t) (formVelocity b t) + fun i y =>
      ⁅b t (i + 1) y, b t (i + 2) y⁆ - ⁅b t (i + 2) y, b t (i + 1) y⁆ :=
    funext fun i => funext fun y => hcd i y
  rw [h1, h4, matForm_add, h2, ← h3, hc t, matForm_cofactorField_symm]
  simp only [Pi.add_apply]
  abel

omit hF [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The rotation of a form turned by bounded matrices is bounded by its first derivatives. -/
theorem norm_starCovCurl_matForm_le {f : OrientedFrame o} {C₀ : ℝ} (hf : IsFrameBounded f C₀)
    {A V : Form M} {T : M → Matrix (Fin 3) (Fin 3) ℝ} {x : M}
    (hT : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => T y i j)
    (hTb : ∀ i j, |T x i j| ≤ C₀ ∧
      ∀ l, |Manifold.frameDeriv f.toFun l (fun y => T y i j) x| ≤ C₀)
    (hV : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (V j)) (a : Fin 3) :
    ‖starCovCurl f A (matForm T V) a x‖ ≤
      2 * C₀ * (∑ b, ∑ k, ‖covDeriv f A (V k) b x‖) + (2 * C₀ + 3 * C₀ ^ 2) * ∑ k, ‖V k x‖ := by
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (hTb 0 0).1
  set N := ∑ k, ‖V k x‖
  set Q := ∑ b, ∑ k, ‖covDeriv f A (V k) b x‖
  have hD : ∀ j b, ‖covDeriv f A (matForm T V j) b x‖ ≤ C₀ * N + C₀ * Q := fun j b => by
    rw [show matForm T V j = fun y => ∑ k, T y j k • V k y from rfl,
      covDeriv_sum_smul f A (fun k => ((hT j k) x).mdifferentiableAt (by simp))
        (fun k => ((hV k) x).mdifferentiableAt (by simp)) b]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun k => C₀ * ‖V k x‖ + C₀ * ‖covDeriv f A (V k) b x‖)
      fun k _ => ?_).trans ?_
    · refine norm_add_le_of_le ?_ ?_ <;> rw [norm_smul, Real.norm_eq_abs]
      · exact mul_le_mul_of_nonneg_right ((hTb j k).2 b) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right (hTb j k).1 (norm_nonneg _)
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun b => ∑ k, ‖covDeriv f A (V k) b x‖)
        (fun b _ => Finset.sum_nonneg fun k _ => norm_nonneg _) (Finset.mem_univ b)) hC₀)
  have hS : ‖∑ k, Manifold.structureFunction f.isFrame (a + 1) (a + 2) k x • matForm T V k x‖ ≤
      3 * (C₀ * (C₀ * N)) := by
    refine (norm_sum_le_of_le _ (n := fun _ => C₀ * (C₀ * N)) fun k _ => ?_).trans_eq (by simp)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hf _ _ k 0 x).1 (norm_matForm_le (fun i j => (hTb i j).1) V k)
      (norm_nonneg _) hC₀
  rw [starCovCurl_eq_covDeriv]
  refine (norm_sub_le_of_le (norm_sub_le_of_le (hD _ _) (hD _ _)) hS).trans_eq ?_
  ring

omit hF in
/-- **The Bochner inequality for a solution of a path of frames and gradients.** -/
theorem exists_bochner_moving_le {δ : ℝ} (hδ : 0 < δ) {C₀ L : ℝ} (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M) (A : ℝ → Form M),
      IsFramePathBounded e F C₀ → IsBoundedGradient e G L → ∀ {S : Set ℝ},
      IsMovingSolutionOn e F G A S →
      let v := movingVelocity e F A
      let w := movingDefect e F A
      ∀ t ∈ S, ∀ x κ, |κ| ≤ C₀ →
        (1 - δ) * gradientDensity (F t) (A t) (v t) (formVelocity v t) x +
          (deriv (fun s => fluxTime (v s) (w s) x) t + κ * fluxTime (v t) (w t) x) +
            frameDiv (F t) (fluxSpace (v t) (w t)) x -
              C * ((1 + √(velocityDensity (v t) x)) * velocityDensity (v t) x +
                velocityDensity (w t) x) ≤
          (deriv (deriv fun s => velocityDensity (v s) x) t +
            κ * deriv (fun s => velocityDensity (v s) x) t +
            frameLaplacian (F t) (velocityDensity (v t)) x) / 2 := by
  set D := 3 * C₀ * L
  set C₁ := 100 * (1 + C₀) ^ 3 with hC₁
  have hC₁0 : C₀ ≤ C₁ := by rw [hC₁]; nlinarith [sq_nonneg C₀, pow_nonneg hC₀ 3]
  obtain ⟨C, hC0, hC⟩ := exists_secondOrder_bochner_le (o := o) hδ
    (C₀ := C₁) (hC₀.trans hC₁0)
  refine ⟨C * (7 + 3 * D), by positivity, fun F G A hF hG S h => ?_⟩
  intro v w t ht x κ hκ
  have hs := hF.toIsSmoothFramePath
  have hv := isSmoothPath_movingVelocity hs h.smooth
  have hvc := isConnection_movingVelocity hs h.smooth h.conn t
  set u := velocityDensity (v t) x
  set N := ∑ k, ‖v t k x‖
  set Φ := ∑ k, ‖starCurvature (F t) (A t) k x‖
  set Q := ∑ b, ∑ k, ‖covDeriv (F t) (A t) (v t k) b x‖
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  -- the remainder of the second derivative
  have hrest : ∀ a, ‖formVelocity (formVelocity v) t a x -
      (starCovCurl (F t) (A t) (starCovCurl (F t) (A t) (v t)) a x +
        starCovCurl (F t) (A t) (w t) a x + formVelocity w t a x)‖ ≤
      C₁ * (Q + (1 + Φ + N) * N) := fun a => by
    rw [h.formVelocity_formVelocity_movingVelocity hs t a x, add_sub_cancel_left]
    have hcurl : ∀ i, ‖starCovCurl (F t) (A t) (v t) i x‖ ≤ 2 * Q + 3 * C₀ * N := fun i => by
      have hle : ∀ j b, ‖covDeriv (F t) (A t) (v t j) b x‖ ≤ Q := fun j b =>
        (Finset.single_le_sum (f := fun k => ‖covDeriv (F t) (A t) (v t k) b x‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum
            (f := fun b => ∑ k, ‖covDeriv (F t) (A t) (v t k) b x‖)
            (fun b _ => Finset.sum_nonneg fun k _ => norm_nonneg _) (Finset.mem_univ b))
      rw [starCovCurl_eq_covDeriv]
      refine (norm_sub_le_of_le (norm_sub_le_of_le (hle _ _) (hle _ _))
        (norm_sum_le_of_le _ (n := fun _ => C₀ * N) fun k _ => ?_)).trans_eq (by simp; ring)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((hF.frame t) _ _ k 0 x).1 (Finset.single_le_sum
        (f := fun k => ‖v t k x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k))
        (norm_nonneg _) hC₀
    have h1 : ‖matForm (matrixVelocity (fun s => cofactorField e (F s)) t)
        (matForm (cofactorField (F t) e) (starCovCurl (F t) (A t) (v t))) a x‖ ≤
        9 * C₀ ^ 2 * (2 * Q + 3 * C₀ * N) := by
      refine (norm_matForm_le (fun i j => (hF.entries t x i j).2.2.2.2) _ a).trans ?_
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        (norm_matForm_le (fun i j => (hF.entries t x i j).2.2.2.1) _ i).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hcurl j) hC₀)) hC₀).trans_eq ?_
      simp
      ring
    have hM : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y =>
        (pathMatrix e F t y * matrixVelocity (symmMatrix e F) t y) i j := fun i j => by
      simp only [Matrix.mul_apply, matrixVelocity, Matrix.of_apply]
      exact contMDiff_finsetSum fun k _ => (contMDiff_slice (hs.smooth i k) t).mul
        (contMDiff_slice (contMDiff_timeDeriv (hs.smooth_symm k j)) t)
    have h2 := norm_starCovCurl_matForm_le (A := A t) (hF.frame t) hM (hF.velocity t x)
      (fun j => (hvc j).1) a
    have hb : ∀ i, ‖formVelocity (fixedComponents e F A) t i x‖ ≤ C₀ * N := fun i => by
      rw [formVelocity_fixedComponents]
      exact norm_matForm_le (fun i j => (hF.entries t x i j).2.1) _ i
    have h3 : ‖matForm (cofactorField e (F t)) (fun i y =>
        ⁅formVelocity (fixedComponents e F A) t (i + 1) y,
          formVelocity (fixedComponents e F A) t (i + 2) y⁆ -
        ⁅formVelocity (fixedComponents e F A) t (i + 2) y,
          formVelocity (fixedComponents e F A) t (i + 1) y⁆) a x‖ ≤
        3 * C₀ * (4 * (C₀ * N * (C₀ * N))) := by
      refine ((norm_matForm_le (fun i j => (hF.entries t x i j).2.2.1) _ a).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => 4 * (C₀ * N * (C₀ * N)))
          fun i _ => ?_) hC₀)).trans_eq (by simp; ring)
      refine (norm_sub_le_of_le (norm_lie_le _ _) (norm_lie_le _ _)).trans ?_
      have h0 : 0 ≤ C₀ * N := mul_nonneg hC₀ hN0
      nlinarith [mul_le_mul (hb (i + 1)) (hb (i + 2)) (norm_nonneg _) h0,
        mul_le_mul (hb (i + 2)) (hb (i + 1)) (norm_nonneg _) h0]
    refine (norm_add₃_le.trans (add_le_add (add_le_add h1 h2) h3)).trans ?_
    have hp : C₀ ≤ (1 + C₀) ^ 3 ∧ C₀ ^ 2 ≤ (1 + C₀) ^ 3 ∧ C₀ ^ 3 ≤ (1 + C₀) ^ 3 := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg C₀, pow_nonneg hC₀ 3]
    have h00 : 0 ≤ Φ * N := mul_nonneg hΦ0 hN0
    rw [hC₁]
    nlinarith [mul_le_mul_of_nonneg_right hp.1 hQ0, mul_le_mul_of_nonneg_right hp.2.1 hQ0,
      mul_le_mul_of_nonneg_right hp.1 hN0, mul_le_mul_of_nonneg_right hp.2.1 hN0,
      mul_le_mul_of_nonneg_right hp.2.2 hN0, mul_le_mul_of_nonneg_right hp.2.2 (mul_nonneg hN0 hN0),
      mul_nonneg (pow_nonneg (add_nonneg zero_le_one hC₀) 3) h00,
      mul_nonneg (pow_nonneg (add_nonneg zero_le_one hC₀) 3) (mul_nonneg hN0 hN0)]
  refine le_trans ?_ (hC (F t) κ (A t) v w t x
    (fun i j k l y => ⟨((hF.frame t) i j k l y).1.trans hC₁0,
      ((hF.frame t) i j k l y).2.1.trans hC₁0, ((hF.frame t) i j k l y).2.2.1.trans hC₁0,
      ((hF.frame t) i j k l y).2.2.2.trans hC₁0⟩)
    (hκ.trans hC₁0) (h.conn t) hv (isSmoothPath_movingDefect hs h.smooth) hvc
    (isConnection_movingDefect hs h.smooth h.conn t) (h.covAdjoint_movingVelocity hs hG ht) hrest)
  -- the curvature is the velocity less the gradient
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw0 : 0 ≤ velocityDensity (w t) x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvR : ∀ a, ‖v t a x‖ ≤ √u := fun a => Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun a => ‖v t a x‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a))
  have hN : N ≤ 3 * √u := by
    simpa [N] using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hvR k
  have hΦ : Φ ≤ 3 * √u + 3 * D := by
    have hk : ∀ k, ‖starCurvature (F t) (A t) k x‖ ≤ √u + D := fun k => by
      set B := fixedComponents e F A t
      have hBc : IsConnection B := isConnection_fixedComponents h.conn t
      have he : starCurvature (F t) (A t) =
          v t - matForm (cofactorField e (F t)) (G t B) := by
        rw [show v t = _ from h.flow t ht, matForm_add, add_sub_cancel_right,
          ← fixedComponents_symm (e := e) (F := F) A t]
        exact starCurvature_matForm_transition e (F t) hBc
      rw [he, Pi.sub_apply, Pi.sub_apply]
      refine norm_sub_le_of_le (hvR k) ((norm_matForm_le (fun i j => (hF.entries t x i j).2.2.1)
        _ k).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          hG.bound t B hBc i x) hC₀).trans_eq ?_))
      simp [D]
      ring
    simpa [Φ, mul_add] using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
  have h2 : 0 ≤ √u * u := by positivity
  have hD : 0 ≤ D := by positivity
  have hmain : (1 + Φ + N) * u + velocityDensity (w t) x ≤
      (7 + 3 * D) * ((1 + √u) * u + velocityDensity (w t) x) := by
    have h1 := mul_le_mul_of_nonneg_right (show 1 + Φ + N ≤ 1 + 3 * D + 6 * √u by linarith) hu0
    nlinarith [mul_nonneg hD h2, mul_nonneg hD hw0]
  linarith [mul_le_mul_of_nonneg_left hmain hC0]

end FarTopology.InstantonClosed
