/-
Time dependent data on the cylinder for the contraction of interpolating data and their reverse.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyEnds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyInverse

/-!
# The time dependent data of the contraction

Interpolating data followed by their reverse are no interpolating data: between them the
perturbation is the one of the second space.  So the equation is written for any path of frames
and any path of gradients in the components of the first frame, and the composite and its
contraction to the constant data are instances of it.

* `FarTopology.InstantonClosed.pathField`: the field of a path of frames and a path of gradients;
  for the paths of interpolating data it is theirs (`pathField_homotopy`).
* `FarTopology.InstantonClosed.pathField_contraction_zero_of_neg`, `..._of_pos`: at the start of
  the contraction it is the field of the first data, translated, then that of the second.
* `FarTopology.InstantonClosed.pathField_contraction_one`: at its end it is that of the first
  perturbation, so the rigid solutions there are constant (`rigid_contraction_one_subset`).
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- Transitions compose. -/
theorem transition_mul_transition (e e' f : OrientedFrame o) (x : M) :
    e'.transition f x * e.transition e' x = e.transition f x := by
  ext a b
  rw [Matrix.mul_apply, transition_apply_eq_sum e' e f x a b]

variable (e) in
/-- The matrix field `Ṫ T⁻¹` of a path of frames, written from the frame `e`. -/
def pathVelocity (F : ℝ → OrientedFrame o) (t : ℝ) (x : M) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun a b => deriv (fun s => e.transition (F s) x a b) t) * (e.transition (F t) x)⁻¹

variable (e) in
/-- A path of gradients given in the components of `e`, moved to the metric and the components of
the frame of each time. -/
def pathGradient (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M) (t : ℝ) (A : Form M) :
    Form M :=
  matForm (fun x => (e.transition (F t) x).det • (e.transition (F t) x).transpose⁻¹)
    (G t (matForm (fun x => (e.transition (F t) x)⁻¹) A))

variable (e) in
/-- The field of the time dependent flow equation of a path of frames and a path of gradients. -/
def pathField (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M) (t : ℝ) (A : Form M) : Form M :=
  matForm (pathVelocity e F t) A + starCurvature (F t) A + pathGradient e F G t A

/-- The velocity at one time depends on the path of frames near that time alone. -/
theorem pathVelocity_congr {F F' : ℝ → OrientedFrame o} {t : ℝ}
    (hF : ∀ᶠ s in 𝓝 t, F s = F' s) : pathVelocity e F t = pathVelocity e F' t :=
  funext fun x => by
    rw [pathVelocity, pathVelocity, hF.self_of_nhds]
    congr 2
    funext a b
    exact (EventuallyEq.deriv_eq (hF.mono fun s hs => by simp [hs]))

/-- The field at one time depends on the paths of frames near that time alone, and on the gradient
at that time. -/
theorem pathField_congr {F F' : ℝ → OrientedFrame o} {G G' : ℝ → Form M → Form M} {t : ℝ}
    (hF : ∀ᶠ s in 𝓝 t, F s = F' s) (hG : G t = G' t) (A : Form M) :
    pathField e F G t A = pathField e F' G' t A := by
  rw [pathField, pathField, pathVelocity_congr hF, pathGradient, pathGradient, hF.self_of_nhds,
    hG]

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element}

/-- For the paths of interpolating data the field is theirs. -/
theorem pathField_homotopy (H : Homotopy P π P' π') (t : ℝ) (A : Form M) :
    pathField e H.frame H.baseGradient t A =
      matForm (H.frameVelocity t) A + starCurvature (H.frame t) A + H.gradient t A :=
  rfl

/-- The gradients along `H` translated back by `T` and then along the reversed data `K` translated
forward by `T`, the latter moved to the components of `e`. -/
def concatGradient (H : Homotopy P π P' π') (K : Homotopy P' π' P π) (T t : ℝ) (A : Form M) :
    Form M :=
  if t ≤ 0 then H.baseGradient (t + T) A
  else matForm (fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x).transpose)
    (K.baseGradient (t - T) (matForm (e.transition e') A))

/-- The step of the contraction in the parameter: `0` up to `1/4` and `1` from `3/4` on. -/
def contractionStep (r : ℝ) : ℝ :=
  Real.smoothTransition (2 * r - 1 / 2)

/-- Up to `1/4` the step is `0`. -/
theorem contractionStep_of_le {r : ℝ} (hr : r ≤ 1 / 4) : contractionStep r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- From `3/4` on the step is `1`. -/
theorem contractionStep_of_ge {r : ℝ} (hr : 3 / 4 ≤ r) : contractionStep r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The gradients of the contraction: those of the composite straightened to the constant gradient
of `π` by the step of the parameter, with extra coefficients `c` in the space of `P`. -/
def contractionGradient (H : Homotopy P π P' π') (K : Homotopy P' π' P π) (T : ℝ)
    (c : ℝ → ℝ → ℕ → ℝ) (r t : ℝ) (A : Form M) : Form M :=
  (1 - contractionStep r) • concatGradient H K T t A + contractionStep r • P.gradient π A +
    fun a x => ∑' i, c r t i • P.grad i A a x

variable (H : Homotopy P π P' π') (K : Homotopy P' π' P π) {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  {F : ℝ → ℝ → OrientedFrame o}

/-- Without extra coefficients the contraction starts at the composite. -/
theorem contractionGradient_zero (hc : c 0 = 0) (t : ℝ) :
    contractionGradient H K T c 0 t = concatGradient H K T t := by
  funext A a x
  simp [contractionGradient, contractionStep_of_le (r := 0) (by norm_num), hc]

/-- A path of frames that is near a time that of `H` translated has the velocity of `H`. -/
theorem pathVelocity_translate {F : ℝ → OrientedFrame o} {t : ℝ}
    (hF : ∀ᶠ s in 𝓝 t, F s = H.frame (s + T)) :
    pathVelocity e F t = H.frameVelocity (t + T) := by
  rw [pathVelocity_congr (F' := fun s => H.frame (s + T)) hF]
  funext x
  simp only [pathVelocity, Homotopy.frameVelocity, Homotopy.matrix]
  congr 2
  funext a b
  exact deriv_comp_add_const (fun s => e.transition (H.frame s) x a b) T t

/-- A path of frames that is near a time that of the reversed data translated has, seen from the
first frame, their velocity. -/
theorem pathVelocity_translate_reversed {F : ℝ → OrientedFrame o} {t : ℝ}
    (hF : ∀ᶠ s in 𝓝 t, F s = K.frame (s - T)) :
    pathVelocity e F t = K.frameVelocity (t - T) := by
  rw [pathVelocity_congr (F' := fun s => K.frame (s - T)) hF]
  funext x
  have hS : IsUnit (e.transition e' x).det := (det_transition_pos e e' x).ne'.isUnit
  have hmul : ∀ s, e.transition (K.frame s) x =
      e'.transition (K.frame s) x * e.transition e' x := fun s =>
    (transition_mul_transition e e' (K.frame s) x).symm
  have hd : ∀ a b, DifferentiableAt ℝ (fun s => e'.transition (K.frame s) x a b) (t - T) :=
    fun a b =>
      (((K.smooth_frame a b).comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable
        (by simp)).differentiableAt
  have hder : Matrix.of (fun a b => deriv (fun s => e.transition (K.frame (s - T)) x a b) t) =
      Matrix.of (fun a b => deriv (fun s => e'.transition (K.frame s) x a b) (t - T)) *
        e.transition e' x := by
    ext a b
    rw [Matrix.of_apply, Matrix.mul_apply,
      deriv_comp_sub_const (fun s => e.transition (K.frame s) x a b) T t]
    simp only [hmul, Matrix.mul_apply, Matrix.of_apply]
    rw [deriv_fun_sum fun k _ => (hd a k).mul_const _]
    exact Finset.sum_congr rfl fun k _ => deriv_mul_const (hd a k) _
  rw [pathVelocity, hder, hmul (t - T), Matrix.mul_inv_rev, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left _ _ hS]
  rfl

/-- Up to the time `0` the start of the contraction has the gradient of `H`, translated. -/
theorem pathGradient_contraction_zero_of_nonpos (hF : ∀ t ≤ 0, F 0 t = H.frame (t + T))
    (hc : c 0 = 0) {t : ℝ} (ht : t ≤ 0) :
    pathGradient e (F 0) (contractionGradient H K T c 0) t = H.gradient (t + T) := by
  funext A
  simp [pathGradient, contractionGradient_zero H K hc, concatGradient, ht, hF t ht,
    Homotopy.gradient, Homotopy.matrix]

/-- After the time `0` the start of the contraction has the gradient of the reversed data, in the
frame of their time. -/
theorem pathGradient_contraction_zero_of_pos (hF : ∀ t, 0 ≤ t → F 0 t = K.frame (t - T))
    (hc : c 0 = 0) {t : ℝ} (ht : 0 < t) :
    pathGradient e (F 0) (contractionGradient H K T c 0) t = K.gradient (t - T) := by
  funext A
  have hS : ∀ x, IsUnit (e.transition e' x).det := fun x => (det_transition_pos e e' x).ne'.isUnit
  have hmul : ∀ x, e.transition (K.frame (t - T)) x =
      e'.transition (K.frame (t - T)) x * e.transition e' x := fun x =>
    (transition_mul_transition e e' (K.frame (t - T)) x).symm
  have h1 : (fun x => e.transition e' x * (e.transition (K.frame (t - T)) x)⁻¹) =
      fun x => (e'.transition (K.frame (t - T)) x)⁻¹ := funext fun x => by
    rw [hmul, Matrix.mul_inv_rev, Matrix.mul_nonsing_inv_cancel_left _ _ (hS x)]
  have h2 : (fun x => ((e.transition (K.frame (t - T)) x).det •
        (e.transition (K.frame (t - T)) x).transpose⁻¹) *
        (((e.transition e' x).det)⁻¹ • (e.transition e' x).transpose)) =
      fun x => (e'.transition (K.frame (t - T)) x).det •
        (e'.transition (K.frame (t - T)) x).transpose⁻¹ := funext fun x => by
    rw [hmul, Matrix.det_mul, Matrix.transpose_mul, Matrix.mul_inv_rev, smul_mul_smul_comm,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (by rw [Matrix.det_transpose]; exact hS x),
      Matrix.mul_one, mul_assoc, mul_inv_cancel₀ (det_transition_pos e e' x).ne', mul_one]
  simp only [pathGradient, contractionGradient_zero H K hc, concatGradient, if_neg ht.not_ge,
    hF t ht.le, matForm_matForm, Homotopy.gradient, Homotopy.matrix]
  rw [h1, h2]

/-- **At the start of the contraction, before the time `0`, the equation is that of `H`.** -/
theorem pathField_contraction_zero_of_neg (hF : ∀ t ≤ 0, F 0 t = H.frame (t + T)) (hc : c 0 = 0)
    {t : ℝ} (ht : t < 0) (A : Form M) :
    pathField e (F 0) (contractionGradient H K T c 0) t A =
      matForm (H.frameVelocity (t + T)) A + starCurvature (H.frame (t + T)) A +
        H.gradient (t + T) A := by
  rw [pathField, pathVelocity_translate H ((eventually_lt_nhds ht).mono fun s hs => hF s hs.le),
    pathGradient_contraction_zero_of_nonpos H K hF hc ht.le, hF t ht.le]

/-- **At the start of the contraction, after the time `0`, the equation is that of the reversed
data**, in the frame of their time. -/
theorem pathField_contraction_zero_of_pos (hF : ∀ t, 0 ≤ t → F 0 t = K.frame (t - T))
    (hc : c 0 = 0) {t : ℝ} (ht : 0 < t) (A : Form M) :
    pathField e (F 0) (contractionGradient H K T c 0) t A =
      matForm (K.frameVelocity (t - T)) A + starCurvature (K.frame (t - T)) A +
        K.gradient (t - T) A := by
  rw [pathField, pathVelocity_translate_reversed K
      ((eventually_gt_nhds ht).mono fun s hs => hF s hs.le),
    pathGradient_contraction_zero_of_pos H K hF hc ht, hF t ht.le]

omit [MeasurableSpace M] [BorelSpace M] in
/-- A constant path of frames does not move the components. -/
theorem pathVelocity_const (t : ℝ) : pathVelocity e (fun _ : ℝ => e) t = fun _ => 0 :=
  funext fun x => by
    have : (Matrix.of fun a b : Fin 3 => deriv (fun _ : ℝ => e.transition e x a b) t) = 0 := by
      ext a b
      simp
    rw [pathVelocity, this, zero_mul]

/-- At the end of the contraction the gradient is that of the first perturbation. -/
theorem pathGradient_contraction_one (hF : ∀ t, F 1 t = e) (hc : c 1 = 0) :
    pathGradient e (F 1) (contractionGradient H K T c 1) = fun _ => P.gradient π := by
  funext t A a x
  simp [pathGradient, hF, transition_self_eq_one, matForm_one, contractionGradient,
    contractionStep_of_ge (r := 1) (by norm_num), hc]

/-- **At the end of the contraction the equation is that of the first perturbation.** -/
theorem pathField_contraction_one (hF : ∀ t, F 1 t = e) (hc : c 1 = 0) (t : ℝ) (A : Form M) :
    pathField e (F 1) (contractionGradient H K T c 1) t A = vectorField P π A := by
  rw [pathField, pathGradient_contraction_one H K hF hc, funext hF, pathVelocity_const,
    matForm_zero, zero_add, vectorField]

variable (e) in
/-- The linearised operator at the time `t` and the connection `A` of a path of frames and a path
of gradients, without the time derivative. -/
def pathOperatorAt (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M) (t : ℝ) (A : Form M)
    (u : Pair M) : Pair M :=
  extendedHessian (F t) A u +
    (fun x => (pathVelocity e F t x).trace • u.1 x,
      (fun a x => deriv (fun s : ℝ => pathGradient e F G t (A + s • u.2) a x) 0) +
        matForm (pathVelocity e F t) u.2)

variable (e) in
/-- The linearised operator along a path of connections. -/
def pathLinearization (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M) (A : ℝ → Form M)
    (u : PairPath M) : PairPath M :=
  fun t => timeDeriv u t - pathOperatorAt e F G t (A t) (u t)

variable (e) in
/-- The path `A` solves the equation of a path of frames and a path of gradients from `α` to `β`,
approaching both exponentially with all derivatives. -/
def IsPathSolution (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M) (α β : Form M)
    (A : ℝ → Form M) : Prop :=
  (∀ t, IsConnection (A t)) ∧
    (∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A p.1 a p.2) ∧
    (∀ t a x, deriv (fun s => A s a x) t = pathField e F G t (A t) a x) ∧
    IsExpSmall e (Iic 0) (fun t => (0, A t - α)) ∧
    IsExpSmall e (Ici 0) (fun t => (0, A t - β))

omit K in
/-- For the paths of interpolating data the solutions are theirs. -/
theorem isPathSolution_homotopy (α β : Form M) (A : ℝ → Form M) :
    IsPathSolution e H.frame H.baseGradient α β A ↔ H.IsFlowLine α β A :=
  Iff.rfl

omit K in
/-- For the paths of interpolating data the linearised operator is theirs. -/
theorem pathLinearization_homotopy (A : ℝ → Form M) (u : PairPath M) :
    pathLinearization e H.frame H.baseGradient A u = H.linearizedOperator A u :=
  rfl

/-- **The solutions at the end of the contraction are the trajectories of the first
perturbation.** -/
theorem isPathSolution_contraction_one (hF : ∀ t, F 1 t = e) (hc : c 1 = 0) (α β : Form M)
    (A : ℝ → Form M) :
    IsPathSolution e (F 1) (contractionGradient H K T c 1) α β A ↔ IsFlowLine P π α β A := by
  simp only [IsPathSolution, IsFlowLine, pathField_contraction_one H K hF hc]

/-- At the end of the contraction the linearised operator is that of the first perturbation. -/
theorem pathLinearization_contraction_one (hF : ∀ t, F 1 t = e) (hc : c 1 = 0) (A : ℝ → Form M)
    (u : PairPath M) :
    pathLinearization e (F 1) (contractionGradient H K T c 1) A u =
      linearizedOperator P π A u := by
  funext t
  simp only [pathLinearization, linearizedOperator, pathOperatorAt, hessian]
  rw [pathGradient_contraction_one H K hF hc, funext hF, pathVelocity_const, matForm_zero]
  simp only [Matrix.trace_zero, zero_smul, add_zero]
  rfl

/-- **At the end of the contraction the rigid solutions are constant**: one with injective
linearised operator from the representative of `a` to a connection of the class `b` is the
constant one and `a = b`. -/
theorem rigid_contraction_one_subset [T2Space M] [CompactSpace M] (hF : ∀ t, F 1 t = e)
    (hc : c 1 = 0) (d : OrientationData P π) {a b : IrreducibleCriticalClass P π}
    {A : ℝ → Form M} {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (h : IsPathSolution e (F 1) (contractionGradient H K T c 1) (d.rep a)
      (gaugeTransform e g (d.rep b)) A)
    (hinj : ∀ u ∈ sections e,
      pathLinearization e (F 1) (contractionGradient H K T c 1) A u = 0 → u = 0) :
    a = b ∧ A = fun _ => d.rep a :=
  rigid_flowLine_subset d hg ((isPathSolution_contraction_one H K hF hc _ _ A).1 h)
    fun u hu h0 => hinj u hu (by rw [pathLinearization_contraction_one H K hF hc, h0])

end FarTopology.InstantonClosed
