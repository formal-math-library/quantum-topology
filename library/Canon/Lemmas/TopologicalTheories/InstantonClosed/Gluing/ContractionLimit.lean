/-
Limits of solutions of the contraction with converging parameters.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ExceptionalSolutions
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.FrameBounds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyLimit

/-!
# Limits of solutions along a contraction

For a family of frames smooth in the parameter, the time and the point and extra coefficients
continuous in the parameter and the time the field of the contraction passes to limits of the
parameter and uniform limits of connections with one derivative.  So solutions at converging
parameters whose velocities decay with all derivatives at one exponential rate have a subsequence
converging with all derivatives, uniformly on the line, to a solution at the limit parameter.

## Main results

* `FarTopology.InstantonClosed.tendstoUniformly_iff_forall_tendsto`: uniform convergence on a
  compact space to a continuous limit is continuous convergence.
* `FarTopology.InstantonClosed.tendsto_pathField`: the field passes to limits.
* `FarTopology.InstantonClosed.tendsto_contractionGradient`: so do the gradients of the
  contraction.
* `FarTopology.InstantonClosed.exists_subseq_isPathSolution_of_decay`: the limit solution.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- **Uniform convergence on a compact space to a continuous function is continuous
convergence.** -/
theorem tendstoUniformly_iff_forall_tendsto {X E ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [PseudoMetricSpace E] {l : Filter ι} {F : ι → X → E} {f : X → E} (hf : Continuous f) :
    TendstoUniformly F f l ↔
      ∀ x, Tendsto (fun q : ι × X => F q.1 q.2) (l ×ˢ 𝓝 x) (𝓝 (f x)) := by
  rw [← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
    tendstoLocallyUniformly_iff_forall_tendsto]
  refine forall_congr' fun x => ?_
  have hx : Tendsto (fun q : ι × X => f q.2) (l ×ˢ 𝓝 x) (𝓝 (f x)) :=
    (hf.tendsto x).comp tendsto_snd
  rw [tendsto_uniformity_iff_dist_tendsto_zero, tendsto_iff_dist_tendsto_zero (a := f x)]
  rw [tendsto_iff_dist_tendsto_zero] at hx
  constructor <;> intro h
  · exact squeeze_zero (fun _ => dist_nonneg) (fun q => dist_triangle_left _ _ _)
      (by simpa using h.add hx)
  · exact squeeze_zero (fun _ => dist_nonneg) (fun q => dist_triangle_right _ _ _)
      (by simpa using hx.add h)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

section Fields

variable {F : ℝ → ℝ → OrientedFrame o}
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
  {ι : Type*} {l : Filter ι} {r : ι → ℝ} {r₀ : ℝ} (hr : Tendsto r l (𝓝 r₀))

include hF in
/-- At a fixed time the frames are a smooth path in the parameter. -/
theorem isSmoothFramePath_parameter (t : ℝ) : IsSmoothFramePath e fun s => F s t := by
  refine isSmoothFramePath_of_smooth fun a b => ?_
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × M => ((p.1, t), p.2) :=
    ContMDiff.prodMk (f := fun p : ℝ × M => ((p.1, t) : ℝ × ℝ)) (g := Prod.snd)
      ((contDiff_id.prodMk contDiff_const).comp_contMDiff contMDiff_fst) contMDiff_snd
  have hc := (hF a b).comp h
  simp only [Function.comp_def] at hc
  exact hc

include hF in
/-- The velocity of the frames at a point depends continuously on the parameter. -/
theorem continuous_pathVelocity_parameter (t : ℝ) (x : M) (a b : Fin 3) :
    Continuous fun s => pathVelocity e (F s) t x a b := by
  have hd : ∀ c d, Continuous fun s => deriv (fun τ => e.transition (F s τ) x c d) t := by
    intro c d
    have hm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) ∞ fun q : ℝ × ℝ => (q, x) :=
      contMDiff_id.prodMk contMDiff_const
    have hc := (hF c d).comp hm
    simp only [Function.comp_def] at hc
    have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => e.transition (F q.1 q.2) x c d :=
      contMDiff_iff_contDiff.1 hc
    have he : ∀ s, deriv (fun τ => e.transition (F s τ) x c d) t =
        fderiv ℝ (fun q : ℝ × ℝ => e.transition (F q.1 q.2) x c d) (s, t) (0, 1) := fun s =>
      ((hg.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv
    simp only [he]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
      ((hg.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const))
  simp only [pathVelocity, Matrix.mul_apply, Matrix.of_apply]
  refine continuous_finsetSum _ fun k _ => (hd a k).mul ?_
  have h := (((isSmoothFramePath_parameter hF t).smooth_symm k b).continuous).comp
    (continuous_id.prodMk (continuous_const (y := x)))
  refine h.congr fun s => ?_
  exact (congrFun (congrFun (congrFun (inv_transition e (F s t)) x) k) b).symm

variable [CompactSpace M]

include hr in
omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Forms moved by matrices continuous in the parameter and the point converge uniformly. -/
theorem tendstoUniformly_matForm_parameter {T : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ a b, Continuous fun p : ℝ × M => T p.1 p.2 a b) {B : ι → Form M} {L : Form M}
    (hL : ∀ a, Continuous (L a)) (h : ∀ a, TendstoUniformly (fun n => B n a) (L a) l) (a : Fin 3) :
    TendstoUniformly (fun n => matForm (T (r n)) (B n) a) (matForm (T r₀) L a) l := by
  have hT₀ : ∀ b, Continuous fun x => T r₀ x a b := fun b =>
    (hT a b).comp (continuous_const.prodMk continuous_id)
  rw [tendstoUniformly_iff_forall_tendsto
    (show Continuous (matForm (T r₀) L a) from continuous_finsetSum _ fun b _ =>
      (hT₀ b).smul (hL b))]
  refine fun x => tendsto_finsetSum _ fun b _ => ?_
  refine Tendsto.smul ?_ ((tendstoUniformly_iff_forall_tendsto (hL b)).1 (h b) x)
  exact ((hT a b).tendsto (r₀, x)).comp ((hr.comp tendsto_fst).prodMk_nhds tendsto_snd)

variable {B : ι → Form M} {L : Form M}

include hF hr in
omit [CompactSpace M] in
/-- The curvature in the frame of the parameter passes to limits. -/
theorem tendsto_starCurvature_parameter (t : ℝ) (x : M)
    (h0 : ∀ a, Tendsto (fun n => B n a x) l (𝓝 (L a x)))
    (h1 : ∀ k a, Tendsto (fun n => e.deriv k (B n a) x) l (𝓝 (e.deriv k (L a) x))) (a : Fin 3) :
    Tendsto (fun n => starCurvature (F (r n) t) (B n) a x) l
      (𝓝 (starCurvature (F r₀ t) L a x)) := by
  have hf := isSmoothFramePath_parameter hF t
  have hd : ∀ i b, Tendsto (fun n => (F (r n) t).deriv i (B n b) x) l
      (𝓝 ((F r₀ t).deriv i (L b) x)) := fun i b => by
    simp only [deriv_eq_sum_transition e (F _ t)]
    exact tendsto_finsetSum _ fun k _ => ((((hf.smooth i k).continuous.comp
      (continuous_id.prodMk (continuous_const (y := x)))).tendsto r₀).comp hr).smul (h1 k b)
  have hS : ∀ i j k, Tendsto (fun n => Manifold.structureFunction (F (r n) t).isFrame i j k x) l
      (𝓝 (Manifold.structureFunction (F r₀ t).isFrame i j k x)) := fun i j k =>
    (((isSmoothFamily_structureFunction hf i j k).continuous.comp
      (continuous_id.prodMk (continuous_const (y := x)))).tendsto r₀).comp hr
  simp only [starCurvature, Ring.lie_def]
  exact (((hd _ _).sub (hd _ _)).sub (tendsto_finsetSum _ fun k _ => (hS _ _ _).smul (h0 k))).add
    (((h0 _).mul (h0 _)).sub ((h0 _).mul (h0 _)))

include hF hr in
omit [CompactSpace M] in
/-- A path of gradients moved to the frames of the parameter passes to limits. -/
theorem tendsto_pathGradient_parameter {G : ℝ → ℝ → Form M → Form M} (t : ℝ) (x : M)
    (h : ∀ b, Tendsto (fun n => G (r n) t
        (matForm ((F (r n) t).transition e) (B n)) b x) l
      (𝓝 (G r₀ t (matForm ((F r₀ t).transition e) L) b x))) (a : Fin 3) :
    Tendsto (fun n => pathGradient e (F (r n)) (G (r n)) t (B n) a x) l
      (𝓝 (pathGradient e (F r₀) (G r₀) t L a x)) := by
  simp only [pathGradient, inv_transition, matForm]
  refine tendsto_finsetSum _ fun b _ => Tendsto.smul ?_ (h b)
  exact ((((isSmoothFramePath_parameter hF t).smooth_cofactor a b).continuous.comp
    (continuous_id.prodMk (continuous_const (y := x)))).tendsto r₀).comp hr

include hF hr in
omit [CompactSpace M] in
/-- **The field passes to limits** of the parameter and of connections with one derivative, if
the gradients do. -/
theorem tendsto_pathField {G : ℝ → ℝ → Form M → Form M} (t : ℝ) (x : M)
    (h0 : ∀ a, Tendsto (fun n => B n a x) l (𝓝 (L a x)))
    (h1 : ∀ k a, Tendsto (fun n => e.deriv k (B n a) x) l (𝓝 (e.deriv k (L a) x)))
    (h : ∀ b, Tendsto (fun n => G (r n) t
        (matForm ((F (r n) t).transition e) (B n)) b x) l
      (𝓝 (G r₀ t (matForm ((F r₀ t).transition e) L) b x))) (a : Fin 3) :
    Tendsto (fun n => pathField e (F (r n)) (G (r n)) t (B n) a x) l
      (𝓝 (pathField e (F r₀) (G r₀) t L a x)) :=
  ((tendsto_finsetSum _ fun b _ =>
      (((continuous_pathVelocity_parameter hF t x a b).tendsto r₀).comp hr).smul (h0 b)).add
    (tendsto_starCurvature_parameter hF hr t x h0 h1 a)).add
      (tendsto_pathGradient_parameter hF hr t x h a)

end Fields

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') (K : Homotopy P' π' P π) {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  {F : ℝ → ℝ → OrientedFrame o} {ρ : ℝ × ℝ → P.Element}

/-- The gradients of the composite pass to uniform limits of connections. -/
theorem tendsto_concatGradient (t : ℝ) {ι : Type*} {l : Filter ι} {B : ι → Form M} {L : Form M}
    (hB : ∀ n, IsConnection (B n)) (hL : IsConnection L)
    (h : ∀ a, TendstoUniformly (fun n => B n a) (L a) l) (a : Fin 3) (x : M) :
    Tendsto (fun n => concatGradient H K T t (B n) a x) l (𝓝 (concatGradient H K T t L a x)) := by
  by_cases ht : t ≤ 0
  · simp only [concatGradient, if_pos ht]
    exact tendsto_baseGradient H (t + T) hB hL h a x
  · simp only [concatGradient, if_neg ht]
    exact tendsto_finsetSum _ fun b _ => (tendsto_baseGradient K (t - T)
      (fun n => isConnection_matForm _ _ (hB n)) (isConnection_matForm _ _ hL)
      (tendstoUniformly_matForm e e' h) b x).const_smul _

/-- **The gradients of the contraction pass to limits** of the parameter and uniform limits of
connections, for extra coefficients continuous in the parameter and the time. -/
theorem tendsto_contractionGradient (hρ : Continuous ρ) (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i)
    {ι : Type*} {l : Filter ι} {r : ι → ℝ} {r₀ : ℝ} (hr : Tendsto r l (𝓝 r₀)) (t : ℝ)
    {B : ι → Form M} {L : Form M} (hB : ∀ n, IsConnection (B n)) (hL : IsConnection L)
    (h : ∀ a, TendstoUniformly (fun n => B n a) (L a) l) (a : Fin 3) (x : M) :
    Tendsto (fun n => contractionGradient H K T c (r n) t (B n) a x) l
      (𝓝 (contractionGradient H K T c r₀ t L a x)) := by
  have hs : Tendsto (fun n => contractionStep (r n)) l (𝓝 (contractionStep r₀)) :=
    ((Real.smoothTransition.continuous.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).tendsto r₀).comp hr
  obtain ⟨N, hN⟩ := P.exists_norm_gradient_le
  have hρn : Tendsto (fun n => ‖ρ (r n, t) - ρ (r₀, t)‖) l (𝓝 0) := by
    rw [← tendsto_iff_norm_sub_tendsto_zero]
    exact ((hρ.comp (continuous_id.prodMk continuous_const)).tendsto r₀).comp hr
  have hextra : Tendsto (fun n => P.gradient (ρ (r n, t)) (B n) a x) l
      (𝓝 (P.gradient (ρ (r₀, t)) L a x)) := by
    refine Tendsto.congr_dist (tendsto_gradient P (ρ (r₀, t)) hB hL h a x) ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using hρn.const_mul N)
    rw [dist_comm, dist_eq_norm]
    refine le_of_eq_of_le (congrArg _ ?_) (hN (ρ (r n, t) - ρ (r₀, t)) (B n) (hB n) a x)
    simp only [PerturbationFamily.gradient]
    rw [← (P.summable_gradient _ (hB n) a x).tsum_sub (P.summable_gradient _ (hB n) a x)]
    exact tsum_congr fun i => (sub_smul _ _ _).symm
  have hsplit : ∀ s A, contractionGradient H K T c s t A a x =
      (1 - contractionStep s) • concatGradient H K T t A a x +
        contractionStep s • P.gradient π A a x + P.gradient (ρ (s, t)) A a x := fun s A => by
    simp only [contractionGradient, Pi.add_apply, Pi.smul_apply, hc]
    rfl
  simp only [hsplit]
  exact ((((tendsto_const_nhds.sub hs).smul (tendsto_concatGradient H K t hB hL h a x))).add
    (hs.smul (tendsto_gradient P π hB hL h a x))).add hextra

/-- **A limit of solutions at converging parameters solves the equation at the limit parameter**:
the values converge uniformly, the derivatives along the frame and the velocities pointwise. -/
theorem formVelocity_eq_pathField_of_limit
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    (hρ : Continuous ρ) (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i) {ι : Type*} {l : Filter ι}
    [l.NeBot] {r : ι → ℝ} {r₀ : ℝ} (hr : Tendsto r l (𝓝 r₀)) {A : ι → ℝ → Form M}
    {L : ℝ → Form M} {t : ℝ} (hA : ∀ n, IsConnection (A n t)) (hL : IsConnection (L t))
    (hflow : ∀ n, formVelocity (A n) t =
      pathField e (F (r n)) (contractionGradient H K T c (r n)) t (A n t))
    (h0 : ∀ a, TendstoUniformly (fun n => A n t a) (L t a) l)
    (h1 : ∀ k a x, Tendsto (fun n => e.deriv k (A n t a) x) l (𝓝 (e.deriv k (L t a) x)))
    (hv : ∀ a x, Tendsto (fun n => formVelocity (A n) t a x) l (𝓝 (formVelocity L t a x))) :
    formVelocity L t = pathField e (F r₀) (contractionGradient H K T c r₀) t (L t) := by
  funext a x
  refine tendsto_nhds_unique (hv a x) (Tendsto.congr (fun n => by rw [hflow n]) ?_)
  refine tendsto_pathField hF hr t x (fun b => (h0 b).tendsto_at x) (fun k b => h1 k b x)
    (fun b => ?_) a
  refine tendsto_contractionGradient H K hρ hc hr t
    (fun n => isConnection_matForm _ _ (hA n)) (isConnection_matForm _ _ hL) (fun i => ?_) b x
  exact tendstoUniformly_matForm_parameter hr (T := fun s => (F s t).transition e)
    (fun a b => ((isSmoothFramePath_parameter hF t).smooth_symm a b).continuous)
    (fun i => (hL i).1.continuous) h0 i

variable [T2Space M] [ConnectedSpace M]

/-- **A subsequence converges to a solution at the limit parameter.**  Solutions along the
contraction at converging parameters, from one connection, whose velocities decay with all
derivatives at one exponential rate have a subsequence converging with all derivatives, uniformly
on the line, to a solution from that connection at the limit parameter, and their ends converge
uniformly to its end. -/
theorem exists_subseq_isPathSolution_of_decay
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    (hρ : Continuous ρ) (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i) {r : ℕ → ℝ} {r₀ : ℝ}
    (hr : Tendsto r atTop (𝓝 r₀)) {α : Form M} (hα : IsConnection α) {β : ℕ → Form M}
    {A : ℕ → ℝ → Form M}
    (hA : ∀ n, IsPathSolution e (F (r n)) (contractionGradient H K T c (r n)) α (β n) (A n))
    {δ : ℝ} (hδ : 0 < δ) {C : ℕ → List (Fin 3) → ℝ}
    (hdec : ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤
      C j w * Real.exp (-δ * |t|)) :
    ∃ (φ : ℕ → ℕ) (L : ℝ → Form M) (γ : Form M), StrictMono φ ∧ IsConnection γ ∧
      IsPathSolution e (F r₀) (contractionGradient H K T c r₀) α γ L ∧
      (∀ i, TendstoUniformly (fun n => β (φ n) i) (γ i) atTop) ∧
      ∀ j w i, TendstoUniformly
        (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A (φ n)) p.1 i) p.2)
        (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop := by
  obtain ⟨φ, L, γ, hφ, hγ, hL, hLs, hL0, hL1, hend, hu⟩ := exists_subseq_limit_from_start hα
    (fun n => (hA n).1) (fun n => (hA n).2.1) (fun n => (hA n).2.2.2.1) (fun n => (hA n).2.2.2.2)
    hδ hdec
  refine ⟨φ, L, γ, hφ, hγ, ⟨hL, hLs, fun t a x => ?_, hL0, hL1⟩, hend, hu⟩
  exact congrFun (congrFun (formVelocity_eq_pathField_of_limit H K hF hρ hc
    (hr.comp hφ.tendsto_atTop) (fun n => (hA (φ n)).1 t) (hL t)
    (fun n => funext fun a => funext fun x => (hA (φ n)).2.2.1 t a x)
    (fun i => Metric.tendstoUniformly_iff.2
      fun ε hε => (Metric.tendstoUniformly_iff.1 (hu 0 [] i) ε hε).mono fun n hn y => hn (t, y))
    (fun k i y => (hu 0 [k] i).tendsto_at (t, y)) fun i y => (hu 1 [] i).tendsto_at (t, y)) a) x

end FarTopology.InstantonClosed

end
