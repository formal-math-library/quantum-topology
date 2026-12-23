/-
Paths of solutions in Coulomb gauge at negative times as paths of points of the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.ChartPoints
import Canon.Lemmas.MonopoleFloer.Limits.SolutionLines
import Canon.Lemmas.MonopoleFloer.Reducible.RadialEquation
import Canon.Lemmas.MonopoleFloer.StableManifold.Equation
import Canon.Lemmas.MonopoleFloer.StableManifold.Phases

/-!
# Half-line solutions in Coulomb gauge

A path of triples, which solves the equation of the flow in Coulomb gauge at negative times and
converges exponentially at the early end, records a path of points of the blow-up which moves
against the gradient at these times and converges, after gauge transformations which depend on the
time.

## Main results

* `MonopoleFloer.IsCoulombPath.exists_temporalPhases`: the gauge transformations.
* `MonopoleFloer.IsCoulombFlow.exists_tendsToPoint`: the limits.
* `MonopoleFloer.IsCoulombFlow.tangentTimeDeriv_scaledPoint`: the equation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_slice contMDiff_timeDeriv)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction direction_sq_add_sq_add_sq norm_spinorSMul)
open FurtherProofs.InstantonKnot (eq_of_forall_inner_basis)
open SemilinearFlow (rotate)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- A function with `R' = - R` at negative times, which converges at the early end, vanishes at
these times. -/
private theorem eq_zero_of_deriv_eq_neg {R : ℝ → ℝ} (hR : ∀ t ≤ 0, HasDerivAt R (-R t) t) {l : ℝ}
    (hl : Tendsto R atBot (𝓝 l)) {t : ℝ} (ht : t ≤ 0) : R t = 0 := by
  have h1 (t : ℝ) (ht : t ≤ 0) : R t = R 0 * Real.exp (-t) := by
    simpa [radialSolution] using eq_mul_radialSolution_of_mem (Λ := fun _ => 1) continuous_const
      (convex_Iic 0) (mem_Iic.2 le_rfl) (fun t ht => (hR t ht).congr_deriv (by ring)) ht
  have h2 : R 0 = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono
      fun t ht => ?_)) ((hl.mul Real.tendsto_exp_atBot).trans_eq (by rw [mul_zero]))
    rw [h1 t ht, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [h1 t ht, h2, zero_mul]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} {ι P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))}
  {lam : ι → ℝ} {s : ℝ} {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N) {ε : P}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include h hu hu0

/-- Smooth paths of triples which solve the equation of the flow at a time move against the vector
field there. -/
theorem IsCoulombFlow.hasDerivAt_of_inner {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t)) {t : ℝ}
    (h0 : (extendedSection.symm ⇑(v t)).2.2 ≠ 0)
    (hd : ∀ k, HasDerivAt (fun t => ⟪b k, hT.embed 2 (v t)⟫)
      (⟪b k, -N 0 ε (hT.embed 2 (v t))⟫ - lam k * ⟪b k, hT.embed 2 (v t)⟫) t) (y : Y) :
    HasDerivAt (fun r => v r y)
      (-extendedSection (coulombField e.isFrame u s (q ε) (extendedSection.symm ⇑(v t))) y) t := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hv' := contMDiff_timeDeriv hv
  let v' (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_slice hv' t)
  have hd' (t : ℝ) (z : Y) : HasDerivAt (fun s => v s z) (v' t z) t :=
    FarTopology.InstantonClosed.hasDerivAt_timePartial hv t z
  obtain ⟨w, hw, hN⟩ := h.exists_value ε (v t) h0
  have h1 : hT.embed 2 (v' t - freeOperator hn (v t)) = -N 0 ε (hT.embed 2 (v t)) := by
    refine eq_of_forall_inner_basis (b := b) fun k => ?_
    have h2 := SemilinearFlow.isSolution_embed h.exists_eigenvector
      (fun t => hj.hasDerivAt_embed hv (hd' t) 2) k t
    exact sub_left_injective (h2.unique (hd k))
  rw [hN, ← map_neg] at h1
  have h2 := hT.embed_injective 2 h1
  rw [neg_add, ← sub_eq_add_neg] at h2
  have h3 : v' t = -w := sub_left_injective h2
  refine (hd' t y).congr_deriv ?_
  rw [h3]
  exact congrArg (fun f => -f y) hw

omit h hu in
/-- The points which converging triples record converge, after gauge transformations which do so. -/
theorem tendsToPoint_pairPoint_gaugeField [ConnectedSpace Y] (hj : IsJetScale hT)
    {v : ℝ → FrameFields e.isFrame SpinorPair} {l : Filter ℝ} [l.IsCountablyGenerated]
    {x : FrameFields e.isFrame SpinorPair} (hx0 : (extendedSection.symm ⇑x).2.2 ≠ 0)
    (hx : ∀ m, Tendsto (fun t => hT.embed m (v t)) l (𝓝 (hT.embed m x))) {θ : ℝ → Y → ℝ}
    (hθ : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ t)) {Θ : Y → ℝ} (hΘ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Θ)
    (hl : TendsSmoothly e.toFun l θ Θ) :
    TendsToPoint e.toFun l (fun t => pairPoint e.toFun (gaugeField e.isFrame u
        (fun y => Complex.exp (θ t y * Complex.I)) (extendedSection.symm ⇑(v t)).2))
      (pairPoint e.toFun (gaugeField e.isFrame u (fun y => Complex.exp (Θ y * Complex.I))
        (extendedSection.symm ⇑x).2)) := by
  have hg {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  have hz (t : ℝ) := (isSmoothExtended_symm (v t).contMDiff).2
  have hxs := (isSmoothExtended_symm x.contMDiff).2
  have h1 := tendsToField_gaugeField e.isFrame hn (fun t => hg (hθ t)) (hg hΘ)
    (isSupClose_exp e.isFrame hθ hΘ ((tendsSmoothly_iff_isSupClose e.isFrame hθ hΘ).1 hl)) hz hxs
      (tendsSmoothly_triple (hj.tendsSmoothly hx)).2
  have h2 := tendsToPoint_blowUp e.isFrame
    (fun t => isSmoothField_gaugeField hn (hg (hθ t)) (hz t))
    (isSmoothField_gaugeField hn (hg hΘ) hxs) (fun h => hx0 (funext fun y => norm_eq_zero.1
      ((norm_spinorSMul (direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) ((hg hΘ).2 y)
        _).symm.trans (norm_eq_zero.2 (congrFun h y))))) h1
  exact ⟨h2.1, h2.2.1.sub_const 1, h2.2.2⟩

variable [ConnectedSpace Y]

omit h in
/-- **The phases of a family of paths** which starts at the triples of a path on the blow-up lead
this path back to temporal gauge. -/
theorem IsCoulombPath.exists_temporalPhases {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
    {Z : ℝ → ℝ → FrameFields e.isFrame SpinorPair} (hZ0 : Z 0 = v)
    (hZ : ∀ n, ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (Z p.1 p.2)) :
    ∃ Θ : ℝ → ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : (Fin 2 → ℝ) × Y => Θ (p.1 0) (p.1 1) p.2) ∧ (∀ t, Θ 0 t = -θ t) ∧
      (∀ r, Θ r 0 = -θ 0) ∧
      (∀ r t y, HasDerivAt (fun t => Θ r t y) ((extendedSection.symm ⇑(Z r t)).1 y) t) ∧
      ∀ r, (∃ z : FrameFields e.isFrame SpinorPair, (extendedSection.symm ⇑z).1 = 0 ∧ ∀ n, ∃ C,
          ∃ μ > 0, ∀ t ≤ 0, ‖hT.embed n (Z r t) - hT.embed n z‖ ≤ C * Real.exp (μ * t)) →
        ∃ f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ TendsSmoothly e.toFun atBot (Θ r) f := by
  obtain ⟨Θ, hΘ, hΘ0, hΘt, hΘl⟩ := exists_phases hu hu0 hZ
  have hθ0 := contMDiff_slice hv.contMDiff 0
  refine ⟨fun r t => Θ r t + -θ 0, hΘ.add (hθ0.neg.comp contMDiff_snd), fun t => ?_,
    fun r => funext fun y => by simp [hΘ0], fun r t y => (hΘt r t y).add_const _, fun r hr => ?_⟩
  · have h1 (y : Y) (t : ℝ) : HasDerivAt (fun t => Θ 0 t y + θ t y) 0 t := by
      refine ((hΘt 0 t y).add (FarTopology.InstantonClosed.hasDerivAt_timePartial hv.contMDiff t
        y)).congr_deriv ?_
      rw [hZ0, hv.coe_eq, LinearEquiv.symm_apply_apply]
      exact neg_add_cancel _
    funext y
    have h2 := is_const_of_deriv_eq_zero (fun t => (h1 y t).differentiableAt)
      (fun t => (h1 y t).deriv) t 0
    rw [hΘ0, zero_add] at h2
    simp only [Pi.add_apply, Pi.neg_apply, ← h2]
    ring
  · obtain ⟨f, hf, hfl⟩ := hΘl r hr
    have hs (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Θ r t) :=
      hΘ.comp ((contMDiff_const (c := ![r, t])).prodMk contMDiff_id)
    exact ⟨f + -θ 0, hf.add hθ0.neg, tendsSmoothly_add e.isFrame hs (fun _ => hθ0.neg) hf hθ0.neg
      hfl fun w ε hε => .of_forall fun t y => by simpa using hε⟩

/-- **The limits** of a path of triples which converges to a triple of the circle of `x`. -/
theorem IsCoulombFlow.exists_tendsToPoint {c : BlownUp Y} (hc : IsConfiguration e.toFun c)
    {x z : FrameFields e.isFrame SpinorPair} (hx : ⇑x = extendedSection (0, c.toPair)) {φ : ℝ}
    (hz : hT.embed 2 z = rotate J φ (hT.embed 2 x)) {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ n, ∃ C, ∃ μ > 0, ∀ t ≤ 0, ‖hT.embed n (v t) - hT.embed n z‖ ≤ C * Real.exp (μ * t)) :
    (extendedSection.symm ⇑z).1 = 0 ∧ ∀ (Θ : ℝ → Y → ℝ) (f : Y → ℝ),
      (∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Θ t)) → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      TendsSmoothly e.toFun atBot Θ f → ∃ g ∈ gaugeGroup Y, TendsToPoint e.toFun atBot
        (fun t => pairPoint e.toFun (gaugeField e.isFrame u
          (fun y => Complex.exp (Θ t y * Complex.I)) (extendedSection.symm ⇑(v t)).2))
        (c.gauge e.isFrame u g) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hgφ := const_mem_gaugeGroup (Y := Y) (Complex.norm_exp_ofReal_mul_I φ)
  rw [rotate_embed hu0 h.exists_phase] at hz
  have hzs : extendedSection.symm ⇑z = (0, gaugeField e.isFrame u
      (fun _ => Complex.exp (φ * Complex.I)) c.toPair) := by
    rw [hT.embed_injective 2 hz, coe_turnFields, LinearEquiv.symm_apply_apply, hx,
      LinearEquiv.symm_apply_apply, gaugeField_const]
  refine ⟨by rw [hzs], fun Θ f hΘ hf hl => ?_⟩
  have hzm (m : ℕ) : Tendsto (fun t => hT.embed m (v t)) atBot (𝓝 (hT.embed m z)) := by
    obtain ⟨C, μ, hμ, hC⟩ := hv m
    have h1 := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hμ)).const_mul C
    rw [mul_zero] at h1
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun t => norm_nonneg _)
      ((eventually_le_atBot 0).mono hC) h1)
  have h1 := tendsToPoint_pairPoint_gaugeField hu0 hj (x := z) (by
    rw [hzs, ← toPair_gauge]
    exact smul_ne_zero (by linarith [(hc.gauge hn hgφ hu0).2.1])
      (spinor_ne_zero (hc.gauge hn hgφ hu0))) hzm hΘ hf hl
  have h2 : (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  refine ⟨_, mul_mem_gaugeGroup hgφ h2, ?_⟩
  rwa [hzs, gaugeField_gaugeField hu0 h2 hgφ, ← toPair_gauge,
    pairPoint_toPair (hc.gauge hn (mul_mem_gaugeGroup hgφ h2) hu0)] at h1

omit [ConnectedSpace Y] in
/-- **The points of a path of solutions** move against the gradient, also for the flow inside the
boundary. -/
theorem IsCoulombFlow.tangentTimeDeriv_scaledPoint (hq : IsTame e.isFrame u (q ε))
    (hs : s = 1 ∨ s = 0) {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t))
    (h0 : ∀ t, (extendedSection.symm ⇑(v t)).2.2 ≠ 0)
    (hd : ∀ k, ∀ t ≤ 0, HasDerivAt (fun t => ⟪b k, hT.embed 2 (v t)⟫)
      (⟪b k, -N 0 ε (hT.embed 2 (v t))⟫ - lam k * ⟪b k, hT.embed 2 (v t)⟫) t) {Θ : ℝ → Y → ℝ}
    (hΘ : FarTopology.InstantonClosed.IsSmoothFamily Θ)
    (hΘt : ∀ t y, HasDerivAt (fun t => Θ t y) ((extendedSection.symm ⇑(v t)).1 y) t)
    {X : ℝ → Field Y} (hX : X = fun t => gaugeField e.isFrame u
      (fun y => Complex.exp (Θ t y * Complex.I)) (extendedSection.symm ⇑(v t)).2)
    (hXs : IsSmoothFamily X) (hX0 : ∀ t, (X t).2 ≠ 0) {c : BlownUp Y}
    (hl : TendsToPoint e.toFun atBot (fun t => pairPoint e.toFun (X t)) c) {t : ℝ} (ht : t ≤ 0) :
    scaledPoint e.toFun s (X t) = pairPoint e.toFun (X t) ∧
      tangentTimeDeriv (coordinates fun t => scaledPoint e.toFun s (X t)) t =
        -blownGradient e.isFrame u (q ε) (scaledPoint e.toFun s (X t)) := by
  have h1 (t : ℝ) (ht : t ≤ 0) := tangentTimeDeriv_pairPoint_gaugeField hu hu0 hq hv h0 hΘ (hΘt t)
    (h.hasDerivAt_of_inner hu hu0 hv (h0 t) fun k => hd k t ht)
    (c := fun t => pairPoint e.toFun (X t)) (by rw [hX])
  have hR : Differentiable ℝ fun t => (pairPoint e.toFun (X t)).radius :=
    ((isSmoothTangentPath_blowUp e.isFrame hXs hX0).2.sub contDiff_const).differentiable (by simp)
  have h2 : scaledPoint e.toFun s (X t) = pairPoint e.toFun (X t) := by
    refine BlownUp.ext rfl ?_ rfl
    rcases hs with rfl | rfl
    · exact one_mul _
    · refine (zero_mul _).trans (eq_zero_of_deriv_eq_neg (fun t ht => ?_) hl.2.1 ht).symm
      refine (hR t).hasDerivAt.congr_deriv
        ((congrArg (fun v : Tangent Y => v.2.1) (h1 t ht)).trans ?_)
      simp
  refine ⟨h2, ?_⟩
  have h3 : tangentTimeDeriv (coordinates fun t => scaledPoint e.toFun s (X t)) t =
      ((tangentTimeDeriv (coordinates fun t => pairPoint e.toFun (X t)) t).1,
        s * (tangentTimeDeriv (coordinates fun t => pairPoint e.toFun (X t)) t).2.1,
        (tangentTimeDeriv (coordinates fun t => pairPoint e.toFun (X t)) t).2.2) :=
    Prod.ext rfl (Prod.ext (deriv_const_mul_field s) rfl)
  rw [h3, h1 t ht, h2]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  rcases hs with rfl | rfl
  · simp
  · have h4 := congrArg BlownUp.radius h2
    simp only [scaledPoint, zero_mul, BlownUp.radius_mk] at h4
    simp [blownGradient, ← h4]

end MonopoleFloer
