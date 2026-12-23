/-
The linearised flow equation of the diagonal model along paths of constant spinors on the flat
three-torus.
-/
import Canon.MonopoleFloer.Trajectory
import Canon.Lemmas.MonopoleFloer.FlatTorusModel
import Canon.Lemmas.Manifold.TorusTimeFamily

/-!
# The linearised flow of the model along paths of constant spinors

Along a path of constant spinors `P + S j` that moves by `P' = 2 S² P`, `S' = -2 P² S` and tends
to `1` at `+∞`, the linearised equation of the model falls into six scalar equations, each solved
by an integrating factor.

* `MonopoleFloer.EigenPath`: the data of such a path and of its integrating factors.
* `MonopoleFloer.EigenPath.exists_solution`: a decaying solution for a right-hand side with
  compact support in time, given one of the radial equation.
* `MonopoleFloer.EigenPath.kernel_eq`: the decaying solutions of the homogeneous equation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace MonopoleFloer

section TendsSmoothly

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The iterated derivatives of a constant function. -/
theorem iteratedFrameDeriv_const (w : List (Fin 3)) (c : V) :
    iteratedFrameDeriv (torusFrame (d := 3)) w (fun _ => c) = fun _ => if w = [] then c else 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    show frameDeriv torusFrame i (iteratedFrameDeriv torusFrame w fun _ => c) = _
    rw [ih]
    funext x
    simp [frameDeriv_fun_const]

/-- The iterated derivatives of a smooth function are smooth. -/
theorem contMDiff_iteratedFrameDeriv {G : FlatTorus 3 → V}
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G) (w : List (Fin 3)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (iteratedFrameDeriv (torusFrame (d := 3)) w G) := by
  induction w with
  | nil => exact hG
  | cons i w ih => exact contMDiff_frameDeriv_torusFrame ih i

/-- The iterated derivatives of a multiple plus a constant. -/
theorem iteratedFrameDeriv_smul_add {G : FlatTorus 3 → V} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G)
    (c : ℝ) (d : V) (w : List (Fin 3)) :
    iteratedFrameDeriv (torusFrame (d := 3)) w (fun y => c • G y + d) =
      fun y => c • iteratedFrameDeriv (torusFrame (d := 3)) w G y + if w = [] then d else 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    show frameDeriv torusFrame i (iteratedFrameDeriv torusFrame w fun y => c • G y + d) = _
    rw [ih]
    funext x
    have hd := (contMDiff_iteratedFrameDeriv hG w).mdifferentiableAt (x := x) (by simp)
    rw [frameDeriv_fun_add (e := torusFrame) (i := i)
      (f := fun y => c • iteratedFrameDeriv (torusFrame (d := 3)) w G y)
      (g := fun _ => if w = [] then d else 0) (hd.const_smul c) mdifferentiableAt_const,
      frameDeriv_fun_const]
    refine congrArg₂ (· + ·) ?_ (by simp)
    exact frameDeriv_clm_apply torusFrame i (c • ContinuousLinearMap.id ℝ V) hd

/-- Functions that are eventually `c t • G + d t`, with `c → 0` and `d → d₀`, tend to `d₀`. -/
theorem tendsSmoothly_of_eventually_eq {l : Filter ℝ} {f : ℝ → FlatTorus 3 → V}
    {G : FlatTorus 3 → V} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G) {c : ℝ → ℝ} {d : ℝ → V} {d₀ : V}
    (hf : ∀ᶠ t in l, f t = fun y => c t • G y + d t) (hc : Tendsto c l (𝓝 0))
    (hd : Tendsto d l (𝓝 d₀)) :
    TendsSmoothly (torusFrame (d := 3)) l f fun _ => d₀ := by
  intro w ε hε
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_iteratedFrameDeriv hG w).continuous.continuousOn
  have h := (hc.abs.mul_const C).add (tendsto_iff_norm_sub_tendsto_zero.1 hd)
  simp only [abs_zero, zero_mul, add_zero] at h
  filter_upwards [hf, h.eventually_lt_const hε] with t ht htε x
  rw [ht, iteratedFrameDeriv_smul_add hG, iteratedFrameDeriv_const]
  refine lt_of_le_of_lt ?_ htε
  have h2 : ‖(if w = [] then d t else 0) - (if w = [] then d₀ else 0)‖ ≤ ‖d t - d₀‖ := by
    split_ifs <;> simp
  calc ‖c t • iteratedFrameDeriv (torusFrame (d := 3)) w G x + (if w = [] then d t else 0) -
        (if w = [] then d₀ else 0)‖
      ≤ ‖c t • iteratedFrameDeriv (torusFrame (d := 3)) w G x‖ +
        ‖(if w = [] then d t else 0) - (if w = [] then d₀ else 0)‖ := by
        rw [add_sub_assoc]
        exact norm_add_le _ _
    _ ≤ |c t| * C + ‖d t - d₀‖ := by
        refine add_le_add ?_ h2
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC x (mem_univ x)) (abs_nonneg _)

/-- Spatially constant functions tend smoothly when their values do. -/
theorem tendsSmoothly_const_family {l : Filter ℝ} {f : ℝ → FlatTorus 3 → V} {d : ℝ → V} {d₀ : V}
    (hf : ∀ᶠ t in l, f t = fun _ => d t) (hd : Tendsto d l (𝓝 d₀)) :
    TendsSmoothly (torusFrame (d := 3)) l f fun _ => d₀ :=
  tendsSmoothly_of_eventually_eq (G := fun _ => 0) contMDiff_const (c := fun _ => 0)
    (hf.mono fun t ht => by simpa using ht) tendsto_const_nhds hd

/-- Smooth convergence gives convergence at each point. -/
theorem TendsSmoothly.tendsto {l : Filter ℝ} {f : ℝ → FlatTorus 3 → V} {g : FlatTorus 3 → V}
    (h : TendsSmoothly (torusFrame (d := 3)) l f g) (x : FlatTorus 3) :
    Tendsto (fun t => f t x) l (𝓝 (g x)) :=
  Metric.tendsto_nhds.2 fun ε hε => (h [] ε hε).mono fun t ht => by
    rw [dist_eq_norm]
    exact ht x

/-- Smooth convergence of continuous functions gives convergence of the means. -/
theorem TendsSmoothly.tendsto_integral [CompleteSpace V] {l : Filter ℝ}
    {f : ℝ → FlatTorus 3 → V} {g : FlatTorus 3 → V}
    (h : TendsSmoothly (torusFrame (d := 3)) l f g) (hf : ∀ t, Continuous (f t))
    (hg : Continuous g) :
    Tendsto (fun t => ∫ x, f t x ∂haar 3) l (𝓝 (∫ x, g x ∂haar 3)) :=
  Metric.tendsto_nhds.2 fun ε hε => (h [] (ε / 2) (half_pos hε)).mono fun t ht => by
    rw [dist_eq_norm, ← integral_sub (integrable_of_continuous_torus (hf t))
      (integrable_of_continuous_torus hg)]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    simpa [iteratedFrameDeriv] using norm_integral_le_of_norm_le_const (μ := haar 3) (C := ε / 2)
      (ae_of_all _ fun x => (ht x).le)

end TendsSmoothly

/-- The real part, as a continuous linear map. -/
def reCLM : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (QuaternionAlgebra.reₗ _ _ _)

/-- The component along `i`, as a continuous linear map. -/
def imICLM : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (QuaternionAlgebra.imIₗ _ _ _)

/-- The component along `j`, as a continuous linear map. -/
def imJCLM : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (QuaternionAlgebra.imJₗ _ _ _)

/-- The component along `k`, as a continuous linear map. -/
def imKCLM : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (QuaternionAlgebra.imKₗ _ _ _)

/-- The real part as a value. -/
@[simp] theorem reCLM_apply (x : ℍ[ℝ]) : reCLM x = x.re := rfl

/-- The component along `i` as a value. -/
@[simp] theorem imICLM_apply (x : ℍ[ℝ]) : imICLM x = x.imI := rfl

/-- The component along `j` as a value. -/
@[simp] theorem imJCLM_apply (x : ℍ[ℝ]) : imJCLM x = x.imJ := rfl

/-- The component along `k` as a value. -/
@[simp] theorem imKCLM_apply (x : ℍ[ℝ]) : imKCLM x = x.imK := rfl

/-- A multiple of an unbounded factor has a finite limit only if it vanishes. -/
theorem eq_zero_of_tendsto_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ℝ} [l.NeBot] {h : ℝ → ℝ} (hh : Tendsto h l atTop) {c L : V}
    (hL : Tendsto (fun t => h t • c) l (𝓝 L)) : c = 0 := by
  by_contra hc
  exact not_tendsto_nhds_of_tendsto_atTop
    ((hh.atTop_mul_const (norm_pos_iff.2 hc)).congr' (by
      filter_upwards [hh.eventually_ge_atTop 0] with t ht
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht])) _ hL.norm

/-- A path of constant spinors `P + S j` that moves by the vector field of the model and tends to
`1` at `+∞`, with integrating factors for the components of the linearised equation. -/
structure EigenPath where
  /-- The coefficient of `1`. -/
  P : ℝ → ℝ
  /-- The coefficient of `j`. -/
  S : ℝ → ℝ
  /-- The factor of the radial component. -/
  radial : ℝ → ℝ
  /-- The factor of the mean-zero component. -/
  meanFree : ℝ → ℝ
  /-- The factor of the component along `i`. -/
  phase : ℝ → ℝ
  /-- The factor of the component along `k`. -/
  cross : ℝ → ℝ
  /-- The factor of the component along `-S + P j`. -/
  turn : ℝ → ℝ
  unit : ∀ t, P t ^ 2 + S t ^ 2 = 1
  smooth : ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ S
  smooth_factor : ContDiff ℝ ∞ radial ∧ ContDiff ℝ ∞ meanFree ∧ ContDiff ℝ ∞ phase ∧
    ContDiff ℝ ∞ cross ∧ ContDiff ℝ ∞ turn
  factor_ne : ∀ t, radial t ≠ 0 ∧ meanFree t ≠ 0 ∧ phase t ≠ 0 ∧ cross t ≠ 0 ∧ turn t ≠ 0
  hasDerivAt_P : ∀ t, HasDerivAt P (2 * S t ^ 2 * P t) t
  hasDerivAt_S : ∀ t, HasDerivAt S (-(2 * P t ^ 2) * S t) t
  hasDerivAt_radial : ∀ t, HasDerivAt radial (-(S t ^ 2 - P t ^ 2) * radial t) t
  hasDerivAt_meanFree : ∀ t, HasDerivAt meanFree (-(3 - (S t ^ 2 - P t ^ 2)) * meanFree t) t
  hasDerivAt_phase : ∀ t, HasDerivAt phase (2 * S t ^ 2 * phase t) t
  hasDerivAt_cross : ∀ t, HasDerivAt cross (-(2 * P t ^ 2) * cross t) t
  hasDerivAt_turn : ∀ t, HasDerivAt turn (2 * (S t ^ 2 - P t ^ 2) * turn t) t
  tendsto_atTop : Tendsto P atTop (𝓝 1) ∧ Tendsto S atTop (𝓝 0) ∧
    Tendsto radial atTop atTop ∧ Tendsto meanFree atTop (𝓝 0) ∧ Tendsto cross atTop (𝓝 0) ∧
    Tendsto turn atTop (𝓝 0) ∧ ∃ a, Tendsto phase atTop (𝓝 a)
  tendsto_meanFree_atBot : Tendsto meanFree atBot atTop

namespace EigenPath

variable (d : EigenPath)

/-- The number `Λ` along the path. -/
def rateAt (t : ℝ) : ℝ := d.S t ^ 2 - d.P t ^ 2

/-- The path in the blow-up. -/
def path (t : ℝ) : BlownUp (FlatTorus 3) := constantPoint (eigenSum (d.P t) (d.S t))

/-- The spinor with mean-zero part `U` and components `I`, `K`, `X`. -/
def combine (U : ℝ → FlatTorus 3 → ℍ[ℝ]) (I K X : ℝ → ℝ) (t : ℝ) (y : FlatTorus 3) : ℍ[ℝ] :=
  U t y + (I t • unitI + K t • unitK + X t • eigenTurn (d.P t) (d.S t))

/-- The path of spinors is smooth. -/
theorem contDiff_eigenSum : ContDiff ℝ ∞ fun t => eigenSum (d.P t) (d.S t) :=
  (d.smooth.1.smul contDiff_const).add (d.smooth.2.smul contDiff_const)

/-- The orthogonal direction is smooth. -/
theorem contDiff_eigenTurn : ContDiff ℝ ∞ fun t => eigenTurn (d.P t) (d.S t) :=
  (d.smooth.2.neg.smul contDiff_const).add (d.smooth.1.smul contDiff_const)

/-- The orthogonal direction turns towards the spinor. -/
theorem hasDerivAt_eigenTurn (t : ℝ) :
    HasDerivAt (fun s => eigenTurn (d.P s) (d.S s))
      ((2 * d.P t * d.S t) • eigenSum (d.P t) (d.S t)) t := by
  refine (((d.hasDerivAt_S t).fun_neg.smul_const (1 : ℍ[ℝ])).fun_add
    ((d.hasDerivAt_P t).smul_const unitJ)).congr_deriv ?_
  simp only [eigenSum]
  module

/-- The path tends to `1` at `+∞`. -/
theorem tendsToPoint_atTop :
    TendsToPoint (torusFrame (d := 3)) atTop d.path (constantPoint 1) := by
  refine ⟨tendsSmoothly_const_family (d := fun _ => 0) (Eventually.of_forall fun t => rfl)
    tendsto_const_nhds, tendsto_const_nhds, ?_⟩
  refine tendsSmoothly_const_family (d := fun t => eigenSum (d.P t) (d.S t))
    (Eventually.of_forall fun t => rfl) ?_
  convert (d.tendsto_atTop.1.smul_const (1 : ℍ[ℝ])).add
    (d.tendsto_atTop.2.1.smul_const unitJ) using 2
  · rfl
  · rw [one_smul, zero_smul, add_zero]
    rfl

/-- A spinor in these components is tangent to the unit sphere along the path. -/
theorem integral_inner_combine {U : ℝ → FlatTorus 3 → ℍ[ℝ]} (I K X : ℝ → ℝ) {t : ℝ}
    (hU : Continuous (U t)) (h0 : ∫ y, U t y ∂haar 3 = 0) :
    ∫ y, ⟪eigenSum (d.P t) (d.S t), d.combine U I K X t y⟫ ∂haar 3 = 0 := by
  rw [integral_inner (integrable_of_continuous_torus (by unfold combine; fun_prop))]
  unfold combine
  rw [integral_add (integrable_of_continuous_torus hU) (integrable_const _), h0]
  simp [Quaternion.inner_def, eigenTurn, eigenSum, unitI, unitJ, unitK, imQ_re, imQ_imI, imQ_imJ,
    imQ_imK]
  ring

/-- The linearised equation in components. -/
theorem linearisedFlow_eq {v : ℝ → Tangent (FlatTorus 3)} {t : ℝ}
    {U : ℝ → FlatTorus 3 → ℍ[ℝ]} {b' : FlatTorus 3 → Fin 3 → ℝ} {U' : FlatTorus 3 → ℍ[ℝ]}
    {I K X : ℝ → ℝ} {r' I' K' X' : ℝ} (hv : ∀ s, (v s).2.2 = d.combine U I K X s)
    (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (U t)) (h0 : ∫ y, U t y ∂haar 3 = 0)
    (hb : ∀ y, HasDerivAt (fun s => (v s).1 y) (b' y) t)
    (hr : HasDerivAt (fun s => (v s).2.1) r' t) (hU' : ∀ y, HasDerivAt (fun s => U s y) (U' y) t)
    (hI : HasDerivAt I I' t) (hK : HasDerivAt K K' t) (hX : HasDerivAt X X' t) :
    linearisedFlow isLocalFrameOn_torus (torusFrame 0) modelPerturbation d.path v t =
      (fun y k => b' y k + (v t).1 y k, r' + d.rateAt t * (v t).2.1, fun y =>
        (U' y + (3 - d.rateAt t) • U t y) + ((I' - 2 * d.S t ^ 2 * I t) • unitI +
          (K' + 2 * d.P t ^ 2 * K t) • unitK +
          (X' - 2 * d.rateAt t * X t) • eigenTurn (d.P t) (d.S t))) := by
  rw [linearisedFlow, path, hessian_model_eigenSum (d.unit t) hU h0 (hv t)]
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · show deriv (fun s => (v s).1 y k) t + (v t).1 y k = _
    rw [(hasDerivAt_pi.1 (hb y) k).deriv]
  · show deriv (fun s => (v s).2.1) t + d.rateAt t * (v t).2.1 = _
    rw [hr.deriv]
  · have h : HasDerivAt (fun s => d.combine U I K X s y)
        (U' y + (I' • unitI + K' • unitK + (X t • (2 * d.P t * d.S t) • eigenSum (d.P t) (d.S t) +
          X' • eigenTurn (d.P t) (d.S t)))) t :=
      (hU' y).add (((hI.smul_const unitI).add (hK.smul_const unitK)).add
        (hX.smul (d.hasDerivAt_eigenTurn t)))
    show deriv (fun s => (v s).2.2 y) t + _ = _
    simp only [hv, h.deriv, rateAt]
    module

/-- The decaying solution for a right-hand side with compact support, given the radial one. -/
theorem exists_solution {c : BlownUp (FlatTorus 3)}
    (hc : TendsToPoint (torusFrame (d := 3)) atBot d.path c)
    {w : ℝ → Tangent (FlatTorus 3)} (hw : IsTangentAlong (torusFrame (d := 3)) d.path w) {R : ℝ}
    (hR : ∀ t, R ≤ |t| → w t = 0) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hr' : ∀ t, HasDerivAt r (-(d.rateAt t) * r t + (w t).2.1) t)
    (hrbot : Tendsto r atBot (𝓝 0)) (hrtop : Tendsto r atTop (𝓝 0)) :
    ∃ v : ℝ → Tangent (FlatTorus 3), (fun t => (v t).2.1) = r ∧
      IsDecaying isLocalFrameOn_torus (torusFrame 0) d.path v ∧
      linearisedFlow isLocalFrameOn_torus (torusFrame 0) modelPerturbation d.path v = w := by
  obtain ⟨⟨⟨hwb, hwη⟩, -⟩, hwt⟩ := hw
  set T : ℝ := max R 0
  have hzero : ∀ s, T ≤ |s| → w s = 0 := fun s hs => hR s ((le_max_left R 0).trans hs)
  set gb : ℝ × FlatTorus 3 → Fin 3 → ℝ := fun p => (w p.1).1 p.2
  set gη : ℝ × FlatTorus 3 → ℍ[ℝ] := fun p => (w p.1).2.2 p.2
  set m : ℝ → ℍ[ℝ] := fun t => ∫ y, gη (t, y) ∂haar 3 with hm
  have hmc : ContDiff ℝ ∞ m := contDiff_integral_family hwη
  have hre : ∀ q : ℍ[ℝ] →L[ℝ] ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × FlatTorus 3 => q (m p.1) := fun q =>
    contMDiff_family_of_contDiff (q.contDiff.comp hmc)
  set gI : ℝ × FlatTorus 3 → ℝ := fun p => (m p.1).imI
  set gK : ℝ × FlatTorus 3 → ℝ := fun p => (m p.1).imK
  set gX : ℝ × FlatTorus 3 → ℝ := fun p => turnPart (d.P p.1) (d.S p.1) (m p.1)
  have hgI : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ gI := hre imICLM
  have hgK : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ gK := hre imKCLM
  have hgX : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ gX :=
    contMDiff_family_of_contDiff (c := fun t => turnPart (d.P t) (d.S t) (m t))
      ((d.smooth.2.mul (reCLM.contDiff.comp hmc)).neg.add
        (d.smooth.1.mul (imJCLM.contDiff.comp hmc)))
  set hexp : ℝ → ℝ := fun t => Real.exp (-t)
  have hexpc : ContDiff ℝ ∞ hexp := Real.contDiff_exp.comp contDiff_id.neg
  have hexp0 : ∀ t, hexp t ≠ 0 := fun t => (Real.exp_pos _).ne'
  have hexpd : ∀ t, HasDerivAt hexp ((-1) * hexp t) t := fun t =>
    ((hasDerivAt_id t).neg.exp).congr_deriv (by simp [hexp])
  obtain ⟨-, hcU, hcI, hcK, hcX⟩ := d.smooth_factor
  have hnU := fun t => (d.factor_ne t).2.1
  have hnI := fun t => (d.factor_ne t).2.2.1
  have hnK := fun t => (d.factor_ne t).2.2.2.1
  have hnX := fun t => (d.factor_ne t).2.2.2.2
  set B : ℝ → FlatTorus 3 → Fin 3 → ℝ := timeSolution hexp (-T) gb with hB
  set E : ℝ → FlatTorus 3 → ℍ[ℝ] := timeSolution d.meanFree (-T) gη with hE
  set U : ℝ → FlatTorus 3 → ℍ[ℝ] := fun t y => E t y - ∫ z, E t z ∂haar 3 with hU
  set I : ℝ → ℝ := fun t => timeSolution d.phase (-T) gI t 0 with hI
  set K : ℝ → ℝ := fun t => timeSolution d.cross (-T) gK t 0 with hK
  set X : ℝ → ℝ := fun t => timeSolution d.turn (-T) gX t 0 with hX
  have hBc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × FlatTorus 3 => B p.1 p.2 := contMDiff_timeSolution hexpc hexp0 _ hwb
  have hEc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × FlatTorus 3 => E p.1 p.2 := contMDiff_timeSolution hcU hnU _ hwη
  have hUc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × FlatTorus 3 => U p.1 p.2 :=
    hEc.sub (contMDiff_family_of_contDiff (contDiff_integral_family hEc))
  have hIc : ContDiff ℝ ∞ I := contDiff_family_time (contMDiff_timeSolution hcI hnI _ hgI) 0
  have hKc : ContDiff ℝ ∞ K := contDiff_family_time (contMDiff_timeSolution hcK hnK _ hgK) 0
  have hXc : ContDiff ℝ ∞ X := contDiff_family_time (contMDiff_timeSolution hcX hnX _ hgX) 0
  have hU0 : ∀ t, ∫ y, U t y ∂haar 3 = 0 := fun t => by
    rw [hU, integral_sub (integrable_of_continuous_torus (contMDiff_family_slice hEc t).continuous)
      (integrable_const _)]
    simp
  have hEd : ∀ t y, HasDerivAt (fun s => E s y)
      ((-(3 - d.rateAt t)) • E t y + gη (t, y)) t := fun t y =>
    hasDerivAt_timeSolution hnU hcU.continuous _ hwη.continuous (d.hasDerivAt_meanFree t) y
  have hUd : ∀ t y, HasDerivAt (fun s => U s y)
      ((-(3 - d.rateAt t)) • U t y + (gη (t, y) - m t)) t := fun t y => by
    refine ((hEd t y).fun_sub (hasDerivAt_integral_family hEc t)).congr_deriv ?_
    have i1 : Integrable (fun z => (-(3 - d.rateAt t)) • E t z) (haar 3) :=
      integrable_of_continuous_torus
        ((contMDiff_family_slice hEc t).continuous.const_smul (-(3 - d.rateAt t)))
    have i2 : Integrable (fun z => gη (t, z)) (haar 3) :=
      integrable_of_continuous_torus (contMDiff_family_slice hwη t).continuous
    simp only [(hEd t _).deriv, hU, hm]
    rw [integral_add i1 i2, integral_smul]
    module
  let v : ℝ → Tangent (FlatTorus 3) := fun t => (B t, r t, d.combine U I K X t)
  have hmperp : ∀ t, ⟪eigenSum (d.P t) (d.S t), m t⟫ = 0 := fun t => by
    have h := (hwt t).2
    rw [frameVolume_torusFrame_eq_haar] at h
    have h' : ∫ y, ⟪eigenSum (d.P t) (d.S t), gη (t, y)⟫ ∂haar 3 = 0 := h
    rwa [integral_inner (integrable_of_continuous_torus
      (contMDiff_family_slice hwη t).continuous)] at h'
  have hflow : linearisedFlow isLocalFrameOn_torus (torusFrame 0) modelPerturbation d.path v =
      w := by
    funext t
    rw [d.linearisedFlow_eq (v := v) (fun s => rfl) (contMDiff_family_slice hUc t) (hU0 t)
      (fun y => hasDerivAt_timeSolution hexp0 hexpc.continuous (-T) hwb.continuous (hexpd t) y)
      (hr' t) (hUd t)
      (hasDerivAt_timeSolution hnI hcI.continuous (-T) hgI.continuous (d.hasDerivAt_phase t) 0)
      (hasDerivAt_timeSolution hnK hcK.continuous (-T) hgK.continuous (d.hasDerivAt_cross t) 0)
      (hasDerivAt_timeSolution hnX hcX.continuous (-T) hgX.continuous (d.hasDerivAt_turn t) 0)]
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · show ((-1 : ℝ) • B t y + gb (t, y)) k + B t y k = (w t).1 y k
      simp [gb]
    · show -(d.rateAt t) * r t + (w t).2.1 + d.rateAt t * r t = (w t).2.1
      ring
    · have h := eq_of_orthogonal_eigenSum (d.unit t) (hmperp t)
      show _ = gη (t, y)
      have h2 : gη (t, y) = gη (t, y) - m t + ((m t).imI • unitI + (m t).imK • unitK +
          turnPart (d.P t) (d.S t) (m t) • eigenTurn (d.P t) (d.S t)) := by
        rw [← h, sub_add_cancel]
      conv_rhs => rw [h2]
      simp only [rateAt, hI, hK, hX, smul_eq_mul]
      simp only [gI, gK, gX]
      module
  have hbot : ∀ᶠ t in atBot, v t = (0, r t, 0) := by
    filter_upwards [eventually_le_atBot (-T)] with t ht
    have hz : ∀ s ∈ uIcc (-T) t, w s = 0 := fun s hs => hzero s (by
      rw [uIcc_of_ge ht] at hs
      exact le_trans (by linarith [hs.2]) (neg_le_abs s))
    have hmz : ∀ s ∈ uIcc (-T) t, m s = 0 := fun s hs => by simp [hm, gη, hz s hs]
    refine Prod.ext (funext fun y => timeSolution_eq_zero (fun s hs y => by simp [gb, hz s hs]) y)
      (Prod.ext rfl (funext fun y => ?_))
    have hEz : ∀ y, E t y = 0 := fun y =>
      timeSolution_eq_zero (fun s hs y => by simp [gη, hz s hs]) y
    simp only [v, combine, hU, hEz, hI, hK, hX]
    rw [timeSolution_eq_zero (g := gI) (fun s hs y => by simp [gI, hmz s hs]),
      timeSolution_eq_zero (g := gK) (fun s hs y => by simp [gK, hmz s hs]),
      timeSolution_eq_zero (g := gX) (fun s hs y => by simp [gX, turnPart, hmz s hs])]
    simp
  obtain ⟨hP, hS, -, hUt, hKt, hXt, a, hIt⟩ := d.tendsto_atTop
  set cI : ℝ := (d.phase T)⁻¹ * I T
  set cK : ℝ := (d.cross T)⁻¹ * K T
  set cX : ℝ := (d.turn T)⁻¹ * X T
  set GU : FlatTorus 3 → ℍ[ℝ] := fun y => (d.meanFree T)⁻¹ • U T y with hGU
  set GB : FlatTorus 3 → Fin 3 → ℝ := fun y => (hexp T)⁻¹ • B T y
  have htop : ∀ᶠ t in atTop, (v t).1 = (fun y => hexp t • GB y + 0) ∧ (v t).2.2 = fun y =>
      d.meanFree t • GU y + ((d.phase t * cI) • unitI + (d.cross t * cK) • unitK +
        (d.turn t * cX) • eigenTurn (d.P t) (d.S t)) := by
    filter_upwards [eventually_ge_atTop T] with t ht
    have hz : ∀ s ∈ uIcc T t, w s = 0 := fun s hs => hzero s (by
      rw [uIcc_of_le ht] at hs
      exact hs.1.trans (le_abs_self s))
    have hmz : ∀ s ∈ uIcc T t, m s = 0 := fun s hs => by simp [hm, gη, hz s hs]
    have hEt : ∀ y, E t y = d.meanFree t • (d.meanFree T)⁻¹ • E T y := fun y =>
      timeSolution_eq_smul hnU hcU.continuous hwη.continuous
        (fun s hs y => by simp [gη, hz s hs]) y
    have eI : I t = d.phase t * cI := timeSolution_eq_smul hnI hcI.continuous hgI.continuous
      (fun s hs y => by simp [gI, hmz s hs]) 0
    have eK : K t = d.cross t * cK := timeSolution_eq_smul hnK hcK.continuous hgK.continuous
      (fun s hs y => by simp [gK, hmz s hs]) 0
    have eX : X t = d.turn t * cX := timeSolution_eq_smul hnX hcX.continuous hgX.continuous
      (fun s hs y => by simp [gX, turnPart, hmz s hs]) 0
    refine ⟨funext fun y => ?_, funext fun y => ?_⟩
    · rw [add_zero]
      exact timeSolution_eq_smul hexp0 hexpc.continuous hwb.continuous
        (fun s hs y => by simp [gb, hz s hs]) y
    · simp only [v, combine, eI, eK, eX, hU, hGU, hEt, integral_smul, smul_sub]
  have hturn : Tendsto (fun t => eigenTurn (d.P t) (d.S t)) atTop (𝓝 unitJ) := by
    simpa [eigenTurn, eigenSum] using (hS.neg.smul_const (1 : ℍ[ℝ])).add (hP.smul_const unitJ)
  refine ⟨v, rfl, ⟨⟨⟨⟨hBc, ?_⟩, hr⟩, fun t => ⟨⟨contMDiff_family_slice hBc t, ?_⟩, ?_⟩⟩, ?_, ?_⟩,
    hflow⟩
  · exact hUc.add (contMDiff_family_of_contDiff
      (c := fun t => I t • unitI + K t • unitK + X t • eigenTurn (d.P t) (d.S t))
      (((hIc.smul contDiff_const).add (hKc.smul contDiff_const)).add
        (hXc.smul d.contDiff_eigenTurn)))
  · exact (contMDiff_family_slice hUc t).add contMDiff_const
  · rw [frameVolume_torusFrame_eq_haar]
    exact d.integral_inner_combine I K X (contMDiff_family_slice hUc t).continuous (hU0 t)
  · refine ⟨c, 0, hc, ⟨0, contMDiff_const, ?_⟩, ?_⟩
    · refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y => ?_))
      · simp [gaugeDirection, Pi.zero_def, frameDeriv_fun_const]
      · simp [gaugeDirection]
    · exact ⟨tendsSmoothly_const_family (d := fun _ => 0) (hbot.mono fun t ht => by
          simp only [ht]; rfl) tendsto_const_nhds, hrbot,
        tendsSmoothly_const_family (d := fun _ => 0) (hbot.mono fun t ht => by
          simp only [ht]; rfl) tendsto_const_nhds⟩
  · refine ⟨constantPoint 1, (0, 0, fun _ => (a * cI) • unitI), d.tendsToPoint_atTop,
      ⟨fun _ => -(a * cI), contMDiff_const, ?_⟩, ?_⟩
    · refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y => ?_))
      · simp [gaugeDirection, frameDeriv_fun_const]
      · simp [gaugeDirection, spinorSMul_I_torus, constantPoint]
    · refine ⟨tendsSmoothly_of_eventually_eq (G := GB)
        ((hexp T)⁻¹ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ) |>.contMDiff.comp
          (contMDiff_family_slice hBc T))
        (htop.mono fun t ht => ht.1) (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
        tendsto_const_nhds, hrtop, tendsSmoothly_of_eventually_eq (G := GU)
        ((d.meanFree T)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ] |>.contMDiff.comp
          (contMDiff_family_slice hUc T))
        (htop.mono fun t ht => ht.2) hUt ?_⟩
      convert (((hIt.mul_const cI).smul_const unitI).add
        ((hKt.mul_const cK).smul_const unitK)).add ((hXt.mul_const cX).smul hturn) using 2
      rw [zero_mul, zero_mul, zero_smul, zero_smul, add_zero, add_zero]
      rfl

/-- The decaying solutions of the homogeneous equation. -/
theorem kernel_eq {w : ℝ → Tangent (FlatTorus 3)}
    (hw : IsDecaying isLocalFrameOn_torus (torusFrame 0) d.path w)
    (h : linearisedFlow isLocalFrameOn_torus (torusFrame 0) modelPerturbation d.path w = 0) :
    ∃ cI cK cX : ℝ, ∀ t, w t = (0, 0, fun _ =>
      (d.phase t * cI) • unitI + (d.cross t * cK) • unitK +
        (d.turn t * cX) • eigenTurn (d.P t) (d.S t)) := by
  obtain ⟨⟨⟨⟨hwb, hwη⟩, hwr⟩, hwt⟩, ⟨c, w₀, -, -, hbot⟩, ⟨c', w₁, -, -, htop⟩⟩ := hw
  set η : ℝ × FlatTorus 3 → ℍ[ℝ] := fun p => (w p.1).2.2 p.2
  set m : ℝ → ℍ[ℝ] := fun t => ∫ y, η (t, y) ∂haar 3 with hm
  set U : ℝ → FlatTorus 3 → ℍ[ℝ] := fun t y => η (t, y) - m t with hU
  set I : ℝ → ℝ := fun t => (m t).imI
  set K : ℝ → ℝ := fun t => (m t).imK
  set X : ℝ → ℝ := fun t => turnPart (d.P t) (d.S t) (m t) with hX
  have hmd : ∀ t, HasDerivAt m (∫ y, deriv (fun s => η (s, y)) t ∂haar 3) t :=
    hasDerivAt_integral_family hwη
  set m' : ℝ → ℍ[ℝ] := fun t => ∫ y, deriv (fun s => η (s, y)) t ∂haar 3
  have hmperp : ∀ t, ⟪eigenSum (d.P t) (d.S t), m t⟫ = 0 := fun t => by
    have h := (hwt t).2
    rw [frameVolume_torusFrame_eq_haar] at h
    have h' : ∫ y, ⟪eigenSum (d.P t) (d.S t), η (t, y)⟫ ∂haar 3 = 0 := h
    rwa [integral_inner (integrable_of_continuous_torus
      (contMDiff_family_slice hwη t).continuous)] at h'
  have hsplit : ∀ t, (w t).2.2 = d.combine U I K X t := fun t => by
    funext y
    show η (t, y) = η (t, y) - m t + _
    rw [← eq_of_orthogonal_eigenSum (d.unit t) (hmperp t), sub_add_cancel]
  have hUs : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (U t) := fun t =>
    (contMDiff_family_slice hwη t).sub contMDiff_const
  have hU0 : ∀ t, ∫ y, U t y ∂haar 3 = 0 := fun t => by
    rw [hU, integral_sub (integrable_of_continuous_torus (contMDiff_family_slice hwη t).continuous)
      (integrable_const _)]
    simp [hm]
  have hηd : ∀ t y, HasDerivAt (fun s => η (s, y)) (deriv (fun s => η (s, y)) t) t := fun t y =>
    ((contDiff_family_time hwη y).differentiable (by simp) t).hasDerivAt
  have hbd : ∀ t y, HasDerivAt (fun s => (w s).1 y) (deriv (fun s => (w s).1 y) t) t :=
    fun t y => ((contDiff_family_time (f := fun p => (w p.1).1 p.2) hwb y).differentiable
      (by simp) t).hasDerivAt
  have hrd : ∀ t, HasDerivAt (fun s => (w s).2.1) (deriv (fun s => (w s).2.1) t) t := fun t =>
    (hwr.differentiable (by simp) t).hasDerivAt
  set X' : ℝ → ℝ := fun t => -(-(2 * d.P t ^ 2) * d.S t * (m t).re + d.S t * (m' t).re) +
    (2 * d.S t ^ 2 * d.P t * (m t).imJ + d.P t * (m' t).imJ)
  have hXd : ∀ t, HasDerivAt X (X' t) t := fun t =>
    (((d.hasDerivAt_S t).fun_mul (reCLM.hasFDerivAt.comp_hasDerivAt t (hmd t))).fun_neg
      ).fun_add
      ((d.hasDerivAt_P t).fun_mul (imJCLM.hasFDerivAt.comp_hasDerivAt t (hmd t)))
  have heq : ∀ t, _ = (0 : Tangent (FlatTorus 3)) := fun t =>
    (d.linearisedFlow_eq hsplit (hUs t) (hU0 t) (hbd t) (hrd t)
      (fun y => (hηd t y).fun_sub (hmd t)) (imICLM.hasFDerivAt.comp_hasDerivAt t (hmd t))
      (imKCLM.hasFDerivAt.comp_hasDerivAt t (hmd t)) (hXd t)).symm.trans (congrFun h t)
  set Z : ℝ → ℍ[ℝ] := fun t => ((m' t).imI - 2 * d.S t ^ 2 * I t) • unitI +
      ((m' t).imK + 2 * d.P t ^ 2 * K t) • unitK +
      (X' t - 2 * d.rateAt t * X t) • eigenTurn (d.P t) (d.S t) with hZ
  have heη : ∀ t y, (deriv (fun s => η (s, y)) t - m' t + (3 - d.rateAt t) • U t y) + Z t = 0 :=
    fun t y => congrFun (congrArg (fun v => v.2.2) (heq t)) y
  have hZ0 : ∀ t, Z t = 0 := fun t => by
    have hi1 : Integrable (fun y => deriv (fun s => η (s, y)) t - m' t) (haar 3) := by
      have e : (fun y => deriv (fun s => η (s, y)) t - m' t) =
          fun y => -(Z t) - (3 - d.rateAt t) • U t y := funext fun y => by
        have := heη t y
        rw [← sub_eq_zero, ← this]
        abel
      rw [e]
      exact integrable_of_continuous_torus
        (continuous_const.sub ((hUs t).continuous.const_smul (3 - d.rateAt t)))
    have hi2 : Integrable (fun y => (3 - d.rateAt t) • U t y) (haar 3) :=
      integrable_of_continuous_torus ((hUs t).continuous.const_smul (3 - d.rateAt t))
    have hi3 : Integrable (fun y => deriv (fun s => η (s, y)) t) (haar 3) := by
      simpa using hi1.fun_add (integrable_const (m' t))
    have h := congrArg (fun g => ∫ y, g y ∂haar 3) (funext (heη t))
    simp only [integral_add (hi1.fun_add hi2) (integrable_const _), integral_add hi1 hi2,
      integral_sub hi3 (integrable_const _), integral_smul, hU0, integral_const, probReal_univ,
      one_smul, smul_zero, add_zero] at h
    simpa [m'] using h
  have hzI : ∀ t, (m' t).imI = 2 * d.S t ^ 2 * I t := fun t => by
    have := congrArg (fun x : ℍ[ℝ] => x.imI) (hZ0 t)
    simp [hZ, eigenTurn, eigenSum, unitI, unitJ, unitK, imQ_imI] at this
    linarith
  have hzK : ∀ t, (m' t).imK = -(2 * d.P t ^ 2) * K t := fun t => by
    have := congrArg (fun x : ℍ[ℝ] => x.imK) (hZ0 t)
    simp [hZ, eigenTurn, eigenSum, unitI, unitJ, unitK, imQ_imK] at this
    linarith
  have hzX : ∀ t, X' t = 2 * d.rateAt t * X t := fun t => by
    have := congrArg (fun x : ℍ[ℝ] => turnPart (d.P t) (d.S t) x) (hZ0 t)
    simp [hZ, turnPart, eigenTurn, eigenSum, unitI, unitJ, unitK, imQ_re, imQ_imJ] at this
    linear_combination this - (X' t - 2 * d.rateAt t * X t) * d.unit t
  have hI : ∀ t, I t = d.phase t * ((d.phase 0)⁻¹ * I 0) := exists_eq_smul_of_hasDerivAt
    (fun t => (d.factor_ne t).2.2.1) d.hasDerivAt_phase fun t =>
      (imICLM.hasFDerivAt.comp_hasDerivAt t (hmd t)).congr_deriv (hzI t)
  have hK : ∀ t, K t = d.cross t * ((d.cross 0)⁻¹ * K 0) := exists_eq_smul_of_hasDerivAt
    (fun t => (d.factor_ne t).2.2.2.1) d.hasDerivAt_cross fun t =>
      (imKCLM.hasFDerivAt.comp_hasDerivAt t (hmd t)).congr_deriv (hzK t)
  have hX' : ∀ t, X t = d.turn t * ((d.turn 0)⁻¹ * X 0) := exists_eq_smul_of_hasDerivAt
    (fun t => (d.factor_ne t).2.2.2.2) d.hasDerivAt_turn fun t => (hXd t).congr_deriv (hzX t)
  have hb0 : ∀ t y, (w t).1 y = 0 := by
    intro t y
    have hd : ∀ s, HasDerivAt (fun r => (w r).1 y) ((-1 : ℝ) • (w s).1 y) s := fun s => by
      refine (hbd s y).congr_deriv (funext fun k => ?_)
      have h1 := congrFun (congrFun (congrArg Prod.fst (heq s)) y) k
      simp only [Prod.fst_zero, Pi.zero_apply] at h1
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    have he : ∀ s, HasDerivAt (fun r => Real.exp (-r)) ((-1) * Real.exp (-s)) s := fun s =>
      ((hasDerivAt_id s).neg.exp).congr_deriv (by simp)
    have hs := exists_eq_smul_of_hasDerivAt (fun s => (Real.exp_pos (-s)).ne') he hd
    have hlim := (hbot.1.tendsto y).congr fun s => hs s
    have hc := eq_zero_of_tendsto_smul
      (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop) hlim
    rw [hs t, hc, smul_zero]
  have hr0 : ∀ t, (w t).2.1 = 0 := by
    intro t
    have hd : ∀ s, HasDerivAt (fun r => (w r).2.1) (-(d.rateAt s) • (w s).2.1) s := fun s => by
      refine (hrd s).congr_deriv ?_
      have h1 := congrArg (fun v : Tangent (FlatTorus 3) => v.2.1) (heq s)
      simp only [Prod.snd_zero, Prod.fst_zero] at h1
      simp only [smul_eq_mul]
      linarith
    have hs := exists_eq_smul_of_hasDerivAt (fun s => (d.factor_ne s).1) d.hasDerivAt_radial hd
    have hc := eq_zero_of_tendsto_smul d.tendsto_atTop.2.2.1 (htop.2.1.congr fun s => hs s)
    rw [hs t, hc, smul_zero]
  have hUz : ∀ t y, U t y = 0 := by
    intro t y
    have hd : ∀ s y, HasDerivAt (fun r => U r y) ((-(3 - d.rateAt s)) • U s y) s := fun s y => by
      refine ((hηd s y).fun_sub (hmd s)).congr_deriv ?_
      have h1 := heη s y
      rw [hZ0, add_zero] at h1
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h1
    have hs := fun y => exists_eq_smul_of_hasDerivAt (fun s => (d.factor_ne s).2.1)
      d.hasDerivAt_meanFree fun s => hd s y
    -- the difference of two values has a finite limit at `-∞`
    set g : FlatTorus 3 → ℍ[ℝ] := fun y => (d.meanFree 0)⁻¹ • U 0 y
    have hdiff : ∀ z, g y - g z = 0 := fun z => by
      refine eq_zero_of_tendsto_smul d.tendsto_meanFree_atBot
        (((hbot.2.2.tendsto y).sub (hbot.2.2.tendsto z)).congr fun s => ?_)
      rw [smul_sub, ← hs y s, ← hs z s]
      simp [hU, η]
    have hgi : ∫ z, g z ∂haar 3 = 0 := by rw [integral_smul, hU0, smul_zero]
    have e : (fun z => g z) = fun _ => g y := funext fun z => (sub_eq_zero.1 (hdiff z)).symm
    rw [e] at hgi
    have hg : (d.meanFree 0)⁻¹ • U 0 y = 0 := by simpa [g] using hgi
    rw [hs y t, hg, smul_zero]
  refine ⟨(d.phase 0)⁻¹ * I 0, (d.cross 0)⁻¹ * K 0, (d.turn 0)⁻¹ * X 0, fun t => ?_⟩
  refine Prod.ext (funext fun y => hb0 t y) (Prod.ext (hr0 t) ?_)
  rw [hsplit t]
  funext y
  simp only [combine, hUz t y, zero_add, ← hI, ← hK, ← hX']

end EigenPath

end MonopoleFloer
