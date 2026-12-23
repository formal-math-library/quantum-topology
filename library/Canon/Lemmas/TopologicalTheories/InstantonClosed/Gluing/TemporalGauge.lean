/-
The temporal gauge of a solution of the flow equation on the cylinder.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalGauge.Solution
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalGauge.UniformLimit

/-!
# The temporal gauge

A path of connections `B` with a function `γ` that decays exponentially with all derivatives and
`∂B/∂t = *F + grad π + d_B γ` is carried by the gauge transformations with `∂u/∂t = -γ u`, equal to
one at `-∞`, to a trajectory from the end of `B` at `-∞` to a gauge transform of its end at `+∞`.

* `FarTopology.InstantonClosed.exists_endLimit`: the limit of a family with decaying velocity.
* `FarTopology.InstantonClosed.exists_temporalGauge`: the gauge transformations.
* `FarTopology.InstantonClosed.exists_isFlowLine_of_gaugedFlow`: the trajectory.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- A constant has derivative zero along the frame. -/
theorem deriv_of_const (a : Fin 3) (c : ℍ[ℝ]) (x : M) : e.deriv a (fun _ => c) x = 0 := by
  simp [OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const]
  rfl

/-- A function that does not depend on the time is bounded with all derivatives. -/
theorem isFamilyBounded_const_time [CompactSpace M] {g : M → ℍ[ℝ]}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (S : Set ℝ) (n : ℕ) :
    IsFamilyBounded e S (fun _ => 1) n fun _ => g := by
  induction n generalizing g with
  | zero =>
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuous.continuousOn
    exact ⟨|C|, abs_nonneg C, fun _ _ x => by
      rw [mul_one]; exact (hC x trivial).trans (le_abs_self C)⟩
  | succ n ih =>
    refine ⟨ih hg, ?_, fun a => ih (e.contMDiff_deriv a hg)⟩
    rw [show familyTimeDeriv (fun _ : ℝ => g) = fun (_ : ℝ) (_ : M) => (0 : ℍ[ℝ]) from
      funext fun t => funext fun x => deriv_const t (g x)]
    exact ih contMDiff_const

/-- The zero family is bounded by every profile. -/
theorem isFamilyBounded_zero (S : Set ℝ) (φ : ℝ → ℝ) (n : ℕ) :
    IsFamilyBounded e S φ n fun (_ : ℝ) (_ : M) => (0 : ℍ[ℝ]) := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun t _ x => by simp⟩
  | succ n ih =>
    refine ⟨ih, ?_, fun a => ?_⟩
    · rwa [show familyTimeDeriv (fun (_ : ℝ) (_ : M) => (0 : ℍ[ℝ])) = fun _ _ => 0 from
        funext fun t => funext fun x => deriv_const t (0 : ℍ[ℝ])]
    · rwa [show familyFrameDeriv e a (fun (_ : ℝ) (_ : M) => (0 : ℍ[ℝ])) = fun _ _ => 0 from
        funext fun t => funext fun x => deriv_of_const a 0 x]

/-- The derivatives along the frame of a difference. -/
theorem iteratedDeriv_sub (w : List (Fin 3)) {f g : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    e.iteratedDeriv w (fun x => f x - g x) =
      fun x => e.iteratedDeriv w f x - e.iteratedDeriv w g x := by
  funext x
  have h := congrFun (iteratedDeriv_add e w (hf.sub hg) hg) x
  simp only [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- **The limit at an end.**  A family whose velocity decays exponentially with all derivatives
tends at each end to a smooth function, exponentially with all derivatives. -/
theorem exists_endLimit {F : ℝ → M → ℍ[ℝ]} (hF : IsSmoothFamily F) {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ n, IsFamilyBounded e univ (fun t => Real.exp (-δ * |t|)) n (familyTimeDeriv F))
    {σ : ℝ} (hσ : |σ| = 1) :
    ∃ L : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ L ∧ ∀ n,
      IsFamilyBounded e {t | 0 ≤ σ * t} (fun t => Real.exp (-δ * |t|)) n
        fun t x => F t x - L x := by
  have hexp : ∀ t : ℝ, 0 ≤ Real.exp (-δ * |t|) := fun t => (Real.exp_pos _).le
  have hd := (forall_isFamilyBounded_iff hexp (isSmoothFamily_familyTimeDeriv hF)).1 hb
  have hlim : ∀ w, ∃ (L : M → ℍ[ℝ]) (C : ℝ), 0 ≤ C ∧ ∀ s, 0 ≤ s → ∀ x,
      ‖e.iteratedDeriv w (F (σ * s)) x - L x‖ ≤ C * Real.exp (-δ * s) := by
    intro w
    obtain ⟨C, hC⟩ := hd 0 w
    obtain ⟨hws, hwd⟩ := familyTimeDeriv_foldr (e := e) hF w
    have key : ∀ x, ∃ l, ∀ s, 0 ≤ s →
        ‖e.iteratedDeriv w (F (σ * s)) x - l‖ ≤ C / δ * Real.exp (-δ * s) := by
      intro x
      have hs : ∀ s, HasDerivAt (fun r => e.iteratedDeriv w (F (σ * r)) x)
          (σ • e.iteratedDeriv w (familyTimeDeriv F (σ * s)) x) s := fun s => by
        have h := hasDerivAt_familyTimeDeriv hws (σ * s) x
        rw [hwd] at h
        simpa [Function.comp_def] using h.scomp s ((hasDerivAt_id s).const_mul σ)
      obtain ⟨l, -, hl⟩ := DecayInequality.exists_limit_of_deriv_exp_bound (T := 0) (C := C) hδ
        (fun s _ => (hs s).hasDerivWithinAt)
        (fun s _ => (hs s).continuousAt.continuousWithinAt) (fun s hs' => by
          rw [norm_smul, Real.norm_eq_abs, hσ, one_mul]
          refine (hC (σ * s) trivial x).trans_eq ?_
          rw [abs_mul, hσ, one_mul, abs_of_nonneg hs'])
      exact ⟨l, fun s hs' => hl s hs'⟩
    choose L hL using key
    refine ⟨L, |C / δ|, abs_nonneg _, fun s hs x => (hL x s hs).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  choose L C hC hL using hlim
  have hu : ∀ w, TendstoUniformly (fun s => e.iteratedDeriv w (F (σ * s))) (L w) atTop := by
    intro w
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h0 : Tendsto (fun s : ℝ => C w * Real.exp (-δ * s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul (C w)
    filter_upwards [h0.eventually (gt_mem_nhds hε), eventually_ge_atTop 0] with s hs hs0 x
    rw [dist_eq_norm, norm_sub_rev]
    exact (hL w s hs0 x).trans_lt hs
  obtain ⟨hLs, hLw⟩ := contMDiff_of_tendstoUniformly_iteratedDeriv e
    (fun s => contMDiff_slice hF (σ * s)) hu
  have hsub : IsSmoothFamily fun t x => F t x - L [] x := hF.sub (hLs.comp contMDiff_snd)
  refine ⟨L [], hLs, fun n => (forall_isFamilyBounded_iff hexp hsub).2 (fun j w => ?_) n⟩
  rcases j with _ | j
  · refine ⟨C w, fun t ht x => ?_⟩
    have hσσ : σ * (σ * t) = t := by
      rw [← mul_assoc, ← abs_mul_abs_self σ, hσ, one_mul, one_mul]
    have h := hL w (σ * t) ht x
    rw [hσσ] at h
    rw [Function.iterate_zero_apply, iteratedDeriv_sub w (contMDiff_slice hF t) hLs, hLw]
    refine h.trans_eq ?_
    rw [← abs_of_nonneg (show 0 ≤ σ * t from ht), abs_mul, hσ, one_mul]
  · obtain ⟨D, hD⟩ := hd j w
    refine ⟨D, fun t _ x => ?_⟩
    rw [Function.iterate_succ_apply, show familyTimeDeriv (fun t x => F t x - L [] x) =
      familyTimeDeriv F from funext fun t => funext fun x => deriv_sub_const (L [] x)]
    exact hD t trivial x

/-- **The gauge transformations to the temporal gauge**: the solution of `∂u/∂t = -γ u` that is
one at `-∞`, its limit at `+∞`, and their exponential convergence. -/
theorem exists_temporalGauge [CompactSpace M] {γ : ℝ → M → ℍ[ℝ]} (hγ : IsSmoothFamily γ)
    (hγre : ∀ t x, (γ t x).re = 0) {δ : ℝ} (hδ : 0 < δ)
    (hγb : ∀ n, IsFamilyBounded e univ (fun t => Real.exp (-δ * |t|)) n γ) :
    ∃ (u : ℝ → M → ℍ[ℝ]) (g : M → ℍ[ℝ]), IsSmoothFamily u ∧ (∀ t, u t ∈ gaugeGroup M) ∧
      g ∈ gaugeGroup M ∧ (∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t) ∧
      (∀ n, IsFamilyBounded e (Iic 0) (fun t => Real.exp (-δ * |t|)) n fun t x => u t x - 1) ∧
      ∀ n, IsFamilyBounded e (Ici 0) (fun t => Real.exp (-δ * |t|)) n fun t x => u t x - g x := by
  have hexp : ∀ t : ℝ, 0 ≤ Real.exp (-δ * |t|) := fun t => (Real.exp_pos _).le
  have hcs : IsSmoothFamily fun t x => -γ t x := hγ.neg
  have hcre : ∀ t x, (-γ t x).re = 0 := fun t x => by simp [hγre]
  have hcb : ∀ n, IsFamilyBounded e univ (fun t => Real.exp (-δ * |t|)) n fun t x => -γ t x :=
    fun n => (hγb n).neg hγ
  obtain ⟨u, hu, -, hu1, hud⟩ := exists_unitSolution hcs hcre
  have hub : ∀ n, IsFamilyBounded e univ (fun _ => 1) n u := fun n =>
    isFamilyBounded_of_linearEquation (f := fun _ _ => 0) hδ hcs hcre hcb n hu contMDiff_const
      (fun t x => by simpa using hud t x) (isFamilyBounded_zero univ _ n)
  have hdu : familyTimeDeriv u = fun t x => -γ t x * u t x :=
    funext fun t => funext fun x => (hud t x).deriv
  have hd : ∀ n, IsFamilyBounded e univ (fun t => Real.exp (-δ * |t|)) n
      (familyTimeDeriv u) := fun n => by
    rw [hdu]
    exact ((hcb n).mul hexp hcs hu (hub n)).mono subset_rfl fun t _ => by rw [mul_one]
  obtain ⟨Lm, hLm, hbm⟩ := exists_endLimit hu hδ hd (σ := -1) (by simp)
  obtain ⟨Lp, hLp, hbp⟩ := exists_endLimit hu hδ hd (σ := 1) (by simp)
  -- the limits have norm one
  have hone : ∀ {L : M → ℍ[ℝ]} {S : Set ℝ} {l : Filter ℝ} [l.NeBot], S ∈ l →
      Tendsto (fun t : ℝ => |t|) l atTop → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ L →
      IsFamilyBounded e S (fun t => Real.exp (-δ * |t|)) 0 (fun t x => u t x - L x) →
      L ∈ gaugeGroup M := by
    rintro L S l _ hS hl hLs ⟨C, -, hC⟩
    refine ⟨hLs, fun x => ?_⟩
    have h0 : Tendsto (fun t => C * Real.exp (-δ * |t|)) l (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp
        (hl.const_mul_atTop_of_neg (neg_neg_of_pos hδ)))).const_mul C
    have h1 : Tendsto (fun t => u t x) l (𝓝 (L x)) := tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
        (eventually_of_mem hS fun t ht => hC t ht x) h0)
    exact tendsto_nhds_unique h1.norm (by simp only [hu1]; exact tendsto_const_nhds)
  have hLm' : Lm ∈ gaugeGroup M := hone (l := atBot)
    (mem_atBot_sets.2 ⟨0, fun t ht => show 0 ≤ -1 * t by linarith⟩)
    tendsto_abs_atBot_atTop hLm (hbm 0)
  have hLp' : Lp ∈ gaugeGroup M := hone (l := atTop)
    (mem_atTop_sets.2 ⟨0, fun t ht => show 0 ≤ 1 * t by linarith⟩)
    tendsto_abs_atTop_atTop hLp (hbp 0)
  have hsm := star_mem_gaugeGroup hLm'
  have hsmf : IsSmoothFamily fun (_ : ℝ) x => star (Lm x) := hsm.1.comp contMDiff_snd
  have hshift : ∀ {L : M → ℍ[ℝ]} {S : Set ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ L →
      (∀ n, IsFamilyBounded e S (fun t => Real.exp (-δ * |t|)) n fun t x => u t x - L x) →
      ∀ n, IsFamilyBounded e S (fun t => Real.exp (-δ * |t|)) n
        fun t x => u t x * star (Lm x) - L x * star (Lm x) := fun hL hb n => by
    simp only [← sub_mul]
    exact ((hb n).mul hexp (hu.sub (hL.comp contMDiff_snd)) hsmf
      (isFamilyBounded_const_time hsm.1 _ n)).mono subset_rfl fun t _ => by rw [mul_one]
  refine ⟨fun t x => u t x * star (Lm x), fun x => Lp x * star (Lm x),
    isSmoothFamily_mul hu hsmf,
    fun t => mul_mem_gaugeGroup ⟨contMDiff_slice hu t, hu1 t⟩ hsm,
    mul_mem_gaugeGroup hLp' hsm, fun t x => ?_, fun n => ?_, fun n => ?_⟩
  · rw [← mul_assoc]
    exact (hud t x).mul_const _
  · refine ((hshift hLm hbm n).mono (S := {t | 0 ≤ -1 * t}) (fun t (ht : t ≤ 0) =>
      show 0 ≤ -1 * t by linarith) fun t _ => le_rfl).congr fun t x => ?_
    rw [mul_star_of_mem_gaugeGroup hLm']
  · exact (hshift hLp hbp n).mono (fun t (ht : 0 ≤ t) => show 0 ≤ 1 * t by linarith)
      fun t _ => le_rfl

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The transform of a path near `β` by gauge transformations near `g` is near the transform of
`β` by `g`, exponentially with all derivatives. -/
theorem isFamilyBounded_gaugeTransform_sub [CompactSpace M] {S : Set ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    {B : ℝ → Form M} {β : Form M} {u : ℝ → M → ℍ[ℝ]} {g : M → ℍ[ℝ]} (hBs : IsSmoothPath B)
    (hβ : IsConnection β) (hu : IsSmoothFamily u) (hug : ∀ t, u t ∈ gaugeGroup M)
    (hg : g ∈ gaugeGroup M)
    (hB : ∀ a n, IsFamilyBounded e S (fun t => Real.exp (-δ * |t|)) n fun t x => B t a x - β a x)
    (hub : ∀ n, IsFamilyBounded e S (fun t => Real.exp (-δ * |t|)) n fun t x => u t x - g x)
    (a : Fin 3) (n : ℕ) :
    IsFamilyBounded e S (fun t => Real.exp (-δ * |t|)) n
      fun t x => gaugeTransform e (u t) (B t) a x - gaugeTransform e g β a x := by
  have hexp : ∀ t : ℝ, 0 ≤ Real.exp (-δ * |t|) := fun t => (Real.exp_pos _).le
  have hle : ∀ t : ℝ, Real.exp (-δ * |t|) ≤ 1 := fun t =>
    Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
  have hc : ∀ {f : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      IsSmoothFamily fun (_ : ℝ) x => f x := fun hf => hf.comp contMDiff_snd
  set d : ℝ → M → ℍ[ℝ] := fun t x => u t x - g x
  have hd : IsSmoothFamily d := hu.sub (hc hg.1)
  have hsd : IsSmoothFamily fun t x => star (d t x) := isSmoothFamily_star hd
  set p : ℝ → M → ℍ[ℝ] := fun t x => B t a x * u t x + e.deriv a (u t) x
  have hu1 : IsFamilyBounded e S (fun _ => 1) (n + 1) u := by
    have h := ((hub (n + 1)).mono subset_rfl fun t _ => hle t).add hd (hc hg.1)
      (isFamilyBounded_const_time (e := e) hg.1 S (n + 1))
    simpa [d] using h
  have hB1 : IsFamilyBounded e S (fun _ => 1) n fun t x => B t a x := by
    have h := ((hB a n).mono subset_rfl fun t _ => hle t).add ((hBs a).sub (hc (hβ a).1))
      (hc (hβ a).1) (isFamilyBounded_const_time (e := e) (hβ a).1 S n)
    simpa using h
  have hp : IsSmoothFamily p :=
    (isSmoothFamily_mul (hBs a) hu).add (isSmoothFamily_familyFrameDeriv hu a)
  have hp1 : IsFamilyBounded e S (fun _ => 1) n p :=
    ((hB1.mul (fun _ => zero_le_one) (hBs a) hu hu1.1).mono subset_rfl fun t _ => by simp).add
      (isSmoothFamily_mul (hBs a) hu) (isSmoothFamily_familyFrameDeriv hu a) (hu1.2.2 a)
  -- the three terms of the difference
  have h1 : IsFamilyBounded e S (fun t => Real.exp (-δ * |t|)) n fun t x => star (d t x) * p t x :=
    (((hub n).star hd).mul hexp hsd hp hp1).mono subset_rfl fun t _ => by rw [mul_one]
  have h2s : IsSmoothFamily fun t x => (B t a x - β a x) * u t x :=
    isSmoothFamily_mul ((hBs a).sub (hc (hβ a).1)) hu
  have h3s : IsSmoothFamily fun t x => β a x * d t x := isSmoothFamily_mul (hc (hβ a).1) hd
  have h4s := isSmoothFamily_familyFrameDeriv (e := e) hd a
  have h234 : IsFamilyBounded e S (fun t => Real.exp (-δ * |t|)) n
      fun t x => (B t a x - β a x) * u t x + β a x * d t x + familyFrameDeriv e a d t x :=
    ((((hB a n).mul hexp ((hBs a).sub (hc (hβ a).1)) hu hu1.1).mono subset_rfl fun t _ => by
      rw [mul_one]).add h2s h3s (((isFamilyBounded_const_time (hβ a).1 S n).mul
        (fun _ => zero_le_one) (hc (hβ a).1) hd (hub n)).mono subset_rfl fun t _ => by
          rw [one_mul])).add (h2s.add h3s) h4s ((hub (n + 1)).2.2 a)
  have hq : IsSmoothFamily fun (_ : ℝ) x => star (g x) := hc (star_mem_gaugeGroup hg).1
  have h5 : IsFamilyBounded e S (fun t => Real.exp (-δ * |t|)) n fun t x =>
      star (g x) * ((B t a x - β a x) * u t x + β a x * d t x + familyFrameDeriv e a d t x) :=
    ((isFamilyBounded_const_time (star_mem_gaugeGroup hg).1 S n).mul (fun _ => zero_le_one) hq
      ((h2s.add h3s).add h4s) h234).mono subset_rfl fun t _ => by rw [one_mul]
  refine (h1.add (isSmoothFamily_mul hsd hp)
    (isSmoothFamily_mul hq ((h2s.add h3s).add h4s)) h5).congr fun t x => ?_
  have hder : familyFrameDeriv e a d t x = e.deriv a (u t) x - e.deriv a g x := by
    show e.deriv a (fun y => u t y - g y) x = _
    simp only [sub_eq_add_neg]
    rw [e.deriv_fun_add a ((contMDiff_slice hu t x).mdifferentiableAt (by simp))
      ((hg.1.neg x).mdifferentiableAt (by simp))]
    exact congrArg _ (deriv_clm_comp (-ContinuousLinearMap.id ℝ ℍ[ℝ]) a
      ((hg.1 x).mdifferentiableAt (by simp)))
  simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg,
    inv_eq_star_of_mem_gaugeGroup (hug t), p, hder, d, star_sub]
  noncomm_ring

/-- **The temporal gauge of a solution**: a decaying solution of the flow equation with time
component `γ` gives a trajectory to a gauge transform of its end. -/
theorem exists_isFlowLine_of_gaugedFlow [T2Space M] [CompactSpace M] {α β : Form M}
    {B : ℝ → Form M} {γ : ℝ → M → ℍ[ℝ]} (hα : IsConnection α) (hβ : IsConnection β)
    (hB : ∀ t, IsConnection (B t)) (hBs : IsSmoothPath B) (hγ : IsSmoothFamily γ)
    (hγre : ∀ t x, (γ t x).re = 0) (hγd : IsExpSmall e univ fun t => (γ t, (0 : Form M)))
    (heq : ∀ t a x, deriv (fun s => B s a x) t =
      vectorField P π (B t) a x + covDeriv e (B t) (γ t) a x)
    (hBα : IsExpSmall e (Iic 0) fun t => (0, B t - α))
    (hBβ : IsExpSmall e (Ici 0) fun t => (0, B t - β)) :
    ∃ (u : ℝ → M → ℍ[ℝ]) (g : M → ℍ[ℝ]), IsSmoothFamily u ∧ (∀ t, u t ∈ gaugeGroup M) ∧
      g ∈ gaugeGroup M ∧ (∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t) ∧
      (∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) ∧
      IsFlowLine P π α (gaugeTransform e g β) fun t => gaugeTransform e (u t) (B t) := by
  have hc : ∀ {f : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      IsSmoothFamily fun (_ : ℝ) x => f x := fun hf => hf.comp contMDiff_snd
  have h0 : IsSmoothFamily fun (_ : ℝ) (_ : M) => (0 : ℍ[ℝ]) := contMDiff_const
  obtain ⟨δ₀, hδ₀, hγb⟩ := (isExpSmall_iff_isFamilyBounded hγ fun _ => h0).1 hγd
  obtain ⟨δ₁, hδ₁, hαb⟩ :=
    (isExpSmall_iff_isFamilyBounded h0 fun a => (hBs a).sub (hc (hα a).1)).1 hBα
  obtain ⟨δ₂, hδ₂, hβb⟩ :=
    (isExpSmall_iff_isFamilyBounded h0 fun a => (hBs a).sub (hc (hβ a).1)).1 hBβ
  set δ := min δ₀ (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have hmono : ∀ {δ' : ℝ}, δ ≤ δ' → ∀ t : ℝ, Real.exp (-δ' * |t|) ≤ Real.exp (-δ * |t|) :=
    fun h t => Real.exp_le_exp.2 (by nlinarith [abs_nonneg t])
  obtain ⟨u, g, hu, hug, hg, hud, hum, hup⟩ := exists_temporalGauge (e := e) hγ hγre hδ
    fun n => (hγb n).1.mono subset_rfl fun t _ => hmono (min_le_left _ _) t
  have hα' := isFamilyBounded_gaugeTransform_sub (g := fun _ => 1) hδ.le hBs hα hu hug
    one_mem_gaugeGroup (S := Iic 0) (fun a n => ((hαb n).2 a).mono subset_rfl fun t _ =>
      hmono ((min_le_right _ _).trans (min_le_left _ _)) t) hum
  have hβ' := isFamilyBounded_gaugeTransform_sub hδ.le hBs hβ hu hug hg (S := Ici 0)
    (fun a n => ((hβb n).2 a).mono subset_rfl fun t _ =>
      hmono ((min_le_right _ _).trans (min_le_right _ _)) t) hup
  have hone : gaugeTransform e (fun _ => 1) α = α :=
    funext fun a => funext fun x => by simp [gaugeTransform, deriv_of_const]
  rw [hone] at hα'
  have hinv : ∀ t x, (u t x)⁻¹ = star (u t x) := fun t x =>
    inv_eq_star_of_mem_gaugeGroup (hug t) x
  have hA : ∀ a, IsSmoothFamily fun t => gaugeTransform e (u t) (B t) a := fun a => by
    show IsSmoothFamily fun t x => (u t x)⁻¹ * B t a x * u t x + (u t x)⁻¹ * e.deriv a (u t) x
    simp only [hinv]
    exact (isSmoothFamily_mul (isSmoothFamily_mul (isSmoothFamily_star hu) (hBs a)) hu).add
      (isSmoothFamily_mul (isSmoothFamily_star hu) (isSmoothFamily_familyFrameDeriv hu a))
  refine ⟨u, g, hu, hug, hg, hud, fun x => ?_,
    fun t => isConnection_gaugeTransform e (hug t) (hB t), hA, fun t a x => ?_, ?_, ?_⟩
  · obtain ⟨C, -, hC⟩ := hum 0
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (eventually_of_mem (Iic_mem_atBot (0 : ℝ)) fun t ht => hC t ht x) ?_)
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_abs_atBot_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hδ)))).const_mul C
  · obtain ⟨L, hL⟩ := exists_clm_eq_star
    have hs : HasDerivAt (fun s => star (u s x)) (star (-γ t x * u t x)) t := by
      simpa [Function.comp_def, hL] using L.hasFDerivAt.comp_hasDerivAt t (hud t x)
    have hdB : HasDerivAt (fun s => B s a x)
        (vectorField P π (B t) a x + covDeriv e (B t) (γ t) a x) t := by
      rw [← heq]; exact ((contDiff_time (hBs a) x).differentiable (by simp) t).hasDerivAt
    have hdu : HasDerivAt (fun s => e.deriv a (u s) x)
        (-(e.deriv a (γ t) x * u t x + γ t x * e.deriv a (u t) x)) t := by
      refine (hasDerivAt_deriv_family (e := e) hu a t x).congr_deriv ?_
      rw [show (fun y => deriv (fun s => u s y) t) = fun y => -γ t y * u t y from
        funext fun y => (hud t y).deriv]
      show e.deriv a (fun y => -γ t y * u t y) x = _
      simp only [neg_mul]
      rw [show e.deriv a (fun y => -(γ t y * u t y)) x = -e.deriv a (fun y => γ t y * u t y) x from
        deriv_clm_comp (-ContinuousLinearMap.id ℝ ℍ[ℝ]) a
          ((contMDiff_slice (isSmoothFamily_mul hγ hu) t x).mdifferentiableAt (by simp)),
        e.deriv_fun_mul a ((contMDiff_slice hγ t x).mdifferentiableAt (by simp))
        ((contMDiff_slice hu t x).mdifferentiableAt (by simp))]
      abel
    simp only [gaugeTransform, hinv]
    rw [show deriv (fun s => star (u s x) * B s a x * u s x + star (u s x) * e.deriv a (u s) x) t =
      _ from (((hs.mul hdB).mul (hud t x)).add (hs.mul hdu)).deriv]
    simp only [vectorField, Pi.add_apply]
    rw [starCurvature_gaugeTransform e (hug t) (hB t),
      P.gradient_gaugeTransform π (hug t) (hB t), StarMul.star_mul, star_neg,
      Quaternion.star_eq_neg.2 (hγre t x), neg_neg]
    simp only [covDeriv, Ring.lie_def, Pi.mul_apply]
    noncomm_ring
  · refine (isExpSmall_iff_isFamilyBounded h0 fun a => (hA a).sub (hc (hα a).1)).2
      ⟨δ, hδ, fun n => ⟨isFamilyBounded_zero _ _ n, fun a => hα' a n⟩⟩
  · refine (isExpSmall_iff_isFamilyBounded h0 fun a => (hA a).sub
      (hc ((isConnection_gaugeTransform e hg hβ) a).1)).2
      ⟨δ, hδ, fun n => ⟨isFamilyBounded_zero _ _ n, fun a => hβ' a n⟩⟩

end FarTopology.InstantonClosed

end
