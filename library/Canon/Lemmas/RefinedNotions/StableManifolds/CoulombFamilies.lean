/-
Families of half-trajectories from families in Coulomb gauge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.ChartPoints
import Canon.Lemmas.MonopoleFloer.Limits.IntervalTrajectories
import Canon.Lemmas.MonopoleFloer.Limits.LineTrajectories
import Canon.Lemmas.RefinedNotions.StableManifolds.Basic
import Canon.Lemmas.RefinedNotions.StableManifolds.FamilyPrimitive
import Canon.Lemmas.RefinedNotions.StableManifolds.GaugedFamilies
import Canon.Lemmas.RefinedNotions.StableManifolds.Values

/-!
# Families of half-trajectories

Lines in Coulomb gauge are trajectories on the blow-up, after gauge transformations that depend on
the time.  If the lines depend smoothly on a parameter, then so do the gauge transformations.  So
the velocity of the family at time zero is tangent to the unstable manifold.

## Main results

* `RefinedNotions.exists_phasePrimitive`: the gauge transformations.
* `RefinedNotions.isHalfTrajectory_of_isSmoothLine`: lines are half-trajectories.
* `RefinedNotions.mem_halfTangentSpace_of_lineFamily`: **velocities of families of lines are tangent**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter MonopoleFloer
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (rotate)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace RefinedNotions

/-- A function without derivative on a half-line is constant there. -/
theorem eq_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ t ≤ 0, HasDerivAt f 0 t) {t : ℝ} (ht : t ≤ 0) :
    f t = f 0 :=
  (constant_of_has_deriv_right_zero
    (fun s hs => (hf s hs.2).continuousAt.continuousWithinAt)
    (fun s hs => (hf s hs.2.le).hasDerivWithinAt) 0 ⟨ht, le_rfl⟩).symm

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}

include hu hu0

/-- The pairs of a family of triples which is smooth in every order. -/
theorem isSmoothFamily_pair {Z : ℝ → ℝ → FrameFields e.isFrame SpinorPair}
    (hZ : ∀ n, ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (Z p.1 p.2)) :
    IsSmoothFamily fun A : Fin 2 → ℝ => (extendedSection.symm ⇑(Z (A 0) (A 1))).2 :=
  have h1 := extendedValue.symm.contDiff.contMDiff.comp (contMDiff_of_contDiff_embed
    (isJetScale_freeOperator hu hu0 hn hT) (hasSmoothCore_freeOperator hu hu0 hn hT)
    (z := fun A : Fin 2 → ℝ => Z (A 0) (A 1)) fun n =>
      (hZ n).comp ((contDiff_apply ℝ ℝ 0).prodMk (contDiff_apply ℝ ℝ 1)))
  ⟨(contDiff_fst.comp contDiff_snd).contMDiff.comp h1,
    (contDiff_snd.comp contDiff_snd).contMDiff.comp h1⟩

/-- The derivatives of the components of a path of triples. -/
theorem hasDerivAt_components_of_embed {Z : ℝ → FrameFields e.isFrame SpinorPair}
    (hZ : ∀ n, ContDiff ℝ ∞ fun r => hT.embed n (Z r)) {z : FrameFields e.isFrame SpinorPair}
    {n : ℕ} {r : ℝ} (h : HasDerivAt (fun r => hT.embed n (Z r)) (hT.embed n z) r) (y : Y) :
    HasDerivAt (fun r => (extendedSection.symm ⇑(Z r)).1 y) ((extendedSection.symm ⇑z).1 y) r ∧
      HasDerivAt (fun r => (extendedSection.symm ⇑(Z r)).2.1 y)
        ((extendedSection.symm ⇑z).2.1 y) r ∧
      HasDerivAt (fun r => (extendedSection.symm ⇑(Z r)).2.2 y)
        ((extendedSection.symm ⇑z).2.2 y) r := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have h1 := (hT.inclusion ^ n).hasFDerivAt.comp_hasDerivAt r h
  simp only [Function.comp_def, FarTopology.InstantonClosed.Cylinder.inclusion_pow_embed_self]
    at h1
  exact hasDerivAt_components (hj.hasDerivAt_of_coe
    ((hj.isSmoothFamily_iff (hasSmoothCore_freeOperator hu hu0 hn hT)).2 hZ) h1 y)

omit [ConnectedSpace Y] in
/-- The function of a triple, as a triple: a bounded operator in every order. -/
theorem exists_functionPart (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) :
    ∃ (L : ℕ → Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
        Completion (FrameFields e.isFrame SpinorPair))
      (P : FrameFields e.isFrame SpinorPair → FrameFields e.isFrame SpinorPair),
      (∀ n v, L n (hT.embed n v) = hT.embed n (P v)) ∧
        ∀ v, ⇑(P v) = extendedSection ((extendedSection.symm ⇑v).1, 0) := by
  have hP (n : ℕ) : ∃ L : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair), ∀ v : FrameFields e.isFrame SpinorPair,
        L (hT.embed n v) = hT.embed n (v - pairProjection e v) := by
    obtain ⟨_, h1, -⟩ := fieldMul_mem_adjointableTerms (e := e)
      (isJetScale_freeOperator hu hu0 hn hT) (Z := fun _ => pairValue) contMDiff_const
    exact ⟨.id ℝ _ - SolvableOperator.scaleMap (h1 n).1, fun v => by
      rw [map_sub]
      exact congrArg (_ - ·) (SolvableOperator.scaleMap_embed (h1 n).1 v)⟩
  choose L hL using hP
  exact ⟨L, _, hL, fun v => (congrArg₂ (· - ·) (extendedSection.apply_symm_apply ⇑v).symm
    (coe_pairProjection v)).trans ((map_sub extendedSection _ _).symm.trans
      (congrArg extendedSection (Prod.ext (sub_zero _) (sub_self _))))⟩

/-- **Primitives in the time** of the functions in a family of triples, with a given value at time
zero.  They converge at `-∞` if the triples converge exponentially to a triple without function. -/
theorem exists_phasePrimitive {Z : ℝ → ℝ → FrameFields e.isFrame SpinorPair}
    (hZ : ∀ n, ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (Z p.1 p.2)) {f₀ : Y → ℝ}
    (hf₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₀) : ∃ φ : ℝ → ℝ → Y → ℝ,
      ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : (Fin 2 → ℝ) × Y => φ (p.1 0) (p.1 1) p.2) ∧ (∀ r, φ r 0 = f₀) ∧
      (∀ r t y, HasDerivAt (fun t => φ r t y) ((extendedSection.symm ⇑(Z r t)).1 y) t) ∧
      ∀ r (x : FrameFields e.isFrame SpinorPair), (extendedSection.symm ⇑x).1 = 0 →
        (∃ μ > 0, ∀ n, ∃ C, ∀ t ≤ 0,
          ‖hT.embed n (Z r t) - hT.embed n x‖ ≤ C * Real.exp (μ * t)) →
          ∃ f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ TendsSmoothly e.toFun atBot (φ r) f := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  obtain ⟨L, P, hL, hp⟩ := exists_functionPart hu hu0 hT
  have hw (n : ℕ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (P (Z p.1 p.2)) := by
    simp only [← hL]
    exact (L n).contDiff.comp (hZ n)
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : FrameFields e.isFrame SpinorPair, ⇑p₀ = extendedSection (f₀, 0) :=
    ⟨.mk e.isFrame _ (contMDiff_extendedSection ⟨hf₀, contMDiff_const, contMDiff_const⟩), rfl⟩
  obtain ⟨G, hG, hG0, hGd⟩ : ∃ G : ℝ → ℝ → FrameFields e.isFrame SpinorPair,
      (∀ n, ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (G p.1 p.2)) ∧ (∀ r, G r 0 = p₀) ∧
        ∀ n r t, HasDerivAt (fun t => hT.embed n (G r t)) (hT.embed n (P (Z r t))) t := by
    obtain ⟨G, hG, hG0, hGd⟩ := exists_familyPrimitive hcore (w := fun r t => P (Z r t)) hw
    refine ⟨fun r t => p₀ + G r t, fun n => ?_, fun r => by simp only [hG0, add_zero],
      fun n r t => ?_⟩
    · simp only [map_add]
      exact contDiff_const.add (hG n)
    · simp only [map_add]
      exact (hGd n r t).const_add _
  have hGs (r : ℝ) : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(G r t) :=
    (hj.isSmoothFamily_iff hcore).2 fun n => (hG n).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun r t => (extendedSection.symm ⇑(G r t)).1, ?_, fun r => ?_, fun r t y => ?_,
    fun r x hx hμ => ?_⟩
  · exact contDiff_fst.contMDiff.comp (extendedValue.symm.contDiff.contMDiff.comp
      (contMDiff_of_contDiff_embed hj hcore (z := fun w : Fin 2 → ℝ => G (w 0) (w 1)) fun n =>
        (hG n).comp ((contDiff_apply ℝ ℝ 0).prodMk (contDiff_apply ℝ ℝ 1))))
  · change (extendedSection.symm ⇑(G r 0)).1 = f₀
    rw [hG0, hp₀, LinearEquiv.symm_apply_apply]
  · have h1 := hasDerivAt_components (hj.hasDerivAt_of_coe (hGs r)
      (by simpa only [SolvableOperator.embed_zero] using hGd 0 r t) y)
    rw [hp, LinearEquiv.symm_apply_apply] at h1
    exact h1.1
  · obtain ⟨μ, hμ, h⟩ := hμ
    have h0 : P x = 0 := FrameFields.ext' (by
      rw [hp, hx]
      exact map_zero extendedSection)
    obtain ⟨f, hf⟩ := exists_tendsto_atBot_embed hcore
      (fun n => (hw n).continuous.comp (Continuous.prodMk_right r)) (fun n t => hGd n r t) hμ
      fun n => by
        obtain ⟨C, hC⟩ := h n
        refine ⟨‖L n‖ * C, fun t ht => ?_⟩
        have h1 : hT.embed n (P (Z r t)) = L n (hT.embed n (Z r t) - hT.embed n x) := by
          rw [map_sub (L n), hL, hL, h0, map_zero, sub_zero]
        rw [h1, mul_assoc]
        exact (L n).le_opNorm_of_le (hC t ht)
    exact ⟨_, (isSmoothExtended_symm f.contMDiff).1, (tendsSmoothly_triple (hj.tendsSmoothly hf)).1⟩

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] hu hu0 in
/-- In the boundary of the blow-up the vector fields on triples agree. -/
theorem isSmoothLine_of_radius_eq_zero {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {I : Set ℝ} {s : ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : IsSmoothLine (fun _ => coulombField e.isFrame u s q) I v)
    (h0 : ∀ t, (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).radius = 0) :
    IsSmoothLine (fun _ => coulombField e.isFrame u 1 q) I v := by
  refine ⟨hv.1, fun t y ht => ?_⟩
  have h1 : coulombField e.isFrame u 1 q (extendedSection.symm ⇑(v t)) =
      coulombField e.isFrame u s q (extendedSection.symm ⇑(v t)) := by
    simp [coulombField, blownGradient, h0 t]
  rw [h1]
  exact hv.2 t y ht

/-- **Lines in Coulomb gauge are half-trajectories**, after gauge transformations that depend on the
time. -/
theorem isHalfTrajectory_of_isSmoothLine {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : IsTame e.isFrame u q) {a : CriticalClass e.isFrame u q} {c : BlownUp Y}
    (hc : a.IsRepresentedBy e.isFrame u q c) {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : IsSmoothLine (fun _ => coulombField e.isFrame u 1 q) (Iic 0) v)
    (h0 : ∀ t, 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).radius)
    {x : FrameFields e.isFrame SpinorPair} (hxc : ⇑x = extendedSection (0, c.toPair))
    (hx : ∀ n, Tendsto (fun t => hT.embed n (v t)) atBot (𝓝 (hT.embed n x))) {θ : ℝ → Y → ℝ}
    (hθ : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ t))
    (hd : ∀ t y, HasDerivAt (fun t => θ t y) ((extendedSection.symm ⇑(v t)).1 y) t) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hθf : TendsSmoothly e.toFun atBot θ f) :
    IsHalfTrajectory e.isFrame u q (Iic 0) atBot a fun t => pairPoint e.toFun
      (gaugeField e.isFrame u (fun y => Complex.exp (θ t y * Complex.I))
        (extendedSection.symm ⇑(v t)).2) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  refine ⟨?_, _, hc.gauge hu hu0 hq (expI_mem_gaugeGroup hf), ?_⟩
  · obtain ⟨θ', h1, h2, hv', h3⟩ := hv.exists_isTrajectoryOn hu hu0 (fun _ => hq) h0
    convert h3.gauge hu hu0 (fun _ => hq) (expI_mem_gaugeGroup (hθ 0)) using 2 with t
    have h4 (y : Y) : θ t y = -θ' t y + θ 0 y := by
      have h4 := is_const_of_deriv_eq_zero (f := fun t => θ t y + θ' t y)
        (fun t => ((hd t y).add (h2 t y)).differentiableAt)
        (fun t => (((hd t y).add (h2 t y)).deriv).trans (add_neg_cancel _)) t 0
      simp only [h1, Pi.zero_apply, add_zero] at h4
      linarith
    rw [pairPoint_gaugeField hu0 (expI_mem_gaugeGroup (hθ t)),
      gauge_gauge_point hu0 (expI_mem_gaugeGroup (hθ 0))]
    · refine congrArg (BlownUp.gauge e.isFrame u · _) (funext fun y => ?_)
      rw [← Complex.exp_add, ← add_mul, h4, Complex.ofReal_add]
    · exact expI_mem_gaugeGroup (contMDiff_slice hv'.contMDiff t).neg
  · have hx0 : (extendedSection.symm ⇑x).2.2 ≠ 0 := by
      rw [hxc, LinearEquiv.symm_apply_apply]
      exact smul_ne_zero (by linarith [hc.1.1.2.1]) (spinor_ne_zero hc.1.1)
    have h1 := tendsToPoint_pairPoint_gaugeField (he := e.isFrame) hu0 hn
      (fun t => (isSmoothExtended_symm (v t).contMDiff).2) (isSmoothExtended_symm x.contMDiff).2 hx0
      (tendsSmoothly_triple (hj.tendsSmoothly hx)).2 hθ hf hθf
    rwa [hxc, LinearEquiv.symm_apply_apply, pairPoint_toPair hc.1.1] at h1

/-- **Velocities of families of half-trajectories**: a family of lines in Coulomb gauge, whose
velocity is the variation `W` of a path on the blow-up, gives a tangent vector of the unstable
manifold. -/
theorem mem_halfTangentSpace_of_lineFamily
    (hJ : ∀ v : FrameFields e.isFrame SpinorPair, ∃ w : FrameFields e.isFrame SpinorPair,
      ⇑w = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1) ∧
        ∀ n, J (hT.embed n v) = hT.embed n w)
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsTame e.isFrame u q)
    {a : CriticalClass e.isFrame u q} {c : BlownUp Y} (hc : a.IsRepresentedBy e.isFrame u q c)
    {x : FrameFields e.isFrame SpinorPair} (hx : ⇑x = extendedSection (0, c.toPair))
    {γ : ℝ → BlownUp Y} (hγ : ∀ t, IsConfiguration e.toFun (γ t)) {θ : ℝ → Y → ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
    (hvc : Continuous fun t => hT.embed 2 (v t))
    {w : ℝ → Completion (FrameFields e.isFrame SpinorPair)} (hwc : Continuous w)
    {W : ℝ → Tangent Y} (hW : IsCoulombVariation hT J γ θ v w W)
    (hWγ : ∀ t, IsTangent e.toFun (γ t) (W t))
    (hWl : ∃ c z, TendsToPoint e.toFun atBot γ c ∧ IsOrbitTangent e.isFrame u c z ∧
      TendsToTangent e.toFun atBot W z) {Z : ℝ → ℝ → FrameFields e.isFrame SpinorPair}
    (hZ : ∀ n, ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (Z p.1 p.2)) (hZ0 : ∀ t ≤ 0, Z 0 t = v t)
    (hZd : ∀ t ≤ 0, HasDerivAt (fun r => hT.embed 2 (Z r t)) (w t +
      (∫ τ in 0..t, ⟪J (hT.embed 2 (v τ)), w τ⟫) • J (hT.embed 2 (v t))) 0)
    (hZ1 : ∀ r t, (extendedSection.symm ⇑(Z r t)).2.2 ≠ 0)
    (hZr : ∀ᶠ r in 𝓝[≥] 0, IsSmoothLine (fun _ => coulombField e.isFrame u 1 q) (Iic 0) (Z r) ∧
      ∀ t, 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(Z r t)).2).radius)
    (hZx : ∀ r, ∃ α : ℝ, ∃ μ > 0, ∀ n, ∃ C, ∀ t ≤ 0,
      ‖hT.embed n (Z r t) - rotate J α (hT.embed n x)‖ ≤ C * Real.exp (μ * t)) :
    W 0 ∈ halfTangentSpace e.isFrame u q (Iic 0) atBot a (γ 0) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  obtain ⟨g, F, hg, hF, hF0, -, hFd, hFW⟩ := hW
  have hθ (t : ℝ) := contMDiff_slice hv.contMDiff t
  obtain ⟨φ, hφ, hφ0, hφd, hφl⟩ := exists_phasePrimitive hu hu0 hZ (hθ 0).neg
  have hφs {A : ℝ → Fin 2 → ℝ} (hA : ContDiff ℝ ∞ A) :
      FarTopology.InstantonClosed.IsSmoothFamily fun t => φ (A t 0) (A t 1) :=
    hφ.comp ((hA.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hφt (r : ℝ) : FarTopology.InstantonClosed.IsSmoothFamily (φ r) :=
    hφs (A := fun t => ![r, t]) (contDiff_pi.2 fun i => by
      fin_cases i
      exacts [contDiff_const, contDiff_id])
  have hφr (t : ℝ) : FarTopology.InstantonClosed.IsSmoothFamily fun r => φ r t :=
    hφs (A := fun r => ![r, t]) (contDiff_pi.2 fun i => by
      fin_cases i
      exacts [contDiff_id, contDiff_const])
  have hZs (t : ℝ) (n : ℕ) : ContDiff ℝ ∞ fun r => hT.embed n (Z r t) :=
    (hZ n).comp (contDiff_id.prodMk contDiff_const)
  -- the path at the parameter zero
  have hφγ (t : ℝ) (ht : t ≤ 0) (y : Y) : φ 0 t y = -θ t y := by
    have h1 := eq_of_hasDerivAt_zero (f := fun t => φ 0 t y + θ t y) (fun t ht => by
      have h1 := (hφd 0 t y).add
        (FarTopology.InstantonClosed.hasDerivAt_timePartial hv.contMDiff t y)
      rw [hZ0 t ht, hv.coe_eq, LinearEquiv.symm_apply_apply] at h1
      exact h1.congr_deriv (neg_add_cancel _)) ht
    have h2 : φ 0 0 y = -θ 0 y := congrFun (hφ0 0) y
    linarith
  have hΓγ (t : ℝ) (ht : t ≤ 0) : pairPoint e.toFun (gaugeField e.isFrame u
      (fun y => Complex.exp (φ 0 t y * Complex.I)) (extendedSection.symm ⇑(Z 0 t)).2) = γ t := by
    rw [pairPoint_gaugeField hu0 (expI_mem_gaugeGroup (contMDiff_slice (hφt 0) t)), hZ0 t ht,
      hv.pairPoint_eq hn hu0 hγ t]
    refine Eq.trans (congrArg (BlownUp.gauge e.isFrame u · _) (funext fun y => ?_))
      (gauge_inv_gauge hu0 (expI_mem_gaugeGroup (hθ t)) (γ t))
    rw [hφγ t ht, ← Complex.exp_neg, Complex.ofReal_neg, neg_mul]
  -- the velocity
  set κ : ℝ → ℝ := fun t => ∫ τ in 0..t, ⟪J (hT.embed 2 (v τ)), w τ⟫
  have hκ (t : ℝ) : HasDerivAt κ ⟪J (hT.embed 2 (v t)), w t⟫ t :=
    (((J.continuous.comp hvc).inner hwc).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hcomp (t : ℝ) (ht : t ≤ 0) (y : Y) :
      HasDerivAt (fun r => (extendedSection.symm ⇑(Z r t)).1 y)
        ((extendedSection.symm ⇑(g t)).1 y) 0 ∧
      HasDerivAt (fun r => (extendedSection.symm ⇑(Z r t)).2.1 y)
        (((extendedSection.symm ⇑(g t)).2 + κ t •
          orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 1).1 y) 0 ∧
      HasDerivAt (fun r => (extendedSection.symm ⇑(Z r t)).2.2 y)
        (((extendedSection.symm ⇑(g t)).2 + κ t •
          orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 1).2 y) 0 := by
    obtain ⟨j, hj1, hj2⟩ := hJ (v t)
    have h1 : HasDerivAt (fun r => hT.embed 2 (Z r t)) (hT.embed 2 (g t + κ t • j)) 0 := by
      rw [map_add, map_smul, hg, ← hj2]
      exact hZd t ht
    have h2 := hasDerivAt_components_of_embed hu hu0 (hZs t) h1 y
    rw [FrameFields.coe_add, FrameFields.coe_smul, hj1, map_add, map_smul,
      LinearEquiv.symm_apply_apply] at h2
    refine ⟨h2.1.congr_deriv ?_, h2.2⟩
    simp
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => ![p.1, p.2] := contDiff_pi.2 fun i => by
    fin_cases i
    exacts [contDiff_fst, contDiff_snd]
  have hφv (t : ℝ) (ht : t ≤ 0) (y : Y) : deriv (fun r => φ r t y) 0 = F t y - κ t := by
    have h1 := eq_of_hasDerivAt_zero
      (f := fun t => deriv (fun r => φ r t y) 0 - F t y + κ t) (fun t ht => by
        have h1 := hasDerivAt_deriv_comm (f := fun p => φ p.1 p.2 y)
          (hφ.comp ((hA.contMDiff (n := ∞)).prodMk (contMDiff_const (c := y)))).contDiff 0 t
        simp only [(hφd _ _ y).deriv, (hcomp t ht y).1.deriv] at h1
        exact ((h1.sub (hFd t y)).add (hκ t)).congr_deriv (by ring)) ht
    simp only [hφ0, hF0, κ, intervalIntegral.integral_same, deriv_const, Pi.zero_apply] at h1
    linarith
  have hΓW (t : ℝ) (ht : t ≤ 0) : tangentTimeDeriv (coordinates fun r => pairPoint e.toFun
      (gaugeField e.isFrame u (fun y => Complex.exp (φ r t y * Complex.I))
        (extendedSection.symm ⇑(Z r t)).2)) 0 = W t := by
    have hg₁ := expI_mem_gaugeGroup (hθ t)
    have h1 : timeDeriv 1 (fun r => (extendedSection.symm ⇑(Z r t)).2) 0 =
        (extendedSection.symm ⇑(g t)).2 +
          κ t • orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 1 := by
      rw [timeDeriv_one]
      exact Prod.ext (funext fun y => (hcomp t ht y).2.1.deriv)
        (funext fun y => (hcomp t ht y).2.2.deriv)
    have h2 : (fun y => deriv (fun r => φ r t y) 0) = F t + (-κ t) • (1 : Y → ℝ) := funext fun y =>
      (hφv t ht y).trans (by simp [sub_eq_add_neg])
    have h3 := tangentTimeDeriv_pairPoint_gaugeField (he := e.isFrame) hu0 hn
      (z := fun r => (extendedSection.symm ⇑(Z r t)).2)
      (isSmoothFamily_triple ((hj.isSmoothFamily_iff hcore).2 (hZs t))).2
      (fun r => hZ1 r t) (hφr t)
      ((hγ t).gauge hn hg₁ hu0) (by rw [hZ0 t ht, hv.coe_eq, LinearEquiv.symm_apply_apply])
      (V := turnTangent e.isFrame u (fun y => Complex.exp (θ t y * Complex.I)) (W t))
      (isTangent_turnTangent hu0 hn hg₁ (hWγ t)) (by
        rw [h1, h2, hZ0 t ht, orbitDirection_add_smul (contMDiff_slice hF t) (g := 1)
          contMDiff_const,
          neg_smul, ← sub_eq_add_neg, add_add_sub_cancel, hFW]
        exact turnField_pushTangent _ _ _)
    have h4 : (fun y => Complex.exp (θ t y * Complex.I)) =
        fun y => (Complex.exp (φ 0 t y * Complex.I))⁻¹ := funext fun y => by
      rw [hφγ t ht, ← Complex.exp_neg, Complex.ofReal_neg, neg_mul, neg_neg]
    rw [h4] at h3
    exact h3.trans (turnTangent_inv hu0 (expI_mem_gaugeGroup (contMDiff_slice (hφt 0) t)) _)
  obtain ⟨c₀, z, hc₀, hz, hWz⟩ := hWl
  refine Submodule.subset_span ⟨fun r t => pairPoint e.toFun (gaugeField e.isFrame u
    (fun y => Complex.exp (φ r t y * Complex.I)) (extendedSection.symm ⇑(Z r t)).2), ?_, ?_,
      hΓγ 0 le_rfl, ⟨c₀, z, tendsToPoint_congr ?_ hc₀, hz, tendsToTangent_congr ?_ hWz⟩,
      (hΓW 0 le_rfl).symm⟩
  · have h1 := isSmoothPointFamily_scaledPoint e.isFrame (isSmoothFamily_gaugeField_exp hn
      (isSmoothFamily_pair hu hu0 hZ) (θ := fun A => φ (A 0) (A 1)) hφ)
      (fun A => gaugeField_snd_ne_zero hu0 (expI_mem_gaugeGroup (contMDiff_slice (hφt _) _))
        (hZ1 _ _)) 1
    simp only [scaledPoint, one_mul] at h1
    exact h1
  · filter_upwards [hZr] with r hr
    obtain ⟨α, μ, hμ, hb⟩ := hZx r
    have hα := const_mem_gaugeGroup (Y := Y) (Complex.norm_exp_ofReal_mul_I α)
    simp only [rotate_embed hu0 hJ] at hb
    have hxc : ⇑(turnFields hn hu0 hα x) = extendedSection
        (0, (c.gauge e.isFrame u fun _ => Complex.exp (α * Complex.I)).toPair) := by
      rw [coe_turnFields, hx, LinearEquiv.symm_apply_apply, toPair_gauge]
      refine congrArg extendedSection (Prod.ext rfl (Prod.ext (funext₂ fun y k => ?_) rfl))
      simp [gaugeField, turnField, frameDeriv_fun_const]
    obtain ⟨f, hf, hfl⟩ := hφl r _ (by rw [hxc, LinearEquiv.symm_apply_apply]) ⟨μ, hμ, hb⟩
    refine isHalfTrajectory_of_isSmoothLine (hT := hT) hu hu0 hq (hc.gauge hu hu0 hq hα) hr.1 hr.2
      hxc (fun n => ?_) (fun t => contMDiff_slice (hφt r) t) (hφd r) hf hfl
    obtain ⟨C, hC⟩ := hb n
    have h1 : Tendsto (fun t => C * Real.exp (μ * t)) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hμ)).const_mul C
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun t => norm_nonneg _)
      ((eventually_le_atBot 0).mono hC) h1)
  · filter_upwards [eventually_le_atBot 0] with t ht using (hΓγ t ht).symm
  · filter_upwards [eventually_le_atBot 0] with t ht using (hΓW t ht).symm

end RefinedNotions
