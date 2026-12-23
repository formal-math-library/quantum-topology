/-
Families of half-line trajectories through a trajectory.
-/
import Canon.Lemmas.MonopoleFloer.PathSections.LineFamilies
import Canon.Lemmas.MonopoleFloer.StableManifold.Basic
import Canon.Lemmas.MonopoleFloer.StableManifold.CoulombHalfLines
import Canon.Lemmas.MonopoleFloer.StableManifold.PairVelocity

/-!
# Families of half-line trajectories

A smooth family of paths of triples, which solve the equation of the flow in Coulomb gauge at
negative times and converge exponentially at the early end, gives a smooth family of half-line
trajectories.  If it starts at a trajectory, its velocity there is the variation which belongs to
the velocity of the triples.

## Main results

* `MonopoleFloer.exists_tangentInner_le_of_tendsToTangent`: convergent variations are bounded.
* `MonopoleFloer.IsCoulombFlow.exists_pointFamily`: **the families**.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction direction_sq_add_sq_add_sq norm_spinorSMul)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Slices

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The slices of a smooth family with two parameters are smooth. -/
private theorem contMDiff_slices {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → ℝ → Y → V} (hf : ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞
      fun p : (Fin 2 → ℝ) × Y => f (p.1 0) (p.1 1) p.2) :
    (∀ t, FarTopology.InstantonClosed.IsSmoothFamily fun r => f r t) ∧
      ∀ r, FarTopology.InstantonClosed.IsSmoothFamily (f r) := by
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => ![p.1, p.2] := contDiff_pi.2 fun i => by
    fin_cases i <;> [exact contDiff_fst; exact contDiff_snd]
  exact ⟨fun t => hf.comp (((hp.comp (contDiff_id.prodMk contDiff_const)).contMDiff.comp
    contMDiff_fst).prodMk contMDiff_snd), fun r => hf.comp (((hp.comp
      (contDiff_const.prodMk contDiff_id)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)⟩

end Slices

section Points

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The points of a family of pairs which starts at a path of configurations. -/
private theorem curveVelocity_scaledPoint
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {γ : ℝ → BlownUp Y}
    (hγ : ∀ t, IsConfiguration e (γ t)) {V : ℝ → Tangent Y} (hV : ∀ t, IsTangent e (γ t) (V t))
    {s : ℝ} (hs : s = 1 ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ ∀ t, (V t).2.1 = 0)
    {X : ℝ → ℝ → Field Y} (hX : ∀ t, IsSmoothFamily fun r => X r t) (hX0 : ∀ r t, (X r t).2 ≠ 0)
    (hX1 : ∀ t, X 0 t = (γ t).toPair) (hXV : ∀ t, timeDeriv 1 (fun r => X r t) 0 =
      pushTangent ⟨(γ t).form, 1 + (γ t).radius, (γ t).spinor⟩ (V t)) :
    (fun t => scaledPoint e s (X 0 t)) = γ ∧
      ∀ t, curveVelocity (fun r t => scaledPoint e s (X r t)) t = V t := by
  refine ⟨funext fun t => ?_, fun t => (tangentTimeDeriv_scaledPoint he (hX t) (fun r => hX0 r t)
    (hγ t) (hX1 t) (hV t) (hXV t) s).trans (Prod.ext rfl (Prod.ext ?_ rfl))⟩
  · rw [scaledPoint, hX1, pairPoint_toPair (hγ t)]
    refine BlownUp.ext rfl ?_ rfl
    rcases hs with rfl | ⟨rfl, h1, -⟩
    exacts [one_mul _, (zero_mul _).trans (h1 t).symm]
  · rcases hs with rfl | ⟨rfl, -, h1⟩
    exacts [one_mul _, (zero_mul _).trans (h1 t).symm]

/-- Paths of variations which converge at the early end are bounded at negative times. -/
theorem exists_tangentInner_le_of_tendsToTangent
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {v : ℝ → Tangent Y}
    (hv : IsSmoothTangentPath v) {z : Tangent Y} (hz : IsSmoothField (z.1, z.2.2))
    (hl : TendsToTangent e atBot v z) : ∃ C, ∀ t ≤ 0, tangentInner e (v t) (v t) ≤ C := by
  have h1 : Continuous fun t => tangentInner e (v t) (v t) :=
    (continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_fieldInner_path he hv.1 hv.1 t).continuousAt).add
        (hv.2.continuous.mul hv.2.continuous)
  have h2 : ∃ B, ∀ᶠ t in atBot, tangentInner e (v t) (v t) ≤ B := by
    obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hz.1.continuous.continuousOn
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hz.2.continuous.continuousOn
    refine ⟨∫ _, (B + 1) ^ 2 + (1 / 4) * ∑ _ : Fin 3, (A + 1) ^ 2 ∂frameVolume e +
      (|z.2.1| + 1) ^ 2, ?_⟩
    filter_upwards [hl.1 [] 1 one_pos, hl.2.2 [] 1 one_pos,
      hl.2.1.eventually (Metric.ball_mem_nhds _ one_pos)] with t ht1 ht2 ht3
    have hvt := isSmoothField_slice hv.1 t
    have hfin := isLocallyFiniteMeasure_frameVolume he
    have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
    have h2 {V : Type} [SeminormedAddCommGroup V] {x x' : V} {r : ℝ} (h : ‖x - x'‖ < 1)
        (h' : ‖x'‖ ≤ r) : ‖x‖ ≤ r + 1 := by linarith [norm_le_norm_add_norm_sub' x x']
    refine add_le_add (integral_mono (integrable_frameVolume he (continuous_fieldInner hvt hvt))
      (integrable_const _) fun y => add_le_add ?_ (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ => ?_) (by norm_num))) ?_
    · rw [real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (h2 (ht2 y) (hB y trivial)) 2
    · rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm ((v t).1 y) k).trans
        (h2 (ht1 y) (hA y trivial))) 2
    · rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h2 (x := (v t).2.1) (x' := z.2.1)
        (by simpa [dist_eq_norm] using ht3) le_rfl) 2
  obtain ⟨B, hB⟩ := h2
  obtain ⟨R, hR⟩ := eventually_atBot.1 hB
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := R) (b := 0)).exists_bound_of_continuousOn h1.continuousOn
  exact ⟨max B C, fun t ht => (le_total t R).elim (fun h => (hR t h).trans (le_max_left _ _))
    fun h => (le_abs_self _).trans ((hC t ⟨h, ht⟩).trans (le_max_right _ _))⟩

end Points

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

/-- The pairs of a family of triples, in temporal gauge, form a smooth family. -/
private theorem isSmoothFamily_temporalPair
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {Z : ℝ → ℝ → FrameFields e.isFrame SpinorPair}
    (hZ : ∀ n, ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (Z p.1 p.2)) {Θ : ℝ → ℝ → Y → ℝ}
    (hΘ : ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (Fin 2 → ℝ) × Y => Θ (p.1 0) (p.1 1) p.2) :
    IsSmoothFamily fun x : Fin 2 → ℝ => gaugeField e.isFrame u
      (fun y => Complex.exp (Θ (x 0) (x 1) y * Complex.I))
        (extendedSection.symm ⇑(Z (x 0) (x 1))).2 := by
  have h1 := extendedValue.symm.contDiff.contMDiff.comp
    (contMDiff_of_contDiff_embed (isJetScale_freeOperator hu hu0 hn hT)
      (hasSmoothCore_freeOperator hu hu0 hn hT) (z := fun x : Fin 2 → ℝ => Z (x 0) (x 1))
        fun n => (hZ n).comp ((contDiff_apply ℝ ℝ 0).prodMk (contDiff_apply ℝ ℝ 1)))
  exact isSmoothFamily_gaugeField_exp hn ⟨(contDiff_fst.comp contDiff_snd).contMDiff.comp h1,
    (contDiff_snd.comp contDiff_snd).contMDiff.comp h1⟩ (θ := fun x : Fin 2 → ℝ => Θ (x 0) (x 1)) hΘ

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- The pair of a triple in Coulomb gauge, back in temporal gauge. -/
private theorem IsCoulombPath.temporalPair (hu0 : ∀ x, u x ≠ 0) {γ : ℝ → BlownUp Y}
    {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
    {Θ : ℝ → Y → ℝ} (hΘ : ∀ t, Θ t = -θ t) (t : ℝ) :
    gaugeField e.isFrame u (fun y => Complex.exp (Θ t y * Complex.I))
      (extendedSection.symm ⇑(v t)).2 = (γ t).toPair := by
  have h1 := hv.mem_gaugeGroup t
  have h2 : (fun y => Complex.exp (Θ t y * Complex.I)) =
      fun y => (Complex.exp (θ t y * Complex.I))⁻¹ := by
    simp [hΘ, ← Complex.exp_neg]
  rw [h2, hv.coe_eq, LinearEquiv.symm_apply_apply, toPair_gauge,
    gaugeField_gaugeField hu0 (inv_mem_gaugeGroup h1) h1]
  simp only [mul_inv_cancel₀ (Complex.exp_ne_zero _), gaugeField_one]

variable {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} {ι P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))}
  {lam : ι → ℝ} {s : ℝ} {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include h hu hu0

/-- **Families of half-line trajectories** from families of solutions in Coulomb gauge. -/
theorem IsCoulombFlow.exists_pointFamily {ε : P} (hq : IsTame e.isFrame u (q ε))
    {γ : ℝ → BlownUp Y} (hγ : ∀ t, IsConfiguration e.toFun (γ t)) {θ : ℝ → Y → ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
    {w : ℝ → Completion (FrameFields e.isFrame SpinorPair)} {V : ℝ → Tangent Y}
    (hw : IsCoulombVariation hT J γ θ v w V) (hV : ∀ t, IsTangent e.toFun (γ t) (V t))
    (hs : s = 1 ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ ∀ t, (V t).2.1 = 0) {c : BlownUp Y}
    (hc : IsConfiguration e.toFun c) {x : FrameFields e.isFrame SpinorPair}
    (hx : ⇑x = extendedSection (0, c.toPair))
    {Z : ℝ → ℝ → FrameFields e.isFrame SpinorPair} (hZ0 : Z 0 = v)
    (hZ : ∀ n, ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (Z p.1 p.2))
    (hZn : ∀ r t, J (hT.embed 2 (Z r t)) ≠ 0)
    (hZd : ∀ r k, ∀ t ≤ 0, HasDerivAt (fun t => ⟪b k, hT.embed 2 (Z r t)⟫)
      (⟪b k, -N 0 ε (hT.embed 2 (Z r t))⟫ - lam k * ⟪b k, hT.embed 2 (Z r t)⟫) t)
    (hZl : ∀ r, ∃ z : FrameFields e.isFrame SpinorPair, (∃ φ, hT.embed 2 z =
      SemilinearFlow.rotate J φ (hT.embed 2 x)) ∧ ∀ n, ∃ C, ∃ μ > 0, ∀ t ≤ 0,
        ‖hT.embed n (Z r t) - hT.embed n z‖ ≤ C * Real.exp (μ * t)) {τ : ℝ → ℝ} (hτ0 : τ 0 = 0)
    (hτ : ∀ t, HasDerivAt τ ⟪J (hT.embed 2 (v t)), w t⟫ t)
    (hZr : ∀ t, HasDerivAt (fun r => hT.embed 2 (Z r t)) (w t + τ t • J (hT.embed 2 (v t))) 0) :
    ∃ Γ : ℝ → ℝ → BlownUp Y, Γ 0 = γ ∧ (∀ t, curveVelocity Γ t = V t) ∧
      IsSmoothPointFamily (fun x : Fin 2 → ℝ => Γ (x 0) (x 1)) ∧
      (∀ r t, ∫ y, ‖(Γ r t).spinor y‖ ^ 2 ∂frameVolume e.toFun = 1) ∧
      (∀ r, ∀ t ≤ 0, tangentTimeDeriv (coordinates (Γ r)) t =
        -blownGradient e.isFrame u (q ε) (Γ r t)) ∧
      (∀ r, ∃ g ∈ gaugeGroup Y, TendsToPoint e.toFun atBot (Γ r) (c.gauge e.isFrame u g)) ∧
      (s = 0 → ∀ r t, (Γ r t).radius = 0) := by
  subst hZ0
  obtain ⟨Θ, hΘ, hΘ0, hΘ1, hΘt, hΘl⟩ := hv.exists_temporalPhases hu hu0 rfl hZ
  have hX := isSmoothFamily_temporalPair hu hu0 hZ hΘ
  have hX1 := hv.temporalPair hu0 hΘ0
  have hXV := h.timeDeriv_family hu hu0 hw rfl hZ hτ0 hτ hZr hΘ hΘ0 hΘ1 hΘt
  have hZ2 (r t : ℝ) : (extendedSection.symm ⇑(Z r t)).2.2 ≠ 0 := fun h0 =>
    hZn r t ((h.apply_embed_eq_zero_iff hu0 2 (Z r t)).2 h0)
  set X : ℝ → ℝ → Field Y := fun r t => gaugeField e.isFrame u
    (fun y => Complex.exp (Θ r t y * Complex.I)) (extendedSection.symm ⇑(Z r t)).2
  have hXa := contMDiff_slices (f := fun r t => (X r t).1) hX.1
  have hXb := contMDiff_slices (f := fun r t => (X r t).2) hX.2
  have hX0 (r t : ℝ) : (X r t).2 ≠ 0 := fun h0 => hZ2 r t (funext fun y => norm_eq_zero.1
    ((norm_spinorSMul (direction_sq_add_sq_add_sq e.isFrame u (hu0 y))
      (Complex.norm_exp_ofReal_mul_I _) _).symm.trans (norm_eq_zero.2 (congrFun h0 y))))
  have hl (r : ℝ) : ∃ g ∈ gaugeGroup Y, TendsToPoint e.toFun atBot
      (fun t => pairPoint e.toFun (X r t)) (c.gauge e.isFrame u g) := by
    obtain ⟨z, ⟨φ, hz⟩, hC⟩ := hZl r
    obtain ⟨h1, h2⟩ := h.exists_tendsToPoint hu hu0 hc hx hz hC
    obtain ⟨f, hf, hfl⟩ := hΘl r ⟨z, h1, hC⟩
    exact h2 (Θ r) f (fun t => contMDiff_slice ((contMDiff_slices hΘ).2 r) t) hf hfl
  obtain ⟨h1, h2⟩ := curveVelocity_scaledPoint e.isFrame hγ hV hs
    (fun t => ⟨hXa.1 t, hXb.1 t⟩) hX0 hX1 hXV
  have hZs (r : ℝ) : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(Z r t) :=
    ((isJetScale_freeOperator hu hu0 hn hT).isSmoothFamily_iff
      (hasSmoothCore_freeOperator hu hu0 hn hT)).2 fun n => (hZ n).comp
        (contDiff_const.prodMk contDiff_id)
  have h3 (r : ℝ) {t : ℝ} (ht : t ≤ 0) := h.tangentTimeDeriv_scaledPoint hu hu0 hq
    (hs.imp_right And.left) (hZs r) (hZ2 r) (hZd r) ((contMDiff_slices hΘ).2 r) (hΘt r) rfl
    ⟨hXa.2 r, hXb.2 r⟩ (hX0 r) (hl r).choose_spec.2 ht
  refine ⟨fun r t => scaledPoint e.toFun s (X r t), h1, h2,
    isSmoothPointFamily_scaledPoint e.isFrame hX (fun x => hX0 _ _) s, fun r t => ?_,
    fun r t ht => (h3 r ht).2, fun r => ?_, fun hs r t => ?_⟩
  · exact (isConfiguration_blowUp e.isFrame (x := X r t) (isSmoothField_slice
      (z := X r) ⟨hXa.2 r, hXb.2 r⟩ t) (hX0 r t)).1.2.2
  · obtain ⟨g, hg, hgl⟩ := hl r
    exact ⟨g, hg, hgl.1, hgl.2.1.congr' ((eventually_le_atBot 0).mono fun t ht =>
      (congrArg BlownUp.radius (h3 r ht).1).symm), hgl.2.2⟩
  · simp [scaledPoint, hs]

end MonopoleFloer
