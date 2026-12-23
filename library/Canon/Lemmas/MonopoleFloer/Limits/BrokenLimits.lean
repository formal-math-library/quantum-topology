/-
Limits of lines on the blow-up after translations.
-/
import Canon.Lemmas.MonopoleFloer.Limits.LineSteps
import Canon.Lemmas.Topology.BrokenLines.Limits

/-!
# Broken limits of lines on the blow-up

Lines for perturbations which tend to `q` subconverge after translations.  If their starts converge
and there is a height, then they are bounded, and each limit is a trajectory between classes which
broken trajectories join to those of the ends.

## Main results

* `MonopoleFloer.TendsToPerturbation.exists_subseq_tendsto_end`: the ends subconverge.
* `MonopoleFloer.TendsToPerturbation.exists_subseq_ratedLine`: the lines subconverge.
* `MonopoleFloer.exists_forall_norm_le`,
  `MonopoleFloer.TendsToPerturbation.exists_forall_norm_embed_le`: the lines are bounded.
* `MonopoleFloer.TendsToPerturbation.exists_isTrajectory_of_tendsto`: **the limits**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsCircleAction OrbitSpace)
open BrokenLines (IsDescending SubconvergesTo IsStep RunsBetween)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {q : Field Y → Field Y}
  (hq : IsTame e.isFrame u q) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {Q : TameFamily e.isFrame u E} {k : ℝ → ℝ} {ε : ℕ → E} {δ : ℕ → ℝ}
  {q' : ℕ → Field Y → Field Y} (h : TendsToPerturbation Q k q ε δ q') {A L : ℝ}
  {v w : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
  (hv : ∀ n, IsRatedLine u q A L (q' n) (v n) (w n))

include hu hu0 in
/-- **Lines with convergent starts are bounded**, if a height falls along their limits. -/
theorem exists_forall_norm_le {ι : Type}
    {β : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
    {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair)} {hJ : IsCircleAction β lam J}
    {P : Set (OrbitSpace hJ)} {W : Set (ℝ → OrbitSpace hJ)} {H : OrbitSpace hJ → ℕ}
    (hW : IsDescending P W H)
    (hv : ∀ n, FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v n t))
    (hs : SubconvergesTo (fun n t => orbitPoint hJ hT (v n t)) W)
    {x x' : ℕ → FrameFields e.isFrame SpinorPair}
    (hx : ∀ n, Tendsto (fun t => hT.embed 2 (v n t)) atBot (𝓝 (hT.embed 2 (x n))) ∧
      Tendsto (fun t => hT.embed 2 (v n t)) atTop (𝓝 (hT.embed 2 (x' n))))
    {z₀ : FrameFields e.isFrame SpinorPair}
    (hz₀ : Tendsto (fun n => hT.embed 2 (x n)) atTop (𝓝 (hT.embed 2 z₀))) :
    ∃ M, ∀ᶠ n in atTop, ∀ t, ‖v n t‖ ≤ M := by
  obtain ⟨R, hR⟩ := BrokenLines.exists_forall_dist_le hW
    (fun n => continuous_orbitPoint (isJetScale_freeOperator hu hu0 hn hT) (hv n)) hs
    (fun n => ⟨tendsto_orbitPoint hJ (hx n).1, tendsto_orbitPoint hJ (hx n).2⟩)
    (tendsto_orbitPoint hJ hz₀)
  obtain ⟨M, hM⟩ := exists_norm_le_of_isBounded (hJ := hJ) (hT := hT)
    (x := fun p : {p : ℕ × ℝ // dist (orbitPoint hJ hT (v p.1 p.2)) (orbitPoint hJ hT z₀) ≤ R} =>
      v p.1.1 p.1.2) (Metric.isBounded_closedBall.subset (range_subset_iff.2 fun p => p.2))
  exact ⟨M, hR.mono fun n hn t => hM ⟨(n, t), hn t⟩⟩

include hu hu0 hq h hv

/-- **The ends of lines subconverge** to rest points. -/
theorem TendsToPerturbation.exists_subseq_tendsto_end {M : ℝ} {l : Filter ℝ}
    (hl : l = atBot ∨ l = atTop) {x : ℕ → FrameFields e.isFrame SpinorPair}
    (hx : ∀ n m, Tendsto (fun t => hT.embed m (v n t)) l (𝓝 (hT.embed m (x n))))
    (hM : ∀ n, ‖x n‖ ≤ M) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : FrameFields e.isFrame SpinorPair,
      coulombField e.isFrame u 1 q (extendedSection.symm ⇑z) = 0 ∧
      0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑z).2).radius ∧
      |rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑z).2)| ≤ L ∧
      ∀ m, Tendsto (fun n => hT.embed m (x (φ n))) atTop (𝓝 (hT.embed m z)) := by
  have h0 (n : ℕ) : ∃ s : ℝ, ∀ t : ℝ, |t| ≤ n → ∀ m ≤ n,
      dist (hT.embed m (v n (s + t))) (hT.embed m (x n)) ≤ 1 / ((n : ℝ) + 1) := by
    have h1 : ∀ᶠ t in l, ∀ m ∈ Iic n,
        dist (hT.embed m (v n t)) (hT.embed m (x n)) ≤ 1 / ((n : ℝ) + 1) :=
      (finite_Iic n).eventually_all.2 fun m _ => (Metric.tendsto_nhds.1 (hx n m) _
        Nat.one_div_pos_of_nat).mono fun t ht => ht.le
    rcases hl with rfl | rfl
    · obtain ⟨S, hS⟩ := eventually_atBot.1 h1
      exact ⟨S - n, fun t ht => hS _ (by linarith [(abs_le.1 ht).2])⟩
    · obtain ⟨S, hS⟩ := eventually_atTop.1 h1
      exact ⟨S + n, fun t ht => hS _ (by linarith [(abs_le.1 ht).1])⟩
  choose s hs using h0
  obtain ⟨φ, hφ, v', w', hv', hlim⟩ := exists_subseq_isRatedLine hu hu0 hq h (hT := hT) (M := M + 1)
    (fun n => (hv n).comp_const_add (s n)) fun n => by
      have h1 := hs n 0 (by simp) 0 (Nat.zero_le n)
      rw [dist_eq_norm, ← map_sub] at h1
      have h2 := (Completion.norm_coe (v n (s n + 0) - x n)).symm.trans_le h1
      have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
      have h4 := norm_le_norm_add_norm_sub' (v n (s n + 0)) (x n)
      linarith [hM n]
  have h1 (m : ℕ) (t : ℝ) :
      Tendsto (fun n => hT.embed m (x (φ n))) atTop (𝓝 (hT.embed m (v' t))) := by
    refine (tendsto_iff_of_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))).1
        (BrokenLines.tendsto_at (hlim m) t)
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop (max ⌈|t|⌉₊ m)] with n hn
    exact hs _ t (Nat.ceil_le.1 ((le_max_left _ _).trans hn)) m ((le_max_right _ _).trans hn)
  have h2 (t : ℝ) : v' t = v' 0 := hT.embed_injective 0 (tendsto_nhds_unique (h1 0 t) (h1 0 0))
  refine ⟨φ, hφ, v' 0, extendedSection.injective ?_, hv'.radius_nonneg 0, hv'.abs_rate_le 0,
    fun m => h1 m 0⟩
  rw [map_zero]
  funext y
  have h3 := hv'.hasDerivAt 0 y trivial
  simp only [h2] at h3
  exact neg_eq_zero.1 (h3.unique (hasDerivAt_const 0 (v' 0 y)))

/-- **Lines which are bounded** are bounded in every order. -/
theorem TendsToPerturbation.exists_forall_norm_embed_le
    (hM : ∃ M, ∀ᶠ n in atTop, ∀ t, ‖v n t‖ ≤ M) (m : ℕ) :
    ∃ M, ∀ᶠ n in atTop, ∀ t, ‖hT.embed m (v n t)‖ ≤ M := by
  obtain ⟨M, hM⟩ := hM
  by_contra! hf
  obtain ⟨χ, hχ, h1⟩ := extraction_forall_of_frequently fun n : ℕ => (hf n).and_eventually hM
  choose h1 h2 using h1
  choose τ hτ using h1
  obtain ⟨φ, hφ, v', -, -, hlim⟩ := exists_subseq_isRatedLine hu hu0 hq (h.comp hχ.tendsto_atTop)
    (hT := hT) (fun n => (hv (χ n)).comp_const_add (τ n)) fun n => h2 n (τ n + 0)
  refine not_tendsto_atTop_of_tendsto_nhds (BrokenLines.tendsto_at (hlim m) 0).norm
    (tendsto_atTop_mono (fun n => ?_)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop))
  rw [add_zero]
  exact (hτ (φ n)).le

variable {I : Set ℝ} (hI : I = univ ∨ I = {0} ∧ ∀ r > 0, ∀ᶠ n in atTop, ∀ t,
    (pairPoint e.toFun (extendedSection.symm ⇑(v n t)).2).radius ≤ r)

include hI

/-- **Lines subconverge** in every order, after translations. -/
theorem TendsToPerturbation.exists_subseq_ratedLine {χ : ℕ → ℕ} (hχ : StrictMono χ) {τ : ℕ → ℝ}
    {M : ℝ} (hM : ∀ n, ‖v (χ n) (τ n)‖ ≤ M) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v' w',
      IsRatedLine u q A L q v' w' ∧
      (∀ t, (pairPoint e.toFun (extendedSection.symm ⇑(v' t)).2).radius ∈ I) ∧
      ∀ m, TendstoLocallyUniformly (fun n t => hT.embed m (v (χ (φ n)) (τ (φ n) + t)))
        (fun t => hT.embed m (v' t)) atTop := by
  obtain ⟨φ, hφ, v', w', hv', hlim⟩ := exists_subseq_isRatedLine hu hu0 hq
    (h.comp hχ.tendsto_atTop) (hT := hT) (fun n => (hv (χ n)).comp_const_add (τ n))
    fun n => by simpa only [add_zero] using hM n
  refine ⟨φ, hφ, v', w', hv', fun t => ?_, hlim⟩
  rcases hI with rfl | ⟨rfl, hI⟩
  · exact mem_univ _
  · have h1 := tendsToPair_pairPoint (isJetScale_freeOperator hu hu0 hn hT)
      (fun m => BrokenLines.tendsto_at (hlim m) t) (fun n => (hv _).radius_nonneg _)
      (hv'.radius_nonneg t)
    refine le_antisymm (le_of_forall_pos_le_add fun r hr => ?_) (hv'.radius_nonneg t)
    rw [zero_add]
    exact le_of_tendsto h1.tendsto_radius (((hχ.comp hφ).tendsto_atTop.eventually (hI r hr)).mono
      fun n hn => hn _)

variable {ι : Type} {β : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))}
  {lam : ι → ℝ} {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} {hJ : IsCircleAction β lam J}

/-- **The orbits of lines** subconverge after translations. -/
theorem TendsToPerturbation.subconvergesTo : SubconvergesTo (fun n t => orbitPoint hJ hT (v n t))
    (ratedOrbits hT q hJ A L I) := fun χ τ hχ hb => by
  obtain ⟨M, hM⟩ := exists_norm_le_of_isBounded hb
  obtain ⟨φ, hφ, v', w', hv', hI', hlim⟩ :=
    h.exists_subseq_ratedLine hu hu0 hq hv hI (hT := hT) hχ hM
  exact ⟨φ, hφ, _, ⟨v', ⟨⟨w', hv'⟩, hI'⟩, rfl⟩, tendstoLocallyUniformly_orbitPoint (hlim 2)⟩

variable {H : OrbitSpace hJ → ℕ}
  (hW : IsDescending (restOrbits hT q hJ L) (ratedOrbits hT q hJ A L I) H)
  {x x' : ℕ → FrameFields e.isFrame SpinorPair}
  (hx : ∀ n m, Tendsto (fun t => hT.embed m (v n t)) atBot (𝓝 (hT.embed m (x n))) ∧
    Tendsto (fun t => hT.embed m (v n t)) atTop (𝓝 (hT.embed m (x' n))))
  {z₀ : FrameFields e.isFrame SpinorPair}
  (hz₀ : Tendsto (fun n => hT.embed 2 (x n)) atTop (𝓝 (hT.embed 2 z₀)))

include hW hx hz₀

/-- **Lines with convergent starts are bounded.** -/
theorem TendsToPerturbation.exists_forall_norm_le : ∃ M, ∀ᶠ n in atTop, ∀ t, ‖v n t‖ ≤ M :=
  MonopoleFloer.exists_forall_norm_le hu hu0 hW (fun n => (hv n).isSmoothFamily)
    (h.subconvergesTo hu hu0 hq hv hI) (fun n => hx n 2) hz₀

variable {b : CriticalClass e.isFrame u q}
  (hb : ∀ (φ : ℕ → ℕ) (z : FrameFields e.isFrame SpinorPair), Tendsto φ atTop atTop →
    coulombField e.isFrame u 1 q (extendedSection.symm ⇑z) = 0 →
    0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑z).2).radius →
    (∀ m, Tendsto (fun n => hT.embed m (x' (φ n))) atTop (𝓝 (hT.embed m z))) →
      b.IsOrbit hT hJ (orbitPoint hJ hT z))

include hb

/-- **The ends of the lines** are near rest points of the right class. -/
theorem TendsToPerturbation.eventually_exists_dist_le {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∃ p ∈ restOrbits hT q hJ L ∩ {p | b.IsOrbit hT hJ p},
      dist (orbitPoint hJ hT (x' n)) p ≤ r := by
  obtain ⟨M, hM⟩ := h.exists_forall_norm_le hu hu0 hq hv hI hW hx hz₀
  by_contra hf
  obtain ⟨χ, hχ, h1⟩ := extraction_of_frequently_atTop
    ((not_eventually.1 hf).and_eventually hM)
  obtain ⟨φ, hφ, z, hz, hz0, hzL, hlim⟩ := (h.comp hχ.tendsto_atTop).exists_subseq_tendsto_end
    hu hu0 hq (hT := hT) (fun n => hv (χ n)) (.inr rfl) (fun n m => (hx (χ n) m).2) (M := M)
    fun n => by
      have h0 (x : FrameFields e.isFrame SpinorPair) : ‖hT.embed 0 x‖ = ‖x‖ := Completion.norm_coe x
      have h2 := (hx (χ n) 0).2.norm
      simp only [h0] at h2
      exact le_of_tendsto h2 (.of_forall (h1 n).2)
  obtain ⟨n, hn⟩ := ((tendsto_orbitPoint hJ (hlim 2)).eventually
    (Metric.closedBall_mem_nhds _ hr)).exists
  exact (h1 (φ n)).1 ⟨_, ⟨⟨z, ⟨hz, hz0, hzL⟩, rfl⟩,
    hb _ z (hχ.comp hφ).tendsto_atTop hz hz0 hlim⟩, hn⟩

variable {N : ℕ → E → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}
  (hF : IsCoulombFlow hT β lam J 1 (fun ε => q + Q.map ε) N)
  (hc : ∀ c, IsCriticalPoint e.isFrame u q c → IsNondegenerate e.isFrame u q c)
  (hH : ∀ (a : CriticalClass e.isFrame u q) p p', a.IsOrbit hT hJ p → a.IsOrbit hT hJ p' →
    H p = H p') {a : CriticalClass e.isFrame u q}
  (hp₀ : orbitPoint hJ hT z₀ ∈ restOrbits hT q hJ L) (ha : a.IsOrbit hT hJ (orbitPoint hJ hT z₀))
  {v' w' : ℝ → FrameFields e.isFrame SpinorPair} (hv' : IsRatedLine u q A L q v' w')
  (hI' : ∀ t, (pairPoint e.toFun (extendedSection.symm ⇑(v' t)).2).radius ∈ I)
  (hlim : TendstoLocallyUniformly (fun n t => hT.embed 2 (v n t)) (fun t => hT.embed 2 (v' t))
    atTop)

include hF hc hH hp₀ ha hv' hI' hlim

/-- **Limits of lines** are trajectories between classes which broken trajectories join to those of
the ends. -/
theorem TendsToPerturbation.exists_isTrajectory_of_tendsto :
    ∃ (γ : ℝ → BlownUp Y) (θ : ℝ → Y → ℝ) (a' b' : CriticalClass e.isFrame u q),
      IsCoulombPath u γ θ v' ∧ θ 0 = 0 ∧ IsCoulombGauge e.isFrame u γ θ ∧
      IsTrajectory e.isFrame u q a' b' γ ∧ (∀ t, (γ t).radius ∈ I) ∧
      Reaches I a a' ∧ Reaches I b' b ∧
      ((∃ t, ∀ p ∈ restOrbits hT q hJ L, dist (orbitPoint hJ hT (v' t)) p ≠ 0) →
        ¬ IsConstantModuloGauge (e := e.toFun) e.isFrame u γ) ∧
      (a' = a → b' = b → TendstoUniformly (fun n t => orbitPoint hJ hT (v n t))
        (fun t => orbitPoint hJ hT (v' t)) atTop) := by
  obtain ⟨γ, θ, a', b', c, c', y, y', hγv, hθ, hγθ, hγ, hac, hac', hy, hy', hyl⟩ :=
    hv'.exists_isTrajectory hu hu0 hq hF hc
  have hw : (fun t => orbitPoint hJ hT (v' t)) ∈ ratedOrbits hT q hJ A L I :=
    ⟨v', ⟨⟨w', hv'⟩, hI'⟩, rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, _, ⟨z', hz', rfl⟩, hr⟩ := hW.exists_runsBetween _ hw
  have ha' : a'.IsOrbit hT hJ (orbitPoint hJ hT z) :=
    CriticalClass.IsOrbit.congr hu hu0 hq hF.exists_phase ⟨c, y, hac, hy, rfl⟩
      (tendsto_nhds_unique_inseparable hr.1 (tendsto_orbitPoint hJ (hyl 2).1))
  have hb' : b'.IsOrbit hT hJ (orbitPoint hJ hT z') :=
    CriticalClass.IsOrbit.congr hu hu0 hq hF.exists_phase ⟨c', y', hac', hy', rfl⟩
      (tendsto_nhds_unique_inseparable hr.2 (tendsto_orbitPoint hJ (hyl 2).2))
  have hno {a : CriticalClass e.isFrame u q} {p p'} (hp : a.IsOrbit hT hJ p)
      (hp' : a.IsOrbit hT hJ p') :
      ¬ Relation.TransGen (IsStep (restOrbits hT q hJ L) (ratedOrbits hT q hJ A L I)) p p' :=
    fun h => (hW.lt_of_transGen h).ne (hH a _ _ hp' hp)
  have hcont (n : ℕ) := continuous_orbitPoint (hJ := hJ) (isJetScale_freeOperator hu hu0 hn hT)
    (hv n).isSmoothFamily
  have hs := h.subconvergesTo (hJ := hJ) (hT := hT) hu hu0 hq hv hI
  have hrun (n : ℕ) : RunsBetween (fun t => orbitPoint hJ hT (v n t)) (orbitPoint hJ hT (x n))
      (orbitPoint hJ hT (x' n)) :=
    ⟨tendsto_orbitPoint hJ (hx n 2).1, tendsto_orbitPoint hJ (hx n 2).2⟩
  have hB : restOrbits hT q hJ L ∩ {p | b.IsOrbit hT hJ p} ⊆ restOrbits hT q hJ L :=
    inter_subset_left
  have hend (r : ℝ) (hr : r > 0) := h.eventually_exists_dist_le hu hu0 hq hv hI hW hx hz₀ hb hr
  have hl := tendstoLocallyUniformly_orbitPoint (hJ := hJ) hlim
  obtain ⟨h1, p₁, hp₁, h2⟩ := BrokenLines.exists_dist_eq_zero_or_transGen hW hcont hs hp₀ hB hrun
    (tendsto_orbitPoint hJ hz₀) hend hl ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩ hr
  refine ⟨γ, θ, a', b', hγv, hθ, hγθ, hγ, fun t => ?_, ?_, ?_, fun ⟨t, ht⟩ hconst => ?_, ?_⟩
  · have h1 := hI' t
    rwa [hγv.pairPoint_eq hn hu0 hγ.2.1] at h1
  · refine h1.elim (fun h1 => ?_) fun h1 => reaches_of_transGen hu hu0 hq hF hc hW hH h1 ha ha'
    obtain rfl := ha.unique hu hu0 hq hF.exists_phase ha' (Metric.inseparable_iff.2 h1)
    exact .refl
  · refine h2.elim (fun h2 => ?_) fun h2 =>
      reaches_of_transGen hu hu0 hq hF hc hW hH h2 hb' hp₁.2
    obtain rfl := hb'.unique hu hu0 hq hF.exists_phase hp₁.2 (Metric.inseparable_iff.2 h2)
    exact .refl
  · obtain rfl := hγ.eq_of_isConstantModuloGauge hu hu0 hq hconst
    exact hno ha' hb' (.single ⟨⟨z, hz, rfl⟩, ⟨z', hz', rfl⟩, _, hw, hr, t, ht _ ⟨z, hz, rfl⟩⟩)
  · rintro rfl rfl
    refine BrokenLines.tendstoUniformly_of_runsBetween hW hcont hs hp₀ hB hrun
      (tendsto_orbitPoint hJ hz₀) hend hl (fun p hp p' hp' => hno hp.2 hp'.2)
      (p₁ := orbitPoint hJ hT z') ⟨⟨z', hz', rfl⟩, hb'⟩ ⟨?_, hr.2⟩
    refine BrokenLines.tendsto_of_dist_eq_zero hr.1 ?_
    rw [dist_comm]
    exact h1.resolve_right (hno ha ha')

end MonopoleFloer
