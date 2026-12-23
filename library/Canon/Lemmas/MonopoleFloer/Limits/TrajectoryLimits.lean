/-
Limits of trajectories on the blow-up, for perturbations which tend to a given one.
-/
import Canon.Lemmas.Manifold.FrameHodge.SupBound
import Canon.Lemmas.MonopoleFloer.Limits.BrokenLimits
import Canon.Lemmas.MonopoleFloer.Limits.Energy
import Canon.Lemmas.MonopoleFloer.Limits.Heights
import Canon.Lemmas.MonopoleFloer.Limits.Trajectories
import Canon.Lemmas.MonopoleFloer.Push.Paths
import Canon.Lemmas.MonopoleFloer.Push.TripleLimits

/-!
# Limits of trajectories

Trajectories between critical points which converge, for perturbations which tend to a given one,
subconverge up to gauge transformations after translations, if their rates are bounded.  The limit
is a trajectory between classes which broken trajectories join to those of the ends.  If these are
the classes of the ends, then the trajectories converge uniformly in the time.

## Main results

* `MonopoleFloer.TendsToPerturbation.exists_subseq_tendsTo`: limits after given translations.
* `MonopoleFloer.TendsToPerturbation.exists_subseq_isTrajectory`: **limits of trajectories**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open SemilinearFlow (IsCircleAction OrbitSpace)
open BrokenLines (IsDescending)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {Q : TameFamily e.isFrame u E} {k : ℝ → ℝ} {ε : ℕ → E}
  {δ : ℕ → ℝ} {q' : ℕ → Field Y → Field Y} (h : TendsToPerturbation Q k q ε δ q')
  (hc : ∀ c, IsCriticalPoint e.isFrame u q c → IsNondegenerate e.isFrame u q c)
  {a b : CriticalClass e.isFrame u q} {I : Set ℝ}

section Coulomb

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {ι : Type}
  {β : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} {hJ : IsCircleAction β lam J} {A L : ℝ}
  {v w : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
  (hv : ∀ n, IsRatedLine u q A L (q' n) (v n) (w n))

include hu hu0 hq h hv

/-- **Trajectories in Coulomb gauge whose orbits converge uniformly**, after translations, converge
uniformly in the time. -/
theorem TendsToPerturbation.tendsToPath_of_tendstoUniformly
    (hb : ∃ M, ∀ᶠ n in atTop, ∀ t, ‖v n t‖ ≤ M)
    {N : ℕ → E → Completion (FrameFields e.isFrame SpinorPair) →
      Completion (FrameFields e.isFrame SpinorPair)}
    (hF : IsCoulombFlow hT β lam J 1 (fun ε => q + Q.map ε) N)
    {a' b' : ∀ n, CriticalClass e.isFrame u (q' n)} {γ : ℕ → ℝ → BlownUp Y}
    (hγ : ∀ n, IsTrajectory e.isFrame u (q' n) (a' n) (b' n) (γ n)) {g : ℕ → Y → ℂ}
    (hg : ∀ n, g n ∈ gaugeGroup Y) {θ : ℕ → ℝ → Y → ℝ}
    (hγv : ∀ n, IsCoulombPath u (fun t => (γ n t).gauge e.isFrame u (g n)) (θ n) (v n))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (s : ℕ → ℝ) {γ₀ : ℝ → BlownUp Y}
    (hγ₀ : IsTrajectory e.isFrame u q a b γ₀) {θ₀ : ℝ → Y → ℝ}
    (hγθ : IsCoulombGauge e.isFrame u γ₀ θ₀) {v' : ℝ → FrameFields e.isFrame SpinorPair}
    (hγv' : IsCoulombPath u γ₀ θ₀ v')
    (hunif : TendstoUniformly (fun n t => orbitPoint hJ hT (v (φ n) (s n + t)))
      (fun t => orbitPoint hJ hT (v' t)) atTop)
    (hlim : ∀ m t, Tendsto (fun n => hT.embed m (v (φ n) (s n + t))) atTop
      (𝓝 (hT.embed m (v' t)))) :
    TendsToPath e.isFrame u (fun n t => γ (φ n) (t + s n)) γ₀ := by
  have h1 (m : ℕ) : ∃ M, ∀ᶠ n in atTop, ∀ t, ‖hT.embed m (v (φ n) (s n + t))‖ ≤ M :=
    (h.exists_forall_norm_embed_le hu hu0 hq hv hb m).imp fun M hM =>
      (hφ.tendsto_atTop.eventually hM).mono fun n hn t => hn _
  obtain ⟨M, hM⟩ := hb
  refine tendsToPath_of_embed hu hu0 hF hq hγ₀ hγθ hγv' (g' := fun n => g (φ n))
    (θ' := fun n t => θ (φ n) (t + s n)) (v' := fun n t => v (φ n) (t + s n))
    ((hφ.tendsto_atTop.eventually hM).mono fun n hn => ⟨fun t => (hγ _).2.1 _, hg _,
      ((hv _).isCoulombGauge hu hu0 ((hγ _).gauge hu hu0 ((h.isTameFamily hu hu0 hq).2 _) (hg _))
        (hγv _) ⟨M, hn⟩).shift _, (hγv (φ n)).comp_add_const _⟩) fun m r hr => ?_
  simpa only [add_comm] using
    eventually_exists_norm_sub_rotate_lt hu0 hF.exists_phase hunif h1 hlim m hr

variable (hI : I = univ ∨ I = {0} ∧ ∀ r > 0, ∀ᶠ n in atTop, ∀ t,
    (pairPoint e.toFun (extendedSection.symm ⇑(v n t)).2).radius ≤ r)
  {H : OrbitSpace hJ → ℕ}
  (hW : IsDescending (restOrbits hT q hJ L) (ratedOrbits hT q hJ A L I) H)
  {x x' : ℕ → FrameFields e.isFrame SpinorPair}
  (hx : ∀ n m, Tendsto (fun t => hT.embed m (v n t)) atBot (𝓝 (hT.embed m (x n))) ∧
    Tendsto (fun t => hT.embed m (v n t)) atTop (𝓝 (hT.embed m (x' n))))
  {z₀ : FrameFields e.isFrame SpinorPair}
  (hz₀ : Tendsto (fun n => hT.embed 2 (x n)) atTop (𝓝 (hT.embed 2 z₀)))
  (hb : ∀ (φ : ℕ → ℕ) (z : FrameFields e.isFrame SpinorPair), Tendsto φ atTop atTop →
    coulombField e.isFrame u 1 q (extendedSection.symm ⇑z) = 0 →
    0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑z).2).radius →
    (∀ m, Tendsto (fun n => hT.embed m (x' (φ n))) atTop (𝓝 (hT.embed m z))) →
      b.IsOrbit hT hJ (orbitPoint hJ hT z))
  {N : ℕ → E → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}
  (hF : IsCoulombFlow hT β lam J 1 (fun ε => q + Q.map ε) N)
  (hH : ∀ (a : CriticalClass e.isFrame u q) p p', a.IsOrbit hT hJ p → a.IsOrbit hT hJ p' →
    H p = H p') (hp₀ : orbitPoint hJ hT z₀ ∈ restOrbits hT q hJ L)
  (ha : a.IsOrbit hT hJ (orbitPoint hJ hT z₀))

include hc hI hW hx hz₀ hb hF hH hp₀ ha

/-- **Trajectories in Coulomb gauge subconverge** after translations. -/
theorem TendsToPerturbation.exists_subseq_tendsTo {a' b' : ∀ n, CriticalClass e.isFrame u (q' n)}
    {γ : ℕ → ℝ → BlownUp Y} (hγ : ∀ n, IsTrajectory e.isFrame u (q' n) (a' n) (b' n) (γ n))
    {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y) {θ : ℕ → ℝ → Y → ℝ}
    (hγv : ∀ n, IsCoulombPath u (fun t => (γ n t).gauge e.isFrame u (g n)) (θ n) (v n))
    (s : ℕ → ℝ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (a₁ b₁ : CriticalClass e.isFrame u q) (γ₀ : ℝ → BlownUp Y),
        IsTrajectory e.isFrame u q a₁ b₁ γ₀ ∧ (∀ t, (γ₀ t).radius ∈ I) ∧ Reaches I a a₁ ∧
        Reaches I b₁ b ∧ (∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧ TendsToPair e.toFun
          (fun n => (γ (φ n) (s (φ n))).gauge e.isFrame u (g n)) (γ₀ 0)) ∧
        ((∃ r > 0, ∀ᶠ n in atTop, ∀ p ∈ restOrbits hT q hJ L,
            r ≤ dist (orbitPoint hJ hT (v n (s n))) p) →
          ¬ IsConstantModuloGauge (e := e.toFun) e.isFrame u γ₀) ∧
        (a₁ = a → b₁ = b →
          TendsToPath e.isFrame u (fun n t => γ (φ n) (t + s (φ n))) γ₀) := by
  obtain ⟨M, hM⟩ := h.exists_forall_norm_le hu hu0 hq hv hI hW hx hz₀
  obtain ⟨χ, hχ, hχM⟩ := extraction_of_eventually_atTop hM
  obtain ⟨φ, hφ, v', w', hv', hI', hlim⟩ :=
    h.exists_subseq_ratedLine hu hu0 hq hv hI (hT := hT) hχ (τ := fun n => s (χ n))
      fun n => hχM n _
  have hχφ := hχ.comp hφ
  obtain ⟨γ₀, θ₀, a₁, b₁, hγ₀v, hθ₀, hγ₀θ, hγ₀, h1, h2, h3, h4, h5⟩ :=
    (h.comp hχφ.tendsto_atTop).exists_isTrajectory_of_tendsto hu hu0 hq
      (fun n => (hv (χ (φ n))).comp_const_add (s (χ (φ n))))
      (hI.imp_right fun hI => ⟨hI.1, fun r hr => (hχφ.tendsto_atTop.eventually (hI.2 r hr)).mono
        fun n hn t => hn _⟩) hW
      (fun n m => ⟨(hx (χ (φ n)) m).1.comp (tendsto_atBot_add_const_left _ _ tendsto_id),
        (hx (χ (φ n)) m).2.comp (tendsto_atTop_add_const_left _ _ tendsto_id)⟩)
      (hz₀.comp hχφ.tendsto_atTop) (fun ψ z hψ => hb _ z (hχφ.tendsto_atTop.comp hψ)) hF hc hH hp₀
      ha hv' hI' (hlim 2)
  have hγg (n : ℕ) := (hγ n).gauge hu hu0 ((h.isTameFamily hu hu0 hq).2 n) (hg n)
  refine ⟨χ ∘ φ, hχφ, a₁, b₁, γ₀, hγ₀, h1, h2, h3, ⟨fun n y => g (χ (φ n)) y *
    Complex.exp (θ (χ (φ n)) (s (χ (φ n))) y * Complex.I), fun n => mul_mem_gaugeGroup (hg _)
      ((hγv _).mem_gaugeGroup _), ?_⟩, fun ⟨r, hr, hrp⟩ => h4 ⟨0, fun p hp => ?_⟩,
        fun ha₁ hb₁ => ?_⟩
  · have h6 := tendsToPair_pairPoint (isJetScale_freeOperator hu hu0 hn hT)
      (fun m => BrokenLines.tendsto_at (hlim m) 0) (fun n => (hv _).radius_nonneg _)
      (hv'.radius_nonneg 0)
    rw [hγ₀v.pairPoint_eq hn hu0 hγ₀.2.1, hθ₀] at h6
    simp only [(hγv _).pairPoint_eq hn hu0 (hγg _).2.1, add_zero, Pi.zero_apply,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, BlownUp.gauge_one,
      gauge_gauge_point hu0 ((hγv _).mem_gaugeGroup _) (hg _)] at h6
    exact h6
  · have h6 := tendsto_orbitPoint hJ (BrokenLines.tendsto_at (hlim 2) 0)
    refine (hr.trans_le (ge_of_tendsto (h6.dist tendsto_const_nhds)
      ((hχφ.tendsto_atTop.eventually hrp).mono fun n hn => ?_))).ne'
    rw [add_zero]
    exact hn p hp
  · exact h.tendsToPath_of_tendstoUniformly hu hu0 hq hv ⟨M, hM⟩ hF hγ hg hγv hχφ
      (fun n => s (χ (φ n))) hγ₀ hγ₀θ hγ₀v (h5 ha₁ hb₁) fun m t => BrokenLines.tendsto_at (hlim m) t

end Coulomb

end MonopoleFloer

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : Field Y → Field Y} (hq : IsTame he u q) {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {Q : TameFamily he u E} {k : ℝ → ℝ} {ε : ℕ → E}
  {δ : ℕ → ℝ} {q' : ℕ → Field Y → Field Y} (h : TendsToPerturbation Q k q ε δ q')
  (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) (hf : HasFlatConnection he u)
  {a b : CriticalClass he u q} {a' b' : ∀ n, CriticalClass he u (q' n)} {c d : ℕ → BlownUp Y}
  {c₀ d₀ : BlownUp Y} (ha : a.IsRepresentedBy he u q c₀) (hb : b.IsRepresentedBy he u q d₀)
  (hcc : TendsToPair e c c₀) (hdd : TendsToPair e d d₀)
  (hac : ∀ᶠ n in atTop, (a' n).IsRepresentedBy he u (q' n) (c n))
  (hbd : ∀ᶠ n in atTop, (b' n).IsRepresentedBy he u (q' n) (d n))
  {γ : ℕ → ℝ → BlownUp Y} (hγ : ∀ n, IsTrajectory he u (q' n) (a' n) (b' n) (γ n)) {L : ℝ}
  (hL : ∀ᶠ n in atTop, ∀ t, |rate he u q (γ n t)| ≤ L) {I : Set ℝ}
  (hI : I = univ ∨ I = {0} ∧ ∀ r > 0, ∀ᶠ n in atTop, ∀ t, (γ n t).radius ≤ r)

include hu hu0 hq h hf hc ha hb hcc hdd hac hbd hγ hL hI

/-- **Limits of trajectories.**  They subconverge up to gauge transformations, after translations if
the ends are different, to a trajectory that moves. -/
theorem TendsToPerturbation.exists_subseq_isTrajectory :
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (a₁ b₁ : CriticalClass he u q) (γ₀ : ℝ → BlownUp Y),
      IsTrajectory he u q a₁ b₁ γ₀ ∧ (∀ t, (γ₀ t).radius ∈ I) ∧ Reaches I a a₁ ∧ Reaches I b₁ b ∧
      (∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
        TendsToPair e (fun n => (γ (ψ n) 0).gauge (e := e) he u (g n)) (γ₀ 0)) ∧
      (a₁ = a → b₁ = b → TendsToPath he u (fun n => γ (ψ n)) γ₀)) ∧
    (a ≠ b → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (s : ℕ → ℝ) (a₁ b₁ : CriticalClass he u q)
      (γ₀ : ℝ → BlownUp Y), IsTrajectory he u q a₁ b₁ γ₀ ∧
      ¬ IsConstantModuloGauge (e := e) he u γ₀ ∧ (∀ t, (γ₀ t).radius ∈ I) ∧
      Reaches I a a₁ ∧ Reaches I b₁ b ∧
      (a₁ = a → b₁ = b → TendsToPath he u (fun n t => γ (ψ n) (t + s n)) γ₀)) := by
  obtain ⟨o, e, rfl⟩ := Manifold.FrameHodge.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT : SolvableOperator (freeOperator (he := e.isFrame) hn) :=
    solvableOperator_freeOperator hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨ι, β, lam, J, N, hF⟩ := exists_isCoulombFlow hu hu0 (hT := hT) hq Q 1
  have hJ := (hF.isCircleAction hu hu0 fun ε => isTame_add hu hu0 hq (Q.isTame ε)).1
  obtain ⟨B, hB⟩ := exists_isLinearlyBounded E hq
  obtain ⟨A, hA⟩ := exists_integral_gradient_le_of_isLinearlyBounded hu hu0 hf B
  obtain ⟨M, hM⟩ := exists_isCoulombPath hu hu0 (hT := hT) A B
  obtain ⟨H, hW, hH⟩ := exists_isDescending_rated hu hu0 hq hF hJ hc hf M L
  have hq' := (h.isTameFamily hu hu0 hq).2
  -- a subsequence with bounds, in Coulomb gauge
  obtain ⟨χ, hχ, h1⟩ := extraction_of_eventually_atTop ((hB Q k ε δ q' h).and hL)
  have h2 (n : ℕ) := hM (q' (χ n)) (hq' _) (h1 n).1 _ _ (γ (χ n)) (hγ _)
    (hA (q' (χ n)) (hq' _) (h1 n).1 _ _ _ (hγ (χ n)))
  choose g hg θ v w c' d' x x' hγv hv hw hac' hbd' hx hx' hxM hlim using h2
  have hγg (n : ℕ) := (hγ (χ n)).gauge hu hu0 (hq' _) (hg n)
  have hr (n : ℕ) : IsRatedLine u q M L (q' (χ n)) (v n) (w n) := ⟨hv n, hw n, fun t => by
    rw [(hγv n).pairPoint_eq hn hu0 (hγg n).2.1,
      rate_gauge hu hu0 hq ((hγv n).mem_gaugeGroup t) ((hγg n).2.1 t).1,
      rate_gauge hu hu0 hq (hg n) ((hγ _).2.1 t).1]
    exact (h1 n).2 t⟩
  -- the starts converge
  obtain ⟨φ, hφ, z₀, hz, hz0, hzL, hz₀⟩ := (h.comp hχ.tendsto_atTop).exists_subseq_tendsto_end
    hu hu0 hq (hT := hT) hr (.inl rfl) (fun n m => (hlim n m).1) hxM
  have hχφ := hχ.comp hφ
  have hp₀ : orbitPoint hJ hT z₀ ∈ restOrbits hT q hJ L := ⟨z₀, ⟨hz, hz0, hzL⟩, rfl⟩
  have haz : a.IsOrbit hT hJ (orbitPoint hJ hT z₀) := isOrbit_of_tendsto_embed hu hu0 hq ha
    ⟨fun m => (hcc.tendsto_fieldNorm m).comp hχ.tendsto_atTop,
      hcc.tendsto_radius.comp hχ.tendsto_atTop⟩ (hχ.tendsto_atTop.eventually hac) hac' hx
      hφ.tendsto_atTop hz hz0 hz₀
  have hbz (ψ : ℕ → ℕ) (z : FrameFields e.isFrame SpinorPair) (hψ : Tendsto ψ atTop atTop)
      (hz : coulombField e.isFrame u 1 q (extendedSection.symm ⇑z) = 0)
      (hz0 : 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑z).2).radius)
      (hl : ∀ m, Tendsto (fun n => hT.embed m (x' (φ (ψ n)))) atTop (𝓝 (hT.embed m z))) :
      b.IsOrbit hT hJ (orbitPoint hJ hT z) := isOrbit_of_tendsto_embed hu hu0 hq hb
    ⟨fun m => (hdd.tendsto_fieldNorm m).comp hχ.tendsto_atTop,
      hdd.tendsto_radius.comp hχ.tendsto_atTop⟩ (hχ.tendsto_atTop.eventually hbd) hbd' hx'
      (hφ.tendsto_atTop.comp hψ) hz hz0 hl
  have hW' : IsDescending (restOrbits hT q hJ L) (ratedOrbits hT q hJ M L I) H :=
    hW.mono (image_mono fun v hv => hv.1)
  have hI' : I = univ ∨ I = {0} ∧ ∀ r > 0, ∀ᶠ n in atTop, ∀ t,
      (pairPoint e.toFun (extendedSection.symm ⇑(v (φ n) t)).2).radius ≤ r := by
    refine hI.imp_right fun hI => ⟨hI.1, fun r hr => ?_⟩
    filter_upwards [hχφ.tendsto_atTop.eventually (hI.2 r hr)] with n h2 t
    rw [(hγv (φ n)).pairPoint_eq hn hu0 (hγg _).2.1]
    exact h2 t
  have key := (h.comp hχφ.tendsto_atTop).exists_subseq_tendsTo hu hu0 hq hc (fun n => hr (φ n)) hI'
    hW' (fun n => hlim (φ n)) (hz₀ 2) hbz hF hH hp₀ haz (fun n => hγ (χ (φ n)))
    (fun n => hg (φ n)) fun n => hγv (φ n)
  refine ⟨?_, fun hab => ?_⟩
  · obtain ⟨ψ, hψ, a₁, b₁, γ₀, h2, h3, h4, h5, h6, -, h7⟩ := key fun _ => 0
    exact ⟨fun n => χ (φ (ψ n)), hχφ.comp hψ, a₁, b₁, γ₀, h2, h3, h4, h5, h6, by
      simpa only [add_zero] using h7⟩
  -- times at which the lines are far from the rest points
  obtain ⟨R, hR, hRP⟩ := hW'.exists_le_dist
  have h2 : ∀ᶠ n in atTop, ∃ s, dist (orbitPoint hJ hT (v (φ n) s)) (orbitPoint hJ hT z₀) =
      R / 2 := by
    filter_upwards [(tendsto_orbitPoint hJ (hz₀ 2)).eventually
      (Metric.ball_mem_nhds _ (half_pos hR)), (h.comp hχφ.tendsto_atTop).eventually_exists_dist_le
        hu hu0 hq (fun n => hr (φ n)) hI' hW' (fun n => hlim (φ n)) (hz₀ 2) hbz
          (show 0 < R / 4 by positivity)] with n h2 ⟨p, ⟨hp, hbp⟩, h3⟩
    have h4 := (hRP _ hp₀ p hp).resolve_left fun h4 =>
      hab (haz.unique hu hu0 hq hF.exists_phase hbp (Metric.inseparable_iff.2 h4))
    have h5 := dist_triangle_left (orbitPoint hJ hT z₀) p (orbitPoint hJ hT (x' (φ n)))
    refine mem_range_of_exists_le_of_exists_ge
      ((continuous_orbitPoint hj (hr (φ n)).isSmoothFamily).dist continuous_const) ?_ ?_
    · exact (((tendsto_orbitPoint hJ (hlim (φ n) 2).1).dist
        tendsto_const_nhds).eventually_le_const h2).exists
    · exact (((tendsto_orbitPoint hJ (hlim (φ n) 2).2).dist
        tendsto_const_nhds).eventually_const_le (by linarith)).exists
  obtain ⟨s, hs⟩ := h2.choice
  obtain ⟨ψ, hψ, a₁, b₁, γ₀, h3, h4, h5, h6, -, h7, h8⟩ := key s
  refine ⟨fun n => χ (φ (ψ n)), hχφ.comp hψ, fun n => s (ψ n), a₁, b₁, γ₀, h3, h7 ⟨R / 2,
    half_pos hR, hs.mono fun n hn p hp => ?_⟩, h4, h5, h6, h8⟩
  have h9 := dist_triangle_left (orbitPoint hJ hT z₀) p (orbitPoint hJ hT (v (φ n) (s n)))
  have h10 := dist_triangle_right (orbitPoint hJ hT (v (φ n) (s n))) (orbitPoint hJ hT z₀) p
  rcases hRP _ hp₀ p hp with h11 | h11 <;> linarith

end MonopoleFloer
