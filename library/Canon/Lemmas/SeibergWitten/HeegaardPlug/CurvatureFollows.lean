/-
The curvature of sequences of solutions that follow one holomorphic disc.
-/
import Canon.Lemmas.Analysis.WeakTranslates
import Canon.Lemmas.FloerAnalysis.SheetCurves.DiscMeanEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BetweenLevels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurvatureLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelChain
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Subsequences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniqueLabel

/-!
# The curvature follows the disc

If the solutions of a sequence follow one holomorphic disc without whole pages, the integrals of
their curvature over the pages tend to the integrals over the points of the disc, uniformly in the
time. Near the disc this is the weak convergence of the curvature. Far from it the solutions are
near a generator, so a subsequence has a constant limit.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.continuous_curvature`: the integrals over the pages are
  continuous in the time.
* `SeibergWitten.HeegaardPlug.exists_forall_exists_hasLimit`: constant limits near a generator.
* `SeibergWitten.HeegaardPlug.exists_forall_exists_tendsto`: the means near a generator.
* `SeibergWitten.HeegaardPlug.IsLevelChain.tendsto_discMean`: the means at a disc of a chain.
* `SeibergWitten.HeegaardPlug.exists_forall_tendstoUniformly`: the curvature follows the disc.
-/

open Complex Filter FloerAnalysis HeegaardFloer MeasureTheory Metric MonopoleFloer
open FurtherProofs.MonopoleKnot Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-! ### Functions on the pages -/

/-- A continuous function with compact support in a chart, extended by zero. -/
theorem continuous_indicator_comp_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] (f : OpenPartialHomeomorph X Y) {φ : X → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ f.source) :
    Continuous (f.target.indicator (φ ∘ f.symm)) := by
  have h1 : IsClosed (f '' tsupport φ) :=
    (hc.isCompact.image_of_continuousOn (f.continuousOn.mono hs)).isClosed
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ f.target
  · refine ContinuousAt.congr (f := φ ∘ f.symm)
      (hφ.continuousAt.comp (f.continuousAt_symm hx)) ?_
    filter_upwards [f.open_target.mem_nhds hx] with y hy
    rw [indicator_of_mem hy]
  · refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const ?_
    filter_upwards [h1.isOpen_compl.mem_nhds (x := x) (by
      rintro ⟨p, hp, rfl⟩
      exact hx (f.map_source (hs hp)))] with y hy
    by_cases hyt : y ∈ f.target
    · rw [indicator_of_mem hyt]
      exact (image_eq_zero_of_notMem_tsupport fun h => hy ⟨_, h, f.right_inv hyt⟩).symm
    · rw [indicator_of_notMem hyt]

/-- Sums over a multiset, from its multiplicities. -/
theorem finsum_toNat_mul {S : Type*} [DecidableEq S] {m : Multiset S} {N : S → ℕ∞} {h : S → ℝ}
    (hN : ∀ p, h p ≠ 0 → N p = m.count p) : ∑ᶠ p, (N p).toNat * h p = (m.map h).sum := by
  rw [Finset.sum_multiset_map_count, finsum_eq_sum_of_support_subset (s := m.toFinset)]
  · refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : h p = 0
    · simp [hp]
    · simp [hN p hp]
  · intro p hp
    have h1 := right_ne_zero_of_mul hp
    have h2 := left_ne_zero_of_mul hp
    rw [hN p h1] at h2
    simpa using h2

/-- Integrals of sums over the points of a tuple that moves, from multiplicities. -/
theorem integral_finsum_toNat_mul {S : Type*} [DecidableEq S] {N : ℝ → S → ℕ∞} {m : ℝ → Multiset S}
    {h : S × ℝ → ℝ} (hN : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ p, h (p, 2 - s) ≠ 0 → N s p = (m s).count p) :
    ∫ s in (0 : ℝ)..1, ∑ᶠ p, (N s p).toNat * h (p, 2 - s) =
      ∫ s in (0 : ℝ)..1, ((m s).map fun p => h (p, 2 - s)).sum := by
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs => finsum_toNat_mul (hN s hs)

/-- Means over the points of a disc of bounded functions are bounded. -/
theorem abs_discMean_le {S : Type*} [TopologicalSpace S] {g : ℕ}
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) {h : S × ℝ → ℝ} {K : ℝ}
    (hK : ∀ p, ‖h p‖ ≤ K) (t : ℝ) : |discMean u h t| ≤ g * K := by
  have h1 (s : ℝ) : ‖((points (stripForm u (s, t))).map fun p => h (p, 2 - s)).sum‖ ≤ g * K := by
    refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ K fun r hr => ?_).trans_eq
      ?_)
    · simp only [Multiset.map_map, Multiset.mem_map] at hr
      obtain ⟨p, -, rfl⟩ := hr
      exact hK _
    · rw [Multiset.card_map, Multiset.card_map, nsmul_eq_mul]
      exact congrArg (fun n : ℕ => n * K) (stripForm u (s, t)).2
  simpa [discMean] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) fun s _ => h1 s

/-- Uniform convergence, from subsequences and sequences of points. -/
private theorem tendstoUniformly_of_forall_exists {α : Type*} {f : ℕ → α → ℝ} {w : α → ℝ}
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ τ : ℕ → α, ∃ χ : ℕ → ℕ,
      Tendsto (fun n => f (ψ (χ n)) (τ (χ n)) - w (τ (χ n))) atTop (𝓝 0)) :
    TendstoUniformly f w atTop := by
  refine tendstoUniformly_iff_tendsto.2 (tendsto_of_subseq_tendsto fun ns hns => ?_)
  obtain ⟨θ, -, h1⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_fst.comp hns)
  obtain ⟨χ, hχ⟩ := h _ h1 fun n => (ns (θ n)).2
  refine ⟨θ ∘ χ, tendsto_uniformity_iff_dist_tendsto_zero.2
    ((tendsto_zero_iff_norm_tendsto_zero.1 hχ).congr fun n => ?_)⟩
  rw [dist_comm, dist_eq_norm]
  rfl

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- The integrals of the curvature over the pages are continuous in the time. -/
theorem PlugField.continuous_curvature [T2Space M] {thin : Set (S × ℝ)}
    (F : PlugField o ι a b c thin T L) {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction F.isFrame u))
    {h : S × ℝ → ℝ} (hh : Continuous h) (hc : HasCompactSupport h)
    (hs : tsupport h ⊆ F.page.source) {z : ℝ → MonopoleFloer.Field M} (hz : IsSmoothFamily z) :
    Continuous fun t => F.curvature u h (z t) := by
  have h1 := continuous_indicator_comp_symm F.page hh hc hs
  have h2 : Continuous fun p : ℝ × M => F.page.target.indicator (h ∘ F.page.symm) p.2 *
      (F.field p.2 ⬝ᵥ starCurvature F.isFrame u (z p.1).1 p.2) :=
    (h1.comp continuous_snd).mul ((F.contMDiff.continuous.comp continuous_snd).dotProduct
      (continuous_pi fun k => (contMDiff_starCurvature_family F.isFrame hu hz k).continuous))
  simpa only [setIntegral_univ] using!
    LargeField.continuous_setIntegral_frameVolume F.isFrame univ ⟨_, h2⟩

/-! ### Sequences -/

variable {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {P : PathSequence o}
  {A : ℕ → Set M} {D : ℝ}

omit [CompactSpace M] in
open Classical in
/-- **The means over a disc**: if the limit consists of the points of a disc, at the times in `U`,
the means of the curvature tend to those over these points. -/
theorem HasVacuumMeans.tendsto_discMean {d : M → Fin 3 → ℝ}
    {C : (S × ℝ → ℝ) → ℝ} (hC : HasVacuumMeans F d C) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hP : IsPlugSequence (fun n => F (φ n)) A D P) (hd : P.direction = d)
    (hb : ∀ y ∈ (F 0).page.target, P.IsBoundedAt y) {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞}
    (hL : HasLimit P (F 0) N B E) {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    {U : Set ℝ} (hU : IsOpen U) (hN : ∀ ζ ∈ verticalStrip 0 1, ζ.im ∈ U → ∀ p ≠ c.symm 0,
      N ζ p = (points (stripForm u (ζ.re, ζ.im))).count p) {h : S × ℝ → ℝ}
    (hh : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h) (hc : HasCompactSupport h)
    (hs : tsupport h ⊆ (c.symm '' closedBall 0 1)ᶜ ×ˢ Ioo 1 2) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρs : HasCompactSupport ρ) (hρU : tsupport ρ ⊆ U) :
    Tendsto (fun n => ∫ t, ρ t *
        (F (φ n)).curvature (fun x => (P.field n).vector (d x) x) h (P.path n t)) atTop
      (𝓝 (∫ t, ρ t * (C h - 4 * π * discMean u h t))) := by
  refine (hC h hh hc hs φ hφ A D P N B E hP hd hb hL U hU (fun ζ hζ h p hp =>
    (hN ζ hζ h p hp).trans_ne (ENat.natCast_ne_top _)) ρ hρ hρs hρU).trans_eq
      (congrArg 𝓝 (integral_congr_ae (.of_forall fun t => ?_)))
  by_cases ht : t ∈ U
  · simp only [discMean]
    rw [integral_finsum_toNat_mul (N := fun s => N (s + t * I))
      (m := fun s => points (stripForm u (s, t)))]
    intro s hs' p hp
    simpa using hN (s + t * I) (by simpa [verticalStrip] using hs') (by simpa using ht) p
      fun h0 => (hs (subset_tsupport _ hp)).1 ⟨0, by simp, h0.symm⟩
  · simp [image_eq_zero_of_notMem_tsupport fun h => ht (hρU h)]

/-- The integrals of the curvature over the pages are continuous in the time, for large `n`. -/
theorem IsPlugSequence.eventually_continuous_curvature [T2Space M] (hP : IsPlugSequence F A D P)
    {h : S × ℝ → ℝ} (hh : Continuous h) (hc : HasCompactSupport h)
    (hs : tsupport h ⊆ (c.symm '' closedBall 0 1)ᶜ ×ˢ Ioo 1 2) : ∀ᶠ n in atTop, Continuous fun t =>
      (F n).curvature (fun x => (P.field n).vector (P.direction x) x) h (P.path n t) := by
  filter_upwards [hP.eventually_isSmoothFamily] with n hn
  have h1 := P.contMDiff_direction_field n
  rw [hP.field_eq n] at h1 ⊢
  refine (F n).continuous_curvature h1 hh hc (fun p hp => ?_) hn
  obtain ⟨h1, h2, h3⟩ := hs hp
  rw [(F n).page_source]
  exact ⟨fun h => h1 ⟨0, by simp, h.symm⟩, ⟨by linarith, by linarith⟩,
    fun h => absurd h2 h.not_gt, fun h => absurd h3 h.not_gt⟩

variable [T2Space M] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]

open Classical in
/-- **Near a generator** on long intervals on both sides, a subsequence has a constant limit. -/
theorem exists_forall_exists_hasLimit (hD : IsPlugDiagram a b c T) :
    ∃ ε₁ > 0, ∀ (thin : ℕ → Set (S × ℝ)) (F : ∀ n, PlugField o ι a b c (thin n) T L),
      ∀ ε < ε₁, ∀ (A : ℕ → Set M) (D : ℝ) (P : PathSequence o) (x) (k : ℕ),
        IsLevelSequence F A D P ε x k → (∀ (φ : ℕ → ℕ) (hφ : StrictMono φ) N B E,
          HasLimit (P.comp hφ) (F 0) N B E → ∀ ζ p, (p, 2 - ζ.re) ∈ (F 0).page.source →
            ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0 ∨ N ζ p = ⊤) →
          (∀ S, ∀ᶠ n in atTop, ∀ s ∈ Ioo (-S) S, IsNearLabel P (F 0) ε x k n s) →
            (∀ y ∈ (F 0).visible, P.IsBoundedAt y) ∧ ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ)
              (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞), HasLimit (P.comp hφ) (F 0) N B E ∧
                ∀ ζ ∈ verticalStrip 0 1, ∀ p ≠ c.symm 0, N ζ p = (points x).count p := by
  obtain ⟨ε₁, hε₁, h18⟩ := exists_forall_eq_zero_of_isNearLabel (L := L) (o := o) (ι := ι) hD
  refine ⟨ε₁, hε₁, fun thin F ε hε A D P x k hP hS hn => ?_⟩
  have hF := hP.isThinning
  have hb : ∀ y ∈ (F 0).visible, P.IsBoundedAt y := fun y hy => hP.isBoundedAt hD hy
  obtain ⟨φ, hφ, N, B, E, hN⟩ := hP.toIsPlugSequence.exists_hasLimit hb
  refine ⟨hb, φ, hφ, N, B, E, hN, fun ζ hζ p hp => ?_⟩
  have h1 := h18 _ (fun n => F (φ n)) ε hε _ D (P.comp hφ) x k N B E (hP.comp hφ)
    (fun χ hχ N B E h ζ p hζ => hS (φ ∘ χ) (hφ.comp hχ) N B E ((hF.hasLimit_iff (φ 0)).1 h) ζ p
      (by rwa [hF.page_eq] at hζ))
    (fun S => ?_) ((hF.hasLimit_iff (φ 0)).2 hN) ζ hζ p hp
  · rw [h1, Multiset.count_eq_of_nodup (nodup_points hD.isCurveFamily_lower hP.mem_torus.1)]
    split_ifs <;> rfl
  · filter_upwards [hφ.tendsto_atTop.eventually (hn S)] with n hn s hs
    exact (hF.isNearLabel_iff (φ 0)).2 (isNearLabel_comp_iff.2 (hn s hs))

open Classical in
/-- **Limits near a generator**: if the paths are near a generator on longer and longer intervals
about the times `τ n`, a subsequence, moved by these times, has a constant limit. -/
theorem exists_forall_exists_hasLimit_shift (hD : IsPlugDiagram a b c T) (hF : IsThinning F) :
    ∃ ε₁ > 0, ∀ (φ : ℕ → ℕ) (ε : ℝ) (A : ℕ → Set M) (D : ℝ) (P : PathSequence o), ε < ε₁ →
      (F 0).IsFine ε → IsPlugSequence (fun n => F (φ n)) A D P →
        (∀ (χ : ℕ → ℕ) (hχ : StrictMono χ) (s : ℕ → ℝ) x k N B E,
          IsLevelSequence (fun n => F (φ (χ n))) (fun n => A (χ n)) D ((P.comp hχ).shift s) ε x k →
            HasLimit ((P.comp hχ).shift s) (F 0) N B E → ∀ ζ p, (p, 2 - ζ.re) ∈ (F 0).page.source →
              ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0 ∨ N ζ p = ⊤) →
        ∀ x ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ k : ℕ, k < T →
          ∀ τ : ℕ → ℝ, (∀ n : ℕ, ∀ᶠ i in atTop, ∀ t ∈ Ioo (-(n : ℝ)) n,
            IsNearLabel P (F 0) ε x k i (t + τ i)) →
          ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞),
            IsPlugSequence (fun n => F (φ (ψ n))) (fun n => A (ψ n)) D
              ((P.comp hψ).shift (τ ∘ ψ)) ∧
            (∀ y ∈ (F 0).page.target, ((P.comp hψ).shift (τ ∘ ψ)).IsBoundedAt y) ∧
            HasLimit ((P.comp hψ).shift (τ ∘ ψ)) (F 0) N B E ∧
            ∀ ζ ∈ verticalStrip 0 1, ∀ p ≠ c.symm 0, N ζ p = (points x).count p := by
  obtain ⟨ε₁, hε₁, h18⟩ := exists_forall_exists_hasLimit (L := L) (o := o) (ι := ι) hD
  refine ⟨ε₁, hε₁, fun φ ε A D P hε hfine hP hS x hx k hk τ hn => ?_⟩
  obtain ⟨ψ, hψ, h1⟩ := extraction_forall_of_eventually fun n =>
    (hn n).and (P.tendsto_strength.eventually_gt_atTop 0)
  have h2 (n : ℕ) (t : ℝ) (ht : t ∈ Ioo (-(n : ℝ)) n) :
      IsNearLabel ((P.comp hψ).shift (τ ∘ ψ)) (F (φ (ψ 0))) ε x k n t :=
    (hF.isNearLabel_iff _).2 (isNearLabel_shift_iff.2 (isNearLabel_comp_iff.2 ((h1 n).1 t ht)))
  have h3 : IsLevelSequence (fun n => F (φ (ψ n))) (fun n => A (ψ n)) D
      ((P.comp hψ).shift (τ ∘ ψ)) ε x k :=
    { toIsPlugSequence := (hP.comp hψ).shift (fun n => (h1 n).2) _
      isFine := (hF.isFine_iff _).2 hfine
      mem_torus := hx
      lt := hk
      exists_isNearLabel := ⟨fun n => n, tendsto_natCast_atTop_atTop, .of_forall fun n t ht =>
        h2 n t ⟨(neg_nonpos.2 n.cast_nonneg).trans_lt ht.1, ht.2⟩⟩ }
  obtain ⟨hb, χ, hχ, N, B, E, hN, hNx⟩ := h18 _ _ ε hε _ D _ x k h3
    (fun χ hχ N B E h ζ p hζ => hS (ψ ∘ χ) (hψ.comp hχ) (τ ∘ ψ ∘ χ) x k N B E (h3.comp hχ)
      ((hF.hasLimit_iff _).1 h) ζ p (by rwa [hF.page_eq] at hζ)) (fun S => by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop S] with n hn t ht
        exact h2 n t ⟨by linarith [ht.1], ht.2.trans_le hn⟩)
  exact ⟨ψ ∘ χ, hψ.comp hχ, N, B, E, (h3.comp hχ).toIsPlugSequence,
    fun y hy => (hb y (.inl (.inl (by rwa [hF.page_eq])))).comp hχ, (hF.hasLimit_iff _).1 hN, hNx⟩

/-- **The means near a generator**: if the paths are near a generator on longer and longer intervals
about the times `τ n`, the means of the curvature of a subsequence tend to those over the points of
the generator. -/
theorem exists_forall_exists_tendsto (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    {d : M → Fin 3 → ℝ} {C : (S × ℝ → ℝ) → ℝ} (hC : HasVacuumMeans F d C) :
    ∃ ε₁ > 0, ∀ (φ : ℕ → ℕ) (ε : ℝ) (A : ℕ → Set M) (D : ℝ) (P : PathSequence o), StrictMono φ →
      ε < ε₁ → (F 0).IsFine ε → IsPlugSequence (fun n => F (φ n)) A D P → P.direction = d →
        (∀ (χ : ℕ → ℕ) (hχ : StrictMono χ) (s : ℕ → ℝ) x k N B E,
          IsLevelSequence (fun n => F (φ (χ n))) (fun n => A (χ n)) D ((P.comp hχ).shift s) ε x k →
            HasLimit ((P.comp hχ).shift s) (F 0) N B E → ∀ ζ p, (p, 2 - ζ.re) ∈ (F 0).page.source →
              ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0 ∨ N ζ p = ⊤) →
        ∀ x ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ k : ℕ, k < T →
          ∀ τ : ℕ → ℝ, (∀ n : ℕ, ∀ᶠ i in atTop, ∀ t ∈ Ioo (-(n : ℝ)) n,
            IsNearLabel P (F 0) ε x k i (t + τ i)) →
          ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ h : S × ℝ → ℝ,
            ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h → HasCompactSupport h →
            tsupport h ⊆ (c.symm '' closedBall 0 1)ᶜ ×ˢ Ioo 1 2 →
            ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
              Tendsto (fun n => ∫ t, ρ t * (F (φ (ψ n))).curvature
                (fun x => (P.field (ψ n)).vector (d x) x) h (P.path (ψ n) (t + τ (ψ n)))) atTop
                  (𝓝 (∫ t, ρ t * (C h - 4 * π * discMean (.const _ x) h t))) := by
  obtain ⟨ε₁, hε₁, h18⟩ := exists_forall_exists_hasLimit_shift hD hF
  refine ⟨ε₁, hε₁, fun φ ε A D P hφ hε hfine hP hd hS x hx k hk τ hn => ?_⟩
  obtain ⟨ψ, hψ, N, B, E, h1, hb, hN, hNx⟩ := h18 φ ε A D P hε hfine hP hS x hx k hk τ hn
  exact ⟨ψ, hψ, fun h hh hc hs ρ hρ hρs => hC.tendsto_discMean (hφ.comp hψ) h1 hd hb hN isOpen_univ
    (fun ζ hζ _ p hp => by rw [hNx ζ hζ p hp, stripForm_const]) hh hc hs hρ hρs (subset_univ _)⟩

omit [CompactSpace S] in
/-- **The means at a disc** of a chain: off the times of whole pages, the means of the curvature
tend to those over the points of the disc. -/
theorem IsLevelChain.tendsto_discMean (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    {d : M → Fin 3 → ℝ} {C : (S × ℝ → ℝ) → ℝ} (hC : HasVacuumMeans F d C) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {ε : ℝ} (hε : (F 0).IsFine ε) (hP : IsPlugSequence (fun n => F (φ n)) A D P)
    (hd : P.direction = d) {m : ℕ} {s : ℕ → Fin m → ℝ}
    {q : Fin (m + 1) → SymmetricProductSpace S g × ℕ} {N : Fin m → ℂ → S → ℕ∞}
    {u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (h : IsLevelChain P (F 0) ε s q N u) (j : Fin m) {f : S × ℝ → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (c.symm '' closedBall 0 1)ᶜ ×ˢ Ioo 1 2) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρs : HasCompactSupport ρ)
    (hρN : ∀ ζ ∈ verticalStrip 0 1, ζ.im ∈ tsupport ρ → ∀ p, N j ζ p ≠ ⊤) :
    Tendsto (fun n => ∫ t, ρ t * (F (φ n)).curvature (fun x => (P.field n).vector (d x) x) f
        (P.path n (t + s n j))) atTop
      (𝓝 (∫ t, ρ t * (C f - 4 * π * discMean (u j) f t))) := by
  classical
  obtain ⟨R, hR⟩ := h.exists_isNearLabel
  have hu := (h.isLevel j).isWhitneyDisk
  have hq : (q j.succ).1 ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) := by
    rw [← hu.2.1 ⟨I, by simp⟩ rfl]
    exact ⟨hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (P.tendsto_strength.eventually_gt_atTop 0)
  have hκ : StrictMono fun n => n + n₀ := strictMono_id.add_const n₀
  have h1 := (hP.comp hκ).shift (fun n => hn₀ _ (Nat.le_add_left n₀ n)) fun n => s (n + n₀) j
  obtain ⟨B, E, hN, -⟩ := h.exists_hasLimit j
  refine (tendsto_add_atTop_iff_nat n₀).1 (hC.tendsto_discMean (hφ.comp hκ) h1 hd (fun y hy => ?_)
    (hN.comp hκ) ((h.isLevel j).finite.image im).isClosed.isOpen_compl (fun ζ hζ h2 p _ =>
      ((h.isLevel j).count_eq ζ hζ (fun p hp => h2 ⟨ζ, ⟨hζ, p, hp⟩, rfl⟩) p).symm) hf hc hs hρ hρs
        ?_)
  · rw [← hF.page_eq (φ (0 + n₀))] at hy
    rw [← (F (φ (0 + n₀))).page.right_inv hy]
    refine h1.isSteadyOver.isBoundedAt_page ((hF.isFine_iff _).2 hε) hq
      ((closedBall_subset_closedBall one_le_two).trans hD.closedBall_subset) hD.lt hD.irrational
        (k := (q j.succ).2) (t₀ := |R| + 3) ?_ isOpen_univ (subset_univ _) ordConnected_univ
          ((F (φ (0 + n₀))).page.map_target hy) trivial
    have h2 : ∀ᶠ n in atTop, ∀ i, (i < j → 0 < s n j - s n i) ∧
        (j < i → 2 * |R| + 5 < s n i - s n j) :=
      eventually_all.2 fun i => by
        rcases lt_trichotomy i j with hij | rfl | hij
        · exact ((h.tendsto_sub i j hij).eventually_gt_atTop 0).mono fun n hn =>
            ⟨fun _ => hn, fun h => absurd h hij.not_gt⟩
        · simp
        · exact ((h.tendsto_sub j i hij).eventually_gt_atTop _).mono fun n hn =>
            ⟨fun h => absurd h hij.not_gt, fun _ => hn⟩
    filter_upwards [hκ.tendsto_atTop.eventually (hR.and h2)] with n hn t ht
    refine (hF.isNearLabel_iff _).2 (isNearLabel_shift_iff.2 (isNearLabel_comp_iff.2
      (hn.1 j.succ _ (fun i hi => ?_) fun i hi => ?_)))
    · have := le_abs_self R
      obtain rfl | hij := (Fin.castSucc_lt_succ_iff.1 hi).eq_or_lt
      · linarith [ht.1]
      · linarith [ht.1, (hn.2 i).1 hij]
    · linarith [ht.2, (hn.2 i).2 (Fin.succ_le_castSucc_iff.1 hi), le_abs_self R]
  · exact fun t ht ⟨ζ, ⟨hζ, p, hp⟩, h2⟩ => hρN ζ hζ (h2 ▸ ht) p hp

/-- **The curvature follows the disc**: if the paths of a sequence follow one disc without whole
pages, the means of the curvature over the pages tend to those over the points of the disc,
uniformly in the time. If they follow none, they tend to those over the points of the generator. The
constants `C` belong to the vacuum. -/
theorem exists_forall_tendstoUniformly (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    {d : M → Fin 3 → ℝ} {C : (S × ℝ → ℝ) → ℝ} (hC : HasVacuumMeans F d C) :
    ∃ ε₁ > 0, ∀ h : S × ℝ → ℝ,
      ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h → HasCompactSupport h →
        tsupport h ⊆ (c.symm '' closedBall 0 1)ᶜ ×ˢ Ioo 1 2 →
          ∀ φ₀ : ℕ → ℕ, StrictMono φ₀ → ∀ (ε : ℝ) (A : ℕ → Set M) (D : ℝ) (P : PathSequence o),
            ε < ε₁ → (F 0).IsFine ε → IsPlugSequence (fun n => F (φ₀ n)) A D P → P.direction = d →
            (∀ (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ) x k N B E,
              IsLevelSequence (fun n => F (φ₀ (φ n))) (fun n => A (φ n)) D ((P.comp hφ).shift s)
                ε x k → HasLimit ((P.comp hφ).shift s) (F 0) N B E → ∀ ζ p,
                  (p, 2 - ζ.re) ∈ (F 0).page.source → ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0 ∨ N ζ p = ⊤) →
            ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
              let f n τ := ∫ t, ρ t *
                (F (φ₀ n)).curvature (fun x => (P.field n).vector (d x) x) h (P.path n (t + τ))
              (∀ s q N u, IsLevelChain P (F 0) ε (m := 1) s q N u → (∀ p, (q p).2 < T) →
                (∀ ζ ∈ verticalStrip 0 1, ∀ p, N 0 ζ p ≠ ⊤) →
                  TendstoUniformly (fun n τ => f n (τ + s n 0))
                    (fun τ => ∫ t, ρ t * (C h - 4 * π * discMean (u 0) h (t + τ))) atTop) ∧
              ∀ s q N u, IsLevelChain P (F 0) ε (m := 0) s q N u → (∀ p, (q p).2 < T) →
                (q 0).1 ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) →
                  TendstoUniformly f (fun _ => ∫ t, ρ t * (C h - 4 * π * ∫ s in (0 : ℝ)..1,
                    ((points (q 0).1).map fun p => h (p, 2 - s)).sum)) atTop := by
  obtain ⟨ε₁, hε₁, h18⟩ := exists_forall_exists_tendsto hD hF hC
  refine ⟨ε₁, hε₁, fun h hh hc hs φ₀ hφ₀ ε A D P hε hfine hP hd hS ρ hρ hρs => ?_⟩
  intro f
  have hA {x : SymmetricProductSpace S g} {k : ℕ}
      (hx : x ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j))) (hk : k < T)
      {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {τ : ℕ → ℝ} (hn : ∀ n : ℕ, ∀ᶠ i in atTop,
        ∀ t ∈ Ioo (-(n : ℝ)) n, IsNearLabel P (F 0) ε x k (ψ i) (t + τ i)) :
      ∃ χ : ℕ → ℕ, StrictMono χ ∧ Tendsto (fun n => f (ψ (χ n)) (τ (χ n))) atTop
        (𝓝 (∫ t, ρ t * (C h - 4 * π * ∫ s in (0 : ℝ)..1,
          ((points x).map fun p => h (p, 2 - s)).sum))) := by
    obtain ⟨χ, hχ, h1⟩ := h18 (φ₀ ∘ ψ) ε _ D (P.comp hψ) (hφ₀.comp hψ) hε hfine (hP.comp hψ) hd
      (fun χ hχ => hS (ψ ∘ χ) (hψ.comp hχ)) x hx k hk τ fun n => (hn n).mono fun i h t ht =>
        isNearLabel_comp_iff.2 (h t ht)
    have h2 := h1 h hh hc hs ρ hρ hρs
    simp only [discMean_const] at h2
    exact ⟨χ, hχ, h2⟩
  refine ⟨fun s q N u hP1 hqT hN => ?_, fun s q N u hP0 hqT hq => ?_⟩
  · obtain ⟨R, hR⟩ := hP1.exists_isNearLabel
    have hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) (q 0).1
      (q 1).1 (u 0) := (hP1.isLevel 0).isWhitneyDisk
    have hq0 : (q 0).1 ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) := by
      rw [← hu.1 ⟨-I, by simp⟩ rfl]
      exact ⟨hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩
    have hq1 : (q 1).1 ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) := by
      rw [← hu.2.1 ⟨I, by simp⟩ rfl]
      exact ⟨hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩
    obtain ⟨hm, hm0, hm1⟩ := continuous_discMean hu hh.continuous
    obtain ⟨K, hK⟩ := hh.continuous.bounded_above_of_compact_support hc
    have hW {τ : ℕ → ℝ} {w : ℝ → ℝ}
        (hτ : ∀ t, Tendsto (fun n => discMean (u 0) h (t + τ n)) atTop (𝓝 (w t))) :
        Tendsto (fun n => ∫ t, ρ t * (C h - 4 * π * discMean (u 0) h (t + τ n))) atTop
          (𝓝 (∫ t, ρ t * (C h - 4 * π * w t))) := by
      refine tendsto_integral_mul_of_forall hρ.continuous hρs (K := |C h| + 4 * π * (g * K))
        (fun n => by fun_prop) (fun n t => ?_) fun t => ((hτ t).const_mul _).const_sub (C h)
      refine (abs_sub _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul, abs_of_pos (by positivity)]
      gcongr
      exact abs_discMean_le _ hK _
    let v (n : ℕ) (t : ℝ) : ℝ :=
      (F (φ₀ n)).curvature (fun x => (P.field n).vector (d x) x) h (P.path n (t + s n 0))
    have hc1 : ∀ᶠ n in atTop, LocallyIntegrable (v n) :=
      (hP.eventually_continuous_curvature hh.continuous hc hs).mono fun n hn =>
        ((hd ▸ hn).comp (continuous_add_const (s n 0))).locallyIntegrable
    refine tendstoUniformly_of_forall_exists fun ψ hψ τ => ?_
    obtain ⟨σ, -, θ, hθ, hσ⟩ := isCompact_univ.tendsto_subseq (x := fun n => (τ n : EReal))
      fun n => mem_univ _
    have hB {x : SymmetricProductSpace S g} {k : ℕ}
        (hx : x ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j))) (hk : k < T)
        (hn : ∀ n : ℕ, ∀ᶠ i in atTop, ∀ t ∈ Ioo (-(n : ℝ)) n,
          IsNearLabel P (F 0) ε x k (ψ (θ i)) (t + (τ (θ i) + s (ψ (θ i)) 0)))
        (hτ : ∀ t, Tendsto (fun n => discMean (u 0) h (t + τ (θ n))) atTop
          (𝓝 (∫ s in (0 : ℝ)..1, ((points x).map fun p => h (p, 2 - s)).sum))) :
        ∃ χ : ℕ → ℕ, Tendsto (fun n => f (ψ (χ n)) (τ (χ n) + s (ψ (χ n)) 0) -
          ∫ t, ρ t * (C h - 4 * π * discMean (u 0) h (t + τ (χ n)))) atTop (𝓝 0) := by
      obtain ⟨χ, hχ, h1⟩ := hA hx hk (hψ.comp hθ) hn
      refine ⟨θ ∘ χ, ?_⟩
      simpa using h1.sub (hW fun t => (hτ t).comp hχ.tendsto_atTop)
    have hθψ : Tendsto (fun n => ψ (θ n)) atTop atTop := (hψ.comp hθ).tendsto_atTop
    induction σ with
    | bot =>
      have hτ : Tendsto (fun n => τ (θ n)) atTop atBot := EReal.tendsto_coe_nhds_bot_iff.1 hσ
      refine hB hq0 (hqT 0) (fun n => ?_) fun t => hm0.comp (tendsto_atBot_add_const_left _ t hτ)
      filter_upwards [hθψ.eventually hR, hτ.eventually_lt_atBot (-n - R)] with i hi h1 t ht
      exact hi 0 _ (fun i h => absurd h (Fin.not_lt_zero _)) fun i _ => by
        rw [Subsingleton.elim i 0]
        linarith [ht.2]
    | coe r =>
      have hτ : Tendsto (fun n => τ (θ n)) atTop (𝓝 r) := EReal.tendsto_coe.1 hσ
      have h2 := tendsto_integral_mul_comp_add (hθψ.eventually hc1) (fun ρ hρ hρs =>
        (hP1.tendsto_discMean hD hF hC hφ₀ hfine hP hd 0 hh hc hs hρ hρs fun ζ hζ _ p =>
          hN ζ hζ p).comp hθψ) hρ hρs hτ
      refine ⟨θ, ?_⟩
      have h3 := h2.sub (hW fun t => (hm.tendsto (t + r)).comp (hτ.const_add t))
      simpa only [sub_self, Function.comp_apply, add_assoc, f, v] using h3
    | top =>
      have hτ : Tendsto (fun n => τ (θ n)) atTop atTop := EReal.tendsto_coe_nhds_top_iff.1 hσ
      refine hB hq1 (hqT 1) (fun n => ?_) fun t => hm1.comp (tendsto_atTop_add_const_left _ t hτ)
      filter_upwards [hθψ.eventually hR, hτ.eventually_gt_atTop (n + R)] with i hi h1 t ht
      refine hi 1 _ (fun i _ => ?_) fun i h => ?_
      · rw [Subsingleton.elim i 0]
        linarith [ht.1]
      · rw [Subsingleton.elim i 0] at h
        exact absurd h (by decide)
  · obtain ⟨R, hR⟩ := hP0.exists_isNearLabel
    refine tendstoUniformly_of_forall_exists fun ψ hψ τ => ?_
    obtain ⟨χ, hχ, h1⟩ := hA hq (hqT 0) hψ (τ := τ) fun n => (hψ.tendsto_atTop.eventually hR).mono
      fun i h t _ => h 0 _ (fun i => i.elim0) fun i => i.elim0
    exact ⟨χ, tendsto_sub_nhds_zero_iff.2 h1⟩

end SeibergWitten.HeegaardPlug
