/-
Solutions whose curvature follows that of one holomorphic disc.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.Variation
import Canon.Lemmas.FloerAnalysis.NICE.VariationTranslate
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChainLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CountableMeans
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FirstLabel

/-!
# Lines that follow one disc in the mean

The means in the time of the curvature over the pages determine the discs that a sequence of
solutions follows. If they tend to those of one disc, the other discs are constant. So there are no
others and no whole pages, if the disc meets the basepoint as often as its labels say.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_exists_eq_translate`: the discs of a chain.
* `SeibergWitten.HeegaardPlug.exists_forall_isLevelChain_of_followsMeans`: there is only one.
-/

open Complex Filter FloerAnalysis HeegaardFloer MeasureTheory Metric FurtherProofs.MonopoleKnot
open Set Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

omit [CompactSpace S] [ConnectedSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The means of a moved disc. -/
theorem discMean_translate (r : ℝ) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
    (h : S × ℝ → ℝ) (t : ℝ) : discMean (translate r u) h t = discMean u h (t + r) :=
  intervalIntegral.integral_congr fun s hs => by
    rw [uIcc_of_le zero_le_one] at hs
    simp only [NICE.stripForm_translate r u (show (s, t) ∈ strip from ⟨hs, trivial⟩)]

/-- **The discs of a chain** that a sequence follows are constant, or equal to the disc `u`, moved,
if the means of the curvature follow `u` at countably many places. If `u` is not constant, it is one
of them. -/
theorem exists_forall_exists_eq_translate (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ x, d x ⬝ᵥ d x = 1) : ∃ Y : ℕ → Weight × PageFunction c, ∃ ε₁ > 0, ∀ ε < ε₁,
      (F 0).IsFine ε → ∀ D, ∃ R : ℕ → ℝ,
      ∀ (φ : ℕ → ℕ) (P : PathSequence o) (C : PageFunction c → ℝ)
        (x y : SymmetricProductSpace S g × ℕ)
        (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)),
        IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x.1 y.1 u →
        IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
        StrictMono φ → P.direction = d → (∀ n, R (φ n) ≤ P.strength n) →
        IsPlugSequence (fun n => F (φ n)) (fun n => A (φ n)) D P →
        x.1 ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) →
        y.1 ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) → y.2 < T →
        (∀ n, ∀ᶠ t in atBot, IsNearLabel P (F 0) ε x.1 x.2 n t) →
        (∀ n, ∀ᶠ t in atTop, IsNearLabel P (F 0) ε y.1 y.2 n t) →
        (∀ i, TendstoUniformly (fun n τ => ∫ t, (Y i).1.1 t * (F (φ n)).curvature
            (fun x => (P.field n).vector (P.direction x) x) (Y i).2.1 (P.path n (t + τ)))
          (fun τ => ∫ t, (Y i).1.1 t * (C (Y i).2 - 4 * π * discMean u (Y i).2.1 (t + τ)))
          atTop) →
        ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (m : ℕ) (s : ℕ → Fin m → ℝ)
          (q : Fin (m + 1) → SymmetricProductSpace S g × ℕ) (N : Fin m → ℂ → S → ℕ∞)
          (v : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)), q 0 = x ∧
            q (Fin.last m) = y ∧ IsLevelChain (P.comp hψ) (F 0) ε s q N v ∧
            (∀ j, (∀ w, v j w = (q j.succ).1) ∨
              ∃ s₀, Tendsto (fun n => s n j) atTop (𝓝 s₀) ∧ v j = translate s₀ u) ∧
            ((∀ w, u w = y.1) ∨
              ∃ j s₀, Tendsto (fun n => s n j) atTop (𝓝 s₀) ∧ v j = translate s₀ u) := by
  obtain ⟨Y, hY⟩ := exists_forall_eq_of_means (g := g) hD
  obtain ⟨C', hC'⟩ := exists_hasVacuumMeans hD hF d
  obtain ⟨ε₁, hε₁, h18⟩ := exists_forall_exists_tendsto hD hF hC'
  refine ⟨Y, ε₁, hε₁, fun ε hε hfine D => ?_⟩
  obtain ⟨R, hR⟩ := exists_forall_eq_zero_or_eq_top hD hF hA.isClosed
    (fun n => (hA.handles_subset n).trans interior_subset) hA.eventually_time hd hd1 D
  refine ⟨R, fun φ P C x y u hu hJ hφ hPd hPR hP hx hy hyT h₀ h₁ hf => ?_⟩
  have hS (χ : ℕ → ℕ) (hχ : StrictMono χ) (s : ℕ → ℝ) (x k N B E)
      (h1 : IsLevelSequence (fun n => F (φ (χ n))) (fun n => A (φ (χ n))) D ((P.comp hχ).shift s) ε
        x k) (h2 : HasLimit ((P.comp hχ).shift s) (F 0) N B E) (ζ : ℂ) (p : S)
      (h3 : (p, 2 - ζ.re) ∈ (F 0).page.source) (h4 : ζ.re < 0 ∨ 1 < ζ.re) :
      N ζ p = 0 ∨ N ζ p = ⊤ :=
    hR (φ ∘ χ) (hφ.comp hχ) ((P.comp hχ).shift s) ε x k N B E hPd (fun n => hPR (χ n)) h1
      ((hF.hasLimit_iff _).2 h2) ζ p h3 h4
  -- the means of the limits and those of `u`
  let IsLimit (ψ : ℕ → ℕ) (τ : ℕ → ℝ)
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (Z : Set ℝ) : Prop :=
    ∀ h : S × ℝ → ℝ, ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h → HasCompactSupport h →
      tsupport h ⊆ (c.symm '' closedBall 0 1)ᶜ ×ˢ Ioo 1 2 → ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ →
        HasCompactSupport ρ → tsupport ρ ⊆ Zᶜ → Tendsto (fun n => ∫ t, ρ t *
          (F (φ (ψ n))).curvature (fun x => (P.field (ψ n)).vector (d x) x) h
            (P.path (ψ n) (t + τ n))) atTop (𝓝 (∫ t, ρ t * (C' h - 4 * π * discMean v h t)))
  have key {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {τ : ℕ → ℝ}
      {v w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {Z : Set ℝ}
      (hv : IsLimit ψ τ v Z) (hw : ∀ h : S × ℝ → ℝ, Continuous h → ∀ t,
        Tendsto (fun n => discMean u h (t + τ n)) atTop (𝓝 (discMean w h t))) (i : ℕ) (r : ℝ)
      (hi : ∀ t ∈ tsupport (Y i).1.1, t + r ∉ Z) :
      ∫ t, (Y i).1.1 t * (C' (Y i).2.1 - 4 * π * discMean v (Y i).2.1 (t + r)) =
        ∫ t, (Y i).1.1 t * (C (Y i).2 - 4 * π * discMean w (Y i).2.1 (t + r)) := by
    have hmu := (continuous_discMean hu (Y i).2.2.1.continuous).1
    obtain ⟨K, hK⟩ := (Y i).2.2.1.continuous.bounded_above_of_compact_support (Y i).2.2.2.1
    have h0 (f : ℝ → ℝ) (s : ℝ) :
        ∫ t, (Y i).1.1 (t - r) * f (t + s) = ∫ t, (Y i).1.1 t * f (t + (r + s)) :=
      (integral_congr_ae (.of_forall fun t => by
        change _ = (Y i).1.1 (t - r) * f (t - r + (r + s))
        ring_nf)).trans (integral_sub_right_eq_self (fun t => (Y i).1.1 t * f (t + (r + s))) r)
    have h1 := hv (Y i).2.1 (Y i).2.2.1 (Y i).2.2.2.1 (Y i).2.2.2.2 (fun t => (Y i).1.1 (t - r))
      ((Y i).1.2.1.comp (contDiff_id.sub contDiff_const))
      ((Y i).1.2.2.comp_homeomorph (Homeomorph.subRight r)) fun t ht => by
        simpa using hi (t - r) (tsupport_comp_subset_preimage (Y i).1.1 (f := fun t => t - r)
          (by fun_prop) ht)
    have h2 := tendsto_integral_mul_of_forall (l := atTop) (Y i).1.2.1.continuous (Y i).1.2.2
      (m := fun n t => C (Y i).2 - 4 * π * discMean u (Y i).2.1 (t + (r + τ n)))
      (w := fun t => C (Y i).2 - 4 * π * discMean w (Y i).2.1 (t + r))
      (K := |C (Y i).2| + 4 * π * (g * K)) (fun n => by fun_prop) (fun n t => by
        refine (abs_sub _ _).trans (add_le_add_right ?_ _)
        rw [abs_mul, abs_of_pos (by positivity)]
        gcongr
        exact abs_discMean_le _ hK _) fun t => (((hw _ (Y i).2.2.1.continuous (t + r)).congr
          fun n => by rw [add_assoc]).const_mul _).const_sub _
    have h3 := (tendstoUniformly_iff_tendsto.1 (hf i)).comp
      (hψ.tendsto_atTop.prodMk (tendsto_top (f := fun n => r + τ n)))
    simp only [Function.comp_def, hPd] at h3
    have h4 := h0 (fun t => C' (Y i).2.1 - 4 * π * discMean v (Y i).2.1 t) 0
    simp only [add_zero] at h4
    exact h4.symm.trans (tendsto_nhds_unique (h1.congr fun n => h0 (fun t => (F (φ (ψ n))).curvature
      (fun x => (P.field (ψ n)).vector (d x) x) (Y i).2.1 (P.path (ψ n) t)) (τ n))
        (h2.congr_uniformity h3))
  -- the chain of discs
  obtain ⟨ψ, hψ, m, s, q, N, v, rfl, rfl, hc⟩ := hP.exists_levels hD ((hF.isFine_iff _).2 hfine)
    (fun χ hχ s x k N B E h1 h2 ζ p h3 => hS χ hχ s x k N B E h1 ((hF.hasLimit_iff _).1 h2) ζ p
      (by rwa [← hF.page_eq (φ 0)])) hx hy hyT
    (fun n => (h₀ n).mono fun s => (hF.isNearLabel_iff _).2)
    fun n => (h₁ n).mono fun s => (hF.isNearLabel_iff _).2
  obtain ⟨σ, -, χ, hχ, hσ⟩ := isCompact_univ.tendsto_subseq
    (x := fun n j => (s n j : EReal)) fun n => mem_univ _
  obtain ⟨ψ, hψ, s, hσ, hc⟩ : ∃ (ψ' : ℕ → ℕ) (hψ' : StrictMono ψ') (s' : ℕ → Fin m → ℝ),
      (∀ j, Tendsto (fun n => (s' n j : EReal)) atTop (𝓝 (σ j))) ∧
        IsLevelChain (P.comp hψ') (F 0) ε s' q N v :=
    ⟨ψ ∘ χ, hψ.comp hχ, s ∘ χ, tendsto_pi_nhds.1 hσ, ((hF.isLevelChain_iff _).1 hc).comp hχ⟩
  have hk := hc.monotone_label
  have hkT (i) : ((q i).2 : ℝ) < T := (Nat.cast_le.2 (hk (Fin.le_last i))).trans_lt hyT
  -- constant discs
  have hconst {w : SymmetricProductSpace S g}
      (hw : w ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) :
      IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) w w (.const _ w) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hw.1, fun _ _ _ => hw.2⟩
  have h0 {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atBot) (h : S × ℝ → ℝ) (hh : Continuous h) (t : ℝ) :
      Tendsto (fun n => discMean u h (t + τ n)) atTop (𝓝 (discMean (.const _ (q 0).1) h t)) := by
    rw [discMean_const]
    exact (continuous_discMean hu hh).2.1.comp (tendsto_atBot_add_const_left _ t hτ)
  have h1 {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop) (h : S × ℝ → ℝ) (hh : Continuous h) (t : ℝ) :
      Tendsto (fun n => discMean u h (t + τ n)) atTop
        (𝓝 (discMean (.const _ (q (Fin.last m)).1) h t)) := by
    rw [discMean_const]
    exact (continuous_discMean hu hh).2.2.comp (tendsto_atTop_add_const_left _ t hτ)
  have hsplit (i : ℕ) (r C : ℝ) {p q : SymmetricProductSpace S g}
      {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
      (hv : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) p q v) :
      ∫ t, (Y i).1.1 t * (C - 4 * π * discMean v (Y i).2.1 (t + r)) =
        (∫ t, (Y i).1.1 t) * C - 4 * π * ∫ t, (Y i).1.1 t * discMean v (Y i).2.1 (t + r) := by
    have h1 := (Y i).1.2.1.continuous
    have h2 := (continuous_discMean hv (Y i).2.2.1.continuous).1
    simp only [mul_sub, mul_left_comm _ (4 * π)]
    rw [integral_sub, integral_mul_const, integral_const_mul]
    exacts [(h1.mul continuous_const).integrable_of_hasCompactSupport (Y i).1.2.2.mul_right,
      (continuous_const.mul (h1.mul (by fun_prop))).integrable_of_hasCompactSupport
        (Y i).1.2.2.mul_right.mul_left]
  have hC (i : ℕ) : (∫ t, (Y i).1.1 t) * C' (Y i).2.1 = (∫ t, (Y i).1.1 t) * C (Y i).2 := by
    choose B hB using fun n => eventually_atBot.1 (h₀ n)
    have h2 : Tendsto (fun n : ℕ => min (B n) 0 - n) atTop atBot :=
      tendsto_atBot_mono (f := fun n : ℕ => -(n : ℝ)) (fun n => by linarith [min_le_right (B n) 0])
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    obtain ⟨ψ, hψ, h3⟩ := h18 φ ε _ D P hφ hε hfine hP hPd hS _ hx (q 0).2 (hkT 0)
      (fun n => min (B n) 0 - n) fun n => by
        filter_upwards [eventually_ge_atTop n] with i hi t ht
        have := Nat.cast_le (α := ℝ).2 hi
        exact hB i _ (by linarith [ht.2, min_le_left (B i) 0])
    have h4 := key hψ (Z := ∅) (fun h hh hc hs ρ hρ hρs _ => h3 h hh hc hs ρ hρ hρs)
      (h0 (h2.comp hψ.tendsto_atTop)) i 0 (by simp)
    rw [hsplit _ _ _ (hconst hx), hsplit _ _ _ (hconst hx)] at h4
    linarith
  have heq {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {τ : ℕ → ℝ} {p q p' q' : SymmetricProductSpace S g}
      {v w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {Z : Set ℝ} (hZ : Z.Finite)
      (hv : IsLimit ψ τ v Z) (hw : ∀ h : S × ℝ → ℝ, Continuous h → ∀ t,
        Tendsto (fun n => discMean u h (t + τ n)) atTop (𝓝 (discMean w h t)))
      (hv' : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) p q v)
      (hw' : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) p' q' w)
      (hJv : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) v)
      (hJw : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) w) : v = w :=
    hY hv' hw' hJv hJw Z hZ fun i r hi => by
      have h2 := key hψ hv hw i r hi
      rw [hsplit _ _ _ hv', hsplit _ _ _ hw', hC] at h2
      exact mul_left_cancel₀ (by positivity : 4 * π ≠ 0) (sub_right_injective h2)
  have hhol (w : SymmetricProductSpace S g) : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ)
      (complexStructurePath _) (ContinuousMap.const (closedBall (0 : ℂ) 1) w) :=
    PlaneModel.isHolomorphicDisk_constDisk _ w
  have hv (j : Fin m) : σ j = ⊥ ∧ v j = .const _ (q 0).1 ∨
      σ j = ⊤ ∧ v j = .const _ (q (Fin.last m)).1 ∨ ∃ r : ℝ, σ j = r ∧ v j = translate r u := by
    have h2 : IsLimit ψ (fun n => s n j) (v j)
        (im '' {ζ ∈ verticalStrip 0 1 | ∃ p, N j ζ p = ⊤}) := fun h hh hs ht ρ hρ hρs hρZ =>
      hc.tendsto_discMean hD hF hC' (hφ.comp hψ) hfine (hP.comp hψ) hPd j hh hs ht hρ hρs
        fun ζ hζ h p hp => hρZ h ⟨ζ, ⟨hζ, p, hp⟩, rfl⟩
    have h3 := (hc.isLevel j).isWhitneyDisk
    have h4 := (hc.isLevel j).isHolomorphicDisk
    have h5 := (hc.isLevel j).finite.image im
    obtain h | ⟨r, h⟩ | h : σ j = ⊥ ∨ (∃ r : ℝ, σ j = r) ∨ σ j = ⊤ := by induction σ j <;> simp
    · exact .inl ⟨h, heq hψ h5 h2 (h0 (EReal.tendsto_coe_nhds_bot_iff.1 (h ▸ hσ j))) h3 (hconst hx)
        h4 (hhol _)⟩
    · have h6 : Tendsto (fun n => s n j) atTop (𝓝 r) := EReal.tendsto_coe.1 (h ▸ hσ j)
      refine .inr (.inr ⟨r, h, heq hψ h5 h2 (fun h hh t => ?_) h3 (hu.comp_diskTranslation _) h4
        (isHolomorphicDisk_translate GenericCurves.isAlmostComplexPath_complexStructurePath.1 hJ
          r)⟩)
      rw [discMean_translate]
      exact ((continuous_discMean hu hh).1.tendsto _).comp (h6.const_add t)
    · exact .inr (.inl ⟨h, heq hψ h5 h2 (h1 (EReal.tendsto_coe_nhds_top_iff.1 (h ▸ hσ j))) h3
        (hconst hy) h4 (hhol _)⟩)
  refine ⟨ψ, hψ, m, s, q, N, v, rfl, rfl, hc, fun j => ?_, ?_⟩
  · have h2 := (hc.isLevel j).isWhitneyDisk.2.1 ⟨I, by simp⟩ rfl
    obtain ⟨-, h⟩ | ⟨-, h⟩ | ⟨r, h, h'⟩ := hv j
    · exact .inl fun w => by rw [← h2, h]; rfl
    · exact .inl fun w => by rw [← h2, h]; rfl
    · exact .inr ⟨r, EReal.tendsto_coe.1 (h ▸ hσ j), h'⟩
  by_cases hr : ∃ j, ∃ r : ℝ, σ j = r
  · obtain ⟨j, r, hj⟩ := hr
    obtain ⟨h, -⟩ | ⟨h, -⟩ | ⟨r, h, h'⟩ := hv j
    · exact absurd (h.symm.trans hj) (EReal.bot_ne_coe r)
    · exact absurd (h.symm.trans hj) (EReal.top_ne_coe r)
    · exact .inr ⟨j, r, EReal.tendsto_coe.1 (h ▸ hσ j), h'⟩
  -- at bounded times the paths are near one generator
  obtain ⟨i, hi⟩ := hc.exists_isNearLabel_of_tendsto hσ fun j => by
    obtain ⟨h, -⟩ | ⟨h, -⟩ | ⟨r, h, -⟩ := hv j
    exacts [.inl h, .inr h, absurd ⟨j, r, h⟩ hr]
  have hqi := hc.mem_torus hx i
  obtain ⟨χ, hχ, h2⟩ := h18 (φ ∘ ψ) ε _ D (P.comp hψ) (hφ.comp hψ) hε hfine (hP.comp hψ) hPd
    (fun χ hχ => hS (ψ ∘ χ) (hψ.comp hχ)) _ hqi (q i).2 (hkT i) (fun _ => 0) fun n => by
      simpa using hi n
  have h3 := heq (hψ.comp hχ) finite_empty (fun h hh hc hs ρ hρ hρs _ => h2 h hh hc hs ρ hρ hρs)
    (fun h hh t => by simp) (hconst hqi) hu (hhol _) hJ
  refine .inl fun w => ?_
  rw [← hu.2.1 ⟨I, by simp⟩ rfl, ← h3]
  rfl

/-- **A sequence that follows a disc in the mean** follows this disc alone: there are no other discs
and no whole pages. -/
theorem exists_forall_isLevelChain_of_followsMeans (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ x, d x ⬝ᵥ d x = 1) : ∃ Y : ℕ → Weight × PageFunction c, ∃ ε₁ > 0, ∀ ε < ε₁,
      (F 0).IsFine ε → ∀ D, ∃ R : ℕ → ℝ,
      ∀ (φ : ℕ → ℕ) (P : PathSequence o) (C : PageFunction c → ℝ)
        (x y : SymmetricProductSpace S g × ℕ)
        (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
        (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x.1 y.1 u),
        IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
        HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
          (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) ((y.2 : ℤ) - x.2) →
        StrictMono φ → P.direction = d → (∀ n, R (φ n) ≤ P.strength n) →
        IsPlugSequence (fun n => F (φ n)) (fun n => A (φ n)) D P →
        x.1 ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) →
        y.1 ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) → y.2 < T →
        (∀ n, ∀ᶠ t in atBot, IsNearLabel P (F 0) ε x.1 x.2 n t) →
        (∀ n, ∀ᶠ t in atTop, IsNearLabel P (F 0) ε y.1 y.2 n t) →
        (∀ i, TendstoUniformly (fun n τ => ∫ t, (Y i).1.1 t * (F (φ n)).curvature
            (fun x => (P.field n).vector (P.direction x) x) (Y i).2.1 (P.path n (t + τ)))
          (fun τ => ∫ t, (Y i).1.1 t * (C (Y i).2 - 4 * π * discMean u (Y i).2.1 (t + τ)))
          atTop) →
        ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
          ((∀ w, u w = y.1) ∧ x = y ∧
            ∀ᶠ n in atTop, ∀ t, IsNearLabel (P.comp hψ) (F 0) ε x.1 x.2 n t) ∨
          ∃ (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
            (hv : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x.1 y.1 v)
            (s : ℕ → ℝ) (s₀ : ℝ) (N : ℂ → S → ℕ∞),
            HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
              (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨v, hv⟩) ((y.2 : ℤ) - x.2) ∧
            Tendsto s atTop (𝓝 s₀) ∧
            (∀ r ∈ Icc (0 : ℝ) 1, ∀ t, stripForm v (r, t) = stripForm u (r, t + s₀)) ∧
            IsLevelChain (P.comp hψ) (F 0) ε (fun n (_ : Fin 1) => s n) ![x, y] (fun _ => N)
              fun _ => v := by
  obtain ⟨Y, ε₁, hε₁, h1⟩ := exists_forall_exists_eq_translate hD hF hA hd hd1
  refine ⟨Y, ε₁, hε₁, fun ε hε hfine D => ?_⟩
  obtain ⟨R, hR⟩ := h1 ε hε hfine D
  refine ⟨R, fun φ P C x y u hu hJ hn hφ hPd hPR hP hx hy hyT h₀ h₁ hf => ?_⟩
  obtain ⟨ψ, hψ, m, s, q, N, v, rfl, rfl, hc, hv, hvu⟩ :=
    hR φ P C x y u hu hJ hφ hPd hPR hP hx hy hyT h₀ h₁ hf
  have hz {a : Fin g → Circle → S} (ha : ∀ j, Disjoint (range (a j)) (c.symm '' closedBall 0 2))
      (j : Fin g) : c.symm 0 ∉ range (a j) := fun h => disjoint_left.1 (ha j) h ⟨0, by simp, rfl⟩
  have hk := hc.monotone_label
  have hlt (j : Fin m) (h : ∀ w, v j w = (q j.succ).1) : (q j.castSucc).2 < (q j.succ).2 := by
    simpa using action_lt_of_isLevel (hc.isLevel j) (hz hD.disjoint_lower) (hz hD.disjoint_upper)
      (hc.exists_ne_zero j) (f := fun _ => 0) fun _ _ => .inl h
  refine ⟨ψ, hψ, ?_⟩
  by_cases h0 : ∀ w, u w = (q (Fin.last m)).1
  · have h2 := eq_zero_of_forall_eq hu h0 (hz hD.disjoint_lower) (hz hD.disjoint_upper) hn
    have h3 : IsEmpty (Fin m) := ⟨fun j => by
      have h3 := hlt j ((hv j).elim id fun ⟨s₀, _, h⟩ w => by
        rw [← (hc.isLevel j).isWhitneyDisk.2.1 ⟨I, by simp⟩ rfl, h]
        exact (h0 _).trans (h0 _).symm)
      have h4 : (q 0).2 ≤ (q j.castSucc).2 := hk (Fin.zero_le _)
      have h5 : (q j.succ).2 ≤ (q (Fin.last m)).2 := hk (Fin.le_last _)
      omega⟩
    obtain rfl : m = 0 := Fintype.card_fin m ▸ Fintype.card_eq_zero_iff.2 h3
    obtain ⟨r, hr⟩ := hc.exists_isNearLabel
    exact .inl ⟨h0, rfl, hr.mono fun n hn t => hn 0 t (fun i => i.elim0) fun i => i.elim0⟩
  obtain ⟨j, s₀, hs, hj⟩ := hvu.resolve_left h0
  obtain ⟨h2, h3⟩ : ∃ h : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j))
      (q 0).1 (q (Fin.last m)).1 (v j), HasClassMultiplicity SymmetricProductSpace.mk
        (fun j => range (a j)) (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨v j, h⟩)
        ((q (Fin.last m)).2 - (q 0).2 : ℤ) := by
    rw [hj]
    exact ⟨hu.comp_diskTranslation _, (hu.whitneyClass_mk_comp_diskTranslation _).symm ▸ hn⟩
  have h4 := ((hc.isLevel j).add_le (hz hD.disjoint_lower) (hz hD.disjoint_upper) h2 h3).1
  have h5 (i : Fin m) : i = j := by
    have h5 : (q 0).2 ≤ (q j.castSucc).2 := hk (Fin.zero_le _)
    have h6 : (q j.succ).2 ≤ (q (Fin.last m)).2 := hk (Fin.le_last _)
    by_contra hi
    obtain hi | hi := lt_or_gt_of_ne hi
    · have h7 := hlt i ((hv i).resolve_right fun ⟨s₁, h7, _⟩ =>
        not_tendsto_nhds_of_tendsto_atTop (hc.tendsto_sub i j hi) _ (hs.sub h7))
      have h8 : (q 0).2 ≤ (q i.castSucc).2 := hk (Fin.zero_le _)
      have h9 : (q i.succ).2 ≤ (q j.castSucc).2 := hk (Fin.succ_le_castSucc_iff.2 hi)
      omega
    · have h7 := hlt i ((hv i).resolve_right fun ⟨s₁, h7, _⟩ =>
        not_tendsto_nhds_of_tendsto_atTop (hc.tendsto_sub j i hi) _ (h7.sub hs))
      have h8 : (q i.succ).2 ≤ (q (Fin.last m)).2 := hk (Fin.le_last _)
      have h9 : (q j.succ).2 ≤ (q i.castSucc).2 := hk (Fin.succ_le_castSucc_iff.2 hi)
      omega
  obtain rfl : m = 1 := by simpa using Fintype.card_eq_one_iff.2 ⟨j, h5⟩
  obtain rfl := h5 0
  refine .inr ⟨v 0, h2, fun n => s n 0, s₀, N 0, h3, hs, fun r hr t => ?_, ?_⟩
  · rw [hj, NICE.stripForm_translate s₀ u (show (r, t) ∈ strip from ⟨hr, trivial⟩)]
  have h6 (i : Fin 1) : 0 = i := Subsingleton.elim _ _
  rw [show ![q 0, q (Fin.last 1)] = q from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩),
    show (fun _ => N 0) = N from funext fun i => congrArg N (h6 i),
    show (fun _ => v 0) = v from funext fun i => congrArg v (h6 i),
    show (fun n _ => s n 0) = s from funext fun n => funext fun i => congrArg (s n) (h6 i)]
  exact hc

end SeibergWitten.HeegaardPlug
