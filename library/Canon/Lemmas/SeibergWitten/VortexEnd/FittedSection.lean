/-
Normal sections near a surface are given by polynomials in the tubes about closed orbits.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceSection
import Canon.Lemmas.SeibergWitten.VortexSurface.EndLog
import Canon.Lemmas.SeibergWitten.VortexSurface.Seam
import Canon.Lemmas.SeibergWitten.VortexSurface.SteadyEnds

/-!
# Normal sections fit to the tubes

A normal section of a surface, such as a current, that is a holomorphic multiple of a given section
where the ends with many sheets begin is given by the polynomials of the sheets in the tubes, up to
a phase and a factor.

## Main result

* `SeibergWitten.VortexEnd.IsSurfaceSection.exists_isFitted`
-/

open Complex Filter Manifold Polynomial SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- Sections in a tube that are given by polynomials and exponentials. -/
theorem isTubeSection_of_log {u : (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e}
    (hT : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → direction he u (T p) = ![-1, 0, 0]) {ν ς : ℝ} {m : ℕ}
    {a : Fin m → ℂ → ℂ} {R : Set (ℝ × ℝ × ℂ)} {σ : ℝ → Y → ℍ[ℝ]} {f : ℝ → Y → ℂ}
    (hf : HasBoundedDerivs e f) {n : ℤ} (h : ∀ s p, (s, p) ∈ R → ‖p.2‖ < T.radius ∧
      σ s (T p) = orbitSpinor (exp (f s (T p)) * (exp (2 * Real.pi * I * n * p.1 / T.period) *
        (exp (m * ν * p.1 * I) * (sheetPolynomial 1 a ⟨ς * s, ς * p.1⟩).eval
          (exp (-(ν * p.1 * I)) * p.2))))) :
    IsTubeSection he u T ν ς (2 * Real.pi * n / T.period + m * ν) a R σ (fun s y => (f s y).im)
      fun s y => Real.exp (f s y).re := by
  have h1 : HasBoundedDerivs e fun s y => (f s y).im := hf.comp he imCLM.contDiff
  have h2 : HasBoundedDerivs e fun s y => Real.exp (f s y).re := hf.comp he reCLM.contDiff.exp
  have hP : (T.period : ℂ) ≠ 0 := ofReal_ne_zero.2 T.period_pos.ne'
  obtain ⟨C, hC⟩ := hf.exists_norm_le []
  refine ⟨h1.contMDiff, h2.contMDiff, fun l => ?_, ⟨Real.exp (-C), Real.exp_pos _, fun t y =>
    Real.exp_le_exp.2 (abs_le.1 ((abs_re_le_norm _).trans (hC t y))).1⟩, ?_, fun s p hp => ?_⟩
  · obtain ⟨C, hC⟩ := h1.exists_norm_le l
    obtain ⟨D, hD⟩ := h2.exists_norm_le l
    exact ⟨max C D, fun t y =>
      ⟨(hC t y).trans (le_max_left _ _), (hD t y).trans (le_max_right _ _)⟩⟩
  · push_cast
    rw [add_mul, add_mul, exp_add, div_mul_cancel₀ _ hP,
      show 2 * Real.pi * n * I = n * (2 * Real.pi * I) by ring, exp_int_mul_two_pi_mul_I, one_mul]
  · obtain ⟨h3, h4⟩ := h s p hp
    have h5 : exp (f s (T p)) = exp ((f s (T p)).im * I) * Real.exp (f s (T p)).re := by
      rw [ofReal_exp, ← exp_add, add_comm, re_add_im]
    have h6 : exp ((2 * Real.pi * n / T.period + m * ν : ℝ) * p.1 * I) =
        exp (2 * Real.pi * I * n * p.1 / T.period) * exp (m * ν * p.1 * I) := by
      rw [← exp_add]
      congr 1
      push_cast
      ring
    rw [h4, hT p h3, smul_orbitSpinor, spinorSMul_orbitSpinor, h5, h6]
    congr 1
    ring

variable [T2Space Y] [CompactSpace Y] {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}
  {b₀ : Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]}

/-- At an end the section is given by the polynomials of the sheets. -/
private theorem exists_log_sheets (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hσ : IsSteady e σ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) (h : IsSheetedEnd T ν ς a σ) (i : ι)
    (hT : ∀ s p, ‖p.2‖ < (T i).radius →
      imQ ![1, 0, 0] * σ s (T i p) = σ s (T i p) * imQ ![-1, 0, 0])
    (h' : ∀ r < (T i).radius, ∃ c S : ℝ, 0 < c ∧ ∀ s p, S < |s| → (T i).radius / 2 ≤ ‖p.2‖ →
      ‖p.2‖ ≤ r → c ≤ ‖σ s (T i p)‖) :
    ∃ (n : ℤ) (f : ℝ → Y → ℂ) (S₀ ε : ℝ), 0 < ε ∧ HasBoundedDerivs e f ∧
      ∀ s (p : ℝ × ℂ), S₀ ≤ ς * s → ‖p.2‖ ≤ 3 / 4 * (T i).radius →
        (1 < m i → σ s (T i p) = orbitSpinor (exp (f s (T i p)) *
          (exp (2 * Real.pi * I * n * p.1 / (T i).period) * (exp (m i * ν i * p.1 * I) *
            (sheetPolynomial 1 (a i) ⟨ς * s, ς * p.1⟩).eval (exp (-(ν i * p.1 * I)) * p.2))))) ∧
        ((T i).radius / 8 ≤ ‖p.2‖ → ε ≤ ‖σ s (T i p)‖) := by
  obtain ⟨c, d, S₁, h⟩ := h
  obtain ⟨hc, ha, h⟩ := h i
  have h1 (s : ℝ) : ς * (ς * s) = s := by
    rcases hς with rfl | rfl <;> ring
  have h2 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      {f : ℝ → Y → W} (hf : HasBoundedDerivs e f) : HasBoundedDerivs e fun s => f (ς * s) := by
    rcases hς with rfl | rfl
    · simpa only [one_mul] using hf
    · simpa only [neg_one_mul] using hf.comp_neg he
  obtain ⟨x, hx⟩ : ∃ x, HasEnd e x fun s => σ (ς * s) := by
    obtain ⟨x, x', hx, hx'⟩ := hσ.exists_hasEnd he
    rcases hς with rfl | rfl
    · exact ⟨x', by simpa only [one_mul] using hx'⟩
    · exact ⟨x, by simpa only [neg_one_mul] using hx⟩
  obtain ⟨n, f, S₀, ε, hε, hf, h3⟩ := exists_log_end he (T i) hc (h2 hσ.toHasBoundedDerivs) hx
    (fun s => hT (ς * s)) (fun p hp hp' => by
      obtain ⟨b, S₂, hb, h'⟩ := h' _ hp'
      refine norm_pos_iff.1 (hb.trans_le (ge_of_tendsto (hx.tendsto (T i p)).norm ?_))
      filter_upwards [eventually_gt_atTop |S₂|] with s hs
      refine h' (ς * s) p ?_ hp le_rfl
      have h3 : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
      rw [abs_mul, h3, one_mul]
      exact (le_abs_self _).trans_lt (hs.trans_le (le_abs_self s))) h
  refine ⟨n, fun s => f (ς * s), max S₀ (S₁ + 1), ε, hε, h2 hf, fun s p hs hp => ?_⟩
  obtain ⟨h4, h5⟩ := h3 (ς * s) p ((le_max_left _ _).trans hs) hp
  rw [h1] at h4 h5
  refine ⟨fun hi => ?_, h5⟩
  rw [h4, (ha hi).eval_eq (ς * s) p.1 p.2 (by linarith [(le_max_right S₀ (S₁ + 1)).trans hs]),
    ← mul_assoc (exp (m i * ν i * p.1 * I)), ← exp_add, add_neg_cancel, exp_zero, one_mul]

variable [Finite ι] {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {V : Set Y} {Z : Set (ℝ × Y)}

/-- **The normal section fits to the tubes**: the phases. -/
theorem IsSurfaceSection.exists_isFitted (h : IsSurfaceSection he u v T k m m' ν V Z a a' σ)
    (hT : ∀ i t, (T i).IsAdapted he u (v t) b₀)
    (hVT : ∀ i, Disjoint V ((T i).image (T i).radius)) {V' : Set Y}
    (hV' : ∀ i, Disjoint V' ((T i).image (T i).radius)) (l : ℝ) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∃ ε > 0, ∀ {σ' P B : ℝ → Y → ℍ[ℝ]}
      {q : ℝ → Y → ℂ}, let Ω := simpleRegion T k m m' (S + l) r (2 / 5) \ {p | p.2 ∈ V'}
      IsPositiveMultiple Ω ε σ σ' → IsSeam he u Ω (seamRegion T k m m' S l r) ε σ σ' P B q →
      IsFitted he u T k m m' ν S l r a a' σ' P B := by
  have h0 (i : ι) (s : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) :
      imQ ![1, 0, 0] * σ s (T i p) = σ s (T i p) * imQ ![-1, 0, 0] := by
    have h0 := h.imQ_mul s (T i p)
    rwa [(hT i s).field_eq p hp, (hT i s).direction_eq p hp] at h0
  choose n₁ f₁ S₁ ε₁ hε₁ hf₁ h₁ using fun i =>
    exists_log_sheets he h.isSteady (.inr rfl) h.isSheetedEnd_left i (h0 i) (h.exists_le_norm i)
  choose n₂ f₂ S₂ ε₂ hε₂ hf₂ h₂ using fun i =>
    exists_log_sheets he h.isSteady (.inl rfl) h.isSheetedEnd_right i (h0 i) (h.exists_le_norm i)
  obtain ⟨S₀, hS₀⟩ := (eventually_all.2 fun i => (eventually_ge_atTop (S₁ i)).and
    (eventually_ge_atTop (S₂ i))).exists
  have hmin (g : ι → ℝ) (hg : ∀ i, 0 < g i) : ∃ r > 0, ∀ i, r ≤ g i := by
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r ≤ g i := eventually_all.2 fun i =>
      (eventually_le_nhds (hg i)).filter_mono nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and h).exists
  refine ⟨S₀, fun S hS => ?_⟩
  -- the cores
  have h₃ (i : ι) : ∃ (n : ℤ) (f : ℝ → Y → ℂ) (r : ℝ), 0 < r ∧ r < (T i).radius ∧
      HasBoundedDerivs e f ∧ (1 < k i → ∀ s (p : ℝ × ℂ), |s| ≤ S + l → ‖p.2‖ ≤ r →
        σ s (T i p) = orbitSpinor (exp (f s (T i p)) *
          (exp (2 * Real.pi * I * n * p.1 / (T i).period) * p.2 ^ k i))) := by
    by_cases hi : 1 < k i
    · obtain ⟨n, f, r, hr, hr', hf, h⟩ := exists_log_core (fun s t => h.isMovingSectionAt
        (s, T i (t, 0)) fun h => disjoint_left.1 (hVT i) h ⟨(t, 0), by simpa using (T i).radius_pos,
          rfl⟩) (by omega) (S + l)
      exact ⟨n, f, r, hr, hr', hf, fun _ => h⟩
    · exact ⟨0, fun _ _ => 0, (T i).radius / 2, half_pos (T i).radius_pos,
        half_lt_self (T i).radius_pos, hasBoundedDerivs_const he contMDiff_const,
        fun h => absurd h hi⟩
  choose n₃ f₃ r₃ hr₃ hr₃' hf₃ h₃ using h₃
  choose C hC using fun i => (hf₃ i).exists_norm_le []
  obtain ⟨r₀, hr₀, hr₀'⟩ := hmin (fun i => r₃ i / 4) fun i => by linarith [hr₃ i]
  refine ⟨r₀, hr₀, fun r hr hr' => ?_⟩
  obtain ⟨ε, hε, hε'⟩ := hmin (fun i => min (min (ε₁ i) (ε₂ i)) (Real.exp (-C i) * r ^ k i))
    fun i => lt_min (lt_min (hε₁ i) (hε₂ i)) (by positivity)
  refine ⟨ε, hε, fun {σ' P B q} hσ' hq => ?_⟩
  classical
  set Ω := simpleRegion T k m m' (S + l) r (2 / 5)
  have hΩ' (i : ι) {s : ℝ} {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius) (h : (s, T i p) ∈ Ω) :
      (s, T i p) ∈ Ω \ {p | p.2 ∈ V'} := ⟨h, fun h => disjoint_left.1 (hV' i) h ⟨p, hp, rfl⟩⟩
  -- where the section is large
  have h4 (i : ι) (s : ℝ) (p : ℝ × ℂ) (hs : 1 < m i ∧ s ≤ -S ∨ 1 < m' i ∧ S ≤ s)
      (hp : ‖p.2‖ ≤ 3 / 4 * (T i).radius) (hΩ : (s, T i p) ∈ Ω) :
      (s, T i p) ∈ seamRegion T k m m' S l r ∨ ε ≤ ‖σ s (T i p)‖ := by
    have hR := (T i).radius_pos
    rcases le_or_gt ‖p.2‖ ((T i).radius / 8) with h | h
    · have h4 : T i p ∈ (T i).image (2 / 5 * (T i).radius) :=
        ⟨p, show ‖p.2‖ < _ by linarith, rfl⟩
      obtain ⟨h5, h6, h7⟩ := hΩ i
      refine .inl ⟨i, p, rfl, h, fun hi => le_of_not_gt fun h8 => h5 hi ⟨p, h8, rfl⟩, hs.imp ?_ ?_⟩
      · exact fun hs => ⟨hs.1, le_of_not_gt fun h8 => h6 hs.1 (by linarith) h4, hs.2⟩
      · exact fun hs => ⟨hs.1, hs.2, le_of_not_gt fun h8 => h7 hs.1 h8 h4⟩
    · refine .inr ?_
      rcases hs with hs | hs
      · exact ((hε' i).trans ((min_le_left _ _).trans (min_le_left _ _))).trans
          ((h₁ i s p (by linarith [(hS₀ i).1]) hp).2 h.le)
      · exact ((hε' i).trans ((min_le_left _ _).trans (min_le_right _ _))).trans
          ((h₂ i s p (by linarith [(hS₀ i).2]) hp).2 h.le)
  have h5 (i : ι) (s : ℝ) (p : ℝ × ℂ) (hi : 1 < k i) (hs : |s| ≤ S + l) (hp : ‖p.2‖ ≤ 4 * r)
      (hΩ : (s, T i p) ∈ Ω) : ε ≤ ‖σ s (T i p)‖ := by
    have h5 : r ≤ ‖p.2‖ := le_of_not_gt fun h5 => (hΩ i).1 hi ⟨p, h5, rfl⟩
    rw [h₃ i hi s p hs (by linarith [hr₀' i]), norm_orbitSpinor, norm_mul, norm_mul, norm_phase,
      one_mul, norm_exp, norm_pow]
    refine ((hε' i).trans (min_le_right _ _)).trans (mul_le_mul (Real.exp_le_exp.2
      (abs_le.1 ((abs_re_le_norm _).trans (hC i s (T i p)))).1) ?_ (by positivity)
        (Real.exp_pos _).le)
    gcongr
  -- the multiple of the section
  set σ₀ : ℝ → Y → ℍ[ℝ] := fun s y => if (s, y) ∈ Ω then σ' s y else
    spinorSMul (direction he u y) (q s y) (σ s y)
  have h6 (i : ι) (s : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius)
      (h : (s, T i p) ∈ Ω → (s, T i p) ∈ seamRegion T k m m' S l r ∨ ε ≤ ‖σ s (T i p)‖) :
      σ₀ s (T i p) = spinorSMul (direction he u (T i p)) (q s (T i p)) (σ s (T i p)) := by
    by_cases h6 : (s, T i p) ∈ Ω
    · exact (if_pos h6).trans (hq.eq_smul s _ (hΩ' i hp h6) (h h6))
    · exact if_neg h6
  obtain ⟨d, hd, hd'⟩ := hq.exists_le_re
  have h7 := hasBoundedDerivs_log he ⟨hq.contMDiff, hq.exists_norm_le⟩ hd hd'
  have h8 (i : ι) (s : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) {w z : ℂ}
      (h : σ₀ s (T i p) = spinorSMul (direction he u (T i p)) (q s (T i p)) (σ s (T i p)))
      (h' : σ s (T i p) = orbitSpinor (exp w * z)) :
      σ₀ s (T i p) = orbitSpinor (exp (log (q s (T i p)) + w) * z) := by
    have h0 : q s (T i p) ≠ 0 := fun h0 => by
      have := hd' s (T i p)
      rw [h0, zero_re] at this
      linarith
    rw [h, h', (hT i 0).direction_eq p hp, spinorSMul_orbitSpinor, exp_add, exp_log h0, mul_assoc]
  have h9 {f : ℝ → Y → ℂ} (hf : HasBoundedDerivs e f) :
      HasBoundedDerivs e fun s y => log (q s y) + f s y :=
    (h7.prodMk he hf).comp he (Φ := fun p => p.1 + p.2) (contDiff_fst.add contDiff_snd)
  refine ⟨?_, σ₀, fun p hp => if_pos hp, fun i => ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩⟩
  · obtain ⟨D, d', hd', h9⟩ := hσ'
    refine ⟨d' * ε, by positivity, fun i s p hs hp hΩ => ?_⟩
    have h10 := hΩ' i (by linarith [(T i).radius_pos]) hΩ
    refine (h4 i s p hs hp hΩ).symm.imp (fun h => ?_) fun h =>
      ⟨hq.pathDirac_eq_zero s _ h10 h, hq.eq_zero s _ h10 h⟩
    obtain ⟨f, hf, -, -, -, h10⟩ := h9 _ h10
    rw [h10 h, norm_smul]
    exact mul_le_mul (hf.trans (Real.le_norm_self f)) h hε.le (norm_nonneg f)
  · exact ⟨_, _, _, isTubeSection_of_log (hT i 0).direction_eq (h9 (hf₁ i)) fun s p hp =>
      have h10 : ‖p.2‖ < (T i).radius := by linarith [(T i).radius_pos, hp.2.1]
      ⟨h10, h8 i s p h10 (h6 i s p h10 (h4 i s p (.inl ⟨hi, hp.1⟩) hp.2.1))
        ((h₁ i s p (by linarith [(hS₀ i).1, hp.1]) hp.2.1).1 hi)⟩⟩
  · exact ⟨_, _, _, isTubeSection_of_log (hT i 0).direction_eq (h9 (hf₂ i)) fun s p hp =>
      have h10 : ‖p.2‖ < (T i).radius := by linarith [(T i).radius_pos, hp.2.1]
      ⟨h10, h8 i s p h10 (h6 i s p h10 (h4 i s p (.inr ⟨hi, hp.1⟩) hp.2.1))
        ((h₂ i s p (by linarith [(hS₀ i).2, hp.1]) hp.2.1).1 hi)⟩⟩
  · refine ⟨_, _, _, isTubeSection_of_log (hT i 0).direction_eq (h9 (hf₃ i)) (n := n₃ i)
      fun s p hp => ?_⟩
    have h10 : ‖p.2‖ < (T i).radius := by linarith [hr₃' i, hr₀' i, hp.2]
    refine ⟨h10, ?_⟩
    rw [h8 i s p h10 (h6 i s p h10 fun hΩ => .inr (h5 i s p hi hp.1 hp.2 hΩ))
      (h₃ i hi s p hp.1 (by linarith [hr₀' i, hp.2]))]
    congr 3
    simp only [sheetPolynomial, ofReal_one, Pi.zero_apply, mul_zero, C_0, sub_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, eval_pow, eval_X, mul_pow]
    rw [← mul_assoc, ← exp_nat_mul, ← exp_add]
    ring_nf
    simp

end SeibergWitten.VortexEnd
