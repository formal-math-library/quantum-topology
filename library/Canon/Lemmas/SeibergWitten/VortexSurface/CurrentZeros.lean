/-
The zeros of sections of the spinor line bundle with many sheets at the ends.
-/
import Canon.Lemmas.EmbeddedContact.Ends.HasDecay
import Canon.Lemmas.SeibergWitten.VortexLine.Cutoff
import Canon.Lemmas.SeibergWitten.VortexLine.TubePull
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentSection
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor

/-!
# Zeros of sections with polynomial ends

A section over the product of the line with a three-manifold has its zeros along a current, which at
the ends is given by the roots of polynomials in tubes. For large times the section is bounded below
off the tubes, and in the tubes its zeros are these roots. For bounded times there are no other
zeros near the multiple cores.

## Main results

* `SeibergWitten.VortexSurface.HasPolynomialEnd.exists_le_norm`,
  `SeibergWitten.VortexSurface.HasPolynomialEnd.eventually_eq_zero_iff`: large times.
* `SeibergWitten.VortexSurface.eventually_ne_zero_of_isMovingSectionAt`,
  `SeibergWitten.VortexSurface.eventually_exists_le_norm`: bounded times.
-/

open Complex EmbeddedContact.Ends Filter SeibergWitten.VortexLine Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- If the coefficients are small then the polynomials have the same zeros in the tube before and
after they are cut off. -/
theorem endPolynomial_eq_zero_iff_of_lt (T : LinearTube e) {m : ℕ} {c : Fin m → ℝ × ℝ → ℂ} {s : ℝ}
    {p : ℝ × ℂ} (hc : ∑ j, ‖c j (s, p.1)‖ * T.radius ^ (j : ℕ) < (T.radius / 6) ^ m)
    (hp : ‖p.2‖ < T.radius) :
    endPolynomial T c s p = 0 ↔ p.2 ^ m + ∑ j, c j (s, p.1) * p.2 ^ (j : ℕ) = 0 := by
  have hR := T.radius_pos
  have h1 {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
      (h : p.2 ^ m + θ • ∑ j, c j (s, p.1) * p.2 ^ (j : ℕ) = 0) : T.cutoff (2 * p.2) = 1 := by
    refine T.cutoff_eq_one ?_
    rw [norm_mul, Complex.norm_two]
    by_contra h2
    have h3 := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, norm_smul, norm_pow, Real.norm_of_nonneg hθ.1] at h3
    refine (pow_le_pow_left₀ (by positivity) (by linarith : T.radius / 6 ≤ ‖p.2‖) m).not_gt
      (lt_of_le_of_lt ?_ hc)
    refine h3.trans_le ((mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans
      (norm_sum_le_of_le _ fun j _ => ?_))
    rw [norm_mul, norm_pow]
    gcongr
  constructor <;> intro h
  · have h2 := h1 (T.cutoff_mem_Icc _) h
    rwa [endPolynomial, h2, one_smul] at h
  · rwa [endPolynomial, h1 (right_mem_Icc.2 zero_le_one) (by rwa [one_smul]), one_smul]

/-- For large times the polynomials have the same zeros in the tube before and after they are cut
off. -/
theorem eventually_endPolynomial_eq_zero_iff (T : LinearTube e) {m : ℕ} {c : Fin m → ℝ × ℝ → ℂ}
    (hc : ∀ j, ∃ δ > 0, HasDecay δ (c j)) : ∀ᶠ s in atTop, ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius →
      (endPolynomial T c s p = 0 ↔ p.2 ^ m + ∑ j, c j (s, p.1) * p.2 ^ (j : ℕ) = 0) := by
  have hR := T.radius_pos
  have h1 : Tendsto (fun z : ℝ × ℝ => ∑ j, ‖c j z‖ * T.radius ^ (j : ℕ))
      (comap Prod.fst atTop) (𝓝 0) := by
    have h2 := tendsto_finsetSum Finset.univ fun j _ => ((hc j).choose_spec.2.tendsto
      (hc j).choose_spec.1).norm.mul_const (T.radius ^ (j : ℕ))
    simpa using h2
  filter_upwards [eventually_comap.1
    (h1.eventually_lt_const (by positivity : 0 < (T.radius / 6) ^ m))] with s hs p hp
  exact endPolynomial_eq_zero_iff_of_lt _ (hs (s, p.1) rfl) hp

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
  {k m : ι → ℕ} {Z : Set (ℝ × Y)} {σ : ℝ → Y → ℍ[ℝ]} {ς : ℝ} {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ}
  {n : ι → ℤ} {x : Y → ℍ[ℝ]}

/-- Off the tubes the section is bounded below for large times. -/
theorem HasPolynomialEnd.exists_le_norm [CompactSpace Y]
    (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2)
    (h0 : ∀ p : ℝ × Y, σ p.1 p.2 = 0 → p ∈ Z ∨ ∃ i t, k i ≠ 0 ∧ p.2 = T i (t, 0))
    (hc : IsPolynomialEnd he u v T k Z ς c) (hx : HasPolynomialEnd T c n x fun s => σ (ς * s)) :
    ∃ b > 0, ∀ᶠ s in atTop, ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 2)) →
      b ≤ ‖σ (ς * s) y‖ := by
  obtain ⟨s, h1, h2⟩ := (hx.eventually_eq.and hc.eventually_notMem).exists
  have hR (i : ι) := (T i).radius_pos
  have hK : IsCompact {y | ∀ i, y ∉ (T i).image ((T i).radius / 2)} := by
    refine IsClosed.isCompact ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => ((T i).isOpen_image he (by linarith [hR i])).isClosed_compl
  have h3 : Continuous fun y => ‖σ (ς * s) y‖ :=
    (hσ.comp (by fun_prop : Continuous fun y : Y => (ς * s, y))).norm
  obtain ⟨b, hb, h4⟩ := hK.exists_forall_le' h3.continuousOn (a := 0) fun y hy =>
    norm_pos_iff.2 fun h => (h0 (ς * s, y) h).elim (h2 y hy) fun ⟨i, t, _, h5⟩ =>
      hy i ⟨(t, 0), by simpa using hR i, h5.symm⟩
  refine ⟨b, hb, ?_⟩
  filter_upwards [hx.eventually_eq] with s' h5 y hy
  rw [h5 y hy, ← h1 y hy]
  exact h4 y hy

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The zeros in the tubes for large times. -/
theorem HasPolynomialEnd.eventually_eq_zero_iff {i : ι} (hc : ∀ j, ∃ δ > 0, HasDecay δ (c i j))
    (hx : HasPolynomialEnd T c n x fun s => σ (ς * s)) : ∀ᶠ s in atTop, ∀ p : ℝ × ℂ,
      2 * ‖p.2‖ < (T i).radius → (σ (ς * s) (T i p) = 0 ↔
        p.2 ^ m i + ∑ j, c i j (s, p.1) * p.2 ^ (j : ℕ) = 0) := by
  filter_upwards [eventually_endPolynomial_eq_zero_iff (T i) hc, hx.eventually_eq_tube i]
    with s hs hs' p hp
  rw [hs' p (by linarith), ← hs p (by linarith [norm_nonneg p.2]), ← norm_eq_zero,
    norm_orbitSpinor, norm_eq_zero, mul_eq_zero, or_iff_right (exp_ne_zero _)]

/-- Near a core there are no other zeros, for bounded times. -/
theorem eventually_ne_zero_of_isMovingSectionAt {v : ℝ → Y → Fin 3 → ℝ} {i : ι}
    (hσ : ∀ t θ, IsMovingSectionAt he u T k Z v σ (t, T i (θ, 0))) (hi : k i ≠ 0) (b : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t θ : ℝ, |t| ≤ b → ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r → σ t (T i (θ, z)) ≠ 0 := by
  have hR := (T i).radius_pos
  have h1 := ((isCompact_Icc (a := -b) (b := b)).prod
    (isCompact_Icc (a := 0) (b := (T i).period))).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℂ)) (P := fun z x => z ≠ 0 → σ x.1 (T i (x.2, z)) ≠ 0) fun x _ => by
        obtain ⟨f, hf0, hf⟩ := (hσ x.1 x.2).exists_eq i x.2 hi rfl
        have h2 : Continuous fun y : ℂ × ℝ × ℝ => (y.2.1, y.2.2, y.1) := by fun_prop
        refine (h2.tendsto (0, x)).eventually (p := fun q => q.2.2 ≠ 0 →
          σ q.1 (T i q.2) ≠ 0) ?_
        filter_upwards [hf, hf.self_of_nhds.1.continuousAt.eventually_ne hf0] with q hq hq' hz
        rw [hq.2, ← norm_ne_zero_iff, norm_orbitSpinor, norm_ne_zero_iff]
        exact mul_ne_zero hq' (pow_ne_zero _ hz)
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr hR)] with r' hr' t θ ht z hz hzr
  have hzR : ‖z‖ < (T i).radius := hzr.trans_lt (hr'.2.trans_le (min_le_right _ _))
  have h3 : Function.Periodic (fun θ => T i (θ, z)) (T i).period := fun θ => by
    simpa using (T i).apply_add_int_mul (p := (θ, z)) 1 hzR
  obtain ⟨θ', hθ', h4⟩ := h3.exists_mem_Ico₀ (T i).period_pos θ
  rw [show T i (θ, z) = T i (θ', z) from h4]
  refine h2 (y := z) ?_ (t, θ') ⟨abs_le.1 ht, hθ'.1, hθ'.2.le⟩ hz
  rw [dist_zero_right]
  exact hzr.trans_lt (hr'.2.trans_le (min_le_left _ _))

/-- Near the cores, but off smaller tubes, the section is bounded below for bounded times. -/
theorem eventually_exists_le_norm [T2Space Y] [CompactSpace Y] [Finite ι] {v : ℝ → Y → Fin 3 → ℝ}
    (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2)
    (hσT : ∀ i t θ, k i ≠ 0 → IsMovingSectionAt he u T k Z v σ (t, T i (θ, 0))) (b : ℝ) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ r > 0, ∃ c > 0, ∀ i, k i ≠ 0 → ∀ t : ℝ, |t| ≤ b → ∀ p : ℝ × ℂ,
      r ≤ ‖p.2‖ → ‖p.2‖ ≤ R → c ≤ ‖σ t (T i p)‖ := by
  have h1 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ i, R < (T i).radius ∧ (k i ≠ 0 → ∀ t θ : ℝ, |t| ≤ b →
      ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ R → σ t (T i (θ, z)) ≠ 0) := by
    refine eventually_all.2 fun i => ?_
    have h2 : ∀ᶠ R in 𝓝[>] (0 : ℝ), R < (T i).radius :=
      eventually_of_mem (Ioo_mem_nhdsGT (T i).radius_pos) fun R hR => hR.2
    by_cases hi : k i = 0
    · filter_upwards [h2] with R hR using ⟨hR, fun h => (h hi).elim⟩
    · filter_upwards [h2, eventually_ne_zero_of_isMovingSectionAt (fun t θ => hσT i t θ hi) hi b]
        with R hR h3 using ⟨hR, fun _ => h3⟩
  filter_upwards [h1] with R hR r hr
  have h2 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i, k i ≠ 0 → ∀ t : ℝ, |t| ≤ b → ∀ p : ℝ × ℂ,
      r ≤ ‖p.2‖ → ‖p.2‖ ≤ R → c ≤ ‖σ t (T i p)‖ := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : k i = 0
    · exact .of_forall fun c h => (h hi).elim
    obtain hr' | hr' := lt_or_ge R r
    · exact .of_forall fun c _ t _ p h3 h4 => absurd (h3.trans h4) hr'.not_ge
    have hrT := hr'.trans (hR i).1.le
    have hK : IsCompact (Icc (-b) b ×ˢ (T i '' {p | ‖p.2‖ ≤ R} ∩ ((T i).image r)ᶜ)) :=
      isCompact_Icc.prod (((T i).isClosed_image_le (hR i).1).inter
        ((T i).isOpen_image he hrT).isClosed_compl).isCompact
    obtain ⟨c, hc, h3⟩ := hK.exists_forall_le' hσ.norm.continuousOn (a := 0) fun q hq => by
      obtain ⟨ht, ⟨p, hp, h4⟩, h5⟩ := hq
      rw [norm_pos_iff, ← h4]
      exact (hR i).2 hi q.1 p.1 (abs_le.2 ht) p.2 (norm_pos_iff.1
        (hr.trans_le (not_lt.1 fun h => h5 ⟨p, h, h4⟩))) hp
    filter_upwards [Ioo_mem_nhdsGT hc] with c' hc' _ t ht p hp hp'
    exact hc'.2.le.trans (h3 (t, T i p) ⟨abs_le.1 ht, ⟨p, hp', rfl⟩, fun h =>
      hp.not_gt (((T i).apply_mem_image (hp'.trans_lt (hR i).1) hrT).1 h)⟩)
  obtain ⟨c, hc, h0⟩ := (h2.and self_mem_nhdsWithin).exists
  exact ⟨c, h0, hc⟩

end SeibergWitten.VortexSurface
