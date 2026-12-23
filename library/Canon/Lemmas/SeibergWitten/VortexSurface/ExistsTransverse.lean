/-
Sections with zeros along surfaces can be made transverse.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceSection
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionNormalForm
import Canon.Lemmas.SeibergWitten.VortexSurface.SimpleZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.SteadyChange

/-!
# Transverse sections of surfaces

The section of a surface is changed to a section with transverse zeros. Near a closed orbit with
multiplicity `k ≥ 2` the factor `z ^ k` is replaced by a function with simple zeros. Near an end
with at least two sheets in the tube about a closed orbit the section is made constant in time.

## Main result

* `SeibergWitten.VortexEnd.IsSurfaceSection.exists_isTransverseSection`
-/

open Complex EmbeddedContact.Ends Filter Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

open VortexLine VortexSurface

/-- A clock that stops soon after the time `S` if `P'` holds, and that is at rest before the time
`-S` if `P` holds. -/
private theorem exists_clock {S : ℝ} (hS : 0 < S) (P P' : Prop) : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧
    (∀ s, (P → -S ≤ s) → (P' → s ≤ S) → τ s = s) ∧
    (P → ∀ s ≤ -S, -(S + 1) ≤ τ s ∧ τ s ≤ -S) ∧ (P' → ∀ s ≥ S, S ≤ τ s ∧ τ s ≤ S + 1) ∧
    (P → ∀ s ≤ -(S + 1), τ s = -(S + 1)) ∧ (P' → ∀ s ≥ S + 1, τ s = S + 1) := by
  classical
  set g : ℝ → ℝ := fun s => s + Real.smoothTransition (s - S) * (S + 1 - s) with hg
  have hg1 : ContDiff ℝ ∞ g := contDiff_id.add
    ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (contDiff_const.sub contDiff_id))
  have hg2 (s : ℝ) (hs : s ≤ S) : g s = s := by
    simp only [hg, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs), zero_mul, add_zero]
  have hg3 (s : ℝ) (hs : S + 1 ≤ s) : g s = S + 1 := by
    simp only [hg, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s - S)]
    ring
  have hg4 (s : ℝ) (hs : S ≤ s) : S ≤ g s ∧ g s ≤ S + 1 := by
    rcases le_total (S + 1) s with h | h
    · rw [hg3 s h]
      constructor <;> linarith
    · have h1 := Real.smoothTransition.nonneg (s - S)
      have h2 := Real.smoothTransition.le_one (s - S)
      simp only [hg]
      constructor <;> nlinarith
  have hg5 (s : ℝ) (hs : -S ≤ s) : -g (-s) = s := by rw [hg2 _ (by linarith), neg_neg]
  have hg6 (s : ℝ) (hs : s ≤ -S) : -(S + 1) ≤ -g (-s) ∧ -g (-s) ≤ -S := by
    have := hg4 (-s) (by linarith)
    constructor <;> linarith
  have hg7 (s : ℝ) (hs : s ≤ -(S + 1)) : -g (-s) = -(S + 1) := by rw [hg3 _ (by linarith)]
  by_cases hP : P <;> by_cases hP' : P' <;> simp only [hP, hP', true_imp_iff, false_imp_iff]
  · refine ⟨fun s => g (-g (-s)), hg1.comp (hg1.comp contDiff_neg).neg, fun s hs hs' => ?_,
      fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩ <;> beta_reduce
    · rw [hg5 s hs, hg2 s hs']
    · rw [hg2 _ (by linarith [hg6 s hs])]
      exact hg6 s hs
    · rw [hg5 s (by linarith)]
      exact hg4 s hs
    · rw [hg7 s hs, hg2 _ (by linarith)]
    · rw [hg5 s (by linarith), hg3 s hs]
  · exact ⟨fun s => -g (-s), (hg1.comp contDiff_neg).neg, hg5, hg6, trivial, hg7,
      trivial⟩
  · exact ⟨g, hg1, hg2, trivial, hg4, trivial, hg3⟩
  · exact ⟨id, contDiff_id, by simp⟩

/-- The power `z ^ k` has small deformations with simple zeros. -/
private theorem exists_simple_power (k : ℕ) {r : ℝ} (hr : 0 < r) : ∃ Q : ℂ → ℂ, ContDiff ℝ ∞ Q ∧
    (∀ z, (1 < k → r ≤ ‖z‖) → Q z = z ^ k) ∧ ∀ z, Q z = 0 → (1 < k → ‖z‖ < r) ∧ k ≠ 0 ∧
      (k = 1 → z = 0) ∧ ∃ b ≠ 0, HasDerivAt Q b z := by
  rcases lt_or_ge 1 k with hk | hk
  · set χ : ContDiffBump (0 : ℂ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    set a : ℂ := (r / 4 : ℝ) ^ k with ha
    have ha' : ‖a‖ = (r / 4) ^ k := by
      rw [ha, norm_pow, norm_real, Real.norm_of_nonneg (by linarith)]
    refine ⟨fun z => z ^ k - χ z • a, (contDiff_id.pow k).sub (χ.contDiff.smul contDiff_const),
      fun z hz => ?_, fun z hz => ?_⟩ <;> beta_reduce at hz ⊢
    · rw [χ.zero_of_le_dist (by simpa using hz hk), zero_smul, sub_zero]
    · have h1 : ‖z‖ ≤ r / 4 := by
        refine le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by linarith) ?_
        rw [← norm_pow, sub_eq_zero.1 hz, norm_smul, ha', Real.norm_of_nonneg χ.nonneg]
        exact mul_le_of_le_one_left (by positivity) χ.le_one
      have h2 : (fun z => z ^ k - χ z • a) =ᶠ[𝓝 z] fun z => z ^ k - a := by
        filter_upwards [continuous_norm.continuousAt.eventually_lt_const
          (by linarith : ‖z‖ < r / 2)] with w hw
        rw [χ.one_of_mem_closedBall (by simpa using hw.le), one_smul]
      have h3 : z ≠ 0 := by
        rintro rfl
        have h4 : 0 ^ k - a = 0 := h2.self_of_nhds.symm.trans hz
        rw [zero_pow (by omega), zero_sub, neg_eq_zero, ← norm_eq_zero, ha'] at h4
        exact (by positivity : (r / 4) ^ k ≠ 0) h4
      exact ⟨fun _ => by linarith, by omega, by omega, k * z ^ (k - 1), mul_ne_zero
        (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ h3),
        ((hasDerivAt_pow k z).sub_const a).congr_of_eventuallyEq h2⟩
  · refine ⟨fun z => z ^ k, contDiff_id.pow k, fun z _ => rfl, fun z hz => ?_⟩
    obtain ⟨h1, h2⟩ := pow_eq_zero_iff'.1 hz
    obtain rfl : k = 1 := by omega
    exact ⟨by simp, h2, fun _ => h1, 1, one_ne_zero, by simpa using hasDerivAt_id' z⟩

/-- A periodic function that has no zeros on the core of a tube has none near it, for a bounded
time. -/
private theorem exists_forall_ne_zero {F : ℝ × ℝ × ℂ → ℂ} {l : ℝ} (hl : 0 < l)
    (hF : ∀ s t z, F (s, t + l, z) = F (s, t, z)) (hF' : ∀ s t, ContinuousAt F (s, t, 0))
    (h0 : ∀ s t, F (s, t, 0) ≠ 0) (A : ℝ) :
    ∃ r > 0, ∀ s t z, -A ≤ s → s ≤ A → ‖z‖ < r → F (s, t, z) ≠ 0 := by
  have h1 := ((isCompact_Icc (a := -A) (b := A)).prod (isCompact_Icc (a := 0)
    (b := l))).eventually_forall_of_forall_eventually (x₀ := (0 : ℂ))
    (P := fun z x => F (x.1, x.2, z) ≠ 0) fun x _ =>
      (ContinuousAt.comp (g := F) (f := fun q : ℂ × ℝ × ℝ => (q.2.1, q.2.2, q.1)) (x := (0, x))
        (hF' x.1 x.2) (by fun_prop)).eventually_ne (h0 x.1 x.2)
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨r, hr, fun s t z hs hs' hz => ?_⟩
  obtain ⟨t', ht', h3⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t => F (s, t, z))
    (fun t => hF s t z) hl t
  rw [h3]
  exact h2 (by simpa using hz) (s, t') ⟨⟨hs, hs'⟩, ht'.1, ht'.2.le⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Polynomials of degree at most one have no multiple zeros at the core. -/
private theorem one_lt_of_endPolynomial_eq {T : LinearTube e} {m k : ℕ} {c : Fin m → ℝ × ℝ → ℂ}
    {s t : ℝ} (hk : 1 < k) {G : ℂ → ℂ} (hG : ContinuousAt G 0) {a : ℂ} (ha : a ≠ 0)
    (h : ∀ᶠ z in 𝓝 0, G z * z ^ k = a * endPolynomial T c s (t, z)) : 1 < m := by
  by_contra hm
  have h0 := h.self_of_nhds
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · exact ha (by simpa [endPolynomial] using h0.symm)
  · have h1 : c 0 (s, t) = 0 := by
      have h2 : T.cutoff 0 = 1 := T.cutoff_eq_one (by
        rw [norm_zero]
        linarith [T.radius_pos])
      simpa [endPolynomial, ha, h2] using h0
    have h2 : Tendsto (fun z => G z * z ^ (k + 1)) (𝓝[≠] 0) (𝓝 (G 0 * 0 ^ (k + 1))) :=
      (hG.mul (continuousAt_id.pow (k + 1))).tendsto.mono_left nhdsWithin_le_nhds
    refine ha (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (by simpa using h2))
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz0
    refine mul_right_cancel₀ (b := z) hz0 ?_
    rw [mul_assoc, ← pow_succ, hz]
    simp [endPolynomial, h1]

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
  {k : ι → ℕ} {C : Set (ℝ × Y)} {σ : ℝ → Y → ℍ[ℝ]}

/-- In a tube the field does not change. -/
private theorem isSectionAt_of_moving {i : ι} (hT : ∀ t p, ‖p.2‖ < (T i).radius →
      v t (T i p) = ![1, 0, 0] ∧ direction he u (T i p) = ![-1, 0, 0]) {s : ℝ} {p : ℝ × ℂ}
    (hp : ‖p.2‖ < (T i).radius) (h : IsMovingSectionAt he u T k C v σ (s, T i p)) :
    IsSectionAt he u (fun _ => ![1, 0, 0]) T k C σ (s, T i p) := by
  have h1 : ∀ᶠ q : ℝ × Y in 𝓝 (s, T i p), v q.1 q.2 = ![1, 0, 0] := by
    filter_upwards [continuousAt_snd.eventually (((T i).isOpen_image he le_rfl).mem_nhds
      ⟨p, hp, rfl⟩)] with q ⟨p', hp', hq⟩
    rw [← hq, (hT q.1 p' hp').1]
  exact h.congr_field (h1.mono fun q hq => ⟨hq.symm, .rfl⟩)

/-- Where many sheets end, the zeros are simple for large times, and near the boundaries of the
tubes the section is constant in time. -/
private theorem eventually_forall_end [Finite ι]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hσ : ∀ i s p, ‖p.2‖ < (T i).radius → (s, T i p) ∈ C → ∃ h, pathDeriv e σ s (T i p) h ≠ 0)
    (hk : ∀ p ∈ C, ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) {F : ι → ℝ × ℝ × ℂ → ℂ}
    (hF : ∀ i, ∀ x : ℝ × ℝ × ℂ, ‖x.2.2‖ < (T i).radius → ContDiffAt ℝ ∞ (F i) x ∧
      σ x.1 (T i x.2) = orbitSpinor (F i x * x.2.2 ^ k i) ∧ (F i x = 0 ↔ (x.1, T i x.2) ∈ C))
    {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {m : ι → ℕ} {ν : ι → ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
    (h : IsSheetedEnd T ν ς a σ) :
    (∀ i, 1 < k i → 1 < m i) ∧ ∃ d : ι → ℤ, ∀ᶠ s in atTop, ∀ i,
      (1 < m i → ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius / 2 → F i (ς * s, p) = 0 →
        ∃ b ≠ 0, HasDerivAt (fun z => F i (ς * s, p.1, z)) b p.2) ∧
      ∀ p : ℝ × ℂ, (T i).radius / 3 ≤ ‖p.2‖ → ‖p.2‖ < (T i).radius / 2 → σ (ς * s) (T i p) =
        orbitSpinor (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * p.2 ^ m i) := by
  obtain ⟨c, d, S, h⟩ := h
  have hr (i : ι) := (T i).radius_pos
  refine ⟨fun i hi => ?_, d, eventually_all.2 fun i => .and ?_ ?_⟩
  · refine one_lt_of_endPolynomial_eq (T := T i) (c := c i) (s := S + 1) (t := 0) hi
      (G := fun z => F i (ς * (S + 1), 0, z)) ?_
      (exp_ne_zero (2 * Real.pi * I * d i * (0 : ℝ) / (T i).period)) ?_
    · exact ContinuousAt.comp (g := F i) (hF i _ (by simpa using hr i)).1.continuousAt (by fun_prop)
    · filter_upwards [continuous_norm.continuousAt.eventually_lt_const (by simpa using hr i :
        ‖(0 : ℂ)‖ < (T i).radius / 2)] with z hz
      exact orbitSpinor_injective ((hF i (ς * (S + 1), 0, z)
        (hz.trans (by linarith [hr i]))).2.1.symm.trans
          ((h i).2.2 (S + 1) (0, z) (lt_add_one S) hz))
  · by_cases hi : 1 < m i
    · refine (eventually_exists_hasDerivAt he (hσ i) (fun s t hi h => hk _ h i t hi rfl) hς (h i).1
        (d := d i) ?_ ((h i).2.1 hi) (hF i)).mono fun s hs _ => hs
      filter_upwards [eventually_gt_atTop S] with s hs p hp using (h i).2.2 s p hs hp
    · exact .of_forall fun s h => absurd h hi
  · filter_upwards [eventually_gt_atTop S] with s hs p hp hp'
    rw [(h i).2.2 s p hs hp', endPolynomial_eq_pow _ _ _ hp]

/-- Where at most one sheet ends, the zeros are uniformly transverse for large times. -/
private theorem exists_le_of_simple (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    {T : LinearTube e} {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {m : ℕ} (hm : m ≤ 1) {c : Fin m → ℝ × ℝ → ℂ}
    (hc : ∀ j, ∃ δ > 0, HasDecay δ (c j)) {d : ℤ} {S : ℝ}
    (h : ∀ s p, S < s → ‖p.2‖ < T.radius / 2 → σ (ς * s) (T p) =
      orbitSpinor (exp (2 * Real.pi * I * d * p.1 / T.period) * endPolynomial T c s p)) :
    ∃ c > 0, ∀ᶠ s in atTop, ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius / 2 → ‖σ (ς * s) (T p)‖ < c → ∀ w : ℍ[ℝ],
      imQ ![1, 0, 0] * w = w * imQ ![-1, 0, 0] →
        c * ‖w‖ ≤ ‖normalVector e σ (ς * s) (T p) w‖ := by
  have hr := T.radius_pos
  have hςς (s : ℝ) : ς * (ς * s) = s := by rcases hς with rfl | rfl <;> ring
  have hphase (t : ℝ) : ‖exp (2 * Real.pi * I * d * t / T.period)‖ = 1 := by
    rw [show 2 * Real.pi * I * d * t / T.period = (2 * Real.pi * d * t / T.period : ℝ) * I by
      push_cast
      ring, norm_exp_ofReal_mul_I]
  have h1 : Tendsto (fun x => ∑ j, ‖c j x‖) (comap Prod.fst atTop) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ =>
      ((hc j).choose_spec.2.tendsto (hc j).choose_spec.1).norm
  refine ⟨min 1 (T.radius / 12), lt_min one_pos (by linarith), ?_⟩
  filter_upwards [eventually_gt_atTop S, eventually_comap.1 (h1.eventually_lt_const
    (by linarith : 0 < T.radius / 12))] with s hs hs' p hp hσp w hw
  have h2 : ‖σ (ς * s) (T p)‖ = ‖endPolynomial T c s p‖ := by
    rw [h s p hs hp, norm_orbitSpinor, norm_mul, hphase, one_mul]
  obtain ⟨h3, h4⟩ := lt_min_iff.1 (h2.symm.trans_lt hσp)
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · simp [endPolynomial] at h3
  have h5 (s : ℝ) (p : ℝ × ℂ) :
      endPolynomial T c s p = p.2 + T.cutoff (2 * p.2) • c 0 (s, p.1) := by
    simp [endPolynomial]
  have h6 : ‖p.2‖ < T.radius / 6 := by
    have h7 : ‖c 0 (s, p.1)‖ < T.radius / 12 := by simpa using hs' (s, p.1) rfl
    rw [h5] at h4
    have h8 : ‖T.cutoff (2 * p.2) • c 0 (s, p.1)‖ ≤ ‖c 0 (s, p.1)‖ := by
      rw [norm_smul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_of_nonneg (T.cutoff_mem_Icc _).1]
      exact (T.cutoff_mem_Icc _).2
    linarith [norm_sub_le_norm_add p.2 (T.cutoff (2 * p.2) • c 0 (s, p.1))]
  have hp' : ‖p.2‖ < T.radius := by linarith
  have h7 : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (ς * s, p), σ x.1 (T x.2) =
      orbitSpinor (firstValue (σ x.1 (T x.2))) := by
    filter_upwards [(continuous_const.mul continuous_fst).continuousAt.eventually_const_lt
      (show S < ς * (ς * s, p).1 by rwa [hςς]), (continuous_snd.comp
      continuous_snd).norm.continuousAt.eventually_lt_const (show ‖(ς * s, p).2.2‖ < _ from hp)]
      with x hx hx'
    have h8 := h (ς * x.1) x.2 hx hx'
    rw [hςς] at h8
    rw [h8, orbitSpinor_firstValue (imQ_mul_orbitSpinor _)]
  have h8 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℂ => σ x.1 (T x.2)) (ς * s, p) :=
    (ContMDiffAt.comp (g := fun q : ℝ × Y => σ q.1 q.2) (ς * s, p) hσ.contMDiffAt
      (contMDiffAt_tube T hp')).contDiffAt
  have h9 := norm_mul_norm_le_norm_normalVector (he := he) (q := (ς * s, p)) hp'
    (g := fun x => firstValue (σ x.1 (T x.2)))
    ((firstValue.contDiff.contDiffAt.comp _ h8).differentiableAt (by simp)) h7
    (b := exp (2 * Real.pi * I * d * p.1 / T.period)) (by
      refine HasDerivAt.congr_of_eventuallyEq (f := fun z =>
        exp (2 * Real.pi * I * d * p.1 / T.period) * (z + c 0 (s, p.1))) ?_ ?_
      · simpa using ((hasDerivAt_id p.2).add_const (c 0 (s, p.1))).const_mul
          (exp (2 * Real.pi * I * d * p.1 / T.period))
      · filter_upwards [continuous_norm.continuousAt.eventually_lt_const h6] with z hz
        refine orbitSpinor_injective ?_
        have h9 := h s (p.1, z) hs (by linarith : ‖z‖ < T.radius / 2)
        rw [h9, orbitSpinor_firstValue (imQ_mul_orbitSpinor _), h5, T.cutoff_eq_one (by
          rw [norm_mul, Complex.norm_two]
          linarith), one_smul]) (firstValue w)
  rw [hphase, one_mul, orbitSpinor_firstValue hw] at h9
  have h10 : ‖firstValue w‖ = ‖w‖ := by rw [← norm_orbitSpinor, orbitSpinor_firstValue hw]
  rw [h10] at h9
  exact (mul_le_of_le_one_left (norm_nonneg w) (min_le_left _ _)).trans h9

/-- The section is changed in the tubes: the factors `z ^ k i` are replaced by the functions `Q i`,
and the time by `τ i`. -/
private theorem exists_section_of_tubes [T2Space Y] [Finite ι]
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hT : ∀ i t p, ‖p.2‖ < (T i).radius →
      v t (T i p) = ![1, 0, 0] ∧ direction he u (T i p) = ![-1, 0, 0])
    (hC : ∀ i s p, ‖p.2‖ < (T i).radius → (s, T i p) ∈ C →
      IsTransverseAt he u (fun _ => ![1, 0, 0]) σ (s, T i p)) {F : ι → ℝ × ℝ × ℂ → ℂ}
    (hF : ∀ i s t z, F i (s, t + (T i).period, z) = F i (s, t, z))
    (hF' : ∀ i, ∀ x : ℝ × ℝ × ℂ, ‖x.2.2‖ < (T i).radius → ContDiffAt ℝ ∞ (F i) x ∧
      σ x.1 (T i x.2) = orbitSpinor (F i x * x.2.2 ^ k i) ∧ (F i x = 0 ↔ (x.1, T i x.2) ∈ C))
    {τ : ι → ℝ → ℝ} (hτ : ∀ i, ContDiff ℝ ∞ (τ i)) {Q : ι → ℂ → ℂ} (hQ : ∀ i, ContDiff ℝ ∞ (Q i))
    (hQ' : ∀ i z, Q i z = 0 → ∃ b ≠ 0, HasDerivAt (Q i) b z)
    (h1 : ∀ i s p, (T i).radius / 3 ≤ ‖p.2‖ → ‖p.2‖ < (T i).radius / 2 →
      orbitSpinor (F i (τ i s, p) * Q i p.2) = σ s (T i p))
    (h2 : ∀ i s p, ‖p.2‖ < (T i).radius / 2 → F i (τ i s, p) = 0 → Q i p.2 ≠ 0 ∧
      ((∃ b ≠ 0, HasDerivAt (fun z => F i (τ i s, p.1, z)) b p.2) ∨
        ∀ᶠ x in 𝓝 (s, p), τ i x.1 = x.1 ∧ Q i x.2.2 = x.2.2 ^ k i)) :
    ∃ σ' : ℝ → Y → ℍ[ℝ], ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => σ' p.1 p.2) ∧
      (∀ s y, imQ (v s y) * σ' s y = σ' s y * imQ (direction he u y)) ∧
      (∀ i s p, ‖p.2‖ < (T i).radius / 2 →
        σ' s (T i p) = orbitSpinor (F i (τ i s, p) * Q i p.2) ∧
        (σ' s (T i p) = 0 → IsTransverseAt he u (fun _ => ![1, 0, 0]) σ' (s, T i p))) ∧
      ∀ s y, (∀ i, y ∉ T i '' {p | ‖p.2‖ ≤ (T i).radius / 3}) → σ' s y = σ s y := by
  have hr (i : ι) := (T i).radius_pos
  choose σ' h3 h4 using fun s => exists_eq_tube hd (r := fun i => (T i).radius / 2)
    (fun i => by linarith [hr i]) (f := fun i p => orbitSpinor (F i (τ i s, p) * Q i p.2))
    (fun i t z => by rw [hF]) (σ s)
  -- off smaller tubes nothing changes
  have h5 (s : ℝ) (y : Y) (hy : ∀ i, y ∉ T i '' {p | ‖p.2‖ ≤ (T i).radius / 3}) :
      σ' s y = σ s y := by
    by_cases h : ∃ i, y ∈ (T i).image ((T i).radius / 2)
    · obtain ⟨i, p, hp, rfl⟩ := h
      rw [h3 s i p hp, h1 i s p (le_of_lt (not_le.1 fun h => hy i ⟨p, h, rfl⟩)) hp]
    · exact h4 s y (not_exists.1 h)
  -- the section in the tubes
  set G : ι → ℝ × ℝ × ℂ → ℂ := fun i x => F i (τ i x.1, x.2) * Q i x.2.2 with hG
  have h7 (i : ι) (x : ℝ × ℝ × ℂ) (hx : ‖x.2.2‖ < (T i).radius / 2) :
      ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℂ => F i (τ i x.1, x.2)) x ∧
        ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℂ => Q i x.2.2) x ∧
        ∀ᶠ y in 𝓝 x, ‖y.2.2‖ < (T i).radius ∧ σ' y.1 (T i y.2) = orbitSpinor (G i y) := by
    refine ⟨ContDiffAt.comp (g := F i) x
      (hF' i (τ i x.1, x.2) (hx.trans (by linarith [hr i]))).1
      (((hτ i).comp contDiff_fst).prodMk contDiff_snd).contDiffAt,
      ((hQ i).comp (contDiff_snd.comp contDiff_snd)).contDiffAt, ?_⟩
    filter_upwards [(continuous_snd.comp continuous_snd).norm.continuousAt.eventually_lt_const hx]
      with y hy using ⟨lt_trans hy (by linarith [hr i]), h3 y.1 i y.2 hy⟩
  refine ⟨σ', fun p => ?_, fun s y => ?_, fun i s p hp => ⟨h3 s i p hp, fun hp0 => ?_⟩, h5⟩
  · obtain ⟨s, y⟩ := p
    by_cases h : ∃ i, y ∈ (T i).image ((T i).radius / 2)
    · obtain ⟨i, p, hp, rfl⟩ := h
      obtain ⟨h8, h9, h10⟩ := h7 i (s, p) hp
      exact contMDiffAt_path_of_tube (he := he) (T i) (q := (s, p)) h10.self_of_nhds.1
        ((contDiff_orbitSpinor.contDiffAt.comp _ (h8.mul h9)).congr_of_eventuallyEq
          (h10.mono fun _ h => h.2))
    · have h8 (i : ι) : ∀ᶠ y' in 𝓝 y, y' ∉ T i '' {p | ‖p.2‖ ≤ (T i).radius / 3} :=
        ((T i).isClosed_image_le (by linarith [hr i])).isOpen_compl.mem_nhds fun ⟨q, hq, h'⟩ =>
          h ⟨i, q, lt_of_le_of_lt hq (show (T i).radius / 3 < (T i).radius / 2 by linarith [hr i]),
            h'⟩
      refine (hσ (s, y)).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (eventually_all.2 h8)] with q hq using h5 _ _ hq
  · by_cases h : ∃ i, y ∈ (T i).image ((T i).radius / 2)
    · obtain ⟨i, p, hp, rfl⟩ := h
      have hp' : ‖p.2‖ < (T i).radius := lt_trans hp (by linarith [hr i])
      rw [h3 s i p hp, (hT i s p hp').1, (hT i s p hp').2, imQ_mul_orbitSpinor]
    · rw [h4 s y (not_exists.1 h), hσv]
  · have hR : ‖p.2‖ < (T i).radius := lt_trans hp (by linarith [hr i])
    obtain ⟨h8, h9, h10⟩ := h7 i (s, p) hp
    have h11 := (h8.mul h9).differentiableAt (by simp)
    by_cases hF0 : F i (τ i s, p) = 0
    · obtain ⟨hQ0, ⟨b, hb, h12⟩ | h12⟩ := h2 i s p hp hF0
      · refine isTransverseAt_of_tube (q := (s, p)) hR ⟨rfl, (hT i s p hR).2⟩ h11
          (h10.mono fun _ h => h.2) (mul_ne_zero hQ0 hb) ?_
        simpa only [mul_comm] using hasDerivAt_disc_mul (h9.differentiableAt (by simp))
          (h8.differentiableAt (by simp)) hF0 h12
      · have h13 := ((hF' i (τ i s, p) hR).2.2).1 hF0
        rw [h12.self_of_nhds.1] at h13
        refine (hC i s p hR h13).congr ?_
        filter_upwards [eventually_exists_tube (he := he) (T i) hR (h10.and h12)]
          with ⟨t, y⟩ ⟨q, ⟨h14, h15⟩, _, h16⟩
        subst h16
        exact h14.2.trans (.trans (by simp only [hG, h15]) (hF' i (t, q) h14.1).2.1.symm)
    · have h12 : Q i p.2 = 0 := by
        have h13 := congrArg norm (h10.self_of_nhds.2.symm.trans hp0)
        rw [norm_orbitSpinor, norm_zero, norm_eq_zero] at h13
        exact (mul_eq_zero.1 h13).resolve_left hF0
      obtain ⟨b, hb, h13⟩ := hQ' i _ h12
      exact isTransverseAt_of_tube (q := (s, p)) hR ⟨rfl, (hT i s p hR).2⟩ h11
        (h10.mono fun _ h => h.2) (mul_ne_zero hF0 hb) (hasDerivAt_disc_mul
          (h8.differentiableAt (by simp)) (h9.differentiableAt (by simp)) h12 h13)

/-- Where at most one sheet ends, the zeros are uniformly transverse for large times. -/
private theorem exists_le_of_isSheetedEnd [Finite ι]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) {ς : ℝ}
    (hς : ς = 1 ∨ ς = -1) {m : ι → ℕ} {ν : ι → ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
    (h : IsSheetedEnd T ν ς a σ) :
    ∃ c > 0, ∀ᶠ s in atTop, ∀ i, m i ≤ 1 → ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius / 2 →
      ‖σ (ς * s) (T i p)‖ < c → ∀ w : ℍ[ℝ], imQ ![1, 0, 0] * w = w * imQ ![-1, 0, 0] →
        c * ‖w‖ ≤ ‖normalVector e σ (ς * s) (T i p) w‖ := by
  obtain ⟨c, d, S, h⟩ := h
  have h1 (i : ι) : ∃ c : Ioi (0 : ℝ), m i ≤ 1 → ∀ᶠ s in atTop, ∀ p : ℝ × ℂ,
      ‖p.2‖ < (T i).radius / 2 → ‖σ (ς * s) (T i p)‖ < c → ∀ w : ℍ[ℝ],
        imQ ![1, 0, 0] * w = w * imQ ![-1, 0, 0] →
          c * ‖w‖ ≤ ‖normalVector e σ (ς * s) (T i p) w‖ := by
    by_cases hi : m i ≤ 1
    · obtain ⟨c', hc', h2⟩ := exists_le_of_simple he hσ hς hi (h i).1 (h i).2.2
      exact ⟨⟨c', hc'⟩, fun _ => h2⟩
    · exact ⟨⟨1, mem_Ioi.2 one_pos⟩, fun h => absurd h hi⟩
  choose c' h1 using h1
  obtain ⟨c₀, h2⟩ := Finite.exists_ge c'
  refine ⟨c₀, c₀.2, eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi => ?_⟩
  have h3 : (c₀ : ℝ) ≤ c' i := h2 i
  filter_upwards [h1 i hi] with s hs p hp hσp w hw
  exact (mul_le_mul_of_nonneg_right h3 (norm_nonneg w)).trans (hs p hp (hσp.trans_le h3) w hw)

variable [T2Space Y] [CompactSpace Y] [Finite ι] {b₀ : Y → Fin 3 → ℝ} {m m' : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}

/-- **Sections of surfaces can be made transverse**: away from closed orbits with multiplicity and
from the ends with many sheets they do not change. -/
theorem IsSurfaceSection.exists_isTransverseSection
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hT : ∀ i t, (T i).IsAdapted he u (v t) b₀)
    (hVT : ∀ i, Disjoint V ((T i).image (T i).radius))
    (h : IsSurfaceSection he u v T k m m' ν V Z a a' σ) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∃ σ' : ℝ → Y → ℍ[ℝ],
      IsTransverseSection he u v σ' ∧ IsSteady e σ' ∧
        ∀ p ∈ simpleRegion T k m m' S r (1 / 3), σ' p.1 p.2 = σ p.1 p.2 := by
  have hr (i : ι) := (T i).radius_pos
  have hT' (i : ι) (t : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) :
      v t (T i p) = ![1, 0, 0] ∧ direction he u (T i p) = ![-1, 0, 0] :=
    ⟨(hT i t).field_eq p hp, (hT i t).direction_eq p hp⟩
  have hσ (i : ι) (s : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) :
      IsSectionAt he u (fun _ => ![1, 0, 0]) T k Z σ (s, T i p) :=
    isSectionAt_of_moving (hT' i) hp
      (h.isMovingSectionAt _ fun hV => disjoint_left.1 (hVT i) hV ⟨p, hp, rfl⟩)
  choose F hF hF' using fun i => exists_core_quotient hd h.ne_core (hσ i)
    fun p hp => ⟨rfl, (hT' i 0 p hp).2⟩
  obtain ⟨hkm, d, h1⟩ := eventually_forall_end he (fun i s p hp => (hσ i s p hp).exists_ne_zero)
    h.ne_core hF' (.inr rfl) h.isSheetedEnd_left
  obtain ⟨hkm', d', h1'⟩ := eventually_forall_end he (fun i s p hp => (hσ i s p hp).exists_ne_zero)
    h.ne_core hF' (.inl rfl) h.isSheetedEnd_right
  obtain ⟨c₁, hc₁, h2⟩ := exists_le_of_isSheetedEnd he h.isSteady.contMDiff (.inr rfl)
    h.isSheetedEnd_left
  obtain ⟨c₁', hc₁', h2'⟩ := exists_le_of_isSheetedEnd he h.isSteady.contMDiff (.inl rfl)
    h.isSheetedEnd_right
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1
    (((h1.and h1').and (h2.and h2')).and (eventually_gt_atTop 0))
  simp only [neg_one_mul, one_mul] at hS₀
  refine ⟨S₀, fun S hS => ?_⟩
  have hS0 : 0 < S := (hS₀ S hS).2
  -- the surface has no points near the multiple closed orbits for a bounded time
  obtain ⟨r₀, hr₀, hr₀'⟩ : ∃ r₀ > 0, ∀ i, r₀ < (T i).radius / 3 ∧ (1 < k i → ∀ s t z, -(S + 1) ≤ s →
      s ≤ S + 1 → ‖z‖ ≤ r₀ → F i (s, t, z) ≠ 0) := by
    have h3 (i : ι) : ∃ ρ : Ioi (0 : ℝ), (ρ : ℝ) < (T i).radius / 3 ∧ (1 < k i → ∀ s t z,
        -(S + 1) ≤ s → s ≤ S + 1 → ‖z‖ ≤ ρ → F i (s, t, z) ≠ 0) := by
      by_cases hi : 1 < k i
      · have h3 (s t : ℝ) := hF' i (s, t, 0) (by simpa using hr i)
        obtain ⟨ρ, hρ, h4⟩ := exists_forall_ne_zero (T i).period_pos (hF i)
          (fun s t => (h3 s t).1.continuousAt)
          (fun s t h0 => h.ne_core _ ((h3 s t).2.2.1 h0) i t (by omega) rfl) (S + 1)
        have h5 : 0 < min ρ ((T i).radius / 3) := lt_min hρ (by linarith [hr i])
        exact ⟨⟨_, half_pos h5⟩, (half_lt_self h5).trans_le (min_le_right _ _),
          fun _ s t z hs hs' hz => h4 s t z hs hs'
            (hz.trans_lt ((half_lt_self h5).trans_le (min_le_left _ _)))⟩
      · exact ⟨⟨(T i).radius / 6, mem_Ioi.2 (by linarith [hr i])⟩,
          show (T i).radius / 6 < (T i).radius / 3 by linarith [hr i], fun h => absurd h hi⟩
    choose ρ hρ hρ' using h3
    obtain ⟨r₀, h3⟩ := Finite.exists_ge ρ
    exact ⟨r₀, r₀.2, fun i => ⟨lt_of_le_of_lt (h3 i) (hρ i),
      fun hi s t z hs hs' hz => hρ' i hi s t z hs hs' (hz.trans (h3 i))⟩⟩
  refine ⟨r₀, hr₀, fun r hr0 hrr => ?_⟩
  choose τ hτ hτ1 hτ2 hτ3 hτ4 hτ5 using fun i => exists_clock hS0 (1 < m i) (1 < m' i)
  choose Q hQ hQ1 hQ2 using fun i => exists_simple_power (k i) hr0
  have h3 (i : ι) (s : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius / 2) (h : 1 < k i → r ≤ ‖p.2‖)
      (h' : 1 < m i → s < -S → (T i).radius / 3 ≤ ‖p.2‖)
      (h'' : 1 < m' i → S < s → (T i).radius / 3 ≤ ‖p.2‖) :
      orbitSpinor (F i (τ i s, p) * Q i p.2) = σ s (T i p) := by
    rw [hQ1 i _ h, ← (hF' i (τ i s, p) (hp.trans (by linarith [hr i]))).2.1]
    by_cases hs : 1 < m i ∧ s < -S
    · have h4 := ((hS₀ (-τ i s) (by linarith [hτ2 i hs.1 s hs.2.le])).1.1.1 i).2 p (h' hs.1 hs.2) hp
      have h5 := ((hS₀ (-s) (by linarith)).1.1.1 i).2 p (h' hs.1 hs.2) hp
      rw [neg_neg] at h4 h5
      rw [h4, h5]
    · by_cases hs' : 1 < m' i ∧ S < s
      · rw [((hS₀ (τ i s) (by linarith [hτ3 i hs'.1 s hs'.2.le])).1.1.2 i).2 p (h'' hs'.1 hs'.2) hp,
          ((hS₀ s (by linarith)).1.1.2 i).2 p (h'' hs'.1 hs'.2) hp]
      · rw [hτ1 i s (fun h => not_lt.1 fun h' => hs ⟨h, h'⟩)
          fun h => not_lt.1 fun h' => hs' ⟨h, h'⟩]
  obtain ⟨σ', h4, h5, h6, h7⟩ := exists_section_of_tubes h.isSteady.contMDiff h.imQ_mul hd hT'
    (fun i s p hp hpZ => (hσ i s p hp).isTransverseAt hn contMDiff_const (fun _ _ => by simp) hpZ)
    hF hF' hτ hQ (fun i z hz => (hQ2 i z hz).2.2.2) (fun i s p hp hp' => h3 i s p hp' (fun _ => by
      linarith [hr₀' i]) (fun _ _ => hp) fun _ _ => hp) fun i s p hp hp0 => by
      have h3 (hi : 1 < k i) : r < ‖p.2‖ := by
        by_contra h
        have h4 : -(S + 1) ≤ τ i s ∧ τ i s ≤ S + 1 := by
          rcases le_total s (-S) with h4 | h4
          · have h5 := hτ2 i (hkm i hi) s h4
            constructor <;> linarith
          · rcases le_total s S with h5 | h5
            · rw [hτ1 i s (fun _ => h4) fun _ => h5]
              constructor <;> linarith
            · have h6 := hτ3 i (hkm' i hi) s h5
              constructor <;> linarith
        exact (hr₀' i).2 hi (τ i s) p.1 p.2 h4.1 h4.2 ((not_lt.1 h).trans hrr) hp0
      refine ⟨fun hQ0 => ?_, ?_⟩
      · obtain ⟨h8, h9, h10, -⟩ := hQ2 i _ hQ0
        by_cases hi : 1 < k i
        · exact (h3 hi).not_gt (h8 hi)
        · refine h.ne_core _ ((hF' i (τ i s, p) (hp.trans (by linarith [hr i]))).2.2.1 hp0) i p.1
            h9 ?_
          rw [← h10 (by omega)]
      · by_cases hs : 1 < m i ∧ s ≤ -S
        · have h4 := ((hS₀ (-τ i s) (by linarith [hτ2 i hs.1 s hs.2])).1.1.1 i).1 hs.1 p hp
          rw [neg_neg] at h4
          exact .inl (h4 hp0)
        · by_cases hs' : 1 < m' i ∧ S ≤ s
          · exact .inl (((hS₀ (τ i s) (by linarith [hτ3 i hs'.1 s hs'.2])).1.1.2 i).1 hs'.1 p hp
              hp0)
          · have h4 : ∀ᶠ t in 𝓝 s, 1 < m i → -S < t := eventually_imp_distrib_left.2 fun h =>
              lt_mem_nhds (not_le.1 fun h' => hs ⟨h, h'⟩)
            have h5 : ∀ᶠ t in 𝓝 s, 1 < m' i → t < S := eventually_imp_distrib_left.2 fun h =>
              gt_mem_nhds (not_le.1 fun h' => hs' ⟨h, h'⟩)
            have h6 : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), 1 < k i → r < ‖x.2.2‖ :=
              eventually_imp_distrib_left.2 fun h =>
                (continuous_snd.comp continuous_snd).norm.continuousAt.eventually_const_lt (h3 h)
            refine .inr ?_
            filter_upwards [continuousAt_fst.eventually (h4.and h5), h6] with x hx hx'
            exact ⟨hτ1 i _ (fun h => (hx.1 h).le) fun h => (hx.2 h).le,
              hQ1 i _ fun h => (hx' h).le⟩
  have h8 (i : ι) (s : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius / 2) (h : 1 < k i → r ≤ ‖p.2‖)
      (h' : 1 < m i → s < -S → (T i).radius / 3 ≤ ‖p.2‖)
      (h'' : 1 < m' i → S < s → (T i).radius / 3 ≤ ‖p.2‖) : σ' s (T i p) = σ s (T i p) := by
    rw [(h6 i s p hp).1, h3 i s p hp h h' h'']
  -- large times
  set K : ι → Set Y := fun i => T i '' {p | ‖p.2‖ ≤ (T i).radius / 3} with hK
  have hK' (i : ι) : IsClosed (K i) := (T i).isClosed_image_le (by linarith [hr i])
  have hr3 (i : ι) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ (T i).radius / 3) : ‖p.2‖ < (T i).radius / 2 := by
    linarith [hr i]
  have h9 (s : ℝ) (y : Y) (hs : S < |s|)
      (hy : ∀ i, 1 < m i ∧ s < 0 ∨ 1 < m' i ∧ 0 < s → y ∉ K i) : σ' s y = σ s y := by
    by_cases h9 : ∃ i, y ∈ K i
    · obtain ⟨i, p, hp, rfl⟩ := h9
      have h10 : ¬(1 < m i ∧ s < 0 ∨ 1 < m' i ∧ 0 < s) := fun h => hy i h ⟨p, hp, rfl⟩
      have hs0 : s ≠ 0 := fun h => by
        rw [h, abs_zero] at hs
        linarith
      exact h8 i s p (hr3 i hp) (fun hi => absurd ((lt_or_gt_of_ne hs0).imp (⟨hkm i hi, ·⟩)
        (⟨hkm' i hi, ·⟩)) h10) (fun hi h => absurd (.inl ⟨hi, by linarith⟩) h10)
        fun hi h => absurd (.inr ⟨hi, by linarith⟩) h10
    · exact h7 s y (not_exists.1 h9)
  have h10 (p : ℝ × Y) (hp : S < |p.1|)
      (hp' : ∀ i, 1 < m i ∧ p.1 < 0 ∨ 1 < m' i ∧ 0 < p.1 → p.2 ∉ K i) :
      ∀ᶠ q in 𝓝 p, σ' q.1 q.2 = σ q.1 q.2 := by
    have h11 : ∀ᶠ q in 𝓝 p, (q.1 < 0 → p.1 < 0) ∧ (0 < q.1 → 0 < p.1) := by
      have hp0 : p.1 ≠ 0 := fun h => by
        rw [h, abs_zero] at hp
        linarith
      rcases lt_or_gt_of_ne hp0 with h | h
      · filter_upwards [continuousAt_fst.eventually_lt_const h] with q hq
        exact ⟨fun _ => h, fun h' => absurd h' hq.not_gt⟩
      · filter_upwards [continuousAt_fst.eventually_const_lt h] with q hq
        exact ⟨fun h' => absurd h' hq.not_gt, fun _ => h⟩
    filter_upwards [continuous_fst.abs.continuousAt.eventually_const_lt hp, h11,
      eventually_all.2 fun i => eventually_imp_distrib_left.2 fun h : p.2 ∉ K i =>
        continuousAt_snd.eventually ((hK' i).isOpen_compl.mem_nhds h)] with q hq hq' hq''
    exact h9 q.1 q.2 hq fun i hi => hq'' i (hp' i (hi.imp (fun h => ⟨h.1, hq'.1 h.2⟩)
      fun h => ⟨h.1, hq'.2 h.2⟩))
  have h11 (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ ≤ (T i).radius / 3) {t s : ℝ}
      (ht : 1 < m i ∧ t < -(S + 1) ∧ s = -(S + 1) ∨ 1 < m' i ∧ S + 1 < t ∧ s = S + 1) :
      ∀ᶠ q in 𝓝 (t, T i p), σ' q.1 q.2 = σ' s q.2 := by
    have h12 : ∀ᶠ q : ℝ × Y in 𝓝 (t, T i p), q.2 ∈ (T i).image ((T i).radius / 2) :=
      continuousAt_snd.eventually (((T i).isOpen_image he (by linarith [hr i])).mem_nhds
        ⟨p, hr3 i hp, rfl⟩)
    rcases ht with ⟨hi, ht, rfl⟩ | ⟨hi, ht, rfl⟩
    · filter_upwards [continuousAt_fst.eventually_lt_const ht, h12] with q hq ⟨p', hp', h13⟩
      rw [← h13, (h6 i _ p' hp').1, (h6 i _ p' hp').1, hτ4 i hi _ hq.le, hτ4 i hi _ le_rfl]
    · filter_upwards [continuousAt_fst.eventually_const_lt ht, h12] with q hq ⟨p', hp', h13⟩
      rw [← h13, (h6 i _ p' hp').1, (h6 i _ p' hp').1, hτ5 i hi _ hq.le, hτ5 i hi _ le_rfl]
  have h12 : IsSteady e σ' := by
    refine h.isSteady.of_eventuallyEq he h4 (A := S + 1) fun p hp => ?_
    by_cases hp' : ∀ i, 1 < m i ∧ p.1 < 0 ∨ 1 < m' i ∧ 0 < p.1 → p.2 ∉ K i
    · exact .inl (h10 p (by linarith) hp')
    · push Not at hp'
      obtain ⟨i, ⟨hi, hi'⟩ | ⟨hi, hi'⟩, q, hq, hqp⟩ := hp'
      · have h12 := h11 i q hq (t := p.1) (.inl ⟨hi, by
          rw [abs_of_neg hi'] at hp
          linarith, rfl⟩)
        rw [hqp] at h12
        exact .inr ⟨_, by rw [abs_neg, abs_of_pos (by linarith)], h12⟩
      · have h12 := h11 i q hq (t := p.1) (.inr ⟨hi, by rwa [abs_of_pos hi'] at hp, rfl⟩)
        rw [hqp] at h12
        exact .inr ⟨_, abs_of_pos (by linarith), h12⟩
  refine ⟨σ', ⟨h4, h12.exists_norm_le, h5, ?_⟩, h12, fun q hq => ?_⟩
  · -- the zeros are uniformly transverse
    obtain ⟨c₀, hc₀, h13⟩ := h.exists_le
    obtain ⟨c₂, hc₂, h14⟩ := exists_le_norm_normalVector (he := he) (u := u)
      (v := fun _ _ => ![1, 0, 0]) hn.continuous continuous_const h4
      ((isCompact_Icc (a := -(S + 2)) (b := S + 2)).prod (isClosed_iUnion_of_finite hK').isCompact)
      fun p hp hp0 => by
        obtain ⟨t, y⟩ := p
        obtain ⟨i, q, hq, rfl : _ = y⟩ := mem_iUnion.1 hp.2
        exact (h6 i t q (hr3 i hq)).2 hp0
    refine ⟨min (min c₀ c₂) (min c₁ c₁'), lt_min (lt_min hc₀ hc₂) (lt_min hc₁ hc₁'),
      fun t y hy w hw => ?_⟩
    simp only [lt_min_iff] at hy
    obtain ⟨⟨hy0, hy2⟩, hy1, hy1'⟩ := hy
    have hcw {c : ℝ} (hc : min (min c₀ c₂) (min c₁ c₁') ≤ c) :
        min (min c₀ c₂) (min c₁ c₁') * ‖w‖ ≤ c * ‖w‖ :=
      mul_le_mul_of_nonneg_right hc (norm_nonneg w)
    by_cases hyK : ∃ i, y ∈ K i
    · obtain ⟨i, q, hq, rfl⟩ := hyK
      have hq' : ‖q.2‖ < (T i).radius := (hr3 i hq).trans (by linarith [hr i])
      rw [(hT' i t q hq').1] at hw
      rcases le_or_gt |t| (S + 2) with ht | ht
      · exact (hcw ((min_le_left _ _).trans (min_le_right _ _))).trans
          (h14 (t, T i q) ⟨abs_le.1 ht, mem_iUnion.2 ⟨i, q, hq, rfl⟩⟩ hy2 w hw)
      · by_cases hi : 1 < m i ∧ t < 0 ∨ 1 < m' i ∧ 0 < t
        · obtain ⟨s, s', hs', h15, h16⟩ : ∃ s s', |s'| ≤ S + 2 ∧
              (∀ᶠ q' in 𝓝 (t, T i q), σ' q'.1 q'.2 = σ' s q'.2) ∧
              ∀ᶠ q' in 𝓝 (s', T i q), σ' q'.1 q'.2 = σ' s q'.2 := by
            rcases hi with ⟨hi, ht0⟩ | ⟨hi, ht0⟩
            · rw [abs_of_neg ht0] at ht
              exact ⟨_, -(S + 2), by rw [abs_neg, abs_of_pos (by linarith)],
                h11 i q hq (.inl ⟨hi, by linarith, rfl⟩), h11 i q hq (.inl ⟨hi, by linarith, rfl⟩)⟩
            · rw [abs_of_pos ht0] at ht
              exact ⟨_, S + 2, by rw [abs_of_pos (by linarith)],
                h11 i q hq (.inr ⟨hi, by linarith, rfl⟩), h11 i q hq (.inr ⟨hi, by linarith, rfl⟩)⟩
          have h17 : pathDeriv e (fun _ => σ' s) t (T i q) = pathDeriv e σ' s' (T i q) := by
            rw [pathDeriv_congr (g := fun _ => σ' s) h16]
            funext a
            simp [pathDeriv]
          rw [normalVector, pathDeriv_congr (g := fun _ => σ' s) h15, h17]
          exact (hcw ((min_le_left _ _).trans (min_le_right _ _))).trans
            (h14 (s', T i q) ⟨abs_le.1 hs', mem_iUnion.2 ⟨i, q, hq, rfl⟩⟩
              (by rwa [h15.self_of_nhds, ← h16.self_of_nhds] at hy2) w hw)
        · have h15 := h10 (t, T i q) (by linarith) fun j hj hjK => by
            obtain ⟨p, hp, h15⟩ := hjK
            obtain rfl : j = i := by
              by_contra hij
              exact disjoint_left.1 (hd hij) ⟨p, (hr3 j hp).trans (by linarith [hr j]), h15⟩
                ⟨q, hq', rfl⟩
            exact hi hj
          rw [normalVector, pathDeriv_congr h15]
          rw [h15.self_of_nhds] at hy1 hy1'
          rcases lt_or_ge t 0 with ht0 | ht0
          · rw [abs_of_neg ht0] at ht
            have h16 := (hS₀ (-t) (by linarith)).1.2.1 i (not_lt.1 fun h => hi (.inl ⟨h, ht0⟩)) q
              (hr3 i hq)
            rw [neg_neg] at h16
            exact (hcw ((min_le_right _ _).trans (min_le_left _ _))).trans
              (h16 hy1 w (hw.trans (by rw [(hT' i t q hq').2])))
          · rw [abs_of_nonneg ht0] at ht
            exact (hcw ((min_le_right _ _).trans (min_le_right _ _))).trans
              ((hS₀ t (by linarith)).1.2.2 i (not_lt.1 fun h => hi (.inr ⟨h, by linarith⟩)) q
                (hr3 i hq) hy1' w (hw.trans (by rw [(hT' i t q hq').2])))
    · rw [not_exists] at hyK
      have h15 : ∀ᶠ q in 𝓝 (t, y), σ' q.1 q.2 = σ q.1 q.2 := by
        filter_upwards [continuousAt_snd.eventually (eventually_all.2 fun i =>
          (hK' i).isOpen_compl.mem_nhds (hyK i))] with q hq using h7 _ _ hq
      rw [normalVector, pathDeriv_congr h15]
      rw [h15.self_of_nhds] at hy0
      exact (hcw ((min_le_left _ _).trans (min_le_left _ _))).trans (h13 t y
        (fun i ⟨p, hp, hpy⟩ => hyK i ⟨p, (le_of_lt hp : ‖p.2‖ ≤ _), hpy⟩) hy0 w hw)
  · obtain ⟨s, y⟩ := q
    by_cases h13 : ∃ i, y ∈ K i
    · obtain ⟨i, p, hp, rfl⟩ := h13
      have h14 := hq i
      rw [one_div_mul_eq_div] at h14
      exact h8 i s p (hr3 i hp) (fun h => not_lt.1 fun h' => h14.1 h ⟨p, h', rfl⟩)
        (fun h h' => not_lt.1 fun h'' => h14.2.1 h h' ⟨p, h'', rfl⟩)
        fun h h' => not_lt.1 fun h'' => h14.2.2 h h' ⟨p, h'', rfl⟩
    · exact h7 s y (not_exists.1 h13)

end SeibergWitten.VortexEnd
