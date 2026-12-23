/-
The length of the explicit field at the ends of a current.
-/
import Canon.Lemmas.EmbeddedContact.Ends.HasDecay
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeVortices
import Canon.Lemmas.SeibergWitten.VortexLine.NearVortices
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentSection
import Canon.Lemmas.SeibergWitten.VortexSurface.EndSection
import Canon.Lemmas.SeibergWitten.VortexSurface.Seam

/-!
# The explicit field at the ends

At the ends of the product a normal section of a current tends to a section whose zeros are closed
orbits. Off the orbits of higher multiplicity the explicit field has the length of radial vortices
about the orbits.

## Main results

* `SeibergWitten.VortexEnd.eventually_abs_norm_profileSection_sub_le`: the length of the limit.
* `SeibergWitten.VortexEnd.eventually_abs_norm_profileSection_sub_limit_le`: the length at late
  times.
-/

open Complex Filter Manifold MonopoleFloer Polynomial SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × Y)} {ε ς : ℝ} {σ σ' : ℝ → Y → ℍ[ℝ]}
  {w : Y → ℍ[ℝ]}

/-- The limit of a positive multiple of a section. -/
private theorem exists_limit_le (h : IsPositiveMultiple Ω ε σ σ')
    (hw : HasEnd e w fun s => σ' (ς * s)) : ∃ c C : ℝ, 0 < c ∧ ∀ (y : Y) (L : ℝ),
      (∀ᶠ s in atTop, (ς * s, y) ∈ Ω) → Tendsto (fun s => ‖σ (ς * s) y‖) atTop (𝓝 L) →
        c * L ≤ ‖w y‖ ∧ ‖w y‖ ≤ C * L := by
  obtain ⟨C, d, hd, h⟩ := h
  refine ⟨d / 2, 3 / 2 * C, half_pos hd, fun y L hy hL => ?_⟩
  have h1 : ∀ᶠ s in atTop, d / 2 * ‖σ (ς * s) y‖ ≤ ‖σ' (ς * s) y‖ ∧
      ‖σ' (ς * s) y‖ ≤ 3 / 2 * C * ‖σ (ς * s) y‖ := by
    filter_upwards [hy] with s hs
    obtain ⟨f, h1, h2, h3, -⟩ := h _ hs
    have h4 := abs_le.1 ((abs_norm_sub_norm_le _ _).trans h3)
    rw [norm_smul, Real.norm_of_nonneg (hd.le.trans h1)] at h4
    have h5 := norm_nonneg (σ (ς * s) y)
    constructor <;> nlinarith [h4.1, h4.2]
  exact ⟨le_of_tendsto_of_tendsto (hL.const_mul _) (hw.tendsto y).norm (h1.mono fun s hs => hs.1),
    le_of_tendsto_of_tendsto (hw.tendsto y).norm (hL.const_mul _) (h1.mono fun s hs => hs.2)⟩

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
  {k m : ι → ℕ} {Z : Set (ℝ × Y)} {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ}
  (hc : IsPolynomialEnd he u v T k Z ς c) {x : Y → ℍ[ℝ]} {n : ι → ℤ}
  (hx : HasPolynomialEnd T c n x fun s => σ (ς * s))

include hc hx in
/-- The lengths of sections with given zeros at the ends. -/
private theorem tendsto_norm_tube {i : ι} {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius / 2) :
    Tendsto (fun s => ‖σ (ς * s) (T i p)‖) atTop (𝓝 (‖p.2‖ ^ m i)) := by
  have h1 (j : Fin (m i)) : Tendsto (fun s => c i j (s, p.1)) atTop (𝓝 0) := by
    obtain ⟨δ, hδ, h⟩ := hc.exists_hasDecay i j
    exact (h.tendsto hδ).comp (tendsto_comap_iff.2 tendsto_id)
  have h2 : Tendsto (fun s => endPolynomial (T i) (c i) s p) atTop (𝓝 (p.2 ^ m i)) := by
    simpa [endPolynomial] using ((tendsto_finsetSum Finset.univ fun j _ => (h1 j).mul_const
      (p.2 ^ (j : ℕ))).const_smul ((T i).cutoff (2 * p.2))).const_add (p.2 ^ m i)
  rw [← norm_pow]
  refine h2.norm.congr' ?_
  filter_upwards [hx.eventually_eq_tube i] with s hs
  rw [hs p hp, norm_orbitSpinor, norm_mul, norm_phase, one_mul]

variable [CompactSpace Y] [Finite ι]
  (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hσ : ∀ p, IsSectionAt he u v T k Z σ p) (hw : HasEnd e w fun s => σ' (ς * s))
  (hσσ' : IsPositiveMultiple Ω ε σ σ') (hΩ : ∀ᶠ s in atTop, ∀ y,
    (∀ i, 1 < m i → y ∉ (T i).image ((T i).radius / 2)) → (ς * s, y) ∈ Ω)

include hd in
omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [Finite ι] in
/-- The points of the tubes where the zeros are simple at the end. -/
theorem notMem_image_half {i : ι} {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius)
    (hi : 1 < m i → (T i).radius / 2 ≤ ‖p.2‖) (j : ι) (hj : 1 < m j) :
    T i p ∉ (T j).image ((T j).radius / 2) := by
  rintro ⟨q, hq : ‖q.2‖ < (T j).radius / 2, h⟩
  have hq' : ‖q.2‖ < (T j).radius := hq.trans (half_lt_self (T j).radius_pos)
  obtain rfl | hij := eq_or_ne i j
  · rw [(((T i).eq_iff q p hq' hp).1 h).1] at hq
    exact (hi hj).not_gt hq
  · exact disjoint_left.1 (hd hij) ⟨p, hp, rfl⟩ ⟨q, hq', h⟩

include hc hx hd hσ hw hσσ' hΩ in
/-- The limit is not small off the orbits. -/
private theorem exists_le_norm : ∃ a > 0,
    (∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 2)) → a ≤ ‖w y‖) ∧ ∀ i, ∀ p : ℝ × ℂ,
      ‖p.2‖ < (T i).radius → (1 < m i → (T i).radius / 2 ≤ ‖p.2‖) →
        a * ‖p.2‖ ^ m i ≤ ‖w (T i p)‖ := by
  obtain ⟨a, C, ha, h1⟩ := exists_limit_le hσσ' hw
  -- off the tubes
  obtain ⟨a', ha', h2⟩ : ∃ a' > 0, ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 2)) →
      a' ≤ ‖w y‖ := by
    obtain ⟨s, hs, hs'⟩ := (hx.eventually_eq.and hc.eventually_notMem).exists
    have hK : IsClosed {y | ∀ i, y ∉ (T i).image ((T i).radius / 2)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i =>
        ((T i).isOpen_image he (by linarith [(T i).radius_pos])).isClosed_compl
    obtain ⟨a', ha', h⟩ := hK.isCompact.exists_forall_le' (f := fun y => ‖σ (ς * s) y‖) (a := 0)
      (fun y _ => ((hσ (ς * s, y)).eventually_contMDiffAt.self_of_nhds.continuousAt.comp
        (f := fun y => (ς * s, y)) (by fun_prop)).norm.continuousWithinAt) fun y hy => by
          refine norm_pos_iff.2 fun h0 => ?_
          obtain h1 | ⟨i, t, -, h1⟩ :=
            (hσ (ς * s, y)).eventually_eq_zero_iff.self_of_nhds.1 h0
          · exact hs' y hy h1
          · exact hy i ⟨(t, 0), by simpa using (T i).radius_pos, h1.symm⟩
    refine ⟨a * a', mul_pos ha ha', fun y hy => ?_⟩
    have h3 := (h1 y ‖x y‖ (hΩ.mono fun s hs => hs y fun i _ => hy i)
      (tendsto_const_nhds.congr' (hx.eventually_eq.mono fun s hs =>
        (congrArg norm (hs y hy)).symm))).1
    rw [← hs y hy] at h3
    exact (mul_le_mul_of_nonneg_left (h y hy) ha.le).trans h3
  obtain ⟨M, hM⟩ := (finite_range fun i => (T i).radius ^ m i).bddAbove
  have hM' (i : ι) : (T i).radius ^ m i ≤ max M 1 := (hM ⟨i, rfl⟩).trans (le_max_left _ _)
  have hM0 : 1 ≤ max M 1 := le_max_right _ _
  refine ⟨min a (a' / max M 1), by positivity, fun y hy => ?_, fun i p hp hi => ?_⟩
  · exact (min_le_right _ _).trans ((div_le_self ha'.le hM0).trans (h2 y hy))
  · rcases lt_or_ge ‖p.2‖ ((T i).radius / 2) with h | h
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (h1 (T i p) _ (hΩ.mono fun s hs => hs _ (notMem_image_half hd hp hi))
          (tendsto_norm_tube hc hx h)).1
    · refine le_trans ?_ (h2 _ (notMem_image hd hp (fun j => by linarith [(T j).radius_pos]) h))
      refine (mul_le_mul (min_le_right _ _) ((pow_le_pow_left₀ (norm_nonneg _) hp.le _).trans
        (hM' i)) (by positivity) (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))

variable {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℝ} (hf : IsProfile κ f) {g : ℕ → ℂ → ℝ}
  (hg : ∀ d, IsRadialVortex κ d (g d))

omit hκ hf hg in
/-- The length of the section of a profile. -/
theorem norm_profileSection {r : ℝ} (hr : 0 ≤ r) :
    ‖profileSection f r‖ = r * Real.exp (f r) := by
  rw [profileSection, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hr,
    Real.norm_of_nonneg (Real.exp_pos _).le]

include hκ hf in
/-- The length of the profile is uniformly continuous. -/
private theorem uniformContinuous_profile :
    UniformContinuous fun r : ℝ => ‖profileSection f r‖ :=
  (hf.isVortex.contDiff_section.continuous.norm.uniformContinuous_of_tendsto_cocompact
    (hf.isVortex.tendsto_norm hκ)).comp isometry_ofReal.uniformContinuous

include hκ hf hg in
private theorem eq_profile : g 1 = f := by
  rw [← (hg 1).potential_eq hκ, pow_one]
  refine potential_eq hκ monic_X hf.contDiff ?_
  simp only [eval_X]
  exact hf.isVortex

include hκ hg in
private theorem eq_zero : g 0 = fun _ => 0 := by
  rw [← (hg 0).potential_eq hκ, pow_zero]
  refine potential_eq hκ monic_one contDiff_const ?_
  have h : realConnection (fun _ => 0) = fun _ => 0 := by
    funext z
    simp [realConnection, StableMappingClass.Moduli.wirtingerBar]
  rw [h]
  simpa using isVortex_one κ

variable (hς : ς ≠ 0) (hT : ∀ i, (T i).IsAdapted he u v b₀) {P B : ℝ → Y → ℍ[ℝ]}
  (hσ' : IsNormalSection he u (fun _ => v) Ω σ' P B)

include hc hx hd hσ hw hσσ' hΩ hκ hf hg hς hT hσ' in
/-- **The length of the explicit field at the end** is that of radial vortices about the simple
orbits, and of the vacuum off the orbits. -/
theorem eventually_abs_norm_profileSection_sub_le {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ ρ : ℝ in atTop,
    (∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 2)) →
      1 - δ ≤ ‖profileSection f (ρ * ‖w y‖ : ℝ)‖) ∧
    ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius → (1 < m i → (T i).radius / 2 ≤ ‖p.2‖) →
      |‖profileSection f (ρ * ‖w (T i p)‖ : ℝ)‖ -
        (ρ * ‖p.2‖) ^ m i * Real.exp (g (m i) (ρ * p.2))| ≤ δ := by
  obtain ⟨a, ha, h1, h2⟩ := exists_le_norm hc hx hd hσ hw hσσ' hΩ
  have hf1 := eq_profile hκ hf hg
  choose R hR using fun d => (hg d).exists_abs_sub_one_le hκ (half_pos hδ)
  have h3 {r : ℝ} (hr : max (R 1) 0 ≤ r) : |‖profileSection f r‖ - 1| ≤ δ / 2 := by
    have h4 : 0 ≤ r := (le_max_right _ _).trans hr
    have h5 := hR 1 r (by
      rw [norm_real, Real.norm_of_nonneg h4]
      exact (le_max_left _ _).trans hr)
    rwa [hf1, pow_one, norm_real, Real.norm_of_nonneg h4, ← norm_profileSection h4] at h5
  have h4 (d : ℕ) {ρ : ℝ} {z : ℂ} (hρ : 0 < ρ) (h : R d ≤ ρ * ‖z‖) :
      |(ρ * ‖z‖) ^ d * Real.exp (g d (ρ * z)) - 1| ≤ δ / 2 := by
    have h5 := hR d (ρ * z) (by rwa [norm_mul, norm_real, Real.norm_of_nonneg hρ.le])
    rwa [norm_mul, norm_real, Real.norm_of_nonneg hρ.le] at h5
  have h5 {x y : ℝ} (hx : |x - 1| ≤ δ / 2) (hy : |y - 1| ≤ δ / 2) : |x - y| ≤ δ := by
    rw [abs_le] at hx hy ⊢
    constructor <;> linarith
  have h6 {b : ℝ} (hb : 0 < b) (r : ℝ) : ∀ᶠ ρ : ℝ in atTop, r ≤ ρ * b :=
    (tendsto_id.atTop_mul_const hb).eventually_ge_atTop r
  refine ((eventually_gt_atTop 0).and (h6 ha (max (R 1) 0))).and (eventually_all.2 fun i => ?_)
    |>.mono fun ρ hρ => ⟨fun y hy => ?_, hρ.2⟩
  · obtain h | h | h : m i = 0 ∨ m i = 1 ∨ 1 < m i := by omega
    · filter_upwards [eventually_gt_atTop 0, h6 ha (max (R 1) 0)] with ρ hρ hρa p hp hi
      have h7 := h2 i p hp hi
      rw [h, pow_zero, mul_one] at h7
      rw [h, pow_zero, one_mul, eq_zero hκ hg, Real.exp_zero]
      exact (h3 (hρa.trans (mul_le_mul_of_nonneg_left h7 hρ.le))).trans (half_le_self hδ.le)
    · have hi (t : ℝ) : ‖((t, 0) : ℝ × ℂ).2‖ < (T i).radius / 2 := by
        simpa using (T i).radius_pos
      have hΩi (t : ℝ) : ∀ᶠ s in atTop, (ς * s, T i (t, 0)) ∈ Ω := hΩ.mono fun s hs =>
        hs _ (notMem_image_half hd ((hi t).trans (half_lt_self (T i).radius_pos)) (by omega))
      have h0 (t : ℝ) : w (T i (t, 0)) = 0 := by
        obtain ⟨_, C, -, h7⟩ := exists_limit_le hσσ' hw
        simpa [h] using (h7 _ _ (hΩi t) (tendsto_norm_tube hc hx (hi t))).2
      obtain ⟨d, hd0, h7⟩ := Metric.uniformContinuous_iff.1 (uniformContinuous_profile hκ hf) δ hδ
      set K := max (max (R 1) 0 / a) (max (R 1) 1) with hK
      have hK0 : 0 < K := one_pos.trans_le ((le_max_right _ _).trans (le_max_right _ _))
      obtain ⟨d', hd', h8⟩ := hσ'.exists_abs_norm_sub_le (hT i) hς hw hΩi h0
        (η := d / (2 * K)) (by positivity)
      filter_upwards [eventually_gt_atTop 0, h6 hd' K] with ρ hρ hρd p hp hi
      rcases le_or_gt K (ρ * ‖p.2‖) with h9 | h9
      · refine h5 (h3 ?_) (h4 _ hρ ?_)
        · have h10 := h2 i p hp hi
          rw [h, pow_one] at h10
          refine ((div_le_iff₀ ha).1 ((le_max_left _ _).trans h9)).trans ?_
          rw [mul_assoc, mul_comm _ a]
          exact mul_le_mul_of_nonneg_left h10 hρ.le
        · rw [h]
          exact ((le_max_left _ _).trans (le_max_right _ _)).trans h9
      · have h10 := h8 p (lt_of_mul_lt_mul_left (h9.trans_le hρd) hρ.le)
        have h11 : dist (ρ * ‖w (T i p)‖) (ρ * ‖p.2‖) < d := by
          rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hρ]
          calc ρ * |‖w (T i p)‖ - ‖p.2‖| ≤ d / (2 * K) * (ρ * ‖p.2‖) := by
                rw [mul_left_comm]
                exact mul_le_mul_of_nonneg_left h10 hρ.le
            _ ≤ d / (2 * K) * K := mul_le_mul_of_nonneg_left h9.le (by positivity)
            _ < d := by
                field_simp
                linarith
        have h12 := h7 h11
        rw [Real.dist_eq, norm_profileSection (r := ρ * ‖p.2‖) (by positivity),
          hf.eq_of_norm_eq _ (ρ * p.2) (by simp [abs_of_pos hρ])] at h12
        rw [h, pow_one, hf1]
        exact h12.le
    · have hr := half_pos (T i).radius_pos
      filter_upwards [eventually_gt_atTop 0, h6 hr (R (m i)),
        h6 (mul_pos ha (pow_pos hr (m i))) (max (R 1) 0)] with ρ hρ hρr hρa p hp hi
      refine h5 (h3 (hρa.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (h2 i p hp hi)) hρ.le)))
        (h4 _ hρ (hρr.trans (mul_le_mul_of_nonneg_left (hi h) hρ.le)))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (hi h) _) ha.le
  · have h7 := (abs_le.1 (h3 (hρ.1.2.trans (mul_le_mul_of_nonneg_left (h1 y hy) hρ.1.1.le)))).1
    linarith

include hw hκ hf in
omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [Finite ι] in
/-- At late times the explicit field has the length of its limit. -/
theorem eventually_abs_norm_profileSection_sub_limit_le {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) :
    ∀ᶠ ρ : ℝ in atTop, ∀ t, ρ ^ τ ≤ t → ∀ y, |‖profileSection f (ρ * ‖σ' (ς * t) y‖ : ℝ)‖ -
      ‖profileSection f (ρ * ‖w y‖ : ℝ)‖| ≤ δ := by
  obtain ⟨d, hd, h1⟩ := Metric.uniformContinuous_iff.1 (uniformContinuous_profile hκ hf) δ hδ
  obtain ⟨c, hc, h⟩ := hw
  obtain ⟨C, hC⟩ := h []
  have h2 := (tendsto_pow_mul_exp_neg_mul_rpow hτ hc 1).const_mul |C|
  simp only [pow_one, mul_zero] at h2
  filter_upwards [h2.eventually_lt_const hd, eventually_ge_atTop 0] with ρ h3 hρ t ht y
  have ht0 : 0 ≤ t := (Real.rpow_nonneg hρ τ).trans ht
  refine (h1 (lt_of_le_of_lt ?_ h3)).le
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hρ, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans ((hC t ht0 y).trans ?_)) hρ
  exact mul_le_mul (le_abs_self C) (by gcongr) (Real.exp_pos _).le (abs_nonneg C)

end SeibergWitten.VortexEnd
