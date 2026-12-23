/-
The number of prongs of a singular foliation is well defined.
-/
import Canon.Lemmas.Surface.MeasuredFoliation.Heights
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The number of prongs

In a coordinate in which a foliation has `k` prongs, `k` rays are leaves that end in the singular
point. Every other coordinate in which the foliation has prongs maps these leaves into its own
prongs, different ones into different ones.

## Main results

* `Surface.SingularFoliation.HasProngs.unique`: the number of prongs is well defined.
-/

open Filter Set Topology

noncomputable section

namespace Surface

namespace SingularFoliation

variable {S : Type*} [TopologicalSpace S] {F : SingularFoliation S} {q : S} {k p : ℕ}

/-- A leaf that ends in `q` is mapped into a prong. -/
theorem norm_eq_re_of_leaf {h : OpenPartialHomeomorph S ℂ} (hp : 0 < p) (hq0 : h q = 0)
    (hh : ∀ x ∈ h.source, x ≠ q → ∃ s : S → ℂ,
      (∀ᶠ w in 𝓝 x, ContinuousAt s w ∧ s w ^ 2 = h w ^ p) ∧ F.HasLevels (fun w => (s w).im) x)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {c : ℝ → S} (hc : ContinuousOn c (Icc 0 r₀)) (hc0 : c 0 = q)
    (hch : ∀ r ∈ Icc 0 r₀, c r ∈ h.source) (hcq : ∀ r ∈ Ioc 0 r₀, c r ≠ q)
    (hleaf : ∀ r ∈ Ioc 0 r₀, ∀ Y : S → ℝ, F.HasLevels Y (c r) →
      ∀ᶠ r' in 𝓝[Ioc 0 r₀] r, Y (c r') = Y (c r)) {r : ℝ} (hr : r ∈ Ioc 0 r₀) :
    (h (c r) ^ p).re = ‖h (c r) ^ p‖ := by
  let B : ℝ → ℝ := fun r => √((‖h (c r) ^ p‖ - (h (c r) ^ p).re) / 2)
  have hB : ∀ r ∈ Ioc 0 r₀, ∀ᶠ r' in 𝓝[Ioc 0 r₀] r, B r' = B r := fun r hr => by
    obtain ⟨s, hs, hl⟩ := hh _ (hch r (Ioc_subset_Icc_self hr)) (hcq r hr)
    have hcr : Tendsto c (𝓝[Ioc 0 r₀] r) (𝓝 (c r)) :=
      (hc r (Ioc_subset_Icc_self hr)).mono Ioc_subset_Icc_self
    filter_upwards [hcr.eventually hs, hleaf r hr _ hl] with r' h1 h2
    show √_ = √_
    rw [← abs_im_eq_sqrt h1.2, ← abs_im_eq_sqrt hs.self_of_nhds.2, h2]
  have hconst : ∀ r' ∈ Ioc 0 r₀, B r' = B r := fun r' hr' =>
    isPreconnected_Ioc.induction₂' (fun x y => B x = B y)
      (fun x hx => (hB x hx).mono fun y hy => ⟨hy.symm, hy⟩)
      (fun _ _ _ _ _ _ => Eq.trans) hr' hr
  have hlim : Tendsto B (𝓝[Ioc 0 r₀] 0) (𝓝 (B 0)) := by
    have h0 : (0 : ℝ) ∈ Icc 0 r₀ := left_mem_Icc.2 hr₀.le
    have h1 : Tendsto (fun r => h (c r)) (𝓝[Ioc 0 r₀] 0) (𝓝 (h (c 0))) :=
      (h.continuousAt (hch 0 h0)).tendsto.comp ((hc 0 h0).mono Ioc_subset_Icc_self)
    have h2 : Continuous fun z : ℂ => √((‖z ^ p‖ - (z ^ p).re) / 2) := by fun_prop
    exact (h2.tendsto _).comp h1
  have hne : (𝓝[Ioc 0 r₀] (0 : ℝ)).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT hr₀]
    infer_instance
  have h0 : B r = B 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun r' hr' => (hconst r' hr').symm))
    hlim
  have h1 : B 0 = 0 := by simp [B, hc0, hq0, hp.ne']
  have h2 := Real.sqrt_eq_zero'.1 (h0.trans h1)
  exact le_antisymm (Complex.re_le_norm _) (by linarith)

/-- The prongs of one coordinate are prongs of the other. -/
theorem exists_prong {h₁ h₂ : OpenPartialHomeomorph S ℂ} (hp : 0 < p) (hq₁ : q ∈ h₁.source)
    (h₁0 : h₁ q = 0) (hh₁ : ∀ x ∈ h₁.source, x ≠ q → ∃ s : S → ℂ,
      (∀ᶠ w in 𝓝 x, ContinuousAt s w ∧ s w ^ 2 = h₁ w ^ k) ∧ F.HasLevels (fun w => (s w).im) x)
    (hq₂ : q ∈ h₂.source) (h₂0 : h₂ q = 0) (hh₂ : ∀ x ∈ h₂.source, x ≠ q → ∃ s : S → ℂ,
      (∀ᶠ w in 𝓝 x, ContinuousAt s w ∧ s w ^ 2 = h₂ w ^ p) ∧ F.HasLevels (fun w => (s w).im) x)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr : Metric.closedBall 0 r₀ ⊆ h₁.target ∩ h₁.symm ⁻¹' h₂.source) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hζk : ζ ^ k = 1) : ∃ ω : ℂ, ω ^ p = 1 ∧
      ∀ r ∈ Icc 0 r₀, h₂ (h₁.symm (r * ζ)) = ‖h₂ (h₁.symm (r * ζ))‖ * ω := by
  have hz : ∀ r ∈ Icc 0 r₀, (r * ζ : ℂ) ∈ Metric.closedBall (0 : ℂ) r₀ := fun r hr => by
    rw [mem_closedBall_zero_iff, norm_mul, hζ, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1]
    exact hr.2
  have hc0 : h₁.symm ((0 : ℝ) * ζ) = q := by
    rw [Complex.ofReal_zero, zero_mul, ← h₁0, h₁.left_inv hq₁]
  have hc : ContinuousOn (fun r : ℝ => h₁.symm (r * ζ)) (Icc 0 r₀) := fun r h =>
    (ContinuousAt.comp (f := fun r : ℝ => (r * ζ : ℂ)) (h₁.continuousAt_symm (hr (hz r h)).1)
      (by fun_prop)).continuousWithinAt
  have hcq : ∀ r ∈ Ioc 0 r₀, h₁.symm (r * ζ) ≠ q := fun r h e => by
    have h1 := h₁.right_inv (hr (hz r (Ioc_subset_Icc_self h))).1
    rw [e, h₁0, eq_comm, mul_eq_zero, Complex.ofReal_eq_zero] at h1
    exact h1.elim h.1.ne' fun h => by simp [h] at hζ
  have hleaf : ∀ r ∈ Ioc 0 r₀, ∀ Y : S → ℝ, F.HasLevels Y (h₁.symm (r * ζ)) →
      ∀ᶠ r' : ℝ in 𝓝[Ioc 0 r₀] r, Y (h₁.symm (r' * ζ)) = Y (h₁.symm (r * ζ)) :=
    fun r hr' Y hY => by
      have hr'' := Ioc_subset_Icc_self hr'
      obtain ⟨s, hs, hl⟩ := hh₁ _ (h₁.map_target (hr (hz r hr'')).1) (hcq r hr')
      obtain ⟨U, hU, hUi⟩ := (hl.sameLevels hY).exists_mem_nhds
      have hcr : Tendsto (fun r : ℝ => h₁.symm (r * ζ)) (𝓝[Ioc 0 r₀] r) (𝓝 (h₁.symm (r * ζ))) :=
        (hc r hr'').mono Ioc_subset_Icc_self
      have him : ∀ x ∈ Ioc 0 r₀, s (h₁.symm (x * ζ)) ^ 2 = h₁ (h₁.symm (x * ζ)) ^ k →
          (s (h₁.symm (x * ζ))).im = 0 := fun x hx hsx => by
        rw [h₁.right_inv (hr (hz x (Ioc_subset_Icc_self hx))).1, mul_pow, hζk, mul_one,
          ← Complex.ofReal_pow] at hsx
        have h := abs_im_eq_sqrt hsx
        rwa [Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (pow_nonneg hx.1.le k),
          sub_self, zero_div, Real.sqrt_zero, abs_eq_zero] at h
      filter_upwards [hcr.eventually hs, hcr.eventually hU, eventually_mem_nhdsWithin] with
        x h1 h2 h3
      exact (hUi _ h2 _ (mem_of_mem_nhds hU)).1
        ((him x h3 h1.2).trans (him r hr' hs.self_of_nhds.2).symm)
  have hne : ∀ r ∈ Ioc 0 r₀, h₂ (h₁.symm (r * ζ)) ≠ 0 := fun r h e =>
    hcq r h (h₂.injOn (hr (hz r (Ioc_subset_Icc_self h))).2 hq₂ (e.trans h₂0.symm))
  let u : ℝ → ℂ := fun r => h₂ (h₁.symm (r * ζ)) / ‖h₂ (h₁.symm (r * ζ))‖
  have hu : ∀ r ∈ Ioc 0 r₀, u r ^ p = 1 := fun r h => by
    have hre := norm_eq_re_of_leaf hp h₂0 hh₂ hr₀ hc hc0 (fun r h => (hr (hz r h)).2) hcq hleaf h
    have him : (h₂ (h₁.symm (r * ζ)) ^ p).im = 0 := by
      have h1 := Complex.sq_norm (h₂ (h₁.symm (r * ζ)) ^ p)
      rw [Complex.normSq_apply, hre] at h1
      nlinarith
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (by simpa using hne r h)), ← Complex.ofReal_pow,
      ← norm_pow]
    exact Complex.ext hre him
  have hfin : {z : ℂ | z ^ p = 1}.Finite :=
    (Polynomial.nthRootsFinset p (1 : ℂ)).finite_toSet.subset fun z hz =>
      (Polynomial.mem_nthRootsFinset hp 1).2 hz
  have huc : ContinuousOn u (Ioc 0 r₀) := fun r h => by
    have h1 : ContinuousWithinAt (fun r : ℝ => h₂ (h₁.symm (r * ζ))) (Ioc 0 r₀) r :=
      ContinuousAt.comp_continuousWithinAt (f := fun r : ℝ => h₁.symm (r * ζ))
        (h₂.continuousAt (hr (hz r (Ioc_subset_Icc_self h))).2)
        ((hc r (Ioc_subset_Icc_self h)).mono Ioc_subset_Icc_self)
    exact h1.div (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt h1.norm)
      (by simpa using hne r h)
  refine ⟨u r₀, hu r₀ ⟨hr₀, le_rfl⟩, fun r h => ?_⟩
  rcases h.1.eq_or_lt with rfl | h0
  · rw [hc0, h₂0, norm_zero, Complex.ofReal_zero, zero_mul]
  · rw [isPreconnected_Ioc.constant_of_mapsTo hfin.isDiscrete huc (fun r h => hu r h)
      ⟨hr₀, le_rfl⟩ ⟨h0, h.2⟩]
    exact (mul_div_cancel₀ _ (by simpa using hne r ⟨h0, h.2⟩)).symm

/-- A coordinate with at least one prong has no fewer prongs than any other. -/
theorem HasProngs.le (hk : F.HasProngs q k) (hp : F.HasProngs q p) (h0 : 0 < p) : k ≤ p := by
  rcases k.eq_zero_or_pos with rfl | hk0
  · exact Nat.zero_le p
  obtain ⟨h₁, hq₁, h₁0, hh₁⟩ := hk
  obtain ⟨h₂, hq₂, h₂0, hh₂⟩ := hp
  obtain ⟨r₀, hr₀, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (h₁.open_target.mem_nhds (h₁.map_source hq₁))
      ((h₁.tendsto_symm hq₁).eventually (h₂.open_source.mem_nhds hq₂)))
  rw [h₁0] at hr
  have key : ∀ ζ ∈ Polynomial.nthRootsFinset k (1 : ℂ), ‖ζ‖ = 1 ∧ ∃ ω : ℂ, ω ^ p = 1 ∧
      ∀ r ∈ Icc 0 r₀, h₂ (h₁.symm (r * ζ)) = ‖h₂ (h₁.symm (r * ζ))‖ * ω := fun ζ hζ => by
    have h1 := (Polynomial.mem_nthRootsFinset hk0 1).1 hζ
    have h2 := Complex.norm_eq_one_of_pow_eq_one h1 hk0.ne'
    exact ⟨h2, exists_prong h0 hq₁ h₁0 hh₁ hq₂ h₂0 hh₂ hr₀ hr h2 h1⟩
  choose! hn ω hω hω' using key
  rw [← (Complex.isPrimitiveRoot_exp k hk0.ne').card_nthRootsFinset,
    ← (Complex.isPrimitiveRoot_exp p h0.ne').card_nthRootsFinset]
  have hinj : ∀ ζ ∈ Polynomial.nthRootsFinset k (1 : ℂ), ∀ ζ' ∈ Polynomial.nthRootsFinset k (1 : ℂ),
      ω ζ = ω ζ' → ‖h₂ (h₁.symm (r₀ * ζ))‖ ≤ ‖h₂ (h₁.symm (r₀ * ζ'))‖ → ζ = ζ' :=
    fun ζ hζ ζ' hζ' he hle => by
      have hz : ∀ ζ ∈ Polynomial.nthRootsFinset k (1 : ℂ), ∀ r ∈ Icc 0 r₀,
          (r * ζ : ℂ) ∈ Metric.closedBall (0 : ℂ) r₀ := fun ζ hζ r hr => by
        rw [mem_closedBall_zero_iff, norm_mul, hn ζ hζ, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr.1]
        exact hr.2
      have hr₀' : r₀ ∈ Icc 0 r₀ := right_mem_Icc.2 hr₀.le
      have hcont : ContinuousOn (fun r : ℝ => ‖h₂ (h₁.symm (r * ζ'))‖) (Icc 0 r₀) := fun r h =>
        (ContinuousAt.comp (f := fun r : ℝ => h₁.symm (r * ζ'))
          (h₂.continuousAt (hr (hz ζ' hζ' r h)).2)
          (ContinuousAt.comp (f := fun r : ℝ => (r * ζ' : ℂ))
            (h₁.continuousAt_symm (hr (hz ζ' hζ' r h)).1) (by fun_prop))).norm.continuousWithinAt
      have h0' : ‖h₂ (h₁.symm ((0 : ℝ) * ζ'))‖ = 0 := by
        rw [Complex.ofReal_zero, zero_mul, ← h₁0, h₁.left_inv hq₁, h₂0, norm_zero]
      obtain ⟨r, hr', hrr⟩ := intermediate_value_Icc hr₀.le hcont
        ⟨h0'.le.trans (norm_nonneg (h₂ (h₁.symm (r₀ * ζ)))), hle⟩
      have h1 : h₂ (h₁.symm (r * ζ')) = h₂ (h₁.symm (r₀ * ζ)) := by
        rw [hω' ζ' hζ' r hr', hω' ζ hζ r₀ hr₀', he]
        exact congrArg (fun x : ℝ => (x : ℂ) * ω ζ') hrr
      have h2 : (r * ζ' : ℂ) = r₀ * ζ := h₁.symm.injOn (hr (hz ζ' hζ' r hr')).1
        (hr (hz ζ hζ r₀ hr₀')).1 (h₂.injOn (hr (hz ζ' hζ' r hr')).2 (hr (hz ζ hζ r₀ hr₀')).2 h1)
      have h3 := congrArg norm h2
      rw [norm_mul, norm_mul, hn ζ hζ, hn ζ' hζ', mul_one, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hr'.1, Real.norm_of_nonneg hr₀.le] at h3
      rw [h3] at h2
      exact (mul_left_cancel₀ (by exact_mod_cast hr₀.ne') h2).symm
  refine Finset.card_le_card_of_injOn ω
    (fun ζ hζ => (Polynomial.mem_nthRootsFinset h0 1).2 (hω ζ hζ)) fun ζ hζ ζ' hζ' he => ?_
  rcases le_total ‖h₂ (h₁.symm (r₀ * ζ))‖ ‖h₂ (h₁.symm (r₀ * ζ'))‖ with h | h
  · exact hinj ζ hζ ζ' hζ' he h
  · exact (hinj ζ' hζ' ζ hζ he.symm h).symm

/-- **The number of prongs** is well defined. -/
theorem HasProngs.unique (hk : F.HasProngs q k) (hp : F.HasProngs q p) (hk0 : 0 < k) (hp0 : 0 < p) :
    k = p :=
  (hk.le hp hp0).antisymm (hp.le hk hk0)

end SingularFoliation

end Surface
