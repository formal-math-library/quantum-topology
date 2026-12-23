import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscInjective
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.HandleWall
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion

/-!
# The caps of a disc cut and the sides of a disc at a circle

In the slab of a disc cut the new edge is two caps, the graphs of the handle's height over the
round disc, and the middle between them is a cell. A disc in an edge with a horizontal circle of a
meridian chart as rim holds exactly one of the two bands beside the circle.

## Main definitions

* `Canon.Chartwise.capMap`, `Canon.Chartwise.bandCapMap`, `Canon.Chartwise.middleMap`

## Main results

* `Canon.Chartwise.handleModel_neg_iff`, `Canon.Chartwise.handleModel_eq_zero_iff`
* `Canon.Chartwise.IsMeridianChart.exists_side`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {τ s : ℝ}

/-- Over the unit disc the model is negative below the handle's height. -/
theorem handleModel_neg_iff (hτ : 0 < τ) {p : ℂ × ℝ} (hp : ‖p.1‖ ≤ 1) :
    handleModel τ p < 0 ↔ |p.2| < handleHeight τ p.1 := by
  rw [← not_le, handleModel_nonneg_iff hτ hp, not_le]

/-- The height at the rim is the whole half thickness. -/
theorem handleHeight_of_norm_eq {w : ℂ} (hw : ‖w‖ = 1) : handleHeight τ w = τ := by
  simp [handleHeight, hw, glueInv]

/-- Over the unit disc, up to the height `τ`, the model vanishes exactly at the handle's height. -/
theorem handleModel_eq_zero_iff (hτ : 0 < τ) {p : ℂ × ℝ} (hp : ‖p.1‖ ≤ 1) (ht : |p.2| ≤ τ) :
    handleModel τ p = 0 ↔ |p.2| = handleHeight τ p.1 := by
  constructor
  · intro h0
    refine ((handleModel_nonneg_iff hτ hp).1 h0.ge).antisymm' ?_
    by_contra hlt
    rw [not_le] at hlt
    rcases hp.lt_or_eq with hw | hw
    · set H := handleHeight τ p.1
      have hH := handleHeight_mem hτ hp
      have h1 : 0 ≤ handleModel τ (p.1, H) :=
        (handleModel_nonneg_iff hτ (p := (p.1, H)) hp).2 (le_abs_self H)
      have hu : 0 < 1 - ‖p.1‖ ^ 2 := by nlinarith [norm_nonneg p.1]
      have hsq : (H / τ) ^ 2 < (p.2 / τ) ^ 2 := by
        rw [div_pow, div_pow, ← sq_abs p.2]
        exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hlt hH.1.le two_ne_zero) (by positivity)
      have hx : 0 < 1 - (p.2 / τ) ^ 2 := by
        by_contra hx
        rw [not_lt] at hx
        rw [handleModel, expNegInvGlue.zero_of_nonpos hx] at h0
        linarith
      have h2 : expNegInvGlue (1 - (p.2 / τ) ^ 2) < expNegInvGlue (1 - (H / τ) ^ 2) :=
        DehnLemma.strictMonoOn_expNegInvGlue (mem_Ici.2 hx.le) (mem_Ici.2 (by linarith))
          (by linarith)
      have h3 : handleModel τ (p.1, H) < handleModel τ p :=
        sub_lt_sub_left (mul_lt_mul_of_pos_left h2 (by positivity)) _
      linarith
    · rw [handleHeight_of_norm_eq hw] at hlt
      linarith
  · intro h
    refine le_antisymm ?_ ((handleModel_nonneg_iff hτ hp).2 h.ge)
    by_cases hw : ‖p.1‖ = 1
    · have h0 : p.2 ^ 2 = τ ^ 2 := by rw [← sq_abs, h, handleHeight_of_norm_eq hw]
      simp [handleModel, hw, div_pow, h0, hτ.ne', expNegInvGlue.zero]
    · by_contra hpos
      rw [not_le] at hpos
      -- a slightly lower point still has positive model
      have hc : Continuous fun t => handleModel τ (p.1, t) :=
        (contDiff_handleModel τ).continuous.comp (continuous_const.prodMk continuous_id)
      have hH := handleHeight_mem hτ hp
      have hev : ∀ᶠ t in 𝓝 |p.2|, 0 < handleModel τ (p.1, t) :=
        hc.continuousAt.eventually_const_lt (by
          have : handleModel τ (p.1, |p.2|) = handleModel τ p := by
            simp [handleModel, div_pow, sq_abs]
          linarith)
      obtain ⟨t, ht1, ht2, ht3⟩ : ∃ t, t < |p.2| ∧ 0 < t ∧ 0 < handleModel τ (p.1, t) :=
        (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[<] |p.2|, t < |p.2|)
          (((eventually_gt_nhds (show 0 < |p.2| from h ▸ hH.1)).filter_mono
            nhdsWithin_le_nhds).and (hev.filter_mono nhdsWithin_le_nhds))).exists
      have h5 := (handleModel_nonneg_iff hτ (p := (p.1, t)) hp).1 ht3.le
      rw [abs_of_pos ht2] at h5
      linarith

variable {N : Type*} [TopologicalSpace N]

/-- The cap of a disc cut on the side `s`. -/
def capMap (e : ℂ × ℝ → N) (τ s : ℝ) (w : ℂ) : N :=
  e (w, s * handleHeight τ w)

/-- The cap on the side `s` continued by the band down to the other side, as one disc. -/
def bandCapMap (e : ℂ × ℝ → N) (τ s : ℝ) (z : ℂ) : N :=
  if ‖z‖ ≤ 1 / 2 then capMap e τ s ((2 : ℝ) • z)
  else e (‖z‖⁻¹ • z, s * τ * (3 - 4 * ‖z‖))

/-- The middle between the caps, parametrised by the cylinder. -/
def middleMap (e : ℂ × ℝ → N) (τ : ℝ) (p : ℂ × ℝ) : N :=
  e (p.1, p.2 * handleHeight τ p.1)

variable {e : OpenPartialHomeomorph (ℂ × ℝ) N}

/-- The caps and the middle lie in the slab. -/
theorem mem_slab_of_height (hτ : 0 < τ) {w : ℂ} (hw : ‖w‖ ≤ 1) {u : ℝ} (hu : |u| ≤ 1) :
    (w, u * handleHeight τ w) ∈ slab τ := by
  have hH := handleHeight_mem hτ hw
  refine ⟨mem_closedBall_zero_iff.2 (by linarith), abs_le.1 ?_⟩
  rw [abs_mul, abs_of_pos hH.1]
  exact (mul_le_of_le_one_left hH.1.le hu).trans hH.2

/-- A cap is a disc. -/
theorem isDiscMap_capMap (hτ : 0 < τ) (hsrc : slab τ ⊆ e.source) (hs : |s| = 1) :
    IsDiscMap (capMap e τ s) := by
  refine ⟨e.continuousOn.comp (continuousOn_id.prodMk
      (continuousOn_const.mul continuousOn_handleHeight)) fun w hw =>
        hsrc (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hw) hs.le),
    fun a ha b hb h => ?_⟩
  exact congrArg Prod.fst (e.injOn
    (hsrc (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 ha) hs.le))
    (hsrc (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hb) hs.le)) h)

/-- The rim of a cap. -/
theorem capMap_image_sphere :
    capMap (e : ℂ × ℝ → N) τ s '' sphere 0 1 = (fun u => e (u, s * τ)) '' sphere 0 1 :=
  image_congr fun u hu => by
    simp [capMap, handleHeight_of_norm_eq (mem_sphere_zero_iff_norm.1 hu)]

/-- The middle is a cell. -/
theorem middleMap_spec (hτ : 0 < τ) (hsrc : slab τ ⊆ e.source) :
    ContinuousOn (middleMap e τ) (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      InjOn (middleMap e τ) (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have hm : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (p.1, p.2 * handleHeight τ p.1) ∈ e.source := fun p hp =>
    hsrc (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hp.1) (abs_le.2 hp.2))
  refine ⟨e.continuousOn.comp (continuous_fst.continuousOn.prodMk
    (continuous_snd.continuousOn.mul (continuousOn_handleHeight.comp continuous_fst.continuousOn
      fun p hp => hp.1))) hm, fun a ha b hb h => ?_⟩
  have h' := e.injOn (hm a ha) (hm b hb) h
  have h1 : a.1 = b.1 := (Prod.ext_iff.1 h').1
  refine Prod.ext h1 (mul_right_cancel₀
    (handleHeight_mem hτ (mem_closedBall_zero_iff.1 ha.1)).1.ne' ?_)
  have h2 : a.2 * handleHeight τ a.1 = b.2 * handleHeight τ b.1 := (Prod.ext_iff.1 h').2
  rwa [← h1] at h2

/-- The middle is the part of the solid cylinder where the model is not positive. -/
theorem mem_image_middleMap_iff (hτ : 0 < τ) (hsrc : slab τ ⊆ e.source) {p : ℂ × ℝ}
    (hp : p ∈ e.source) :
    e p ∈ middleMap e τ '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ↔
      ‖p.1‖ ≤ 1 ∧ |p.2| ≤ handleHeight τ p.1 := by
  constructor
  · rintro ⟨⟨w, u⟩, ⟨hw, hu⟩, h⟩
    have hw' := mem_closedBall_zero_iff.1 hw
    have := e.injOn (hsrc (mem_slab_of_height hτ hw' (abs_le.2 hu))) hp h
    subst this
    refine ⟨hw', ?_⟩
    show |u * handleHeight τ w| ≤ _
    rw [abs_mul, abs_of_pos (handleHeight_mem hτ hw').1]
    exact mul_le_of_le_one_left (handleHeight_mem hτ hw').1.le (abs_le.2 hu)
  · rintro ⟨hw, ht⟩
    have hH := (handleHeight_mem hτ hw).1
    refine ⟨(p.1, p.2 / handleHeight τ p.1),
      ⟨mem_closedBall_zero_iff.2 hw, abs_le.1 ?_⟩, ?_⟩
    · rwa [abs_div, abs_of_pos hH, div_le_one hH]
    · simp [middleMap, div_mul_cancel₀ _ hH.ne']

/-- The cap with the band is a disc. -/
theorem isDiscMap_bandCapMap [T2Space N] (hτ : 0 < τ) (hsrc : slab τ ⊆ e.source) (hs : |s| = 1) :
    IsDiscMap (bandCapMap e τ s) := by
  set A₁ := {z : ℂ | ‖z‖ ≤ 1 / 2}
  set A₂ := {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have h₁ : MapsTo (fun z : ℂ => (2 : ℝ) • z) A₁ (closedBall 0 1) := fun z (hz : ‖z‖ ≤ 1 / 2) => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hdir : ∀ z : ℂ, z ≠ 0 → ‖‖z‖⁻¹ • z‖ = 1 := fun z hz => by simp [hz]
  have hne : ∀ z ∈ A₂, z ≠ 0 := fun z hz h => by
    have := hz.1
    rw [h, norm_zero] at this
    norm_num at this
  have h₂ : MapsTo (fun z : ℂ => (‖z‖⁻¹ • z, s * τ * (3 - 4 * ‖z‖))) A₂ (slab τ) := fun z hz => by
    refine ⟨mem_closedBall_zero_iff.2 (by rw [hdir z (hne z hz)]; linarith), abs_le.1 ?_⟩
    rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hτ]
    exact mul_le_of_le_one_right hτ.le (abs_le.2 ⟨by linarith [hz.2], by linarith [hz.1]⟩)
  have hA₁ : IsClosed A₁ := isClosed_le continuous_norm continuous_const
  have hA₂ : IsClosed A₂ := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have e₂ : ∀ z ∈ A₂, bandCapMap e τ s z = e (‖z‖⁻¹ • z, s * τ * (3 - 4 * ‖z‖)) := fun z hz => by
    by_cases h : ‖z‖ ≤ 1 / 2
    · have hh : ‖z‖ = 1 / 2 := le_antisymm h hz.1
      simp only [bandCapMap, if_pos h, capMap]
      rw [handleHeight_of_norm_eq (by simp [hh]), hh]
      norm_num
    · exact if_neg h
  have hcov : closedBall (0 : ℂ) 1 = A₁ ∪ A₂ := by
    ext z
    simp only [mem_closedBall_zero_iff, A₁, A₂, mem_union, mem_ofPred_eq]
    constructor
    · exact fun h => (le_total ‖z‖ (1 / 2)).imp_right fun h' => ⟨h', h⟩
    · rintro (h | h) <;> [linarith; exact h.2]
  have hcap := isDiscMap_capMap hτ hsrc hs
  have c₁ : ContinuousOn (bandCapMap (e : ℂ × ℝ → N) τ s) A₁ :=
    (hcap.continuousOn.comp (by fun_prop) h₁).congr fun z hz => if_pos hz
  have c₂ : ContinuousOn (bandCapMap (e : ℂ × ℝ → N) τ s) A₂ := by
    refine (e.continuousOn.comp ?_ fun z hz => hsrc (h₂ hz)).congr e₂
    exact ((continuousOn_id.norm.inv₀ fun z hz => norm_ne_zero_iff.2 (hne z hz)).smul
      continuousOn_id).prodMk (by fun_prop)
  refine ⟨hcov ▸ c₁.union_of_isClosed c₂ hA₁ hA₂, ?_⟩
  -- the height of a point of the cap tells it from the band
  have hkey : ∀ a ∈ A₁, ∀ b ∈ A₂, bandCapMap (e : ℂ × ℝ → N) τ s a = bandCapMap e τ s b →
      a = b := fun a ha b hb h => by
    rw [show bandCapMap (e : ℂ × ℝ → N) τ s a = capMap e τ s ((2 : ℝ) • a) from if_pos ha,
      e₂ b hb] at h
    have h' := e.injOn (hsrc (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 (h₁ ha)) hs.le))
      (hsrc (h₂ hb)) h
    have h1 : (2 : ℝ) • a = ‖b‖⁻¹ • b := congrArg Prod.fst h'
    have hn : ‖(2 : ℝ) • a‖ = 1 := by rw [h1]; exact hdir b (hne b hb)
    have h2 : s * handleHeight τ ((2 : ℝ) • a) = s * τ * (3 - 4 * ‖b‖) := congrArg Prod.snd h'
    rw [handleHeight_of_norm_eq hn] at h2
    have hst : s * τ ≠ 0 := mul_ne_zero (fun h0 => by simp [h0] at hs) hτ.ne'
    have h3 : (1 : ℝ) = 3 - 4 * ‖b‖ := mul_left_cancel₀ hst (by linarith)
    rw [show ‖b‖ = (2 : ℝ)⁻¹ by linarith, inv_inv] at h1
    exact smul_right_injective ℂ (two_ne_zero (α := ℝ)) h1
  intro a ha b hb h
  rw [hcov] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [show bandCapMap (e : ℂ × ℝ → N) τ s a = capMap e τ s ((2 : ℝ) • a) from if_pos ha,
      show bandCapMap (e : ℂ × ℝ → N) τ s b = capMap e τ s ((2 : ℝ) • b) from if_pos hb] at h
    exact smul_right_injective ℂ (two_ne_zero (α := ℝ)) (hcap.injOn (h₁ ha) (h₁ hb) h)
  · exact hkey a ha b hb h
  · exact (hkey b hb a ha h.symm).symm
  · rw [e₂ a ha, e₂ b hb] at h
    have h' := e.injOn (hsrc (h₂ ha)) (hsrc (h₂ hb)) h
    have h1 : ‖a‖⁻¹ • a = ‖b‖⁻¹ • b := congrArg Prod.fst h'
    have h2 : s * τ * (3 - 4 * ‖a‖) = s * τ * (3 - 4 * ‖b‖) := congrArg Prod.snd h'
    have hst : s * τ ≠ 0 := mul_ne_zero (fun h0 => by simp [h0] at hs) hτ.ne'
    have hn : ‖a‖ = ‖b‖ := by linarith [mul_left_cancel₀ hst h2]
    rw [hn] at h1
    exact smul_right_injective ℂ (inv_ne_zero (norm_ne_zero_iff.2 (hne b hb))) h1

/-- The cap with the band consists of the cap and the band. -/
theorem bandCapMap_image (hτ : 0 < τ) (hs : |s| = 1) :
    bandCapMap (e : ℂ × ℝ → N) τ s '' closedBall 0 1 =
      capMap e τ s '' closedBall 0 1 ∪ e '' (sphere 0 1 ×ˢ Icc (-τ) τ) := by
  have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) ?_
  · rw [mem_closedBall_zero_iff] at hz
    by_cases h : ‖z‖ ≤ 1 / 2
    · refine Or.inl ⟨(2 : ℝ) • z, ?_, (if_pos h).symm⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    · refine Or.inr ⟨(‖z‖⁻¹ • z, s * τ * (3 - 4 * ‖z‖)), ⟨?_, abs_le.1 ?_⟩, (if_neg h).symm⟩
      · have : z ≠ 0 := fun h0 => h (by norm_num [h0])
        simp [this]
      · rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hτ]
        exact mul_le_of_le_one_right hτ.le (abs_le.2 ⟨by linarith, by linarith [not_le.1 h]⟩)
  · rintro _ (⟨w, hw, rfl⟩ | ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩)
    · rw [mem_closedBall_zero_iff] at hw
      have hn : ‖(1 / 2 : ℝ) • w‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith
      refine ⟨(1 / 2 : ℝ) • w, mem_closedBall_zero_iff.2 (by linarith), ?_⟩
      rw [show bandCapMap (e : ℂ × ℝ → N) τ s ((1 / 2 : ℝ) • w) =
        capMap e τ s ((2 : ℝ) • (1 / 2 : ℝ) • w) from if_pos hn, smul_smul]
      norm_num
    · rw [mem_sphere_zero_iff_norm] at hu
      set r := (3 - s * t / τ) / 4
      have hb : |s * t / τ| ≤ 1 := by
        rw [abs_div, abs_mul, hs, one_mul, abs_of_pos hτ, div_le_one hτ]
        exact abs_le.2 ht
      obtain ⟨hb1, hb2⟩ := abs_le.1 hb
      have hr : 1 / 2 ≤ r ∧ r ≤ 1 := ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
      have hnr : ‖r • u‖ = r := by
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
      refine ⟨r • u, mem_closedBall_zero_iff.2 (hnr.trans_le hr.2), ?_⟩
      have h4 : s * τ * (3 - 4 * r) = t := by
        simp only [r]
        field_simp
        linear_combination t * hss
      by_cases h : ‖r • u‖ ≤ 1 / 2
      · have hr' : r = 1 / 2 := le_antisymm (hnr ▸ h) hr.1
        rw [show bandCapMap (e : ℂ × ℝ → N) τ s (r • u) = capMap e τ s ((2 : ℝ) • r • u) from
          if_pos h, smul_smul, hr']
        norm_num [capMap, handleHeight_of_norm_eq hu]
        rw [hr'] at h4
        norm_num at h4
        rw [h4]
      · rw [show bandCapMap (e : ℂ × ℝ → N) τ s (r • u) =
          e (‖r • u‖⁻¹ • r • u, s * τ * (3 - 4 * ‖r • u‖)) from if_neg h, hnr, h4,
          inv_smul_smul₀ (by linarith)]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {f : N → ℝ}

/-- A disc in the edge with a horizontal circle of the chart as rim holds one band beside the
circle and misses the other. -/
theorem IsMeridianChart.exists_side [T2Space N] (he : IsMeridianChart f e)
    (hX : HasPlaneCharts {x // f x = 0}) {q : ℂ → N} (hq : IsDiscMap q)
    (hqz : MapsTo q (closedBall 0 1) {x | f x = 0}) {a δ : ℝ} (hδ : 0 < δ)
    (hrim : q '' sphere 0 1 = (fun u => e (u, a)) '' sphere 0 1)
    (hsrc : ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t - a| ≤ δ → (u, t) ∈ e.source) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t - a| ≤ δ →
      (e (u, t) ∈ q '' closedBall 0 1 ↔ 0 ≤ s * (t - a)) := by
  classical
  let X := {x // f x = 0}
  have hz0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  let Q : ℂ → X := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨q z, hqz hz⟩ else ⟨q 0, hqz hz0⟩
  have hQ : ∀ z ∈ closedBall (0 : ℂ) 1, (Q z : N) = q z := fun z hz => by simp only [Q, dif_pos hz]
  have hQd : IsDiscMap Q :=
    ⟨Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hq.continuousOn.congr hQ),
      fun z hz w hw h => hq.injOn hz hw (by rw [← hQ z hz, h, hQ w hw])⟩
  have hopen : IsOpen (Q '' ball 0 1) := hQd.isOpen_image_ball hX
  have hclosed : IsClosed (Q '' closedBall 0 1) := hQd.isCompact_image.isClosed
  have hmemQ : ∀ x : X, x ∈ Q '' closedBall 0 1 ↔ (x : N) ∈ q '' closedBall 0 1 := fun x =>
    ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, by rw [← hQ z hz, h]⟩,
      fun ⟨z, hz, h⟩ => ⟨z, hz, Subtype.ext ((hQ z hz).trans h)⟩⟩
  have hz : ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t - a| ≤ δ → f (e (u, t)) = 0 := fun u t hu ht =>
    (he.eq_zero_iff _ (hsrc u t hu ht)).2 hu
  have hca : ∀ u : ℂ, ‖u‖ = 1 → e (u, a) ∈ q '' sphere 0 1 := fun u hu =>
    hrim.symm ▸ mem_image_of_mem (fun u => e (u, a)) (mem_sphere_zero_iff_norm.2 hu)
  -- a band beside the circle is in or out
  have key : ∀ J : Set ℝ, IsPreconnected J → (∀ t ∈ J, |t - a| ≤ δ ∧ t ≠ a) →
      (∀ u t, ‖u‖ = 1 → t ∈ J → e (u, t) ∈ q '' closedBall 0 1) ∨
        ∀ u t, ‖u‖ = 1 → t ∈ J → e (u, t) ∉ q '' closedBall 0 1 := by
    intro J hJ hJa
    let P : (sphere (0 : ℂ) 1) × J → X := fun p =>
      ⟨e (p.1, p.2), hz _ _ (mem_sphere_zero_iff_norm.1 p.1.2) (hJa _ p.2.2).1⟩
    have hP : Continuous P := Continuous.subtype_mk (e.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      fun p => hsrc _ _ (mem_sphere_zero_iff_norm.1 p.1.2) (hJa _ p.2.2).1) _
    have : PreconnectedSpace (sphere (0 : ℂ) 1) := isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1)
    have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.1 hJ
    have hcov : range P ⊆ Q '' ball 0 1 ∪ (Q '' closedBall 0 1)ᶜ := by
      rintro _ ⟨⟨u, t⟩, rfl⟩
      by_cases h : P (u, t) ∈ Q '' closedBall 0 1
      · obtain ⟨z, hzB, hzP⟩ := h
        refine Or.inl ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hzB).lt_of_ne
          fun h1 => ?_), hzP⟩
        obtain ⟨v, hv, hve⟩ := hrim.subset ⟨z, mem_sphere_zero_iff_norm.2 h1, rfl⟩
        have hzP' : q z = e (u, t) := (hQ z hzB).symm.trans (congrArg Subtype.val hzP)
        have := congrArg Prod.snd (e.injOn
          (hsrc _ a (mem_sphere_zero_iff_norm.1 hv) (by simp [hδ.le]))
          (hsrc _ _ (mem_sphere_zero_iff_norm.1 u.2) (hJa _ t.2).1) (hve.trans hzP'))
        exact (hJa _ t.2).2 this.symm
      · exact Or.inr h
    rcases (em (range P ∩ Q '' ball 0 1).Nonempty) with hne | hne
    · refine Or.inl fun u t hu ht => ?_
      have := (isPreconnected_range hP).subset_left_of_subset_union hopen hclosed.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) hcov hne
        (mem_range_self (⟨u, mem_sphere_zero_iff_norm.2 hu⟩, ⟨t, ht⟩))
      exact (hmemQ _).1 (image_mono ball_subset_closedBall this)
    · refine Or.inr fun u t hu ht hm => ?_
      rcases hcov (mem_range_self (⟨u, mem_sphere_zero_iff_norm.2 hu⟩, ⟨t, ht⟩)) with h | h
      · exact hne ⟨_, mem_range_self _, h⟩
      · exact h ((hmemQ _).2 hm)
  obtain ⟨v, hv⟩ : ∃ v : ℂ, ‖v‖ = 1 := ⟨1, by simp⟩
  -- an open part of the edge round a point of the circle
  let W : Set X := Subtype.val ⁻¹' (e '' (e.source ∩ {p | |p.2 - a| < δ}))
  have hWo : IsOpen W := (e.isOpen_image_of_subset_source (e.open_source.inter
    (isOpen_lt (by fun_prop) continuous_const)) inter_subset_left).preimage continuous_subtype_val
  let xv : X := ⟨e (v, a), hz v a hv (by simp [hδ.le])⟩
  have hxW : xv ∈ W := ⟨(v, a), ⟨hsrc v a hv (by simp [hδ.le]), by simp [hδ]⟩, rfl⟩
  obtain ⟨z, hzS, hzv⟩ := hca v hv
  have hzQ : Q z = xv := Subtype.ext ((hQ z (sphere_subset_closedBall hzS)).trans hzv)
  have hnotboth : ¬ ∀ u t, ‖u‖ = 1 → |t - a| ≤ δ → e (u, t) ∈ q '' closedBall 0 1 := fun hall => by
    refine hQd.notMem_interior hX (mem_sphere_zero_iff_norm.1 hzS) ?_
    rw [hzQ, mem_interior_iff_mem_nhds]
    refine mem_of_superset (hWo.mem_nhds hxW) fun y hy => ?_
    obtain ⟨⟨u, t⟩, ⟨hus, ht⟩, hy'⟩ := hy
    refine (hmemQ y).2 (hy' ▸ hall u t ((he.eq_zero_iff _ hus).1 ?_) (le_of_lt ht))
    rw [hy']
    exact y.2
  have hone : ∃ u t, ‖u‖ = 1 ∧ |t - a| ≤ δ ∧ t ≠ a ∧ e (u, t) ∈ q '' closedBall 0 1 := by
    obtain ⟨y, hyW, ⟨w, hw, rfl⟩⟩ := mem_closure_iff.1
      (hzQ ▸ hQd.mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hzS).le) W hWo hxW
    obtain ⟨⟨u, t⟩, ⟨hus, ht⟩, hy'⟩ := hyW
    rw [hQ w (ball_subset_closedBall hw)] at hy'
    have hu : ‖u‖ = 1 := (he.eq_zero_iff _ hus).1 (by
      rw [hy']; exact hqz (ball_subset_closedBall hw))
    refine ⟨u, t, hu, le_of_lt ht, fun hta => ?_, w, ball_subset_closedBall hw, hy'.symm⟩
    obtain ⟨z', hz', hz'e⟩ := hca u hu
    have := hq.injOn (sphere_subset_closedBall hz') (ball_subset_closedBall hw)
      (hz'e.trans (hta ▸ hy'))
    rw [this, mem_sphere_zero_iff_norm] at hz'
    exact (mem_ball_zero_iff.1 hw).ne hz'
  have hup := key (Ioc a (a + δ)) isPreconnected_Ioc fun t ht =>
    ⟨abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, ht.1.ne'⟩
  have hdn := key (Ico (a - δ) a) isPreconnected_Ico fun t ht =>
    ⟨abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, ht.2.ne⟩
  have hIoc : ∀ {t}, |t - a| ≤ δ → a < t → t ∈ Ioc a (a + δ) := fun {t} ht h =>
    ⟨h, by linarith [(abs_le.1 ht).2]⟩
  have hIco : ∀ {t}, |t - a| ≤ δ → t < a → t ∈ Ico (a - δ) a := fun {t} ht h =>
    ⟨by linarith [(abs_le.1 ht).1], h⟩
  have hat : ∀ u, ‖u‖ = 1 → e (u, a) ∈ q '' closedBall 0 1 := fun u hu =>
    image_mono sphere_subset_closedBall (hca u hu)
  rcases hup with hu1 | hu1 <;> rcases hdn with hd1 | hd1
  · refine (hnotboth fun u t hu ht => ?_).elim
    rcases lt_trichotomy t a with h | rfl | h
    exacts [hd1 u t hu (hIco ht h), hat u hu, hu1 u t hu (hIoc ht h)]
  · refine ⟨1, Or.inl rfl, fun u t hu ht => ?_⟩
    rw [one_mul, sub_nonneg]
    rcases lt_trichotomy t a with h | rfl | h
    · exact iff_of_false (hd1 u t hu (hIco ht h)) h.not_ge
    · exact iff_of_true (hat u hu) le_rfl
    · exact iff_of_true (hu1 u t hu (hIoc ht h)) h.le
  · refine ⟨-1, Or.inr rfl, fun u t hu ht => ?_⟩
    rw [neg_one_mul, neg_nonneg, sub_nonpos]
    rcases lt_trichotomy t a with h | rfl | h
    · exact iff_of_true (hd1 u t hu (hIco ht h)) h.le
    · exact iff_of_true (hat u hu) le_rfl
    · exact iff_of_false (hu1 u t hu (hIoc ht h)) h.not_ge
  · obtain ⟨u, t, hu, ht, hta, hm⟩ := hone
    rcases lt_or_gt_of_ne hta with h | h
    · exact absurd hm (hd1 u t hu (hIco ht h))
    · exact absurd hm (hu1 u t hu (hIoc ht h))

end Canon.Chartwise
