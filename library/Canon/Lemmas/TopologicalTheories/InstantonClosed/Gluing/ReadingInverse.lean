/-
Curves through the points of a space parametrised by a reading.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliReading
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Curves parametrised by a reading

Let an injective continuous function on a neighbourhood show that the space is a subset of a line
there, and let a second function, the reading, have positive derivative along a continuous curve
through each point.  Then the reading is itself injective near each point and its inverse is a
curve with neighbourhoods of the point as images, which is near each of its times the curve of
the point there, traversed with positive speed.

## Main results

* `FarTopology.InstantonClosed.image_Ioo_mem_nhds`: the images of the curves are neighbourhoods.
* `FarTopology.InstantonClosed.exists_readingChart`: the curve parametrised by the reading.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {X : Type*} [TopologicalSpace X] {U : Set X} {P ℓ : X → ℝ} {γ : ℝ → X} {x : X}

/-- A continuous injective function on a compact set has a continuous inverse on its image. -/
theorem exists_continuousOn_inverse_of_injOn {K : Set X} (hK : IsCompact K) (hc : ContinuousOn P K)
    (hi : InjOn P K) (x₀ : X) : ∃ j : ℝ → X, ContinuousOn j (P '' K) ∧
      ∀ z ∈ K, j (P z) = z := by
  have : Nonempty X := ⟨x₀⟩
  refine ⟨Function.invFunOn P K, continuousOn_iff_isClosed.2 fun C hC =>
    ⟨P '' (K ∩ C), ((hK.inter_right hC).image_of_continuousOn
      (hc.mono inter_subset_left)).isClosed, ?_⟩, fun z hz => hi.leftInvOn_invFunOn hz⟩
  ext p
  constructor
  · rintro ⟨hp, z, hz, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hz] at hp
    exact ⟨⟨z, ⟨hz, hp⟩, rfl⟩, z, hz, rfl⟩
  · rintro ⟨⟨z, ⟨hz, hzC⟩, rfl⟩, -⟩
    refine ⟨?_, z, hz, rfl⟩
    rwa [mem_preimage, hi.leftInvOn_invFunOn hz]

/-- Along the curve the injective function takes all values near the one at the origin. -/
theorem image_comp_Ioo_mem_nhds (hU : U ∈ 𝓝 x) (hP : ContinuousOn P U) (hi : InjOn P U)
    (hγ : ∀ᶠ r in 𝓝 (0 : ℝ), ContinuousAt γ r) (h0 : γ 0 = x)
    {q : ℝ} (hq : 0 < q) (hℓ : HasDerivAt (fun r => ℓ (γ r)) q 0) {ε : ℝ} (hε : 0 < ε) :
    (fun r => P (γ r)) '' (Ioo (-ε) ε ∩ γ ⁻¹' U) ∈ 𝓝 (P x) := by
  have hsign := eventually_sign_of_hasDerivAt (hℓ.sub_const (ℓ x)) hq (by simp [h0])
  have hmem : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ U :=
    hγ.self_of_nhds.preimage_mem_nhds (h0.symm ▸ hU)
  obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1 ((hsign.and (hγ.and hmem)).and
    (Ioo_mem_nhds (neg_lt_zero.2 hε) hε))
  have hev' : ∀ r ∈ Icc (-(δ / 2)) (δ / 2), ((0 < ℓ (γ r) - ℓ x ↔ 0 < r) ∧
      (ℓ (γ r) - ℓ x < 0 ↔ r < 0)) ∧ (ContinuousAt γ r ∧ γ r ∈ U) ∧ r ∈ Ioo (-ε) ε := fun r hr =>
    let h := hev (y := r) (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;>
      linarith [hr.1, hr.2])
    ⟨h.1.1, h.1.2, h.2⟩
  set a := δ / 2 with ha
  have ha0 : 0 < a := half_pos hδ
  set c := fun r => P (γ r) with hc
  have hcc : ContinuousOn c (Icc (-a) a) := hP.comp
    (fun r hr => (hev' r hr).2.1.1.continuousWithinAt) fun r hr => (hev' r hr).2.1.2
  have hxU : x ∈ U := mem_of_mem_nhds hU
  have hne : ∀ r ∈ Icc (-a) a, r ≠ 0 → c r ≠ P x := fun r hr hr0 h => by
    have h' := (hev' r hr).1
    rw [hi (hev' r hr).2.1.2 hxU h, sub_self] at h'
    rcases hr0.lt_or_gt with hneg | hpos
    · exact lt_irrefl _ (h'.2.2 hneg)
    · exact lt_irrefl _ (h'.1.2 hpos)
  -- the two halves are on different sides
  have hdiff : ∀ r₁ ∈ Icc 0 a, ∀ r₂ ∈ Icc (-a) 0, c r₁ = c r₂ → c r₁ = P x :=
      fun r₁ h₁ r₂ h₂ h => by
    have h1 : r₁ ∈ Icc (-a) a := ⟨by linarith [h₁.1], h₁.2⟩
    have h2 : r₂ ∈ Icc (-a) a := ⟨h₂.1, by linarith [h₂.2]⟩
    rcases h₁.1.eq_or_lt with rfl | hpos
    · simp [hc, h0]
    · have h' := (hev' r₁ h1).1.1.2 hpos
      rw [hi (hev' r₁ h1).2.1.2 (hev' r₂ h2).2.1.2 h] at h'
      exact absurd ((hev' r₂ h2).1.1.1 h') h₂.2.not_gt
  have hc0 : c 0 = P x := by simp [hc, h0]
  have h₁ := hne a (right_mem_Icc.2 (by linarith)) ha0.ne'
  have h₂ := hne (-a) (left_mem_Icc.2 (by linarith)) (neg_ne_zero.2 ha0.ne')
  have hopp : P x ∈ Ioo (min (c (-a)) (c a)) (max (c (-a)) (c a)) := by
    have hsub₁ := intermediate_value_uIcc (hcc.mono (by
      rw [uIcc_of_le ha0.le]; exact Icc_subset_Icc_left (by linarith)) :
        ContinuousOn c (uIcc 0 a))
    have hsub₂ := intermediate_value_uIcc (hcc.mono (by
      rw [uIcc_of_le (neg_nonpos.2 ha0.le)]; exact Icc_subset_Icc_right ha0.le) :
        ContinuousOn c (uIcc (-a) 0))
    rw [uIcc_of_le ha0.le, hc0] at hsub₁
    rw [uIcc_of_le (neg_nonpos.2 ha0.le), hc0] at hsub₂
    by_contra hno
    simp only [mem_Ioo, min_lt_iff, lt_max_iff, not_and_or, not_or, not_lt] at hno
    rcases hno with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · set v := min (c (-a)) (c a)
      have hv : P x < v := lt_min (hl.lt_of_ne' h₂) (hr.lt_of_ne' h₁)
      obtain ⟨r₁, hr₁, e₁⟩ := hsub₁ (mem_uIcc.2 (.inl ⟨hv.le, min_le_right _ _⟩))
      obtain ⟨r₂, hr₂, e₂⟩ := hsub₂ (mem_uIcc.2 (.inr ⟨hv.le, min_le_left _ _⟩))
      exact hv.ne' (e₁.symm.trans (hdiff r₁ hr₁ r₂ hr₂ (e₁.trans e₂.symm)))
    · set v := max (c (-a)) (c a)
      have hv : v < P x := max_lt (hl.lt_of_ne h₂) (hr.lt_of_ne h₁)
      obtain ⟨r₁, hr₁, e₁⟩ := hsub₁ (mem_uIcc.2 (.inr ⟨le_max_right _ _, hv.le⟩))
      obtain ⟨r₂, hr₂, e₂⟩ := hsub₂ (mem_uIcc.2 (.inl ⟨le_max_left _ _, hv.le⟩))
      exact hv.ne (e₁.symm.trans (hdiff r₁ hr₁ r₂ hr₂ (e₁.trans e₂.symm)))
  filter_upwards [Ioo_mem_nhds hopp.1 hopp.2] with p hp
  obtain ⟨r, hr, hrp⟩ := intermediate_value_uIcc
    (show ContinuousOn c (uIcc (-a) a) by rw [uIcc_of_le (by linarith)]; exact hcc)
    (show p ∈ uIcc (c (-a)) (c a) from ⟨hp.1.le, hp.2.le⟩)
  rw [uIcc_of_le (by linarith)] at hr
  exact ⟨r, ⟨(hev' r hr).2.2, (hev' r hr).2.1.2⟩, hrp⟩

/-- **The images of a curve are neighbourhoods** when the reading increases through its origin
along it. -/
theorem image_Ioo_mem_nhds (hU : U ∈ 𝓝 x) (hP : ContinuousOn P U) (hi : InjOn P U)
    (hγ : ∀ᶠ r in 𝓝 (0 : ℝ), ContinuousAt γ r) (h0 : γ 0 = x)
    {q : ℝ} (hq : 0 < q) (hℓ : HasDerivAt (fun r => ℓ (γ r)) q 0) {ε : ℝ} (hε : 0 < ε) :
    γ '' Ioo (-ε) ε ∈ 𝓝 x := by
  filter_upwards [hU, (hP.continuousAt hU).preimage_mem_nhds
    (image_comp_Ioo_mem_nhds hU hP hi hγ h0 hq hℓ hε)] with z hzU hz
  obtain ⟨r, ⟨hr, hrU⟩, hrz⟩ := hz
  exact ⟨r, hr, hi hrU hzU hrz⟩

/-- **The curve parametrised by a reading.** -/
theorem exists_readingChart [T2Space X] (hU : U ∈ 𝓝 x) (hP : ContinuousOn P U) (hi : InjOn P U)
    (hℓ : ContinuousOn ℓ U) (Γ : X → ℝ → X)
    (hΓ : ∀ y ∈ U, Γ y 0 = y ∧ (∀ᶠ r in 𝓝 (0 : ℝ), ContinuousAt (Γ y) r) ∧
      ∃ q > 0, HasDerivAt (fun r => ℓ (Γ y r)) q 0) :
    ∃ G : ℝ → X, ContinuousOn G (Icc (-1) 1) ∧ InjOn G (Icc (-1) 1) ∧ G 0 = x ∧
      (∀ ε, 0 < ε → ε ≤ 1 → G '' Ioo (-ε) ε ∈ 𝓝 x) ∧ (∀ r ∈ Icc (-1 : ℝ) 1, G r ∈ U) ∧
      ∀ r ∈ Ioo (-1 : ℝ) 1, ∃ (ψ : ℝ → ℝ) (p : ℝ), 0 < p ∧ ψ r = 0 ∧ HasDerivAt ψ p r ∧
        ∀ᶠ s in 𝓝 r, G s = Γ (G r) (ψ s) := by
  classical
  have hnhds : ∀ y ∈ interior U, ∀ ε > (0 : ℝ), Γ y '' Ioo (-ε) ε ∈ 𝓝 y := fun y hy ε hε => by
    obtain ⟨h0, hc, q, hq, hd⟩ := hΓ y (interior_subset hy)
    exact image_Ioo_mem_nhds (mem_interior_iff_mem_nhds.1 hy) hP hi hc h0 hq hd hε
  have hxi : x ∈ interior U := mem_interior_iff_mem_nhds.2 hU
  obtain ⟨h0, hc, q, hq, hd⟩ := hΓ x (mem_of_mem_nhds hU)
  -- a compact piece of the curve of `x` parametrised by the injective function
  obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1 (hc.and
    (hc.self_of_nhds.preimage_mem_nhds (h0.symm ▸ isOpen_interior.mem_nhds hxi)))
  have hev' : ∀ r ∈ Icc (-(δ / 2)) (δ / 2), ContinuousAt (Γ x) r ∧ Γ x r ∈ interior U :=
    fun r hr => hev (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;>
      linarith [hr.1, hr.2])
  set K := Γ x '' Icc (-(δ / 2)) (δ / 2)
  have hKc : IsCompact K :=
    isCompact_Icc.image_of_continuousOn fun r hr => (hev' r hr).1.continuousWithinAt
  have hKU : K ⊆ interior U := image_subset_iff.2 fun r hr => (hev' r hr).2
  have hKx : K ∈ 𝓝 x :=
    mem_of_superset (hnhds x hxi _ (half_pos hδ)) (image_mono Ioo_subset_Icc_self)
  obtain ⟨j, hjc, hj⟩ := exists_continuousOn_inverse_of_injOn hKc
    (hP.mono (hKU.trans interior_subset)) (hi.mono (hKU.trans interior_subset)) x
  -- the values near the one at `x` are taken on that piece
  obtain ⟨e₀, he₀, he₀K⟩ := Metric.mem_nhds_iff.1 (mem_of_superset
    (image_comp_Ioo_mem_nhds hU hP hi hc h0 hq hd (half_pos hδ))
    (show _ ⊆ P '' K from image_subset_iff.2 fun r hr =>
      ⟨Γ x r, ⟨r, Ioo_subset_Icc_self hr.1, rfl⟩, rfl⟩))
  set W := interior U ∩ P ⁻¹' Metric.ball (P x) e₀
  have hWo : IsOpen W :=
    (hP.mono interior_subset).isOpen_inter_preimage isOpen_interior Metric.isOpen_ball
  have hxW : x ∈ W := ⟨hxi, Metric.mem_ball_self he₀⟩
  have hjP : ∀ p ∈ Metric.ball (P x) e₀, j p ∈ K ∧ P (j p) = p := fun p hp => by
    obtain ⟨z, hz, rfl⟩ := he₀K hp
    rw [hj z hz]
    exact ⟨hz, rfl⟩
  have hjW : ∀ z ∈ W, j (P z) = z := fun z hz => by
    obtain ⟨h1, h2⟩ := hjP _ hz.2
    exact hi (interior_subset (hKU h1)) (interior_subset hz.1) h2
  -- the reading is injective there
  set f := fun p => ℓ (j p)
  have hfc : ContinuousOn f (Metric.ball (P x) e₀) :=
    hℓ.comp (hjc.mono he₀K) fun p hp => interior_subset (hKU (hjP p hp).1)
  have hext : ∀ p ∈ Metric.ball (P x) e₀, ¬IsLocalExtr f p := fun p hp hex => by
    obtain ⟨hpK, hpj⟩ := hjP p hp
    obtain ⟨g0, gc, g, hg, gd⟩ := hΓ (j p) (interior_subset (hKU hpK))
    have hW : j p ∈ W := ⟨hKU hpK, show P (j p) ∈ _ by rwa [hpj]⟩
    have hev₁ : ∀ᶠ r in 𝓝 (0 : ℝ), Γ (j p) r ∈ W :=
      gc.self_of_nhds.preimage_mem_nhds (g0.symm ▸ hWo.mem_nhds hW)
    have htend : Tendsto (fun r => P (Γ (j p) r)) (𝓝 0) (𝓝 p) := by
      have h : ContinuousAt (fun r => P (Γ (j p) r)) 0 :=
        ContinuousAt.comp_of_eq (hP.continuousAt (mem_of_superset
          (hWo.mem_nhds hW) (inter_subset_left.trans interior_subset))) gc.self_of_nhds g0
      simpa only [ContinuousAt, g0, hpj] using h
    have hs := eventually_sign_of_hasDerivAt (gd.sub_const (ℓ (j p))) hg (by simp [g0])
    have hf : ∀ {r}, Γ (j p) r ∈ W → f (P (Γ (j p) r)) = ℓ (Γ (j p) r) := fun h =>
      congrArg ℓ (hjW _ h)
    rcases hex with hmin | hmax
    · obtain ⟨r, ⟨⟨h1, h2⟩, h3⟩, hr⟩ := (((hs.and hev₁).and (htend.eventually hmin)).filter_mono
        (nhdsWithin_le_nhds (s := Iio 0))).and self_mem_nhdsWithin |>.exists
      have h3' : f p ≤ f (P (Γ (j p) r)) := h3
      rw [hf h2] at h3'
      have h4 : ℓ (Γ (j p) r) - ℓ (j p) < 0 := h1.2.2 hr
      linarith
    · obtain ⟨r, ⟨⟨h1, h2⟩, h3⟩, hr⟩ := (((hs.and hev₁).and (htend.eventually hmax)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
      have h3' : f (P (Γ (j p) r)) ≤ f p := h3
      rw [hf h2] at h3'
      have h4 : 0 < ℓ (Γ (j p) r) - ℓ (j p) := h1.1.2 hr
      linarith
  have hlt : ∀ p₁ ∈ Metric.ball (P x) e₀, ∀ p₂ ∈ Metric.ball (P x) e₀, p₁ < p₂ → f p₁ ≠ f p₂ :=
    fun p₁ h₁ p₂ h₂ hlt h => by
      rw [Real.ball_eq_Ioo] at h₁ h₂
      have hsub : Icc p₁ p₂ ⊆ Metric.ball (P x) e₀ := by
        rw [Real.ball_eq_Ioo]
        exact Icc_subset_Ioo h₁.1 h₂.2
      obtain ⟨c, hc', hex⟩ := exists_isLocalExtr_Ioo hlt (hfc.mono hsub) h
      exact hext c (hsub (Ioo_subset_Icc_self hc')) hex
  have hℓi : InjOn ℓ W := fun z hz w hw h => by
    have hf : f (P z) = f (P w) := by simp only [f, hjW z hz, hjW w hw, h]
    rw [← hjW z hz, ← hjW w hw]
    rcases lt_trichotomy (P z) (P w) with h' | h' | h'
    · exact absurd hf (hlt _ hz.2 _ hw.2 h')
    · rw [h']
    · exact absurd hf.symm (hlt _ hw.2 _ hz.2 h')
  -- the inverse of the reading
  obtain ⟨δ₁, hδ₁, hev₁⟩ := Metric.eventually_nhds_iff.1
    ((eventually_sign_of_hasDerivAt (hd.sub_const (ℓ x)) hq (by simp [h0])).and
      (hc.and (hc.self_of_nhds.preimage_mem_nhds (h0.symm ▸ hWo.mem_nhds hxW))))
  set a := δ₁ / 2 with ha
  have ha0 : 0 < a := half_pos hδ₁
  have hev₂ := fun r (hr : r ∈ Icc (-a) a) => hev₁ (y := r)
    (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have hl₁ : 0 < ℓ (Γ x a) - ℓ x := (hev₂ a (right_mem_Icc.2 (by linarith))).1.1.2 ha0
  have hl₂ : ℓ (Γ x (-a)) - ℓ x < 0 :=
    (hev₂ (-a) (left_mem_Icc.2 (by linarith))).1.2.2 (neg_neg_iff_pos.2 ha0)
  set e₁ := min (ℓ (Γ x a) - ℓ x) (ℓ x - ℓ (Γ x (-a))) with he₁
  have he₁0 : 0 < e₁ := lt_min hl₁ (by linarith)
  set K₁ := Γ x '' Icc (-a) a
  have hK₁W : K₁ ⊆ W := image_subset_iff.2 fun r hr => (hev₂ r hr).2.2
  have hW' : W ⊆ U := inter_subset_left.trans interior_subset
  have hK₁c : IsCompact K₁ :=
    isCompact_Icc.image_of_continuousOn fun r hr => (hev₂ r hr).2.1.continuousWithinAt
  obtain ⟨k, hkc, hk⟩ := exists_continuousOn_inverse_of_injOn hK₁c
    (hℓ.mono (hK₁W.trans hW')) (hℓi.mono hK₁W) x
  have hlc : ContinuousOn (fun r => ℓ (Γ x r)) (uIcc (-a) a) := by
    rw [uIcc_of_le (by linarith)]
    exact hℓ.comp (fun r hr => (hev₂ r hr).2.1.continuousWithinAt) fun r hr =>
      hW' (hev₂ r hr).2.2
  have hv : ∀ s ∈ Icc (-1 : ℝ) 1, ∃ z ∈ K₁, ℓ z = ℓ x + e₁ * s := fun s hs => by
    obtain ⟨r, hr, hrs⟩ := intermediate_value_uIcc hlc (mem_uIcc.2 (.inl
      ⟨show ℓ (Γ x (-a)) ≤ ℓ x + e₁ * s by
        nlinarith [hs.1, min_le_right (ℓ (Γ x a) - ℓ x) (ℓ x - ℓ (Γ x (-a)))],
      show ℓ x + e₁ * s ≤ ℓ (Γ x a) by
        nlinarith [hs.2, min_le_left (ℓ (Γ x a) - ℓ x) (ℓ x - ℓ (Γ x (-a)))]⟩))
    rw [uIcc_of_le (by linarith)] at hr
    exact ⟨_, mem_image_of_mem _ hr, hrs⟩
  set G := fun s => k (ℓ x + e₁ * s)
  have hG : ∀ s ∈ Icc (-1 : ℝ) 1, G s ∈ K₁ ∧ ℓ (G s) = ℓ x + e₁ * s := fun s hs => by
    obtain ⟨z, hz, hzs⟩ := hv s hs
    show k (ℓ x + e₁ * s) ∈ K₁ ∧ ℓ (k (ℓ x + e₁ * s)) = ℓ x + e₁ * s
    rw [← hzs, hk z hz]
    exact ⟨hz, rfl⟩
  have hGc : ContinuousOn G (Icc (-1) 1) :=
    hkc.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun s hs => let ⟨z, hz, hzs⟩ := hv s hs; ⟨z, hz, hzs⟩
  have h01 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  refine ⟨G, hGc, fun s hs t ht h => ?_, ?_, fun ε hε hε1 => ?_,
    fun r hr => hW' (hK₁W (hG r hr).1), fun r hr => ?_⟩
  · have h' := congrArg ℓ h
    rw [(hG s hs).2, (hG t ht).2] at h'
    exact mul_left_cancel₀ he₁0.ne' (add_left_cancel h')
  · exact hℓi (hK₁W (hG 0 h01).1) hxW (by simp [(hG 0 h01).2])
  · filter_upwards [hnhds x hxi a ha0, hWo.mem_nhds hxW,
      (hℓ.continuousAt hU).preimage_mem_nhds (Ioo_mem_nhds
        (show ℓ x - e₁ * ε < ℓ x by nlinarith) (show ℓ x < ℓ x + e₁ * ε by nlinarith))]
      with z hzK hzW hz
    have hz' : (ℓ z - ℓ x) / e₁ ∈ Ioo (-ε) ε := by
      constructor
      · rw [lt_div_iff₀ he₁0]; nlinarith [hz.1]
      · rw [div_lt_iff₀ he₁0]; nlinarith [hz.2]
    refine ⟨_, hz', hℓi (hK₁W (hG _ ⟨by linarith [hz'.1], by linarith [hz'.2]⟩).1) hzW ?_⟩
    rw [(hG _ ⟨by linarith [hz'.1], by linarith [hz'.2]⟩).2, mul_div_cancel₀ _ he₁0.ne']
    ring
  -- near each time
  set y := G r
  have hyW : y ∈ W := hK₁W (hG r (Ioo_subset_Icc_self hr)).1
  obtain ⟨g0, gc, g, hg, gd⟩ := hΓ y (hW' hyW)
  set S := fun s => (fun t : ℝ => |t|) '' {t | Γ y t = G s}
  have hsel : ∀ s, ∃ t, (∀ t₀, Γ y t₀ = G s → Γ y t = G s ∧ |t| ≤ |t₀| + |s - r|) ∧
      (s = r → t = 0) := fun s => by
    rcases eq_or_ne s r with rfl | hs
    · exact ⟨0, fun t₀ _ => ⟨g0, by simp⟩, fun _ => rfl⟩
    · by_cases hne : (S s).Nonempty
      · obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
          (lt_add_of_pos_right (sInf (S s)) (abs_pos.2 (sub_ne_zero.2 hs)))
        have hb : BddBelow (S s) := ⟨0, by rintro _ ⟨u, -, rfl⟩; exact abs_nonneg u⟩
        exact ⟨t, fun t₀ h₀ => ⟨ht, hlt.le.trans (add_le_add_left
          (csInf_le hb ⟨t₀, h₀, rfl⟩) _)⟩, fun h => absurd h hs⟩
      · exact ⟨0, fun t₀ h₀ => absurd ⟨|t₀|, t₀, h₀, rfl⟩ hne, fun h => absurd h hs⟩
  choose ψ hψ hψr using hsel
  have hGr : ContinuousAt G r := hGc.continuousAt (Icc_mem_nhds hr.1 hr.2)
  have hbound : ∀ ε > 0, ∀ᶠ s in 𝓝 r, Γ y (ψ s) = G s ∧ |ψ s| < ε := fun ε hε => by
    filter_upwards [hGr.preimage_mem_nhds (hnhds y hyW.1 (ε / 2) (half_pos hε)),
      Metric.ball_mem_nhds r (half_pos hε)] with s hs hs'
    obtain ⟨t₀, ht₀, ht₀s⟩ := hs
    obtain ⟨h1, h2⟩ := hψ s t₀ ht₀s
    rw [Metric.mem_ball, Real.dist_eq] at hs'
    exact ⟨h1, by linarith [abs_lt.2 ⟨ht₀.1, ht₀.2⟩]⟩
  have hψ0 : ψ r = 0 := hψr r rfl
  have hψc : ContinuousAt ψ r := by
    rw [ContinuousAt, hψ0]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hbound ε hε] with s hs
    simpa [Real.dist_eq] using hs.2
  refine ⟨ψ, (g / e₁)⁻¹, by positivity, hψ0, ?_, (hbound 1 one_pos).mono fun s hs => hs.1.symm⟩
  refine HasDerivAt.of_local_left_inverse (f := fun t => (ℓ (Γ y t) - ℓ x) / e₁) hψc ?_
    (by positivity) ?_
  · rw [hψ0]
    exact (gd.sub_const _).div_const _
  · filter_upwards [hbound 1 one_pos, Icc_mem_nhds hr.1 hr.2] with s hs hsI
    rw [hs.1, (hG s hsI).2, add_sub_cancel_left, mul_div_cancel_left₀ _ he₁0.ne']

end FarTopology.InstantonClosed

end
