/-
Coordinates of the points of tuples in the collars of curves.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.SeparatedPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarLift

/-!
# Coordinates of the pages near an edge

A family of tuples of points of a surface, over a strip, may have one point in each of several
disjoint collars. These points have continuous coordinates. If the tuples are near those of a given
family in a part of the strip, the coordinates are near the given ones there.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_collar_lift`.
-/

open Complex Filter FloerAnalysis.GenericCurves Function HeegaardFloer Metric Set
open SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {C : Fin g → Set S} {w δ δ' ε : ℝ} {P : Fin g → ℂ → S} (hw : 0 < w)
  (hP : ∀ i, IsCollar (C i) w δ (P i))

include hw hP

/-- Tuples near tuples with one point in each collar have such points with nearby coordinates. -/
private theorem exists_forall_mem_ball (hε : 0 < ε) (hεδ : ε ≤ δ - δ') :
    ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)), ∀ V, ∀ z : Fin g → ℂ, (∀ i, |(z i).im| ≤ δ') →
      (V, SymmetricProductSpace.mk fun i => P i (z i)) ∈ O →
        ∃ y : Fin g → ℂ, (∀ i, ‖y i - z i‖ < ε) ∧
          V = SymmetricProductSpace.mk fun i => P i (y i) := by
  have hδ : δ' < δ := by linarith
  have hK : IsCompact (univ.pi fun _ : Fin g => Icc 0 w ×ℂ Icc (-δ') δ') :=
    isCompact_univ_pi fun _ => isCompact_Icc.reProdIm isCompact_Icc
  refine ⟨{x | ∀ z : Fin g → ℂ, (∀ i, |(z i).im| ≤ δ') →
    x.2 = SymmetricProductSpace.mk (fun i => P i (z i)) → ∃ y : Fin g → ℂ, (∀ i, ‖y i - z i‖ < ε) ∧
      x.1 = SymmetricProductSpace.mk fun i => P i (y i)}, mem_nhdsSet_iff_forall.2 ?_,
    fun V z hz hV => hV z hz rfl⟩
  rintro ⟨V, V'⟩ hV
  obtain rfl : V = V' := hV
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := (V, V)) (P := fun x z =>
    x.2 = SymmetricProductSpace.mk (fun i => P i (z i)) → ∃ y : Fin g → ℂ, (∀ i, ‖y i - z i‖ < ε) ∧
      x.1 = SymmetricProductSpace.mk fun i => P i (y i)) fun z hz => ?_
  · filter_upwards [h1] with x hx z hz hxz
    -- move the coordinates by periods
    obtain ⟨n, hn⟩ : ∃ n : Fin g → ℤ, n = fun i => ⌊(z i).re / w⌋ := ⟨_, rfl⟩
    have h2 (i : Fin g) : (z i - n i * w).re ∈ Icc 0 w := by
      have h3 := Int.floor_le ((z i).re / w)
      have h4 := (Int.lt_floor_add_one ((z i).re / w)).le
      rw [le_div_iff₀ hw] at h3
      rw [div_le_iff₀ hw] at h4
      simp only [hn, sub_re, mul_re, intCast_re, intCast_im, ofReal_re, ofReal_im, mul_zero,
        sub_zero, mem_Icc]
      constructor <;> linarith
    have h3 (i : Fin g) : (z i - n i * w).im = (z i).im := by simp
    have h4 (i : Fin g) : P i (z i - n i * w) = P i (z i) :=
      ((hP i).eq_iff _ _ (by rw [h3]; exact (hz i).trans_lt hδ) ((hz i).trans_lt hδ)).2
        ⟨n i, by ring⟩
    obtain ⟨y, hy, hy'⟩ := hx (fun i => z i - n i * w)
      (fun i _ => ⟨h2 i, abs_le.1 ((congrArg abs (h3 i)).trans_le (hz i))⟩) (by simpa only [h4])
    have h5 (i : Fin g) : |(y i).im| < δ := by
      have h6 := (abs_im_le_norm (y i - (z i - n i * w))).trans_lt (hy i)
      rw [sub_im, h3] at h6
      have h7 := abs_sub_abs_le_abs_sub (y i).im (z i).im
      linarith [hz i]
    refine ⟨fun i => y i + n i * w, fun i => ?_, hy'.trans (congrArg _ (funext fun i =>
      ((hP i).eq_iff _ _ (h5 i) (by simpa using h5 i)).2 ⟨n i, rfl⟩))⟩
    rw [show y i + n i * w - z i = y i - (z i - n i * w) by ring]
    exact hy i
  · have hzδ (i : Fin g) : |(z i).im| < δ := by
      have := (hz i trivial).2
      exact (abs_le.2 this).trans_lt hδ
    have hPz (i : Fin g) : ContinuousAt (P i) (z i) :=
      ((hP i).isLocalDiffeomorphAt (hzδ i)).contMDiffAt.continuousAt
    have h2 : ContinuousAt (fun z : Fin g → ℂ => SymmetricProductSpace.mk fun i => P i (z i)) z :=
      (SymmetricProductSpace.mk.continuous.continuousAt).comp
        (continuousAt_pi.2 fun i => (hPz i).comp (f := fun z : Fin g → ℂ => z i)
          (continuousAt_apply i z))
    have h4 : Tendsto (fun x : ((SymmetricProductSpace S g × SymmetricProductSpace S g) ×
        (Fin g → ℂ)) => x.2) (𝓝 ((V, V), z)) (𝓝 z) := continuousAt_snd
    by_cases h3 : V = SymmetricProductSpace.mk fun i => P i (z i)
    · have h5 : SymmetricProductSpace.mk '' univ.pi (fun i => P i '' ball (z i) (ε / 2)) ∈ 𝓝 V := by
        rw [h3]
        refine isOpenMap_mk.image_mem_nhds (set_pi_mem_nhds finite_univ fun i _ => ?_)
        rw [← ((hP i).isLocalDiffeomorphAt (hzδ i)).map_nhds_eq']
        exact image_mem_map (ball_mem_nhds _ (half_pos hε))
      have h6 : ∀ᶠ z' : Fin g → ℂ in 𝓝 z, ∀ i, ‖z' i - z i‖ < ε / 2 := eventually_all.2 fun i => by
        filter_upwards [(continuousAt_apply i z).eventually (ball_mem_nhds (z i) (half_pos hε))]
          with z' hz'
        exact mem_ball_iff_norm.1 hz'
      filter_upwards [continuousAt_fst.fst.eventually h5, h4.eventually h6] with x hx hxz _
      obtain ⟨q, hq, hqx⟩ := hx
      choose y hy hyq using fun i => hq i trivial
      refine ⟨y, fun i => ?_, hqx.symm.trans (congrArg _ (funext fun i => (hyq i).symm))⟩
      have h7 := norm_sub_le_norm_sub_add_norm_sub (y i) (z i) (x.2 i)
      rw [norm_sub_rev (z i)] at h7
      linarith [hxz i, mem_ball_iff_norm.1 (hy i)]
    · have h5 : Tendsto (fun x : ((SymmetricProductSpace S g × SymmetricProductSpace S g) ×
          (Fin g → ℂ)) => x.1.2) (𝓝 ((V, V), z)) (𝓝 V) := continuousAt_fst.snd
      filter_upwards [(h5.prodMk_nhds (h2.tendsto.comp h4)).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds h3)] with x hx hx'
      exact absurd hx' hx

/-- **Coordinates near an edge**: let the tuples `V` be near the tuples of the points `P i (f i)` up
to the depth `r`, and have one point in each collar nearer to the edge. Then they are given by
continuous functions. -/
theorem exists_forall_collar_lift [Nonempty S] {ℓ : ℝ} {f : Fin g → ℝ × ℝ → ℂ}
    (hd : Pairwise (Disjoint on fun i => P i '' {z | |z.im| < δ}))
    (hf : ∀ i, ContinuousOn (f i) (univ ×ˢ Icc 0 ℓ)) (hδ : δ' < δ)
    (hfδ : ∀ i s, ∀ t ∈ Icc 0 ℓ, |(f i (s, t)).im| ≤ δ') (hε : 0 < ε) :
    ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)),
      ∀ (μ r : ℝ) (V : ℝ × ℝ → SymmetricProductSpace S g), 0 ≤ μ → r ∈ Ioo μ ℓ →
      ContinuousOn V (univ ×ˢ Ioc μ ℓ) →
      (∀ s, ∀ t ∈ Icc r ℓ, (V (s, t), SymmetricProductSpace.mk fun i => P i (f i (s, t))) ∈ O) →
      ∀ ε' ∈ Ioc 0 δ, (∀ s, ∀ t ∈ Ioo μ r,
        V (s, t) ∈ SymmetricProductSpace.mk '' univ.pi fun i => P i '' {z | |z.im| < ε'}) →
      ∃ Y : Fin g → ℝ × ℝ → ℂ, (∀ i, ContinuousOn (Y i) (univ ×ˢ Ioc μ ℓ) ∧
        (∀ s, ∀ t ∈ Ioo μ r, |(Y i (s, t)).im| < ε') ∧
        ∀ s, ∀ t ∈ Icc r ℓ, ‖Y i (s, t) - f i (s, t)‖ ≤ ε) ∧
        ∀ s, ∀ t ∈ Ioc μ ℓ, V (s, t) = SymmetricProductSpace.mk fun i => P i (Y i (s, t)) := by
  obtain ⟨ε₀, hε₀, hε₀ε, hε₀δ, hε₀w⟩ : ∃ ε₀ > 0, ε₀ ≤ ε ∧ ε₀ ≤ δ - δ' ∧ ε₀ ≤ w / 4 :=
    ⟨min ε (min (δ - δ') (w / 4)), by have := sub_pos.2 hδ; positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨O, hO, h1⟩ := exists_forall_mem_ball hw hP (δ' := δ') hε₀ hε₀δ
  obtain ⟨π, hπ⟩ := exists_contMDiffAt_points (fun i => (hP i).isOpen_image) hd
  refine ⟨O, hO, fun μ r V hμ hr hV hVO ε' hε' hVε' => ?_⟩
  have hδ0 : 0 < δ := hε'.1.trans_le hε'.2
  -- the points of the tuples near the disc
  have h2 (s t : ℝ) (ht : t ∈ Icc r ℓ) : ∃ y : Fin g → ℂ, (∀ i, ‖y i - f i (s, t)‖ < ε₀ ∧
      |(y i).im| < δ) ∧ V (s, t) = SymmetricProductSpace.mk fun i => P i (y i) := by
    have ht0 : t ∈ Icc 0 ℓ := ⟨hμ.trans (hr.1.le.trans ht.1), ht.2⟩
    obtain ⟨y, hy, hyV⟩ := h1 _ (fun i => f i (s, t)) (fun i => hfδ i s t ht0) (hVO s t ht)
    refine ⟨y, fun i => ⟨hy i, ?_⟩, hyV⟩
    have h3 := (abs_im_le_norm (y i - f i (s, t))).trans_lt (hy i)
    rw [sub_im] at h3
    have h4 := abs_sub_abs_le_abs_sub (y i).im (f i (s, t)).im
    linarith [hfδ i s t ht0]
  have h3 (s t : ℝ) (ht : t ∈ Ioc μ ℓ) : ∃ y : Fin g → ℂ, (∀ i, |(y i).im| < δ) ∧
      V (s, t) = SymmetricProductSpace.mk fun i => P i (y i) := by
    rcases lt_or_ge t r with h4 | h4
    · obtain ⟨q, hq, hqV⟩ := hVε' s t ⟨ht.1, h4⟩
      choose y hy hyq using fun i => hq i trivial
      exact ⟨y, fun i => (hy i).trans_le hε'.2, hqV.symm.trans
        (congrArg _ (funext fun i => (hyq i).symm))⟩
    · obtain ⟨y, hy, hyV⟩ := h2 s t ⟨h4, ht.2⟩
      exact ⟨y, fun i => (hy i).2, hyV⟩
  have h4 (y : Fin g → ℂ) (hy : ∀ i, |(y i).im| < δ) :=
    hπ (fun i => P i (y i)) fun i _ => mem_image_of_mem _ (hy i)
  -- the strip as an image of the plane
  have hμℓ : 0 < ℓ - μ := sub_pos.2 (hr.1.trans hr.2)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ, θ = fun x => μ + (ℓ - μ) * min 1 (Real.exp x) := ⟨_, rfl⟩
  have hθ1 : Continuous θ := by
    rw [hθ]
    fun_prop
  have hθ2 (x : ℝ) : θ x ∈ Ioc μ ℓ := by
    have h5 : 0 < min 1 (Real.exp x) := lt_min one_pos (Real.exp_pos x)
    have h6 := mul_le_mul_of_nonneg_left (min_le_left 1 (Real.exp x)) hμℓ.le
    rw [hθ]
    exact ⟨lt_add_of_pos_right μ (mul_pos hμℓ h5), by simp only; linarith⟩
  obtain ⟨j, hj⟩ : ∃ j : ℝ → ℝ, j = fun t => Real.log ((t - μ) / (ℓ - μ)) := ⟨_, rfl⟩
  have hθj (t : ℝ) (ht : t ∈ Ioc μ ℓ) : θ (j t) = t := by
    have h5 : 0 < (t - μ) / (ℓ - μ) := div_pos (sub_pos.2 ht.1) hμℓ
    have h6 : (t - μ) / (ℓ - μ) ≤ 1 := (div_le_one hμℓ).2 (by linarith [ht.2])
    rw [hθ, hj]
    simp only
    rw [Real.exp_log h5, min_eq_right h6]
    field_simp
    ring
  have hjℓ : j ℓ = 0 := by
    rw [hj]
    simp [hμℓ.ne']
  have hj1 : ContinuousOn j (Ioc μ ℓ) := by
    rw [hj]
    exact ContinuousOn.log (by fun_prop) fun t ht => (div_pos (sub_pos.2 ht.1) hμℓ).ne'
  -- the coordinates
  have h5 (i : Fin g) : Continuous fun x : ℝ × ℝ => π (V (x.1, θ x.2)) i := by
    have h6 : Continuous fun x : ℝ × ℝ => V (x.1, θ x.2) :=
      hV.comp_continuous (by fun_prop) fun x => ⟨trivial, hθ2 x.2⟩
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨y, hy, hyV⟩ := h3 x.1 (θ x.2) (hθ2 x.2)
    have h7 := ((h4 y hy).2 i).continuousAt
    rw [← hyV] at h7
    exact h7.comp (f := fun x : ℝ × ℝ => V (x.1, θ x.2)) h6.continuousAt
  have h6 (i : Fin g) (x : ℝ × ℝ) : π (V (x.1, θ x.2)) i ∈ P i '' {z | |z.im| < δ} := by
    obtain ⟨y, hy, hyV⟩ := h3 x.1 (θ x.2) (hθ2 x.2)
    rw [hyV, (h4 y hy).1]
    exact mem_image_of_mem _ (hy i)
  obtain ⟨y₀, hy₀, hy₀V⟩ := h2 0 ℓ ⟨hr.2.le, le_rfl⟩
  have hθ0 : θ 0 = ℓ := by
    rw [← hjℓ, hθj ℓ ⟨hr.1.trans hr.2, le_rfl⟩]
  choose F hF hF0 hFq using fun i => (hP i).exists_lift hw.ne' (h5 i) (h6 i) (a := (0, 0))
    (hy₀ i).2 (by simp only [hθ0, hy₀V, (h4 y₀ fun i => (hy₀ i).2).1])
  have h7 (i : Fin g) (s t : ℝ) (ht : t ∈ Ioc μ ℓ) :
      |(F i (s, j t)).im| < δ ∧ P i (F i (s, j t)) = π (V (s, t)) i := by
    have h8 := hFq i (s, j t)
    simp only [hθj t ht] at h8
    exact h8
  have h8 (i : Fin g) (s t : ℝ) (ht : t ∈ Ioc μ ℓ) (y : Fin g → ℂ) (hy : ∀ i, |(y i).im| < δ)
      (hyV : V (s, t) = SymmetricProductSpace.mk fun i => P i (y i)) :
      ∃ n : ℤ, y i = F i (s, j t) + n * w := by
    refine ((hP i).eq_iff _ _ (h7 i s t ht).1 (hy i)).1 ((h7 i s t ht).2.trans ?_)
    rw [hyV, (h4 y hy).1]
  have h9 (i : Fin g) : ContinuousOn (fun x : ℝ × ℝ => F i (x.1, j x.2)) (univ ×ˢ Ioc μ ℓ) :=
    (hF i).comp_continuousOn (continuousOn_fst.prodMk (hj1.comp continuousOn_snd fun x hx => hx.2))
  refine ⟨fun i x => F i (x.1, j x.2), fun i => ⟨h9 i, fun s t ht => ?_, fun s t ht => ?_⟩,
    fun s t ht => ?_⟩
  · obtain ⟨q, hq, hqV⟩ := hVε' s t ht
    choose y hy hyq using fun i => hq i trivial
    obtain ⟨n, hn⟩ := h8 i s t ⟨ht.1, ht.2.le.trans hr.2.le⟩ y (fun i => (hy i).trans_le hε'.2)
      (hqV.symm.trans (congrArg _ (funext fun i => (hyq i).symm)))
    have h10 := hy i
    rw [mem_ofPred_eq, hn] at h10
    simpa using h10
  · -- the difference is small or large
    have h10 (s t : ℝ) (ht : t ∈ Icc r ℓ) : ‖F i (s, j t) - f i (s, t)‖ < ε₀ ∨
        w / 2 < ‖F i (s, j t) - f i (s, t)‖ := by
      obtain ⟨y, hy, hyV⟩ := h2 s t ht
      obtain ⟨n, hn⟩ := h8 i s t ⟨hr.1.trans_le ht.1, ht.2⟩ y (fun i => (hy i).2) hyV
      have h11 := (hy i).1
      rcases eq_or_ne n 0 with rfl | hn0
      · left
        rwa [hn, Int.cast_zero, zero_mul, add_zero] at h11
      · right
        have h12 : w ≤ ‖(n * w : ℂ)‖ := by
          rw [norm_mul, norm_real, Real.norm_of_nonneg hw.le, norm_intCast]
          exact le_mul_of_one_le_left hw.le (mod_cast Int.one_le_abs hn0)
        have h13 := norm_sub_norm_le (n * w : ℂ) (y i - f i (s, t))
        rw [hn, show n * w - (F i (s, j t) + n * w - f i (s, t)) =
          -(F i (s, j t) - f i (s, t)) by ring, norm_neg, ← hn] at h13
        linarith
    have h11 : ‖F i (0, j ℓ) - f i (0, ℓ)‖ < ε₀ := by
      rw [hjℓ, hF0]
      exact (hy₀ i).1
    refine (h10 s t ht).elim (fun h12 => h12.le.trans hε₀ε) fun h12 => ?_
    have hA : IsPreconnected (univ ×ˢ Icc r ℓ : Set (ℝ × ℝ)) :=
      isPreconnected_univ.prod isPreconnected_Icc
    obtain ⟨x, hx, hx'⟩ := hA.intermediate_value
      (a := ((0 : ℝ), ℓ)) (b := (s, t)) ⟨trivial, hr.2.le, le_rfl⟩ ⟨trivial, ht⟩
      (f := fun x : ℝ × ℝ => ‖F i (x.1, j x.2) - f i x‖)
      (((h9 i).mono (prod_mono_right fun t ht => ⟨hr.1.trans_le ht.1, ht.2⟩)).sub
        ((hf i).mono (prod_mono_right fun t ht => ⟨hμ.trans (hr.1.le.trans ht.1), ht.2⟩))).norm
      (show w / 2 ∈ Icc _ _ from ⟨by simp only; linarith, h12.le⟩)
    have h13 := h10 x.1 x.2 hx.2
    simp only at hx'
    rw [hx'] at h13
    rcases h13 with h13 | h13 <;> linarith
  · obtain ⟨y, hy, hyV⟩ := h3 s t ht
    rw [hyV]
    refine congrArg _ (funext fun i => ?_)
    rw [(h7 i s t ht).2, hyV, (h4 y hy).1]

end SeibergWitten.HeegaardPlug
