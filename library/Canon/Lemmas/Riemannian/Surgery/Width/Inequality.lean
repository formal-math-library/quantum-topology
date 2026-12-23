/-
The differential inequality for the width of a class along a Ricci flow.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars
import Canon.Lemmas.Riemannian.Surgery.Width.ClassWidth
import Canon.Lemmas.Riemannian.Surgery.Width.CriticalMap
import Canon.Lemmas.Riemannian.Surgery.Width.FlowField
import Canon.Lemmas.Riemannian.Surgery.Width.Slope

/-!
# The differential inequality for the width

Along a Ricci flow of a closed three-manifold the width `W` of a class of maps of the 3-sphere
that is not trivial has upper right derivative at most `-4 π - (κ / 2) W` where `κ` bounds the
scalar curvature below.  The parameter trick reduces this to critical maps of the perturbed
energies with nearly maximal energy and small entropy.

## Main results

* `Riemannian.Width.eventually_slope_classWidth_le`: the inequality.
-/

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

section

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M]
  {ι : M → EuclideanSpace ℝ (Fin N)} {r : EuclideanSpace ℝ (Fin N) → M}
  {χ : EuclideanSpace ℝ (Fin N) → ℝ} {U : Set (EuclideanSpace ℝ (Fin N))}
  (hT : IsTube (n := n) ι r χ U)
  {G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {a b : ℝ} (hG : IsRicciFlowOn G (Icc a b))
include hT hG

/-- The widths of a class at two times of a flow with uniformly comparable metrics. -/
theorem exists_perturbedWidth_comparison :
    ∃ C, 0 ≤ C ∧
      (∀ t ∈ Icc a b, ∀ x ∈ range ι, ∀ v,
        |fieldRate (fun s => ambientMetric (G s) ι r χ) (Icc a b) t x v v| ≤
          C * ambientMetric (G t) ι r χ x v v ∧
        ∀ s ∈ Icc a t, ambientMetric (G t) ι r χ x v v ≤
          ambientMetric (G s) ι r χ x v v +
            (t - s) * fieldRate (fun s => ambientMetric (G s) ι r χ) (Icc a b) t x v v +
            C * (t - s) ^ 2 * ambientMetric (G t) ι r χ x v v) ∧
      ∀ (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, range ι)) (p : ℝ), 1 ≤ p → p ≤ 2 →
        ∀ s ∈ Icc a b, ∀ t ∈ Icc s b, C * (t - s) ≤ 1 / 4 →
          perturbedWidth (ambientMetric (G t) ι r χ) p {u | IsSweepOutOf f u} ≤
            (1 + 4 * (C * (t - s))) *
                perturbedWidth (ambientMetric (G s) ι r χ) p {u | IsSweepOutOf f u} +
              2 * (C * (t - s)) * ∫ z, roundDensity z := by
  have hI : UniqueDiffOn ℝ (Icc a b) := by
    obtain ⟨c, hc, d, hd, hcd⟩ := hG.nontrivial.exists_lt
    exact uniqueDiffOn_Icc (hc.1.trans_lt hcd |>.trans_le hd.2)
  obtain ⟨C, hC, h⟩ := exists_family_bounds hI (contDiffOn_ambientFamily hT hG)
    (isCompact_range hT.contMDiff_embedding.continuous) (Subset.rfl)
    fun t x v hv => (isMetricOn_ambientMetric (g := G t) hT).pos x (mem_univ x) v hv
  refine ⟨C, hC, fun t ht x hx v => ⟨(h t ht x hx v).1, fun s hs => ((h t ht x hx v).2 s hs).1⟩,
    fun f p hp hp2 s hs t ht hc => ?_⟩
  exact perturbedWidth_le_of_le_mul (K := range ι) (fun u hu => hu.1) (hT.nonempty_sweepOuts f)
    (ambientMetric_symm hT) (ambientMetric_nonneg hT) (continuous_ambientMetric hT)
    (ambientMetric_symm hT) (ambientMetric_nonneg hT) (continuous_ambientMetric hT) hp hp2
    (mul_nonneg hC (sub_nonneg.2 ht.1)) hc fun x hx v =>
      ((h t ⟨hs.1.trans ht.1, ht.2⟩ x hx v).2 s ⟨hs.1, ht.1⟩).2

/-- A critical map from the left difference quotients of the perturbed width along a flow. -/
theorem exists_critical_of_flow (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, range ι))
    {v : ℝ} (hv : v ∈ Ioc a b) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x ∈ range ι, ∀ y,
      |fieldRate (fun s => ambientMetric (G s) ι r χ) (Icc a b) v x y y| ≤
          C * ambientMetric (G v) ι r χ x y y ∧
        ∀ s ∈ Icc a v, ambientMetric (G v) ι r χ x y y ≤
          ambientMetric (G s) ι r χ x y y +
            (v - s) * fieldRate (fun s => ambientMetric (G s) ι r χ) (Icc a b) v x y y +
            C * (v - s) ^ 2 * ambientMetric (G v) ι r χ x y y)
    {ε κ q η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : 0 < κ) (hη : 0 < η)
    (hev : ∀ᶠ h in 𝓝[>] 0,
      perturbedWidth (ambientMetric (G (v - h)) ι r χ) (1 + ε + κ * h) {u | IsSweepOutOf f u} +
          q * h ≤ perturbedWidth (ambientMetric (G v) ι r χ) (1 + ε) {u | IsSweepOutOf f u}) :
    ∃ (φ ψ : ℂ → EuclideanSpace ℝ (Fin N)) (P Q : ℂ → ℂ →L[ℝ] EuclideanSpace ℝ (Fin N)),
      IsCriticalMap (ambientMetric (G v) ι r χ) (range ι) ε φ ψ P Q ∧
      limitEnergy (ambientMetric (G v) ι r χ) ε φ P =
        perturbedWidth (ambientMetric (G v) ι r χ) (1 + ε) {u | IsSweepOutOf f u} ∧
      Integrable (entropyDensity (ambientMetric (G v) ι r χ) ε φ P) ∧
      0 ≤ limitEntropy (ambientMetric (G v) ι r χ) ε φ P ∧
      q ≤ limitTimeDeriv (ambientMetric (G v) ι r χ)
          (fieldRate (fun s => ambientMetric (G s) ι r χ) (Icc a b) v) ε φ P -
        κ * limitEntropy (ambientMetric (G v) ι r χ) ε φ P + 2 * η ∧
      limitTimeDeriv (ambientMetric (G v) ι r χ)
          (fieldRate (fun s => ambientMetric (G s) ι r χ) (Icc a b) v) ε φ P ≤
        C * ((1 + ε) * perturbedWidth (ambientMetric (G v) ι r χ) (1 + ε)
          {u | IsSweepOutOf f u} + ε / 2 * ∫ z, roundDensity z) := by
  have hK : IsCompact (range ι) := isCompact_range hT.contMDiff_embedding.continuous
  set V := U ∩ interior {x | χ x = 1}
  have hV : IsOpen V := hT.isOpen.inter isOpen_interior
  have hKV : range ι ⊆ V := range_subset_iff.2 fun x =>
    ⟨(hT.mem x).1, mem_interior_iff_mem_nhds.2 (hT.eventually_eq_one x)⟩
  have hπ : ContDiffOn ℝ ∞ (ι ∘ r) V := hT.contDiffOn_comp.mono inter_subset_left
  have hπK : MapsTo (ι ∘ r) V (range ι) := fun _ _ => ⟨_, rfl⟩
  have hπid : ∀ x ∈ range ι, (ι ∘ r) x = x := by rintro _ ⟨x, rfl⟩; simp [hT.left_inv]
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV hKV
  have hfam := contDiffOn_ambientFamily hT hG
  have hI : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc (hv.1.trans_le hv.2)
  have hvI : v ∈ Icc a b := Ioc_subset_Icc_self hv
  have htay : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ range ι, ∀ y, ambientMetric (G v) ι r χ x y y ≤
      ambientMetric (G (v - h)) ι r χ x y y +
        h * fieldRate (fun s => ambientMetric (G s) ι r χ) (Icc a b) v x y y +
        C * h ^ 2 * ambientMetric (G v) ι r χ x y y := by
    filter_upwards [eventually_mem_nhdsWithin, (eventually_le_nhds (sub_pos.2 hv.1)).filter_mono
      nhdsWithin_le_nhds] with h (hh : 0 < h) hle x hx y
    have h1 := (hb x hx y).2 (v - h) ⟨by linarith, by linarith⟩
    rwa [sub_sub_cancel] at h1
  exact exists_critical_of_slope (G := fun s => ambientMetric (G s) ι r χ) (I := Icc a b)
    hK hV hKV hπ hπK hπid (fun s => ambientMetric_symm hT)
    (fun s x y hy => (isMetricOn_ambientMetric (g := G s) hT).pos x (mem_univ x) y hy)
    (fun s => continuous_ambientMetric hT) hfam.continuousOn (continuous_fieldRate hI hfam hvI)
    (contDiffOn_univ.1 (isMetricOn_ambientMetric (g := G v) hT).contDiffOn)
    (fun x hx y => ambientMetric_retraction_le hT hx.1
      (interior_subset (s := {x | χ x = 1}) hx.2) y)
    hvI (Icc_mem_nhdsLT_of_mem hv) (fun u hu => hu.1) (hT.nonempty_sweepOuts f) hδ
    (fun w hw w' hw' hd => IsSweepOutOf.of_dist_le hK.isClosed hπ.continuousOn hπK hπid hδV hw hw'
      hd)
    hε hε1 hκ hη hC (fun x hx y => (hb x hx y).1) htay hev

end

variable {N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
  {ι : M → EuclideanSpace ℝ (Fin N)} {r : EuclideanSpace ℝ (Fin N) → M}
  {χ : EuclideanSpace ℝ (Fin N) → ℝ} {U : Set (EuclideanSpace ℝ (Fin N))}

/-- **The differential inequality for the width of a class along a Ricci flow.** -/
theorem eventually_slope_classWidth_le (hT : IsTube (n := 3) ι r χ U)
    {G : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {a b : ℝ} (hG : IsRicciFlowOn G (Icc a b))
    (hest : ∀ η > 0, ∀ p > 0, ∀ Λ R₀ : ℝ, ∃ θ > 0, ∀ t ∈ Icc a b,
      (∀ x, R₀ ≤ Global.scal (G t) x) → ∀ ε ∈ Ioc 0 θ, ∀ f g P Q,
      IsCriticalMap (ambientMetric (G t) ι r χ) (range ι) ε f g P Q →
      p ≤ limitEnergy (ambientMetric (G t) ι r χ) ε f P →
      limitEnergy (ambientMetric (G t) ι r χ) ε f P ≤ Λ →
      Integrable (entropyDensity (ambientMetric (G t) ι r χ) ε f P) →
      ε * limitEntropy (ambientMetric (G t) ι r χ) ε f P ≤ θ →
      limitTimeDeriv (ambientMetric (G t) ι r χ)
          (fieldRate (fun s => ambientMetric (G s) ι r χ) (Icc a b) t) ε f P ≤
        -4 * Real.pi - R₀ / 2 * limitEnergy (ambientMetric (G t) ι r χ) ε f P + η)
    {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, range ι)} (hf : ¬ f.Nullhomotopic)
    {t κ : ℝ} (ht : t ∈ Ico a b) (hκ : ∀ x, κ ≤ Global.scal (G t) x) {s : ℝ}
    (hs : -4 * Real.pi - κ / 2 * classWidth (G t) ι r χ f < s) :
    ∀ᶠ u in 𝓝[>] t, slope (fun v => classWidth (G v) ι r χ f) t u ≤ s := by
  set 𝒮 := {u | IsSweepOutOf f u}
  set F : ℝ → EuclideanSpace ℝ (Fin N) → _ := fun v => ambientMetric (G v) ι r χ
  set W : ℝ → ℝ → ℝ := fun p v => perturbedWidth (F v) p 𝒮
  set W₀ := W 1 t
  have hW₀ : 0 < W₀ := classWidth_pos hT hf
  have hsym : ∀ v x y z, F v x y z = F v x z y := fun v => ambientMetric_symm hT
  have hnn : ∀ v x y, 0 ≤ F v x y y := fun v => ambientMetric_nonneg hT
  have hcont : ∀ v, Continuous (F v) := fun v => continuous_ambientMetric hT
  have h𝒮 : ∀ u ∈ 𝒮, IsSweepOut (range ι) u := fun u hu => hu.1
  have hne : 𝒮.Nonempty := hT.nonempty_sweepOuts f
  have hmono : ∀ v {p q : ℝ}, 1 ≤ p → p ≤ q → W p v ≤ W q v := fun v {p q} hp hpq =>
    perturbedWidth_mono h𝒮 hne (hsym v) (hnn v) (hcont v) hp hpq
  have hlim : ∀ v, Tendsto (fun p => W p v) (𝓝[>] 1) (𝓝 (W 1 v)) := fun v =>
    tendsto_perturbedWidth h𝒮 hne (hsym v) (hnn v) (hcont v)
  -- the constants
  obtain ⟨C, hC, hbound, hcmp⟩ := exists_perturbedWidth_comparison hT hG
  set A := ∫ z, roundDensity z
  have hA : 0 ≤ A := integral_nonneg fun z => (roundDensity_pos z).le
  set S := 2 * |W 2 t| + A with hS
  set CC := 4 * C * S + 2 * C * A + C * (2 * S + A) with hCC
  set d := s - (-4 * Real.pi - κ / 2 * W₀) with hd
  have hd0 : 0 < d := sub_pos.2 hs
  set η := min (min 1 (W₀ / 2)) (d / (|κ| / 2 + (W₀ + 1) / 2 + 4)) with hη_def
  have hden : 0 < |κ| / 2 + (W₀ + 1) / 2 + 4 := by positivity
  have hη : 0 < η := lt_min (lt_min one_pos (half_pos hW₀)) (div_pos hd0 hden)
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hηW : η ≤ W₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηd : η * (|κ| / 2 + (W₀ + 1) / 2 + 4) ≤ d := (le_div_iff₀ hden).1 (min_le_right _ _)
  set B := -4 * Real.pi - κ / 2 * W₀ + η * (|κ| / 2 + (W₀ + 1) / 2 + 1) with hB
  obtain ⟨θ₀, hθ₀, hθ₀est⟩ := hest η hη (W₀ / 2) (half_pos hW₀) (W₀ + 1) (κ - η)
  obtain ⟨θ, ⟨hθup, hθle⟩, hθ⟩ : ∃ θ, (W (1 + θ) t < W₀ + η / 2 ∧ θ ≤ min θ₀ 1) ∧ 0 < θ := by
    have h1 : Tendsto (fun θ : ℝ => 1 + θ) (𝓝[>] 0) (𝓝[>] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const.add continuous_id).tendsto' (0 : ℝ) 1 (by simp)).mono_left
          nhdsWithin_le_nhds) ?_
      filter_upwards [eventually_mem_nhdsWithin] with θ (hθ : 0 < θ)
      simpa using hθ
    exact ((((hlim t).comp h1).eventually (eventually_lt_nhds (by linarith))).and
      ((eventually_le_nhds (lt_min hθ₀ one_pos)).filter_mono nhdsWithin_le_nhds)
      |>.and eventually_mem_nhdsWithin).exists
  have hθ0 : θ ≤ θ₀ := hθle.trans (min_le_left _ _)
  have hθ1 : θ ≤ 1 := hθle.trans (min_le_right _ _)
  -- short intervals
  have htI : t ∈ Icc a b := Ico_subset_Icc_self ht
  have hscal : ∀ᶠ v in 𝓝 t, ∀ x ∈ (univ : Set M),
      v ∈ Icc a b → κ - η < Global.scal (G v) x := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have h := (hG.continuousOn_scal (t, x) ⟨htI, mem_univ x⟩).eventually
      (eventually_gt_nhds ((sub_lt_self κ hη).trans_le (hκ x)))
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h] with p hp hv using hp ⟨hv, mem_univ _⟩
  obtain ⟨c, hc, hcsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
    (inter_mem (Icc_mem_nhdsGE_of_mem ht) (inter_mem (mem_nhdsWithin_of_mem_nhds hscal)
      ((eventually_classWidth_le_add hT hG htI f hη).filter_mono
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGE_of_mem ht)))))
  have hsmall : ∀ᶠ u in 𝓝[>] t, u - t < θ / (2 * (|CC - B| + 1)) ∧ C * (u - t) < 1 / 4 ∧
      (4 * (W₀ + 1) + 2 * A) * (C * (u - t)) < η / 2 := by
    have h0 : Tendsto (fun u => u - t) (𝓝[>] t) (𝓝 0) :=
      ((continuous_id.sub continuous_const).tendsto' t 0 (sub_self t)).mono_left nhdsWithin_le_nhds
    have h1 := h0.const_mul C
    rw [mul_zero] at h1
    have h2 := h1.const_mul (4 * (W₀ + 1) + 2 * A)
    rw [mul_zero] at h2
    exact (h0.eventually (eventually_lt_nhds (by positivity))).and
      ((h1.eventually (eventually_lt_nhds (by norm_num))).and
        (h2.eventually (eventually_lt_nhds (half_pos hη))))
  filter_upwards [hsmall, eventually_mem_nhdsWithin,
    (eventually_le_nhds hc).filter_mono nhdsWithin_le_nhds] with u hu (htu : t < u) huc
  obtain ⟨hu1, hu2, hu3⟩ := hu
  have hloc : ∀ v ∈ Icc t u, v ∈ Icc a b ∧ (∀ x, κ - η < Global.scal (G v) x) ∧
      W₀ ≤ W 1 v + η := fun v hv => by
    obtain ⟨h1, h2, h3⟩ := hcsub ⟨hv.1, hv.2.trans huc⟩
    exact ⟨h1, fun x => h2 x (mem_univ x) h1, h3⟩
  have hub : u ≤ b := (hloc u (right_mem_Icc.2 htu.le)).1.2
  have hCv : ∀ v ∈ Icc t u, C * (v - t) ≤ C * (u - t) := fun v hv =>
    mul_le_mul_of_nonneg_left (by linarith [hv.2]) hC
  have hWS : ∀ p ∈ Icc (1 : ℝ) 2, ∀ v ∈ Icc t u, W p v ≤ S := by
    intro p hp v hv
    have h1 := hcmp f p hp.1 hp.2 t htI v ⟨hv.1, hv.2.trans hub⟩ (by linarith [hCv v hv])
    have h2 : (1 + 4 * (C * (v - t))) * W p t ≤ (1 + 4 * (C * (v - t))) * |W 2 t| :=
      mul_le_mul_of_nonneg_left ((hmono t hp.1 hp.2).trans (le_abs_self _))
        (by linarith [mul_nonneg hC (sub_nonneg.2 hv.1)])
    have h3 : C * (v - t) ≤ 1 / 4 := by linarith [hCv v hv]
    linarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg (W 2 t)),
      mul_le_mul_of_nonneg_right h3 hA]
  have hS0 : 0 ≤ S := by positivity
  have hlip : ∀ p ∈ Icc (1 : ℝ) 2, AntitoneOn (fun v => W p v - CC * v) (Icc t u) := by
    intro p hp v hv w hw hvw
    have h1 := hcmp f p hp.1 hp.2 v (hloc v hv).1 w ⟨hvw, hw.2.trans hub⟩ (by
      linarith [mul_le_mul_of_nonneg_left
        (show w - v ≤ u - t by linarith [hv.1, hw.2]) hC])
    have h2 : C * (w - v) * W p v ≤ C * (w - v) * S :=
      mul_le_mul_of_nonneg_left (hWS p hp v hv) (mul_nonneg hC (sub_nonneg.2 hvw))
    have h3 : 0 ≤ C * (w - v) * (2 * S + A) :=
      mul_nonneg (mul_nonneg hC (sub_nonneg.2 hvw)) (by linarith)
    simp only [hCC]
    linarith
  have hcrit : ∀ p κ' q v, 1 < p → p ≤ 1 + θ → 0 < κ' → v ∈ Ioc t u →
      (∀ᶠ h in 𝓝[>] 0, W (p + κ' * h) (v - h) + q * h ≤ W p v) →
        ∃ D P, 0 ≤ P ∧ D ≤ CC ∧ q ≤ D - κ' * P + η ∧ ((p - 1) * P ≤ θ → D ≤ B + η) := by
    intro p κ' q v hp hpθ hκ' hv hev
    obtain ⟨ε, rfl⟩ : ∃ ε, p = 1 + ε := ⟨p - 1, by ring⟩
    have hε : 0 < ε := by linarith
    have hε1 : ε ≤ 1 := by linarith
    have hvI' : v ∈ Icc t u := Ioc_subset_Icc_self hv
    obtain ⟨hvI, hvs, hvW⟩ := hloc v hvI'
    have hav : a < v := ht.1.trans_lt hv.1
    obtain ⟨φ, ψ, P, Q, hcm, hγ, hint, hP, hq, hD⟩ := exists_critical_of_flow hT hG f
      ⟨hav, hvI.2⟩ hC (fun x hx y => hbound v hvI x hx y) hε hε1 hκ' (half_pos hη) hev
    have hupper : limitEnergy (F v) ε φ P ≤ W₀ + η := by
      rw [hγ]
      have h1 := hcmp f (1 + θ) (by linarith) (by linarith) t htI v ⟨hvI'.1, hvI.2⟩
        (by linarith [hCv v hvI'])
      have h0 : 0 ≤ C * (v - t) := mul_nonneg hC (sub_nonneg.2 hvI'.1)
      have h2 : (1 + 4 * (C * (v - t))) * W (1 + θ) t ≤
          (1 + 4 * (C * (v - t))) * (W₀ + η / 2) :=
        mul_le_mul_of_nonneg_left hθup.le (by linarith)
      have h3 : (4 * (W₀ + 1) + 2 * A) * (C * (v - t)) ≤
          (4 * (W₀ + 1) + 2 * A) * (C * (u - t)) :=
        mul_le_mul_of_nonneg_left (hCv v hvI') (by positivity)
      have h4 : C * (v - t) * (η / 2) ≤ C * (v - t) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) h0
      refine (hmono v (by linarith) hpθ).trans ?_
      linarith
    have hlower : W₀ - η ≤ limitEnergy (F v) ε φ P := by
      rw [hγ]
      exact (sub_le_iff_le_add.2 hvW).trans (hmono v le_rfl hp.le)
    refine ⟨_, limitEntropy (F v) ε φ P, hP, hD.trans ?_, by linarith, fun hsm => ?_⟩
    · have h1 : W (1 + ε) v ≤ S := hWS _ ⟨hp.le, by linarith⟩ v hvI'
      have h2 : (1 + ε) * W (1 + ε) v + ε / 2 * A ≤ 2 * S + A := by
        linarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + ε by linarith),
          mul_le_mul_of_nonneg_right hε1 hS0, mul_le_mul_of_nonneg_right hε1 hA]
      have h3 : 0 ≤ C * S := mul_nonneg hC hS0
      have h4 : 0 ≤ C * A := mul_nonneg hC hA
      exact (mul_le_mul_of_nonneg_left h2 hC).trans (by linarith)
    · rw [add_sub_cancel_left] at hsm
      have h1 := hθ₀est v hvI (fun x => (hvs x).le) ε ⟨hε, by linarith⟩ φ ψ P Q hcm
        (by linarith) (by linarith) hint (hsm.trans hθ0)
      have h2 : κ * (W₀ - limitEnergy (F v) ε φ P) ≤ |κ| * η := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg κ)
      have h3 : η * limitEnergy (F v) ε φ P ≤ η * (W₀ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hη.le
      simp only [hB]
      linarith
  have main := sub_le_of_parameter_trick (W := W) htu.le hη hθ hu1
    (fun p q v hp hpq _ => hmono v hp hpq) hlip (fun v _ => hlim v) hcrit
  rw [slope_def_field, div_le_iff₀ (sub_pos.2 htu)]
  refine main.trans (mul_le_mul_of_nonneg_right ?_ (sub_pos.2 htu).le)
  simp only [hB]
  linarith

end Riemannian.Width
