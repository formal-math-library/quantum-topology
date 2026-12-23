/-
Uniform injective normal coordinates from curvature bounds and a lower bound on volume.
-/
import Canon.Lemmas.Riemannian.Geometrisation.InjectivityRadius
import Canon.Lemmas.Riemannian.Geometrisation.NormalCoordinates.Immersion
import Canon.Riemannian.Ball

/-!
# Normal coordinates of a uniform size

Where the covariant derivatives of the curvature are bounded and a small ball has definite
volume, the normal map is injective on a ball of definite size, and there it is a chart of bounded
geometry.

* `Riemannian.IsNormalMapOn.ball_subset_image`: a normal map covers the metric balls.
* `Riemannian.exists_injOn_isNormalMapOn`: the uniform radius of injectivity.
* `Riemannian.exists_normalChart`: normal charts of a uniform size and bounded geometry.
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M]
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {p : M} {r : ℝ} {ψ : Space n → M}

/-- **A normal map covers the metric balls** inside a compact ball. -/
theorem IsNormalMapOn.ball_subset_image (hψ : IsNormalMapOn h p r ψ)
    (hK : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
      IsCompact {y | Manifold.riemannianEDist (𝓡 n) p y ≤ ENNReal.ofReal r})
    {s : ℝ} (hs : s ≤ r) : Riemannian.ball h p s ⊆ ψ '' Metric.ball 0 s := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (Space n) (fun x : M => TangentSpace (𝓡 n) x) :=
    isContinuousRiemannianBundle h
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Space n) M
  intro q hq
  change Manifold.riemannianEDist (𝓡 n) p q < ENNReal.ofReal s at hq
  have hs0 : 0 < s := ENNReal.ofReal_pos.1 (lt_of_le_of_lt bot_le hq)
  rcases eq_or_ne q p with rfl | hne
  · exact ⟨0, Metric.mem_ball_self hs0, hψ.map_zero⟩
  set L := (Manifold.riemannianEDist (𝓡 n) p q).toReal
  have hfin := ne_top_of_lt hq
  have hLeq : Manifold.riemannianEDist (𝓡 n) p q = ENNReal.ofReal L :=
    (ENNReal.ofReal_toReal hfin).symm
  have hLs : L < s := by
    rw [hLeq] at hq
    exact (ENNReal.ofReal_lt_ofReal_iff hs0).1 hq
  have hL : 0 < L := by
    refine ENNReal.toReal_pos (fun h0 => ?_) hfin
    obtain ⟨c, hc, hsub⟩ := setOfPred_riemannianEDist_lt_subset_nhds' (𝓡 n)
      (isOpen_compl_singleton.mem_nhds (Ne.symm hne))
    exact hsub (show Manifold.riemannianEDist (𝓡 n) p q < c by rwa [h0]) rfl
  have hKL : IsCompact {y | Manifold.riemannianEDist (𝓡 n) p y ≤ ENNReal.ofReal L} := by
    let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric (𝓡 n) M
    refine hK.of_isClosed_subset ?_
      fun y hy => le_trans hy (ENNReal.ofReal_le_ofReal (hLs.le.trans hs))
    have h1 := Metric.isClosed_closedEBall (a := p) (r := ENNReal.ofReal L)
    simp only [Metric.closedEBall, edist_comm (α := M) _ p] at h1
    exact h1
  obtain ⟨γ, δ, hδ, hγ0, hγL, hγ, -⟩ := exists_minimal_geodesic h hL hLeq hKL
  -- the initial velocity
  set e := chartAt (Space n) p
  have he : e ∈ atlas (Space n) M := chart_mem_atlas _ _
  have hpe : p ∈ e.source := mem_chart_source _ p
  set w : Space n := deriv (e ∘ γ) 0
  have h0r : (0 : Space n) ∈ Metric.ball (0 : Space n) r := Metric.mem_ball_self (by linarith)
  have hψ0e : ψ 0 ∈ e.source := by rw [hψ.map_zero]; exact hpe
  obtain ⟨-, hcf⟩ := contDiffAt_chart_comp (h := h) Metric.isOpen_ball hψ.contMDiffOn h0r he hψ0e
  set A := fderiv ℝ (e ∘ ψ) 0
  have hiso : ∀ u v, chartMetric h.inner e (e p) (A u) (A v) = ⟪u, v⟫ := fun u v => by
    rw [← hψ.isometry_zero u v, hcf u v, hψ.map_zero]
  have hAinj : Function.Injective A := (injective_iff_map_eq_zero _).2 fun u hu => by
    have h1 := hiso u u
    rw [hu] at h1
    replace h1 : (0 : ℝ) = ⟪u, u⟫ := by simpa using h1
    exact inner_self_eq_zero.1 h1.symm
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1
    (show Function.Injective A.toLinearMap from hAinj) w
  replace hv : A v = w := hv
  have hv1 : ‖v‖ = 1 := by
    have h1 := (hγ 0 ⟨by linarith, by linarith⟩).2 e he (by rw [hγ0]; exact hpe)
    rw [hγ0] at h1
    rw [show deriv (e ∘ γ) 0 = A v from hv.symm, hiso, real_inner_self_eq_norm_sq] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).1 h1
  -- the geodesic is the ray
  set δ' := min δ ((r - L) / 2)
  have hδ' : 0 < δ' := lt_min hδ (by linarith)
  set J : Set ℝ := {t | t ∈ Ioo (-δ') (L + δ') ∧ |t| < r}
  have hJ : IsPreconnected J := by
    have : J = Ioo (-δ') (L + δ') ∩ Ioo (-r) r := by
      ext t
      simp [J, abs_lt]
    rw [this]
    exact ((convex_Ioo _ _).inter (convex_Ioo _ _)).isPreconnected
  have hray : ∀ t ∈ J, t • v ∈ Metric.ball (0 : Space n) r := fun t ht => by
    rw [mem_ball_zero_iff, norm_smul, hv1, mul_one, Real.norm_eq_abs]
    exact ht.2
  have h0J : (0 : ℝ) ∈ J := ⟨⟨by linarith, by linarith⟩, by rw [abs_zero]; linarith⟩
  have hψv0 : ψ ((0 : ℝ) • v) = p := by rw [zero_smul]; exact hψ.map_zero
  have hgerm : γ =ᶠ[𝓝 (0 : ℝ)] fun t => ψ (t • v) := by
    obtain ⟨-, -, -, -, I, hI0, hIm, hI⟩ := (hγ 0 ⟨by linarith, by linarith⟩).1.exists_chart he
      (by rw [hγ0]; exact hpe)
    obtain ⟨I', hI'0, hI', hI'm, hI'd⟩ := hψ.exists_chart_ray (v := v) (t := 0) (hray 0 h0J) he
      (by rw [hψv0]; exact hpe)
    obtain ⟨η, hη, hηI⟩ := Metric.mem_nhds_iff.1 ((hI.isOpen.inter hI'.isOpen).mem_nhds ⟨hI0, hI'0⟩)
    have heq := (hI.mono Metric.isOpen_ball fun t ht => (hηI ht).1).eqOn_of_eq
      (hI'.mono Metric.isOpen_ball fun t ht => (hηI ht).2) (isMetricOn_chartMetric h he)
      (convex_ball (0 : ℝ) η).isPreconnected (Metric.mem_ball_self hη)
      (show e (γ 0) = e (ψ ((0 : ℝ) • v)) by rw [hγ0, hψv0]) (by
        rw [hI'd 0 hI'0, zero_smul]
        exact hv.symm)
    exact eventually_of_mem (Metric.ball_mem_nhds 0 hη) fun t ht =>
      e.injOn (hIm (hηI ht).1) (hI'm t (hηI ht).2).2 (heq ht)
  have hLJ : L ∈ J := ⟨⟨by linarith, by linarith⟩, by rw [abs_of_pos hL]; linarith⟩
  refine ⟨L • v, ?_, ?_⟩
  · rwa [mem_ball_zero_iff, norm_smul, hv1, mul_one, Real.norm_eq_abs, abs_of_pos hL]
  · rw [← hγL]
    exact (eqOn_of_isGeodesicAt hJ
      (fun t ht => (hγ t ⟨(neg_le_neg (min_le_left _ _)).trans_lt ht.1.1,
        ht.1.2.trans_le (by linarith [min_le_left δ ((r - L) / 2)])⟩).1)
      (fun t ht => hψ.geodesic v t (hray t ht)) h0J hgerm hLJ).symm

/-- **Injectivity of normal maps from a lower bound on volume.** If `|∇^m Rm|² ≤ C m` on the
compact ball of radius `r` about `p`, `C 0 · r⁴` is at most a constant of the dimension and the
ball of radius `r / 8` has volume at least `v`, then a normal map of radius `r` at `p` is injective
on a ball of a radius that depends on `n`, `r`, `C` and `v` only. -/
theorem exists_injOn_isNormalMapOn (n : ℕ) : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (r : ℝ) (C : ℕ → ℝ) (v : ℝ), 0 < r → 0 < v → C 0 * r ^ 4 ≤ c₀ → ∃ ι > 0, ι ≤ r ∧
      ∀ (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace (Space n) M]
        [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
        (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
        (p : M) (ψ : Space n → M), IsNormalMapOn h p r ψ →
        (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
         IsCompact {y | Manifold.riemannianEDist (𝓡 n) p y ≤ ENNReal.ofReal r}) →
        (∀ m x, letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
            ⟨h.toRiemannianMetric⟩
          Manifold.riemannianEDist (𝓡 n) p x < ENNReal.ofReal r → Global.derivSq h m x ≤ C m) →
        ENNReal.ofReal v ≤ Riemannian.volumeMeasure h (Riemannian.ball h p (r / 8)) →
        InjOn ψ (Metric.ball 0 ι) := by
  obtain ⟨c₀, hc₀, hB⟩ := exists_isNormalMapOn_bounds n
  refine ⟨c₀, hc₀, fun r C v hr hv hC => ?_⟩
  obtain ⟨c, hc⟩ := hB r C hC
  obtain ⟨ι, hι, hιr, hinj⟩ := exists_injOn_radius n (3 * c 1) (R := r) (r := r / 8)
    (by positivity) (by linarith) hv
  refine ⟨ι, hι, by linarith, fun M _ _ _ _ _ _ h p ψ hψ hK hR hvol => ?_⟩
  obtain ⟨hN, hb⟩ := hc h p ψ hψ hR
  refine hinj M h ψ (fun y => comapForm ψ h y) hψ.contMDiffOn hN.toIsMetricOn
    (fun y _ a b => rfl) (fun y hy a => ?_) (fun y hy a => ?_) (hvol.trans (measure_mono ?_))
  · obtain ⟨h1, h2⟩ := (hb y hy).2.1 a
    refine ⟨?_, h2⟩
    calc ‖a‖ ^ 2 = 2 * (1 / 2 * ‖a‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 zero_le_two
  · have hD := ((hb y hy).2.2 1).1
    replace hD : ‖fderiv ℝ (F := Space n →L[ℝ] Space n →L[ℝ] ℝ)
        (fun z : Space n => comapForm ψ h z) y‖ ≤ c 1 :=
      le_of_eq_of_le (norm_iteratedFDeriv_one _).symm hD
    exact (Coord.norm_christoffel_le (hN.isInvertible hy) (fun u => ((hb y hy).2.1 u).1)
      hD a a).trans_eq (by ring)
  · exact (hψ.ball_subset_image hK (by linarith)).trans
      (image_mono (Metric.ball_subset_ball (by linarith)))

omit [T2Space M] in
/-- An injective map of an open set with a pulled back form that is positive is a
parametrisation of the manifold. -/
theorem exists_parametrisation_of_injOn {W : Set (Space n)} (hW : IsOpen W)
    (hψ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψ W) (hinj : InjOn ψ W)
    (hpos : ∀ y ∈ W, ∀ u : Space n, comapForm ψ h y u u = 0 → u = 0) :
    ∃ χ : OpenPartialHomeomorph (Space n) M,
      χ.symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M ∧ χ.source = W ∧ ⇑χ = ψ := by
  have hd : ∀ e ∈ atlas (Space n) M, ∀ a ∈ W, ψ a ∈ e.source →
      ContDiffAt ℝ ∞ (e ∘ ψ) a ∧
        ∃ A : Space n ≃L[ℝ] Space n, HasFDerivAt (e ∘ ψ) (A : Space n →L[ℝ] Space n) a := by
    intro e he a ha hae
    obtain ⟨hc, hcf⟩ := contDiffAt_chart_comp (h := h) hW hψ ha he hae
    set D := fderiv ℝ (e ∘ ψ) a
    have hinjD : Function.Injective D := (injective_iff_map_eq_zero _).2 fun u hu =>
      hpos a ha u <| (hcf u u).trans <| by
        show chartMetric h.inner e (e (ψ a)) (D u) (D u) = 0
        rw [hu]
        simp
    set A := (LinearEquiv.ofBijective D.toLinearMap ⟨hinjD,
      LinearMap.injective_iff_surjective.1 hinjD⟩).toContinuousLinearEquiv
    refine ⟨hc, A, ?_⟩
    rw [show (A : Space n →L[ℝ] Space n) = D from ContinuousLinearMap.ext fun _ => rfl]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  have hnhds : ∀ a ∈ W, map ψ (𝓝 a) = 𝓝 (ψ a) := by
    intro a ha
    set e := chartAt (Space n) (ψ a)
    have hae : ψ a ∈ e.source := mem_chart_source _ _
    obtain ⟨hc, A, hA⟩ := hd e (chart_mem_atlas _ _) a ha hae
    have h1 : map (e ∘ ψ) (𝓝 a) = 𝓝 (e (ψ a)) :=
      (hc.hasStrictFDerivAt' hA (by simp)).map_nhds_eq_of_equiv
    have h2 : ∀ᶠ x in 𝓝 a, (e.symm ∘ (e ∘ ψ)) x = ψ x :=
      ((hψ.continuousOn.continuousAt (hW.mem_nhds ha)).eventually_mem
        (e.open_source.mem_nhds hae)).mono fun x hx => e.left_inv hx
    rw [← map_congr h2, ← Filter.map_map, h1, ← e.map_nhds_eq hae, Filter.map_map]
    exact (map_congr ((e.eventually_left_inverse hae).mono fun x hx => hx)).trans map_id
  have hopen : IsOpenMap ((InjOn.toPartialEquiv ψ W hinj).source.domRestrict ψ) := by
    intro U hU
    have hU' : IsOpen (Subtype.val '' U) := hW.isOpenMap_subtype_val U hU
    show IsOpen ((ψ ∘ Subtype.val) '' U)
    rw [image_comp]
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [← hnhds a (by obtain ⟨b, -, rfl⟩ := ha; exact b.2)]
    exact image_mem_map (hU'.mem_nhds ha)
  let χ := OpenPartialHomeomorph.ofContinuousOpenRestrict (InjOn.toPartialEquiv ψ W hinj)
    hψ.continuousOn hopen hW
  refine ⟨χ, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn χ.symm (fun q hq => ?_) hψ,
    rfl, rfl⟩
  set e := chartAt (Space n) q
  have he := chart_mem_atlas (Space n) q
  have hqe : q ∈ e.source := mem_chart_source _ q
  set φ := χ.trans e
  have hφ : e q ∈ φ.target := by
    refine ⟨e.map_source hqe, ?_⟩
    rw [mem_preimage, e.left_inv hqe]
    exact hq
  have hb : φ.symm (e q) = χ.symm q := by
    show χ.symm (e.symm (e q)) = _
    rw [e.left_inv hqe]
  have hbW : χ.symm q ∈ W := χ.map_target hq
  obtain ⟨hc, A, hA⟩ := hd e he (χ.symm q) hbW (by
    show χ (χ.symm q) ∈ e.source
    rw [χ.right_inv hq]
    exact hqe)
  have hs : ContDiffAt ℝ ∞ φ.symm (e q) :=
    φ.contDiffAt_symm hφ (f₀' := A) (by rw [hb]; exact hA) (by rw [hb]; exact hc)
  refine ((contMDiffAt_iff_contDiffAt.2 hs).comp q
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hqe)).congr_of_eventuallyEq
    ((e.eventually_left_inverse hqe).mono fun x hx => ?_) |>.contMDiffWithinAt
  show χ.symm x = χ.symm (e.symm (e x))
  rw [hx]

/-- **Normal charts of a uniform size.** Under the hypotheses of
`exists_injOn_isNormalMapOn` there is a parametrisation about the point by a coordinate ball of a
radius that depends on `n`, `r`, `C` and `v` only, which covers the metric balls, has its metric
between half and twice the flat one, and has all derivatives of the metric bounded by constants
depending on `n`, `r` and `C` only. -/
theorem exists_normalChart (n : ℕ) : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (r : ℝ) (C : ℕ → ℝ) (v : ℝ), 0 < r → 0 < v → C 0 * r ^ 4 ≤ c₀ →
      ∃ ι > 0, ι ≤ r ∧ ∃ c : ℕ → ℝ,
      ∀ (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace (Space n) M]
        [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
        (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
        (p : M),
        (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
         IsCompact {y | Manifold.riemannianEDist (𝓡 n) p y ≤ ENNReal.ofReal r}) →
        (∀ m x, letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
            ⟨h.toRiemannianMetric⟩
          Manifold.riemannianEDist (𝓡 n) p x < ENNReal.ofReal r → Global.derivSq h m x ≤ C m) →
        ENNReal.ofReal v ≤ Riemannian.volumeMeasure h (Riemannian.ball h p (r / 8)) →
        ∃ χ : OpenPartialHomeomorph (Space n) M,
          χ.symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M ∧ χ.source = Metric.ball 0 ι ∧ χ 0 = p ∧
          (∀ s ≤ ι, Riemannian.ball h p s ⊆ χ '' Metric.ball 0 s) ∧
          ∀ y ∈ Metric.ball (0 : Space n) ι,
            (∀ u : Space n, 1 / 2 * ‖u‖ ^ 2 ≤ chartMetric h.inner χ.symm y u u ∧
              chartMetric h.inner χ.symm y u u ≤ 2 * ‖u‖ ^ 2) ∧
            ∀ k, ‖iteratedFDeriv ℝ k (chartMetric h.inner χ.symm) y‖ ≤ c k := by
  obtain ⟨c₁, hc₁, hI⟩ := exists_injOn_isNormalMapOn n
  obtain ⟨c₂, hc₂, hB⟩ := exists_isNormalMapOn_bounds n
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun r C v hr hv hC => ?_⟩
  obtain ⟨ι, hι, hιr, hinj⟩ := hI r C v hr hv (hC.trans (min_le_left _ _))
  obtain ⟨c, hc⟩ := hB r C (hC.trans (min_le_right _ _))
  refine ⟨ι, hι, hιr, c, fun M _ _ _ _ _ _ h p hK hR hvol => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_isNormalMapOn h p hK
  obtain ⟨-, hb⟩ := hc h p ψ hψ hR
  have hsub : Metric.ball (0 : Space n) ι ⊆ Metric.ball 0 r := Metric.ball_subset_ball hιr
  obtain ⟨χ, hχ, hsrc, hχψ⟩ := exists_parametrisation_of_injOn (h := h) Metric.isOpen_ball
    (hψ.contMDiffOn.mono hsub) (hinj M h p ψ hψ hK hR hvol) fun y hy u hu => by
      have h1 := ((hb y (hsub hy)).2.1 u).1
      rw [hu] at h1
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _)))
  have hG : chartMetric h.inner χ.symm = fun y : Space n => comapForm ψ h y := by
    rw [← hχψ]
    rfl
  refine ⟨χ, hχ, hsrc, by rw [hχψ]; exact hψ.map_zero, fun s hs => ?_, fun y hy => ?_⟩
  · rw [hχψ]
    exact hψ.ball_subset_image hK (hs.trans hιr)
  · rw [hG]
    exact ⟨(hb y (hsub hy)).2.1, fun k => ((hb y (hsub hy)).2.2 k).1⟩

end Riemannian
