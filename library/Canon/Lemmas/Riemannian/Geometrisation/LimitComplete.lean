/-
A complete distance that is short along coordinate segments makes a metric complete.
-/
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Riemannian.LipschitzComplete
import Mathlib.Topology.UnitInterval

/-!
# Completeness of limit metrics

The distance of a limit space is bounded, on small coordinate segments, by their greatest speed
for the limit metric.  Then it is at most twice the Riemannian distance of that metric, which is
complete as soon as the limit distance is.

## Main results

* `Riemannian.edist_le_riemannianEDist_of_locally`: a local comparison with path lengths is a
  global one.
* `Riemannian.IsComplete.of_segment_bound`: the criterion of completeness.
-/

open Filter Set Bundle Metric MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- A distance that near each point is at most `c` times the length of every path is at most `c`
times the Riemannian distance. -/
theorem edist_le_riemannianEDist_of_locally {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [PseudoEMetricSpace H] [ChartedSpace E H]
    [∀ x : H, ENorm (TangentSpace 𝓘(ℝ, E) x)] {c : ℝ≥0∞}
    (hloc : ∀ x : H, ∃ W ∈ 𝓝 x, ∀ (γ : ℝ → H) (a b : ℝ), a < b →
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b) → MapsTo γ (Icc a b) W →
      edist (γ a) (γ b) ≤ c * Manifold.pathELength 𝓘(ℝ, E) γ a b)
    (hc : c ≠ ⊤) (hc0 : c ≠ 0) (x y : H) :
    edist x y ≤ c * Manifold.riemannianEDist 𝓘(ℝ, E) x y := by
  by_contra hne
  have hlt : Manifold.riemannianEDist 𝓘(ℝ, E) x y < edist x y / c :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hc)).2 (by rw [mul_comm]; exact not_le.1 hne)
  obtain ⟨γ, hγ0, hγ1, hγ, hγL⟩ := Manifold.exists_lt_of_riemannianEDist_lt hlt
  choose W hW hWγ using hloc
  have hγc : ∀ t : Icc (0 : ℝ) 1, ContinuousWithinAt γ (Icc 0 1) t := fun t =>
    hγ.continuousOn t t.2
  obtain ⟨t, ht0, htm, ⟨n, htn⟩, htW⟩ := exists_monotone_Icc_subset_open_cover_Icc zero_le_one
    (c := fun p : H => interior ((fun s : Icc (0 : ℝ) 1 => γ s) ⁻¹' W p)) (fun _ => isOpen_interior)
    (fun s _ => mem_iUnion.2 ⟨γ s, mem_interior_iff_mem_nhds.2
      ((hγ.continuousOn.domRestrict.continuousAt (x := s)).preimage_mem_nhds (hW (γ s)))⟩)
  have key : ∀ m, edist x (γ (t m)) ≤ c * Manifold.pathELength 𝓘(ℝ, E) γ 0 (t m) := by
    intro m
    induction m with
    | zero => simp [ht0, hγ0]
    | succ m ih =>
      have hle : (t m : ℝ) ≤ t (m + 1) := htm m.le_succ
      have hstep : edist (γ (t m)) (γ (t (m + 1))) ≤
          c * Manifold.pathELength 𝓘(ℝ, E) γ (t m) (t (m + 1)) := by
        rcases hle.eq_or_lt with he | hlt'
        · simp [he]
        obtain ⟨p, hp⟩ := htW m
        refine hWγ p γ _ _ hlt' (hγ.mono (Icc_subset_Icc (t m).2.1 (t (m + 1)).2.2))
          fun s hs => interior_subset (X := Icc (0 : ℝ) 1) (s := (fun s => γ s.1) ⁻¹' W p)
            (hp (show (⟨s, ⟨(t m).2.1.trans hs.1, hs.2.trans (t (m + 1)).2.2⟩⟩ : Icc (0 : ℝ) 1) ∈
              Icc (t m) (t (m + 1)) from ⟨hs.1, hs.2⟩))
      calc edist x (γ (t (m + 1))) ≤ edist x (γ (t m)) + edist (γ (t m)) (γ (t (m + 1))) :=
            edist_triangle _ _ _
        _ ≤ c * Manifold.pathELength 𝓘(ℝ, E) γ 0 (t m) +
            c * Manifold.pathELength 𝓘(ℝ, E) γ (t m) (t (m + 1)) := add_le_add ih hstep
        _ = c * Manifold.pathELength 𝓘(ℝ, E) γ 0 (t (m + 1)) := by
            rw [← mul_add, Manifold.pathELength_add (t m).2.1 hle]
  have h := key n
  rw [htn n le_rfl, hγ1] at h
  exact hne (absurd (h.trans_lt (lt_of_lt_of_le (ENNReal.mul_lt_mul_right hc0 hc hγL)
    (by rw [ENNReal.mul_div_cancel hc0 hc]))) (lt_irrefl _))

/-- The Cauchy-Schwarz inequality of a positive symmetric form. -/
theorem sq_apply_le_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ u v, B u v = B v u) (hp : ∀ u, u ≠ 0 → 0 < B u u) (u v : E) :
    B u v ^ 2 ≤ B u u * B v v := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hnn : 0 ≤ B (B u u • v - B u v • u) (B u u • v - B u v • u) := by
    rcases eq_or_ne (B u u • v - B u v • u) 0 with h | h
    · simp [h]
    · exact (hp _ h).le
  simp only [map_sub, map_smul, sub_apply, smul_apply,
    smul_eq_mul, hs v u] at hnn
  nlinarith [hp u hu]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Near a point a metric in coordinates is within a factor two of its value there. -/
theorem IsMetricOn.exists_nhds_le_two_mul {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}
    (h : IsMetricOn G U) {z : E} (hz : z ∈ U) :
    ∀ᶠ w in 𝓝 z, w ∈ U ∧ ∀ v, G w v v ≤ 2 * G z v v ∧ G z v v ≤ 2 * G w v v := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨c, hc, hcs⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le'
    (f := fun v => G z v v) (by fun_prop) (a := (0 : ℝ))
    (fun v hv => h.pos z hz v (ne_of_mem_sphere hv one_ne_zero))
  have hlow : ∀ v, c * ‖v‖ ^ 2 ≤ G z v v := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h1 := hcs (‖v‖⁻¹ • v) (by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    simp only [map_smul, smul_apply, smul_eq_mul] at h1
    field_simp at h1
    linarith
  filter_upwards [h.isOpen.mem_nhds hz,
    (h.contDiffAt hz).continuousAt.preimage_mem_nhds (ball_mem_nhds (G z) (half_pos hc))]
    with w hwU hw
  refine ⟨hwU, fun v => ?_⟩
  have hd : |G w v v - G z v v| ≤ c / 2 * ‖v‖ ^ 2 := by
    calc |G w v v - G z v v| = ‖(G w - G z) v v‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖(G w - G z) v‖ * ‖v‖ := ((G w - G z) v).le_opNorm v
      _ ≤ ‖G w - G z‖ * ‖v‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((G w - G z).le_opNorm v) (norm_nonneg _)
      _ ≤ c / 2 * ‖v‖ ^ 2 := by
          rw [mul_assoc, ← pow_two]
          exact mul_le_mul_of_nonneg_right (mem_ball_iff_norm.1 hw).le (by positivity)
  have := abs_le.1 hd
  have := hlow v
  have : (0 : ℝ) ≤ c * ‖v‖ ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

variable {H : Type*} [MetricSpace H] [ChartedSpace E H] [IsManifold 𝓘(ℝ, E) ∞ H] {κ : Type*}

/-- **Completeness.** If a complete distance on `H` is, between nearby parameters of one
parametrisation, at most every bound on the speed of the segment, the metric is complete. -/
theorem IsComplete.of_segment_bound [CompleteSpace H]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : H => TangentSpace 𝓘(ℝ, E) x))
    {P : κ → OpenPartialHomeomorph E H} (hatlas : ∀ a, (P a).symm ∈ atlas E H)
    (hcov : (⋃ a, (P a).target) = univ)
    (hseg : ∀ a, ∀ z ∈ (P a).source, ∃ r > 0, ∀ y ∈ ball z r, ∀ y' ∈ ball z r, ∀ b > 0,
      (∀ w ∈ segment ℝ y y', chartMetric g.inner (P a).symm w (y' - y) (y' - y) < b ^ 2) →
        dist (P a y) (P a y') ≤ b) :
    IsComplete g := by
  let _ : RiemannianBundle (fun x : H => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : H => TangentSpace 𝓘(ℝ, E) x) :=
    isContinuousRiemannianBundle g
  have hle : ∀ x y : H, edist x y ≤ 2 * Manifold.riemannianEDist 𝓘(ℝ, E) x y := by
    refine edist_le_riemannianEDist_of_locally (fun x => ?_) (by simp) (by simp)
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
    set z := (P a).symm x with hz
    have hzs : z ∈ (P a).source := (P a).map_target ha
    set G := chartMetric g.inner (P a).symm with hG
    have hm : IsMetricOn G (P a).source := isMetricOn_chartMetric g (hatlas a)
    obtain ⟨r₀, hr₀, hseg'⟩ := hseg a z hzs
    obtain ⟨r, hr, hrb⟩ := nhds_basis_ball.mem_iff.1
      (inter_mem (ball_mem_nhds z hr₀) (hm.exists_nhds_le_two_mul hzs))
    have hrs : ball z r ⊆ (P a).source := fun w hw => (hrb hw).2.1
    refine ⟨P a '' ball z r, ((P a).isOpen_image_of_subset_source isOpen_ball hrs).mem_nhds
      ⟨z, mem_ball_self hr, (P a).right_inv ha⟩, fun γ s t hst hγ hmaps => ?_⟩
    set y : ℝ → E := fun u => (P a).symm (γ u) with hy
    have hyb : ∀ u ∈ Icc s t, y u ∈ ball z r ∧ γ u ∈ (P a).target := fun u hu => by
      obtain ⟨w, hw, hwe⟩ := hmaps hu
      exact ⟨by simp only [y]; rw [← hwe, (P a).left_inv (hrs hw)]; exact hw,
        hwe ▸ (P a).map_source (hrs hw)⟩
    have hs := left_mem_Icc.2 hst.le
    have ht := right_mem_Icc.2 hst.le
    set Δ := y t - y s with hΔ
    rcases eq_or_ne Δ 0 with h0 | h0
    · have : γ s = γ t := by
        rw [← (P a).right_inv (hyb s hs).2, ← (P a).right_inv (hyb t ht).2]
        exact congrArg (P a) (sub_eq_zero.1 h0).symm
      simp [this]
    set N := √(G z Δ Δ) with hN
    have hN0 : 0 < N := Real.sqrt_pos.2 (hm.pos z hzs Δ h0)
    have hN2 : N ^ 2 = G z Δ Δ := Real.sq_sqrt (hm.pos z hzs Δ h0).le
    set φ : E →L[ℝ] ℝ := N⁻¹ • G z Δ with hφ
    have hφΔ : φ Δ = N := by
      simp only [φ, smul_apply, smul_eq_mul, ← hN2]
      field_simp
    have hφle : ∀ v, |φ v| ≤ √(G z v v) := fun v => by
      refine Real.abs_le_sqrt ?_
      simp only [φ, smul_apply, smul_eq_mul]
      rw [mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity), hN2]
      exact sq_apply_le_mul (G z) (hm.symm z) (hm.pos z hzs) Δ v
    have hdist : dist (γ s) (γ t) ≤ √2 * N := by
      refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
      rw [← (P a).right_inv (hyb s hs).2, ← (P a).right_inv (hyb t ht).2]
      have hb0 : 0 < b := lt_of_le_of_lt (by positivity) hb
      refine hseg' _ (hrb (hyb s hs).1).1 _ (hrb (hyb t ht).1).1 b hb0 fun w hw => ?_
      have hw' := (convex_ball z r).segment_subset (hyb s hs).1 (hyb t ht).1 hw
      calc G w Δ Δ ≤ 2 * G z Δ Δ := ((hrb hw').2.2 Δ).1
        _ = (√2 * N) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hN2]
        _ < b ^ 2 := pow_lt_pow_left₀ hb (by positivity) two_ne_zero
    have hys : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 y (Icc s t) :=
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (hatlas a))).of_le
        (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).comp hγ fun u hu => (hyb u hu).2
    have hψ : ContDiffOn ℝ 1 (φ ∘ y) (Icc s t) :=
      φ.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 hys)
    have hint : ENNReal.ofReal N ≤ ENNReal.ofReal √2 * Manifold.pathELength 𝓘(ℝ, E) γ s t := by
      calc ENNReal.ofReal N = ‖(φ ∘ y) t - (φ ∘ y) s‖ₑ := by
            rw [Function.comp_apply, Function.comp_apply, ← map_sub, ← hΔ, hφΔ,
              Real.enorm_eq_ofReal hN0.le]
        _ ≤ ∫⁻ u in Icc s t, ‖derivWithin (φ ∘ y) (Icc s t) u‖ₑ :=
            enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hψ hst.le
        _ ≤ ∫⁻ u in Icc s t,
            ENNReal.ofReal √2 * ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc s t) u 1‖ₑ := by
          refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
          have hsm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (P a).symm (γ u) :=
            ((contMDiffAt_of_mem_maximalAtlas (n := (∞ : WithTop ℕ∞)) (IsManifold.subset_maximalAtlas (hatlas a))
              (hyb u hu).2)).mdifferentiableAt (by simp)
          have hu' : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc s t) u :=
            (uniqueDiffOn_Icc hst u hu).uniqueMDiffWithinAt
          let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (P a).symm (γ u)
          let v : E := mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc s t) u 1
          have hd : derivWithin (φ ∘ y) (Icc s t) u = φ (D v) := by
            have hyd : HasDerivWithinAt y (D v) (Icc s t) u := by
              have h1 := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ)) u hsm
                ((hγ u hu).mdifferentiableWithinAt one_ne_zero) hu'
              have h2 : derivWithin y (Icc s t) u = D v := by
                rw [← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin]
                exact congrArg (fun L : ℝ →L[ℝ] E => L 1) h1
              exact h2 ▸ ((contMDiffOn_iff_contDiffOn.1 hys).differentiableOn one_ne_zero u
                hu).hasDerivWithinAt
            exact ((φ.hasFDerivAt.comp_hasDerivWithinAt u hyd)).derivWithin
              (uniqueDiffOn_Icc hst u hu)
          rw [hd, Real.enorm_eq_ofReal_abs]
          show _ ≤ ENNReal.ofReal √2 * ‖(mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc s t) u 1)‖ₑ
          rw [← ofReal_norm, norm_eq_sqrt_real_inner, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          refine ENNReal.ofReal_le_ofReal ((hφle _).trans (Real.sqrt_le_sqrt ?_))
          show G z (D v) (D v) ≤ 2 * g.inner (γ u) v v
          rw [← chartMetric_form_mfderiv g.inner (hatlas a) (hyb u hu).2 v v]
          exact ((hrb (hyb u hu).1).2.2 (D v)).2
        _ = _ := by
          rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc edist (γ s) (γ t) = ENNReal.ofReal (dist (γ s) (γ t)) := edist_dist _ _
      _ ≤ ENNReal.ofReal √2 * ENNReal.ofReal N := by
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hdist
      _ ≤ ENNReal.ofReal √2 * (ENNReal.ofReal √2 * Manifold.pathELength 𝓘(ℝ, E) γ s t) :=
          mul_le_mul_right hint _
      _ = 2 * Manifold.pathELength 𝓘(ℝ, E) γ s t := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          simp
  intro u hu
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm k hk => ?_⟩
    have h := (hle (u m) (u k)).trans_lt
      (ENNReal.mul_lt_mul_right (by simp) (by simp) (hN m hm k hk))
    rw [edist_dist, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h
    linarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨x, tendsto_riemannianEDist_of_tendsto g hx⟩

end Riemannian
