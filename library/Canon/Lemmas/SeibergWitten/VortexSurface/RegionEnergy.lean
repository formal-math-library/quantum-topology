/-
The energy of solutions in the regions of a family of lines.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ClusteredData
import Canon.Lemmas.SeibergWitten.LargeField.CoefficientBound
import Canon.Lemmas.SeibergWitten.VortexSurface.NearPathEnergy
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionFamily

/-!
# The energy of solutions in a region

Exact one-forms depend on a parameter and on the time, and each of these lines has a region of
solutions. We consider perturbations near one of the lines which end near a line with a near
parameter. Their solutions in the region have bounded energy.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegionFamily.exists_forall_integral_sq_le`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {l : GradedLabel A}
  {R E₀ h a ε E C v α v' S : ℝ} {Ξ : ℝ → ℝ → D.Slice → Fin 3 → ℝ} {φ : ℝ → ℝ}

/-- The one-forms of a family. -/
private theorem isSmoothFunctionFamily_exactForm
    (H : D.IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ) :
    IsSmoothFunctionFamily fun p : ℝ × ℝ => exactForm D.isLocalFrameOn (Ξ p.1 p.2) :=
  (SeibergWitten.LargeField.isFrameFamily_const D.isLocalFrameOn).frameCurl
    (he := fun _ => D.isLocalFrameOn) H.isSmooth

/-- The one-forms of a family are bounded. -/
private theorem exists_forall_fieldNorm_le
    (H : D.IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ) : ∃ M, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      fieldNorm D.frame 0 (exactForm D.isLocalFrameOn (Ξ s t), 0) ≤ M := by
  have hS := (H.isRegionLine (left_mem_Icc.2 zero_le_one)).nonneg
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -S) (b := S))).bddAbove_image (continuous_fieldNorm_sq_family
      D.isLocalFrameOn (z := fun p : ℝ × ℝ => (exactForm D.isLocalFrameOn (Ξ p.1 p.2), 0))
        ⟨isSmoothFunctionFamily_exactForm H, contMDiff_const⟩ 0).continuousOn
  refine ⟨√M, fun s hs t => Real.le_sqrt_of_sq_le ?_⟩
  have key {t : ℝ} (ht : t ∈ Icc (-S) S) := hM (mem_image_of_mem _ (mk_mem_prod hs ht))
  rcases le_total t (-S) with ht | ht
  · rw [H.eq_left s ht, ← H.eq_left s le_rfl]
    exact key ⟨le_rfl, by linarith⟩
  rcases le_total S t with ht' | ht'
  · rw [(H.isRegionLine hs).eq_right ht']
    exact key ⟨by linarith, le_rfl⟩
  · exact key ⟨ht, ht'⟩

/-- The flux of the path zero through the velocity of the lines is continuous. -/
private theorem exists_continuous_velocityFlux
    (H : D.IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ) :
    ∃ G : ℝ → ℝ, Continuous G ∧ ∀ s ∈ Icc (0 : ℝ) 1, D.velocityFlux (Ξ s) 0 = G s := by
  have he := D.isLocalFrameOn
  have hdir := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  let α (s t : ℝ) (y : D.Slice) : Fin 3 → ℝ := deriv (fun t => Ξ s t y) t
  have hα : IsSmoothFunctionFamily fun p : ℝ × ℝ => α p.1 p.2 := by
    have h1 := ParametricManifoldIntegral.contMDiffOn_fderiv isOpen_univ
      (H.isSmooth.contMDiffOn (s := univ ×ˢ univ))
    rw [univ_prod_univ, contMDiffOn_univ] at h1
    refine (h1.clm_apply (contMDiff_const (c := ((0, 1) : ℝ × ℝ)))).congr fun p => ?_
    have h2 : HasDerivAt (fun t => ((p.1.1, t) : ℝ × ℝ)) (0, 1) p.1.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact ((H.isSmooth.differentiableAt p.2 p.1).hasFDerivAt.comp_hasDerivAt p.1.2 h2).deriv
  have h1 : IsSmoothFunctionFamily fun (p : ℝ × ℝ) y =>
      α p.1 p.2 y ⬝ᵥ starCurvature he D.field (0 : MonopoleFloer.Field D.Slice).1 y := by
    have h1 : ContDiff ℝ ∞ fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => x.1 ⬝ᵥ x.2 := by
      simp only [dotProduct]
      fun_prop
    exact h1.contMDiff.comp (hα.prodMk_space (contMDiff_pi_space.2 fun k =>
      contMDiff_starCurvature_family he hdir (P := ℝ × ℝ) (z := fun _ => 0)
        ⟨contMDiff_const, contMDiff_const⟩ k))
  refine ⟨fun s => ∫ t in -(S + 1)..S + 1, ∫ y, α s t y ⬝ᵥ starCurvature he D.field
    (0 : MonopoleFloer.Field D.Slice).1 y ∂frameVolume D.frame,
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (h1.contDiff_integral he).continuous _ _, fun s hs => ?_⟩
  refine (intervalIntegral.integral_eq_integral_of_support_subset fun t ht => ?_).symm
  by_contra h2
  have h3 : ∃ ξ, ∀ᶠ t in 𝓝 t, Ξ s t = ξ := by
    rcases lt_or_ge t (-S) with h3 | h3
    · exact ⟨_, (eventually_lt_nhds h3).mono fun t ht => H.eq_left s ht.le⟩
    · have h4 : S < t := by
        by_contra! h4
        exact h2 ⟨by linarith, by linarith⟩
      exact ⟨_, (eventually_gt_nhds h4).mono fun t ht => (H.isRegionLine hs).eq_right ht.le⟩
  obtain ⟨ξ, hξ⟩ := h3
  have h4 (y : D.Slice) : α s t y = 0 :=
    ((EventuallyEq.fun_comp (f := Ξ s) (g := fun _ => ξ) hξ (· y)).deriv_eq).trans (deriv_const t _)
  exact ht (by simp [α] at h4; simp [h4])

/-- **The energy of solutions** in the region of a line, for equations near those of the line.
Chains of trajectories may lead from `x₀` to the solution and from it to `y₀`. -/
theorem IsRegionFamily.exists_forall_integral_sq_le
    (H : D.IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ) {u : D.Slice → Fin 3 → ℝ}
    (hD : D.perturbation = fun _ => (u, 0)) (h0 : 0 < h) (hε : ε ≤ 1 / 2) (hR : 0 < R)
    (hE : 5 * (E₀ + (a + 5) / h + R + 20) + 2 ≤ E) (hla : A l.label ≤ a) (N : ℕ) (s₀ : ℝ) :
    ∃ ρ > 0, ∀ s' ∈ Icc (0 : ℝ) 1, |s' - s₀| ≤ ρ →
      ∀ {q q' : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice},
      D.TendsToForm q (exactForm D.isLocalFrameOn (Ξ 0 (-S))) →
      D.TendsToForm q' (exactForm D.isLocalFrameOn (Ξ s' S)) → ∀ᶠ n in atTop,
      ∀ {c c' : D.Change}, c.perturbation = q n → c'.perturbation = q' n →
      ∀ s ∈ Icc (0 : ℝ) 1, |s - s₀| ≤ ρ → ∀ {p z x y x₀ y₀ m k k'},
        D.IsNearPath (fun t => exactForm D.isLocalFrameOn (Ξ s t)) ρ N p →
        IsFlowOn D.isLocalFrameOn D.field p univ z → TendsToField D.frame atBot z x →
        TendsToField D.frame atTop z y →
        IsStationary D.isLocalFrameOn D.field c.perturbation x →
        IsStationary D.isLocalFrameOn D.field c'.perturbation y →
        IsStationary D.isLocalFrameOn D.field c.perturbation x₀ →
        IsStationary D.isLocalFrameOn D.field c'.perturbation y₀ →
        c.datum.functional x ≤ c.datum.functional x₀ →
        c'.datum.functional y₀ ≤ c'.datum.functional y →
        c.datum.HasDegree x₀ k → c'.datum.HasDegree y₀ k' → k' ≤ k + 1 → m ≤ l → x₀ ∈ lab m →
        |D.velocityFlux (Ξ s) z - φ s| ≤ R + 1 → ∀ a b, a ≤ b →
          ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ E := by
  have he := D.isLocalFrameOn
  have hS := (H.isRegionLine (left_mem_Icc.2 zero_le_one)).nonneg
  have hw := isSmoothFunctionFamily_exactForm H
  obtain ⟨M, hM⟩ := exists_forall_fieldNorm_le H
  obtain ⟨ρ₁, hρ₁, hcore⟩ := exists_forall_integral_sq_le_velocityFlux D M N
  obtain ⟨C₁, hC₁, hF⟩ := exists_forall_abs_functional_sub_le D M
  obtain ⟨G, hG, hG'⟩ := exists_continuous_velocityFlux H
  set η : ℝ := min 1 (1 / (40 * (C₁ + 1)))
  have hη : 0 < η := by positivity
  have hη1 : η ∈ Icc (0 : ℝ) 1 := ⟨hη.le, min_le_left _ _⟩
  have hηC : η * (C₁ * (1 + 0 ^ 2)) ≤ 1 / 40 := by
    have h1 : η * (40 * (C₁ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith
  -- lines with near parameters
  have hws (t : ℝ) (s : ℝ) : IsSmoothField ((exactForm he (Ξ s t), 0) :
      MonopoleFloer.Field D.Slice) := ⟨hw.contMDiff (s, t), contMDiff_const⟩
  have hend : ∀ᶠ s in 𝓝 s₀, fieldNorm D.frame 0
      (((exactForm he (Ξ s S), 0) : MonopoleFloer.Field D.Slice) - (exactForm he (Ξ s₀ S), 0)) ≤
        η / 4 := by
    have h1 : IsSmoothFamily fun s => (((exactForm he (Ξ s S), 0) : MonopoleFloer.Field D.Slice) -
        (exactForm he (Ξ s₀ S), 0)) :=
      ⟨ContMDiff.sub (hw.comp_left (g := fun s => (s, S)) (contDiff_id.prodMk contDiff_const))
        (hw.comp_left (g := fun _ : ℝ => (s₀, S)) contDiff_const),
          contMDiff_const.sub contMDiff_const⟩
    have h1 := continuous_fieldNorm_sq_family he h1 0
    refine (h1.continuousAt.eventually_lt continuousAt_const (by
      rw [sub_self, fieldNorm_zero_right, zero_pow two_ne_zero]
      exact pow_pos (show 0 < η / 4 by positivity) 2)).mono fun s hs => ?_
    exact (abs_le_of_sq_le_sq' hs.le (by positivity)).2
  obtain ⟨δ, hδ, hnear⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (hend.and
    ((Metric.continuousAt_iff'.1 hG.continuousAt (1 / 40) (by norm_num)).and
      (Metric.continuousAt_iff'.1 H.continuous.continuousAt (1 / 40) (by norm_num))))
  refine ⟨min δ ρ₁, lt_min hδ hρ₁, fun s' hs' hss' {q q'} hq hq' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hnear (show s' ∈ _ from hss'.trans (min_le_left _ _))
  obtain ⟨b, b', hb, hb', hbb⟩ := (H.isRegionLine hs').exists_isLevelEnd
  have hl := hb.isClusterLabelling
  have hl' := hb'.isClusterLabelling
  rw [H.eq_left s' le_rfl] at hl
  filter_upwards [hl.eventually_isLevelled hD (t := 0) (by simp) hq (ε := 1) (by linarith) one_pos,
    hl'.eventually_isLevelled hD (t := 0) (by simp) hq' (ε := 1) (by linarith) one_pos,
    TendsToForm.eventually_isSmallChange (D := D.perturb (hl.isTame 0)) hq rfl hη,
    TendsToForm.eventually_isSmallChange (D := D.perturb (hl'.isTame 0)) hq' rfl
      (show 0 < η / 2 by positivity)] with n h4 h5 h6 h7 ⟨r, hr, B, hB⟩ ⟨r', hr', B', hB'⟩ hc hc' s
        hs hss p z x y x₀ y₀ m k k' hp hz hzx hzy hx hy hx₀ hy₀ hxx hyy hk hk' hkk hm hxm hflux t t'
        htt
  obtain rfl : r = q n := hc
  obtain rfl : r' = q' n := hc'
  obtain ⟨g1, g2, g3⟩ := hnear (show s ∈ _ from hss.trans (min_le_left _ _))
  -- the functionals of the line
  have ht (t) : IsTame he D.field (exactPerturbation he (Ξ s t)) :=
    isTame_exactPerturbation (H.isSmooth.contMDiff (s, t))
  have h8 := hcore (ξ := Ξ s) (S := S) (H.isRegionLine hs).isSmooth
    (fun t ht => (H.isRegionLine hs).eq_left ht) (fun t ht => (H.isRegionLine hs).eq_right ht)
    (hM s hs) (ht (-S)) (ht S) ⟨fun t x hx => (hp.fieldNorm_sub_le t x hx).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)), hp.exists_eq⟩ hz hzx hzy t t'
    htt
  have h9 : |(D.perturb hr).value x 0 - (D.perturb (ht (-S))).value x 0| ≤ 1 / 40 := by
    obtain ⟨c, hc, h6⟩ := h6.exists_fieldNorm_sub_le
    have h9 := (hF (ht (-S)) (c := exactForm he (Ξ s (-S))) rfl (hM s hs _) η hη1 x hx.smooth).2 _
      hr fun x hx => by
        rw [H.eq_left s le_rfl]
        exact (h6 x hx).trans (mul_le_mul_of_nonneg_right hc.le (by positivity))
    rw [hx.gradient_eq_zero, fieldNorm_zero_right] at h9
    exact h9.trans hηC
  have h10 : |(D.perturb hr').value y 0 - (D.perturb (ht S)).value y 0| ≤ 1 / 40 := by
    obtain ⟨c, hc, h7⟩ := h7.exists_fieldNorm_sub_le
    have h9 := (hF (ht S) (c := exactForm he (Ξ s S)) rfl (hM s hs _) η hη1 y hy.smooth).2 _
      hr' fun x hx => by
        have h10 := isSmoothField_apply hr'.smooth hx
        have h11 (s s') : IsSmoothField (((exactForm he (Ξ s S), 0) : MonopoleFloer.Field D.Slice) -
            (exactForm he (Ξ s' S), 0)) :=
          ⟨(hws S s).1.sub (hws S s').1, (hws S s).2.sub (hws S s').2⟩
        have h12 := fieldNorm_smul he 0 (h11 s s₀) (-1)
        rw [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] at h12
        have h13 := fieldNorm_add_le he 0 (x := q' n x - (exactForm he (Ξ s' S), 0))
          ⟨h10.1.sub (hws S s').1, h10.2.sub (hws S s').2⟩ (h11 s' s)
        have h14 := fieldNorm_add_le he 0 (h11 s' s₀) (h11 s₀ s)
        rw [sub_add_sub_cancel] at h13 h14
        have h15 := h7 x hx
        have h16 : 0 ≤ √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) := Real.sqrt_nonneg _
        have h17 : fieldNorm D.frame 0 (q' n x - (exactForm he (Ξ s' S), 0)) ≤
            c * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1) := h15
        nlinarith
    rw [hy.gradient_eq_zero, fieldNorm_zero_right] at h9
    exact h9.trans hηC
  -- the levels
  have h11 := (abs_le.1 ((h4 hr).abs_sub_le hx₀ hk hxm)).2
  have h12 := (h5 hr').neg_two_le hy₀ hk'
  have h13 : A m.label ≤ A l.label := by
    rcases hm with rfl | hm
    exacts [le_rfl, hm.1.le]
  have h14 : (D.perturb hr).functional x ≤ (D.perturb hr).functional x₀ := hxx
  have h15 : (D.perturb hr').functional y₀ ≤ (D.perturb hr').functional y := hyy
  simp only [value, Int.cast_zero, mul_zero, add_zero] at h8 h9 h10 h11 h12
  have h16 : (k' : ℝ) ≤ k + 1 := mod_cast hkk
  have h17 : (D.perturb hr).functional x₀ - (D.perturb hr).functional 0 -
      ((D.perturb hr').functional y₀ - (D.perturb hr').functional 0) - 2 * Real.pi ^ 2 ≤
        (a + 5) / h + (b' - b) / h := by
    rw [← add_div, le_div_iff₀ h0]
    have h18 : 0 ≤ 2 * Real.pi ^ 2 * h * (k + 1 - k') := mul_nonneg (by positivity) (by linarith)
    linarith
  have h18 : Real.pi ^ 2 < 987 / 100 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have h19 := (abs_le.1 hflux).2
  rw [hG' s hs] at h8
  rw [hG' s' hs'] at hbb
  rw [Real.dist_eq] at h2 h3 g2 g3
  have h20 := abs_lt.1 h2
  have h21 := abs_lt.1 h3
  have h22 := abs_lt.1 g2
  have h23 := abs_lt.1 g3
  have h24 := abs_le.1 h9
  have h25 := abs_le.1 h10
  linarith

end FurtherProofs.MonopoleKnot.SliceDatum
