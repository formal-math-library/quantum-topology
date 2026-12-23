/-
Smooth convergence at infinity when no energy escapes there.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleMass
import Canon.Lemmas.Symplectic.GromovCompactness.EnergyMeasure
import Canon.Lemmas.Symplectic.GromovCompactness.Local.Extend
import Canon.Lemmas.Symplectic.GromovCompactness.Puncture.Infinity
import Canon.Lemmas.FloerAnalysis.REG.Removal.GradientDecay

/-!
# The point at infinity of a sequence

Curves on a whole plane or half plane that converge off finitely many points, with all their
energy accounted for by the limit and those points, carry little energy outside large squares.
Read about infinity they then converge smoothly, near infinity as well.

## Main results

* `IsCurveSetting.exists_eventually_energyOn_outside_le`: no energy escapes.
* `IsCurveSetting.exists_tendstoSmoothlyOn_planeInv`: convergence about infinity.
* `exists_eventually_dist_le_infinity`: the maps are uniformly near the limit value far out.
-/

open Set Filter Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

/-- The origin of a side is a limit of other points of the side. -/
theorem IsCurveSide.zero_mem_closure_sdiff {S U : Set (ℝ × ℝ)} (hS : IsCurveSide S)
    (hU : U ∈ 𝓝 (0 : ℝ × ℝ)) : (0 : ℝ × ℝ) ∈ closure ((U ∩ S) \ {0}) := by
  have hf : Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((show Continuous fun t : ℝ => ((t, 0) : ℝ × ℝ) by fun_prop).tendsto 0)
  refine mem_closure_of_tendsto hf ?_
  filter_upwards [hf hU, self_mem_nhdsWithin] with t ht ht0
  refine ⟨⟨ht, ?_⟩, fun he => (ne_of_gt ht0) (congrArg Prod.fst he)⟩
  rcases hS with rfl | rfl
  · exact mem_univ _
  · exact ⟨mem_Ici.2 (mem_Ioi.1 ht0).le, mem_univ _⟩

variable {X : Type*} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : X → W}
  {S : Set (ℝ × ℝ)}

/-- **Near infinity the maps are uniformly near one value**, when read about infinity they
converge near the origin. -/
theorem exists_eventually_dist_le_infinity (hS : IsCurveSide S) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 0)
    {v v' : ℕ → ℝ × ℝ → X} {w' : ℝ × ℝ → X}
    (hvv' : ∀ n x, x ≠ 0 → v' n x = v n (planeInv x)) (hconv : TendstoSmoothlyOn e S U v' w')
    (hw' : ContinuousWithinAt (e ∘ w') S 0) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∀ᶠ n in atTop, ∀ x ∈ S, R ≤ ‖x‖ → dist (e (v n x)) (e (w' 0)) ≤ η := by
  obtain ⟨δ₀, hδ₀, hδU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  obtain ⟨δ₁, hδ₁, hnear⟩ := Metric.continuousWithinAt_iff.1 hw' (η / 2) (half_pos hη)
  set δ := min δ₀ (δ₁ / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hδ₁)
  have hK : IsCompact (closedBall (0 : ℝ × ℝ) δ ∩ S) :=
    (isCompact_closedBall 0 δ).inter_right hS.isSideSet.isClosed
  have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    ((hconv 0).mono fun x hx =>
      ⟨hδU (closedBall_subset_closedBall (min_le_left δ₀ (δ₁ / 2)) hx.1), hx.2⟩)
  refine ⟨δ⁻¹, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (η / 2) (half_pos hη)] with n hn x hxS hx
  have hx0 : x ≠ 0 := fun h => by
    rw [h, norm_zero] at hx
    linarith [inv_pos.2 hδ]
  have hle : ‖planeInv x‖ ≤ δ := (norm_planeInv_le x).trans (inv_le_of_inv_le₀ hδ hx)
  have hmem : planeInv x ∈ closedBall (0 : ℝ × ℝ) δ ∩ S :=
    ⟨mem_closedBall_zero_iff.2 hle, (planeInv_mem_iff hS x).2 hxS⟩
  have h1 := hn _ hmem
  simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
    LinearIsometryEquiv.dist_map] at h1
  rw [hvv' n _ (fun h => hx0 (planeInv_eq_zero.1 h)), planeInv_planeInv] at h1
  have h2 : dist (e (w' (planeInv x))) (e (w' 0)) < η / 2 := hnear hmem.2 (by
    rw [dist_zero_right]
    linarith [min_le_right δ₀ (δ₁ / 2)])
  linarith [dist_triangle_left (e (v n x)) (e (w' 0)) (e (w' (planeInv x)))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {L : Set X} {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {v : ℕ → ℝ × ℝ → X} {w : ℝ × ℝ → X} {B : Finset (ℝ × ℝ)} {mass : ℝ × ℝ → ℝ}

/-- **No energy escapes to infinity** when the limit and the points account for all of it. -/
theorem IsCurveSetting.exists_eventually_energyOn_outside_le (h : IsCurveSetting L e Ω J)
    (hS : IsCurveSide S) {i : ℕ → Option ℕ}
    (hv : ∀ n, IsHolomorphicOn L (J (i n)) S univ (v n))
    (hw : IsHolomorphicOn L (J none) S univ w) (hwE : energyOn Ω e S w univ ≠ ⊤)
    (hconv : TendstoSmoothlyOn e S (B : Set (ℝ × ℝ))ᶜ v w)
    (hmass : ∀ z ∈ B, HasMassAt Ω e S v z (mass z))
    (hfin : ∀ n, energyOn Ω e S (v n) univ ≠ ⊤)
    (htot : Tendsto (fun n => (energyOn Ω e S (v n) univ).toReal) atTop
      (𝓝 ((energyOn Ω e S w univ).toReal + ∑ z ∈ B, mass z))) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∀ᶠ n in atTop, energyOn Ω e S (v n) (closedBall 0 R)ᶜ ≤ ENNReal.ofReal η := by
  set ν : ℕ → Measure (ℝ × ℝ) := fun n => energyMeasure Ω e S univ (v n) with hνdef
  set ν' := energyMeasure Ω e S univ w with hν'def
  have : ∀ n, IsFiniteMeasure (ν n) := fun n => isFiniteMeasure_energyMeasure _ (hfin n)
  have : IsFiniteMeasure ν' := isFiniteMeasure_energyMeasure _ hwE
  have happly : ∀ (u : ℝ × ℝ → X) {A : Set (ℝ × ℝ)}, MeasurableSet A →
      (energyMeasure Ω e S univ u).real A = (energyOn Ω e S u A).toReal := fun u A hA => by
    rw [measureReal_def, energyMeasure_apply_of_subset u hA (subset_univ _)]
  have hlim : IsPuncturedMeasureLimit ν ν' B mass := by
    refine ⟨fun z hz => (hmass z hz).hasLimitMass univ_mem, fun K hK hKB => ?_,
      fun x r => energyMeasure_sphere w x r, fun n x r => energyMeasure_sphere (v n) x r⟩
    simp only [hνdef, hν'def, happly _ hK.measurableSet]
    exact tendsto_energyOn h hS.isSideSet hv hw hconv hK (subset_univ _)
      (fun x hx => disjoint_left.1 hKB hx) (Eventually.of_forall fun _ => subset_univ _)
      hK.measurableSet Subset.rfl
  have hballs : Tendsto (fun R : ℝ => ν'.real (closedBall 0 R)) atTop (𝓝 (ν'.real univ)) := by
    refine (ENNReal.tendsto_toReal (measure_ne_top ν' _)).comp ?_
    have hu : ⋃ R : ℝ, closedBall (0 : ℝ × ℝ) R = univ :=
      eq_univ_of_forall fun x => mem_iUnion.2 ⟨‖x‖, by simp⟩
    rw [← hu]
    exact tendsto_measure_iUnion_atTop fun a b hab => closedBall_subset_closedBall hab
  obtain ⟨R, hR, hBR⟩ := ((hballs.eventually_const_lt
    (show ν'.real univ - η < ν'.real univ by linarith)).and
    ((eventually_all_finset B).2 fun z _ => (eventually_gt_atTop ‖z‖).mono
      fun R hR => show z ∈ ball (0 : ℝ × ℝ) R from mem_ball_zero_iff.2 hR)).exists
  have hout : Tendsto (fun n => (ν n).real (closedBall 0 R)ᶜ) atTop
      (𝓝 (ν'.real univ + ∑ z ∈ B, mass z - (ν'.real (closedBall 0 R) + ∑ z ∈ B, mass z))) := by
    simp only [measureReal_compl (isClosed_closedBall.measurableSet :
      MeasurableSet (closedBall (0 : ℝ × ℝ) R))]
    refine Tendsto.sub ?_ (hlim.tendsto_real_closedBall hBR)
    simpa only [hνdef, hν'def, happly _ MeasurableSet.univ] using htot
  refine ⟨R, ?_⟩
  filter_upwards [hout.eventually_lt_const (show _ < η by linarith)] with n hn
  rw [← energyMeasure_apply_of_subset (D := univ) _ isClosed_closedBall.measurableSet.compl
    (subset_univ _), ← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hn.le

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

/-- **Convergence about infinity.**  Curves whose energy is accounted for by the limit and the
points converge, read about infinity, smoothly off the images of the points, at `0` as well. -/
theorem IsCurveSetting.exists_tendstoSmoothlyOn_planeInv (h : IsCurveSetting L e Ω J)
    (hS : IsCurveSide S) {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) {v' : ℕ → ℝ × ℝ → X}
    (hv : ∀ n, IsHolomorphicOn L (J (some (κ n))) S univ (v n))
    (hv' : ∀ n, IsHolomorphicOn L (J (some (κ n))) S univ (v' n))
    (hvv' : ∀ n x, x ≠ 0 → v' n x = v n (planeInv x))
    (hw : IsHolomorphicOn L (J none) S univ w) (hwE : energyOn Ω e S w univ ≠ ⊤)
    (hconv : TendstoSmoothlyOn e S (B : Set (ℝ × ℝ))ᶜ v w)
    (hmass : ∀ z ∈ B, HasMassAt Ω e S v z (mass z))
    (hfin : ∀ n, energyOn Ω e S (v n) univ ≠ ⊤)
    (htot : Tendsto (fun n => (energyOn Ω e S (v n) univ).toReal) atTop
      (𝓝 ((energyOn Ω e S w univ).toReal + ∑ z ∈ B, mass z))) :
    ∃ w', IsHolomorphicOn L (J none) S univ w' ∧ (∀ x, x ≠ 0 → w' x = w (planeInv x)) ∧
      TendstoSmoothlyOn e S (planeInv '' (B : Set (ℝ × ℝ)) \ {0})ᶜ v' w' := by
  obtain ⟨w', hw'', hww'⟩ := h.exists_isHolomorphicOn_planeInv hS hw (R := 0) (subset_univ _)
    (ne_top_of_le_ne_top hwE (energyOn_mono (subset_univ _)))
  have hw' : IsHolomorphicOn L (J none) S univ w' := by simpa using hw''
  refine ⟨w', hw', hww', ?_⟩
  obtain ⟨ħ, hħ, hlimit⟩ := h.exists_subseq_limit
  set C : Set (ℝ × ℝ) := planeInv '' (B : Set (ℝ × ℝ)) \ {0} with hCdef
  have hC : IsClosed C := ((B.finite_toSet.image planeInv).sdiff).isClosed
  have hU : IsOpen Cᶜ := hC.isOpen_compl
  have h0U : (0 : ℝ × ℝ) ∈ Cᶜ := fun h0 => h0.2 rfl
  have hUB : ∀ z ∈ Cᶜ, z ≠ 0 → planeInv z ∉ (B : Set (ℝ × ℝ)) := fun z hz hz0 hzB =>
    hz ⟨⟨planeInv z, hzB, planeInv_planeInv z⟩, hz0⟩
  obtain ⟨A, hA⟩ := htot.bddAbove_range
  have hA' : ∀ n, energyOn Ω e S (v' n) univ ≤ ENNReal.ofReal A := fun n => by
    rw [energyOn_planeInv hS (hv n) h.target.contMDiff h.form_self (hvv' n) MeasurableSet.univ
      fun z _ _ => mem_univ _]
    exact (energyOn_mono (subset_univ _)).trans
      ((ENNReal.le_ofReal_iff_toReal_le (hfin n) (ENNReal.toReal_nonneg.trans (hA ⟨n, rfl⟩))).2
        (hA ⟨n, rfl⟩))
  -- every subsequence has one that converges to `w'`
  have key : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      TendstoSmoothlyOn e S Cᶜ (fun n => v' (φ (ψ n))) w' := by
    intro φ hφ
    obtain ⟨ψ, B', u, hψ, hB', hu, hconv', -, hm⟩ := hlimit S hS (κ ∘ φ)
      (hκ.comp hφ.tendsto_atTop) Cᶜ hU (fun _ => univ) (fun n => v' (φ n)) (fun n => hv' (φ n))
      (fun z _ => ⟨1, one_pos, Eventually.of_forall fun _ => subset_univ _⟩) A fun n => hA' (φ n)
    have hσ : Tendsto (fun n => φ (ψ n)) atTop atTop := (hφ.comp hψ).tendsto_atTop
    have hempty : B' = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨m, hm1, hm2⟩ := hm z hz
      obtain ⟨δ, hδ, hball⟩ := hm2 (ħ / 4) (by linarith)
      -- small squares about `z` eventually carry little
      obtain ⟨r, hr, hrδ, hsmall⟩ : ∃ r > 0, r ≤ δ ∧ ∀ᶠ n in atTop,
          (energyOn Ω e S (v' (φ (ψ n))) (closedBall z r)).toReal ≤ ħ / 2 := by
        rcases eq_or_ne z 0 with rfl | hz0
        · obtain ⟨R, hR⟩ := h.exists_eventually_energyOn_outside_le hS hv hw hwE hconv hmass hfin
            htot (show 0 < ħ / 2 by linarith)
          have hρ : 0 < (2 * max R 1)⁻¹ := inv_pos.2 (by linarith [le_max_right R 1])
          refine ⟨min δ ((2 * max R 1)⁻¹ / 2), lt_min hδ (half_pos hρ), min_le_left _ _, ?_⟩
          filter_upwards [hσ.eventually hR] with n hn
          refine ENNReal.toReal_le_of_le_ofReal (by linarith) (le_trans ?_ hn)
          rw [energyOn_planeInv hS (hv _) h.target.contMDiff h.form_self (hvv' _)
            measurableSet_closedBall fun _ _ _ => mem_univ _]
          refine energyOn_mono ?_
          rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
          rw [mem_closedBall_zero_iff] at hx
          exact planeInv_mem_compl_closedBall
            (by linarith [min_le_right δ ((2 * max R 1)⁻¹ / 2)]) hx0
        · obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.nhds_basis_closedBall.mem_iff.1
            ((hU.inter isOpen_compl_singleton).mem_nhds
              (show z ∈ Cᶜ ∩ {0}ᶜ from ⟨(hB' hz).1, hz0⟩))
          have hE1 : ∫⁻ x in S ∩ closedBall z (min r₀ δ),
              ENNReal.ofReal (energyDensity Ω e S w' x) ≠ ⊤ :=
            energyOn_ne_top_of_isCompact hw' h.target.contMDiff h.continuous_form hS.isSideSet
              (isCompact_closedBall _ _) (subset_univ _)
          obtain ⟨r, hr, hrle, hrE⟩ := exists_small_setLIntegral_closedBall (lt_min hr₀ hδ) hE1
            (ENNReal.ofReal_pos.2 (show 0 < ħ / 4 by linarith)).ne'
          refine ⟨r, hr, hrle.trans (min_le_right _ _), ?_⟩
          have hsub : closedBall z r ⊆ Cᶜ ∩ {0}ᶜ :=
            (closedBall_subset_closedBall (hrle.trans (min_le_left _ _))).trans hr₀U
          have h0 : closedBall z r \ {0} = closedBall z r :=
            sdiff_singleton_eq_self fun h0 => (hsub h0).2 rfl
          set K := planeInv '' closedBall z r with hKdef
          have hK : IsCompact K := (isCompact_closedBall z r).image_of_continuousOn
            ((contDiffOn_planeInv (n := 0)).continuousOn.mono fun x hx => (hsub hx).2)
          have hKB : K ⊆ (B : Set (ℝ × ℝ))ᶜ := by
            rintro _ ⟨x, hx, rfl⟩
            exact hUB x (hsub hx).1 (hsub hx).2
          have heq : ∀ {j : Option ℕ} {f f' : ℝ × ℝ → X}, IsHolomorphicOn L (J j) S univ f →
              (∀ x, x ≠ 0 → f' x = f (planeInv x)) →
              energyOn Ω e S f' (closedBall z r) = energyOn Ω e S f K := fun {j f f'} hf hff' => by
            rw [energyOn_planeInv hS hf h.target.contMDiff h.form_self hff'
              measurableSet_closedBall fun _ _ _ => mem_univ _, h0]
          have ht := (tendsto_energyOn h hS.isSideSet hv hw hconv hK (subset_univ _) hKB
            (Eventually.of_forall fun _ => subset_univ _) hK.measurableSet Subset.rfl).comp hσ
          have hlt : (energyOn Ω e S w K).toReal < ħ / 2 := by
            rw [← heq hw hww']
            have := ENNReal.toReal_le_of_le_ofReal (by linarith) hrE.le
            exact lt_of_le_of_lt this (by linarith)
          filter_upwards [ht.eventually_lt_const hlt] with n hn
          rw [heq (hv _) (hvv' _)]
          exact hn.le
      obtain ⟨n, hn1, hn2⟩ := ((hball r ⟨hr, hrδ⟩).and hsmall).exists
      linarith [(abs_le.1 hn1).1]
    refine ⟨ψ, hψ, ?_⟩
    subst hempty
    rw [Finset.coe_empty, sdiff_empty] at hconv'
    -- the limit is `w'`
    have hpt : ∀ {U : Set (ℝ × ℝ)} {f : ℕ → ℝ × ℝ → X} {g : ℝ × ℝ → X} {x : ℝ × ℝ},
        TendstoSmoothlyOn e S U f g → x ∈ U ∩ S →
        Tendsto (fun n => e (f n x)) atTop (𝓝 (e (g x))) := fun {U f g x} hfg hx => by
      have := ((continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) W).continuous.tendsto _).comp
        ((hfg 0).tendsto_at hx)
      simpa [Function.comp_def, iteratedFDerivWithin_zero_eq_comp] using this
    have hoff : EqOn (e ∘ u) (e ∘ w') ((Cᶜ ∩ S) \ {0}) := fun x hx => by
      refine tendsto_nhds_unique (hpt hconv' hx.1) ?_
      have h2 := (hpt hconv ⟨hUB x hx.1.1 hx.2, (planeInv_mem_iff hS x).2 hx.1.2⟩).comp hσ
      rw [Function.comp_apply, hww' x hx.2]
      exact h2.congr fun n => congrArg e (hvv' _ x hx.2).symm
    have hon : EqOn (e ∘ u) (e ∘ w') (Cᶜ ∩ S) :=
      hoff.of_subset_closure (hu.contDiffOn_embedding h.target.contMDiff).continuousOn
        ((hw'.contDiffOn_embedding h.target.contMDiff).continuousOn.mono
          (inter_subset_inter_left _ (subset_univ _))) sdiff_subset fun x hx => by
        rcases eq_or_ne x 0 with rfl | hx0
        · exact hS.zero_mem_closure_sdiff (hU.mem_nhds hx.1)
        · exact subset_closure ⟨hx, hx0⟩
    exact fun k => (hconv' k).congr_right fun x hx =>
      iteratedFDerivWithin_eq_of_eqOn_compl hC (fun y hy => hon ⟨hy.2, hy.1⟩) k ⟨hx.2, hx.1⟩
  intro k
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx.1)
  refine ⟨closedBall x r ∩ (Cᶜ ∩ S), inter_mem
    (nhdsWithin_le_nhds (closedBall_mem_nhds x hr)) self_mem_nhdsWithin, ?_⟩
  by_contra hne
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hne)
  obtain ⟨ψ, -, hψ⟩ := key φ hφ
  have hK : IsCompact (closedBall x r ∩ S) :=
    (isCompact_closedBall x r).inter_right hS.isSideSet.isClosed
  have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    ((hψ k).mono fun y hy => ⟨hrU hy.1, hy.2⟩)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hunif ε hε).exists
  exact hbad (ψ n) fun y hy => hn y ⟨hy.1, hy.2.2⟩

end Symplectic.GromovCompactness
