/-
Canonical neighbourhoods of old points across a surgery.
-/
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Image
import Canon.Lemmas.Riemannian.Global.LocalIsometryCurvature
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.NeckMetric
import Canon.Lemmas.Riemannian.Surgery.Existence.SurgeryFrontier
import Canon.Lemmas.Riemannian.Surgery.Existence.TwoCaps
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Compactness.CylinderSeparators
import Canon.Lemmas.Riemannian.Surgery.Necks.ScalarCurvature

/-!
# Canonical neighbourhoods of old points across a surgery

Let a point of the common part have a canonical neighbourhood of quality `ε` and constant `C`
before a surgery of small quality.  Then it has one after the surgery, of any quality `ε'` with
`1/ε' + 2 ≤ 1/ε` and with the same constant, or it lies in a new cap within a coordinate radius
that depends on `ε'` and `C` only.

* `Riemannian.Surgery.IsSurgery.isNeck_symm`: necks in the common part are new necks.
* `Riemannian.Surgery.IsSurgery.isNeckCentre_or_near_boundary`, `isCapPoint_or_near_boundary`,
  `isPositiveComponentPoint_or_near_boundary`: the three shapes.
* `Riemannian.Surgery.IsSurgery.exists_isCanonicalAt_or_cap`: the transfer.

Route: a neighbourhood is connected and has curvature at most a multiple of its scale, so it lies
in the common part unless it contains a boundary point, and then the point is near a cap.  In the
common part it is mapped isometrically, and for a cap the distances are kept since a path that
leaves the neck of the cap is shortened along its middle sphere.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Metric

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- A connected set that meets an open set is inside it or contains a boundary point of it. -/
theorem exists_mem_closure_diff_of_not_subset {X : Type*} [TopologicalSpace X] {N U : Set X}
    (hN : IsPreconnected N) (hU : IsOpen U) (hne : (N ∩ U).Nonempty) (hNU : ¬N ⊆ U) :
    ∃ q ∈ N, q ∈ closure U ∧ q ∉ U := by
  by_contra hno
  push Not at hno
  exact hNU (hN.subset_left_of_subset_union hU isClosed_closure.isOpen_compl
    (disjoint_compl_right_iff_subset.2 subset_closure)
    (fun q hq => (em (q ∈ closure U)).imp (hno q hq) id) hne)

/-- A path that leaves a closed set crosses its boundary a first time. -/
theorem exists_first_frontier {X : Type*} [TopologicalSpace X] {f : ℝ → X} {K : Set X} {a s : ℝ}
    (hK : IsClosed K) (has : a ≤ s) (hf : ContinuousOn f (Icc a s)) (ha : f a ∈ interior K)
    (hs : f s ∉ K) : ∃ t ∈ Icc a s, f t ∈ frontier K ∧ MapsTo f (Icc a t) K := by
  set T : Set ℝ := Icc a s ∩ f ⁻¹' (interior K)ᶜ
  have hT : IsClosed T :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl
  have hne : T.Nonempty := ⟨s, right_mem_Icc.2 has, fun h => hs (interior_subset h)⟩
  have hbdd : BddBelow T := ⟨a, fun u hu => hu.1.1⟩
  have htT : sInf T ∈ T := hT.csInf_mem hne hbdd
  set t := sInf T
  have hat : a < t := htT.1.1.lt_of_ne fun h => htT.2 (h ▸ ha)
  have hIco : MapsTo f (Ico a t) K := fun u hu => interior_subset (by_contra fun h =>
    notMem_of_lt_csInf hu.2 hbdd ⟨⟨hu.1, hu.2.le.trans htT.1.2⟩, h⟩)
  have hIcc : MapsTo f (Icc a t) K := by
    have h1 := hIco.closure_of_continuousOn
      (by rw [closure_Ico hat.ne]; exact hf.mono (Icc_subset_Icc le_rfl htT.1.2))
    rwa [closure_Ico hat.ne, hK.closure_eq] at h1
  exact ⟨t, htT.1, hK.frontier_eq ▸ ⟨hIcc (right_mem_Icc.2 hat.le), htT.2⟩, hIcc⟩

variable {P : SurgeryParams} {A B : Stage.{u}}
  {old : OpenPartialHomeomorph B.space.carrier A.space.carrier}

/-- A neck in the common part is one of the new metric. -/
theorem IsSurgery.isNeck_symm (h : IsSurgery P A B old) {ε Q : ℝ}
    {φ : Space 3 → A.space.carrier} (hφ : IsNeck (A.metric A.finish) ε Q φ)
    (hmem : MapsTo φ (shell 3 ε⁻¹) old.target) :
    IsNeck (B.metric B.start) ε Q (old.symm ∘ φ) := by
  have hσ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (old.symm ∘ φ) (shell 3 ε⁻¹) :=
    h.contMDiffOn_old_symm.comp hφ.contMDiffOn hmem
  refine ⟨hφ.quality_pos, hφ.scale_pos, hσ, old.symm.injOn.comp hφ.injOn hmem,
    fun j hj x hx => ?_⟩
  have hpull : EqOn (fun z => Q • pullback (B.metric B.start) (old.symm ∘ φ) z - cylinder z)
      (fun z => Q • pullback (A.metric A.finish) φ z - cylinder z) (shell 3 ε⁻¹) := fun z hz => by
    have hev : old ∘ (old.symm ∘ φ) =ᶠ[𝓝 z] φ :=
      eventually_of_mem ((isOpen_shell 3 _).mem_nhds hz) fun w hw => old.right_inv (hmem hw)
    simp only
    rw [← pullback_eq_of_eventuallyEq (A.metric A.finish) hev]
    congr 2
    ext v w
    show (B.metric B.start).inner (old.symm (φ z))
        (mfderiv (𝓡 3) (𝓡 3) (old.symm ∘ φ) z v) (mfderiv (𝓡 3) (𝓡 3) (old.symm ∘ φ) z w) =
      (A.metric A.finish).inner (old (old.symm (φ z)))
        (mfderiv (𝓡 3) (𝓡 3) (old ∘ (old.symm ∘ φ)) z v)
        (mfderiv (𝓡 3) (𝓡 3) (old ∘ (old.symm ∘ φ)) z w)
    rw [mfderiv_comp z ((h.contMDiffOn_old.contMDiffAt
        (old.open_source.mem_nhds (old.map_target (hmem hz)))).mdifferentiableAt (by simp))
      ((hσ.contMDiffAt ((isOpen_shell 3 _).mem_nhds hz)).mdifferentiableAt (by simp))]
    exact (h.isometry _ (old.map_target (hmem hz)) _ _).symm
  rw [(hpull.eventuallyEq_of_mem ((isOpen_shell 3 _).mem_nhds hx)).iteratedFDeriv ℝ j
    |>.eq_of_nhds]
  exact hφ.close j hj x hx

section Shapes

variable {ε ε' C : ℝ} {x : B.space.carrier}

/-- What keeps a neighbourhood of quality `ε'` out of the common part: a boundary point of
curvature at most a multiple of the scale, at bounded distance in it. -/
theorem IsSurgery.isNeckCentre_or_near_boundary (h : IsSurgery P A B old) (hx : x ∈ old.source)
    (hε : 0 < ε) (hε' : ε' ≤ 1 / 20) (hεε' : ε'⁻¹ + 2 ≤ ε⁻¹) (hε'0 : 0 < ε')
    (hsc : ∀ {Q : ℝ} {φ : Space 3 → A.space.carrier}, IsNeck (A.metric A.finish) ε Q φ →
      ∀ z ∈ shell 3 ε⁻¹, Global.scal (A.metric A.finish) (φ z) ≤ 2 * Q)
    (hc : IsNeckCentre (A.metric A.finish) ε (old x)) :
    IsNeckCentre (B.metric B.start) ε' x ∨
      ∃ (q : A.space.carrier) (Q₀ : ℝ), 0 < Q₀ ∧ q ∈ closure old.target ∧ q ∉ old.target ∧
        Global.scal (A.metric A.finish) q ≤ (|C| + 2) * Q₀ ∧
        q ∈ Riemannian.ball (A.metric A.finish) (old x) ((|C| + 2 * ε'⁻¹ + 9) / √Q₀) := by
  obtain ⟨Q, φ, hφ, y, hy, hyx⟩ := hc
  have hεle : ε ≤ ε' := (inv_le_inv₀ hε'0 hε).1 (by linarith)
  have hsub : shell 3 ε'⁻¹ ⊆ shell 3 ε⁻¹ := shell_mono (by linarith)
  have hy' : y ∈ shell 3 ε'⁻¹ := mem_shell_of_norm_eq_one (inv_pos.2 hε'0) hy
  by_cases hN : φ '' shell 3 ε'⁻¹ ⊆ old.target
  · refine Or.inl ⟨Q, old.symm ∘ φ, h.isNeck_symm (hφ.mono hεle) (mapsTo_iff_image_subset.2 hN),
      y, hy, ?_⟩
    rw [Function.comp_apply, hyx, old.left_inv hx]
  · obtain ⟨_, ⟨z, hz, rfl⟩, hq1, hq2⟩ := exists_mem_closure_diff_of_not_subset
      ((isPreconnected_shell _).image φ (hφ.contMDiffOn.continuousOn.mono hsub)) old.open_target
      ⟨φ y, mem_image_of_mem φ hy', hyx ▸ old.map_source hx⟩ hN
    refine Or.inr ⟨φ z, Q, hφ.scale_pos, hq1, hq2, (hsc hφ z (hsub hz)).trans
      (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C]) hφ.scale_pos.le), ?_⟩
    let _ : RiemannianBundle (fun x : A.space.carrier => TangentSpace (𝓡 3) x) :=
      ⟨(A.metric A.finish).toRiemannianMetric⟩
    show Manifold.riemannianEDist (𝓡 3) (old x) (φ z) < _
    rw [← hyx]
    have hy0 : Real.log ‖y‖ = 0 := by rw [hy, Real.log_one]
    have hzl := abs_log_lt_of_mem_shell hz
    have hi := inv_pos.2 hε'0
    refine (hφ.riemannianEDist_le_abs_log_add (hεle.trans (by linarith))
      (ne_zero_of_mem_shell hy') (ne_zero_of_mem_shell hz)
      (by rw [hy0, abs_zero]; linarith) (by linarith)).trans_lt ?_
    rw [hy0, sub_zero]
    exact (ENNReal.ofReal_lt_ofReal_iff (by have := Real.sqrt_pos.2 hφ.scale_pos; positivity)).2
      (div_lt_div_of_pos_right (by linarith [abs_nonneg C]) (Real.sqrt_pos.2 hφ.scale_pos))

/-- A cap in the common part is one of the new metric, with the same bounds. -/
theorem IsSurgery.isCapPoint_or_near_boundary (h : IsSurgery P A B old) (hx : x ∈ old.source)
    (hε : 0 < ε) (hε' : ε' ≤ 1 / 20) (hεε' : ε'⁻¹ + 2 ≤ ε⁻¹) (hε'0 : 0 < ε')
    (hsc : ∀ {Q : ℝ} {φ : Space 3 → A.space.carrier}, IsNeck (A.metric A.finish) ε Q φ →
      ∀ z ∈ shell 3 ε⁻¹, Global.scal (A.metric A.finish) (φ z) ≤ 2 * Q)
    (hc : IsCapPoint (A.metric A.finish) ε C (old x)) :
    IsCapPoint (B.metric B.start) ε' C x ∨
      ∃ (q : A.space.carrier) (Q₀ : ℝ), 0 < Q₀ ∧ q ∈ closure old.target ∧ q ∉ old.target ∧
        Global.scal (A.metric A.finish) q ≤ (|C| + 2) * Q₀ ∧
        q ∈ Riemannian.ball (A.metric A.finish) (old x) ((|C| + 2 * ε'⁻¹ + 9) / √Q₀) := by
  obtain ⟨K, Q, φ, hφ, hxK, htop, hin, hout, hK⟩ := hc
  have hQ := hφ.scale_pos
  have hsQ := Real.sqrt_pos.2 hQ
  have hi := inv_pos.2 hε'0
  have h20 : (20 : ℝ) ≤ ε'⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε'0, inv_eq_one_div]
    exact hε'
  have hεle : ε ≤ ε' := (inv_le_inv₀ hε'0 hε).1 (by linarith)
  have hsub : shell 3 ε'⁻¹ ⊆ shell 3 ε⁻¹ := shell_mono (by linarith)
  obtain ⟨hKc, hKp, hfr⟩ := isCap_topology hφ htop hin
  obtain ⟨a, ha⟩ := (NormedSpace.sphere_nonempty (x := (0 : Space 3))).2 (zero_le_one (α := ℝ))
  have ha1 : ‖a‖ = 1 := mem_sphere_zero_iff_norm.1 ha
  have ha' : a ∈ shell 3 ε'⁻¹ := mem_shell_of_norm_eq_one hi ha1
  have haK : φ a ∈ K := hin ⟨a, ⟨hsub ha', ha1.le⟩, rfl⟩
  let _ : RiemannianBundle (fun x : A.space.carrier => TangentSpace (𝓡 3) x) :=
    ⟨(A.metric A.finish).toRiemannianMetric⟩
  set N := K ∪ φ '' shell 3 ε'⁻¹
  by_cases hN : N ⊆ old.target
  swap
  · obtain ⟨q, hqN, hq1, hq2⟩ := exists_mem_closure_diff_of_not_subset
      (hKp.union (φ a) haK (mem_image_of_mem φ ha')
        ((isPreconnected_shell _).image φ (hφ.contMDiffOn.continuousOn.mono hsub)))
      old.open_target ⟨old x, Or.inl (interior_subset hxK), old.map_source hx⟩ hN
    refine Or.inr ⟨q, Q, hQ, hq1, hq2, ?_, ?_⟩
    · rcases hqN with hqK | ⟨z, hz, rfl⟩
      · exact (hK q hqK).2.1.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hQ.le)
      · exact (hsc hφ z (hsub hz)).trans
          (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C]) hQ.le)
    · rcases hqN with hqK | ⟨z, hz, rfl⟩
      · exact ball_subset_ball (div_le_div_of_nonneg_right (by linarith [le_abs_self C]) hsQ.le)
          (hK q hqK).2.2
      show Manifold.riemannianEDist (𝓡 3) (old x) (φ z) < _
      have ha0 : Real.log ‖a‖ = 0 := by rw [ha1, Real.log_one]
      have hzl := abs_log_lt_of_mem_shell hz
      have h2 := hφ.riemannianEDist_le_abs_log_add (hεle.trans (by linarith))
        (ne_zero_of_mem_shell ha') (ne_zero_of_mem_shell hz)
        (by rw [ha0, abs_zero]; linarith) (by linarith)
      rw [ha0, sub_zero] at h2
      have hC : 0 ≤ |C| / √Q := by positivity
      have h1 : Manifold.riemannianEDist (𝓡 3) (old x) (φ a) ≤ ENNReal.ofReal (|C| / √Q) :=
        (le_of_lt (hK _ haK).2.2).trans
          (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_abs_self C) hsQ.le))
      refine (Manifold.riemannianEDist_triangle.trans (add_le_add h1 h2)).trans_lt ?_
      rw [← ENNReal.ofReal_add hC (by positivity), ← add_div]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (div_lt_div_of_pos_right (by linarith) hsQ)
  have hKt : K ⊆ old.target := subset_union_left.trans hN
  have hφt : MapsTo φ (shell 3 ε'⁻¹) old.target :=
    mapsTo_iff_image_subset.2 (subset_union_right.trans hN)
  have hneck := h.isNeck_symm (hφ.mono hεle) hφt
  have hcK : ContinuousOn old.symm K := old.continuousOn_symm.mono hKt
  have hiK : InjOn old.symm K := old.symm.injOn.mono hKt
  have himg : (old.symm ∘ φ) '' sphere 0 1 = old.symm '' (φ '' sphere 0 1) := image_comp _ _ _
  refine Or.inl ⟨old.symm '' K, Q, old.symm ∘ φ, hneck, ?_, ?_, ?_, ?_, ?_⟩
  · have hop : IsOpen (old.symm '' interior K) :=
      old.symm.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hKt)
    exact interior_maximal (image_mono interior_subset) hop ⟨old x, hxK, old.left_inv hx⟩
  · rw [himg]
    exact htop.imp (fun h => h.image hcK hiK) fun h => h.image hcK hiK
  · rw [image_comp]
    exact image_mono ((image_mono fun _ hy => And.intro (hsub hy.1) hy.2).trans hin)
  · rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨k, hk, hky⟩
    have hkeq : k = φ y := old.symm.injOn (hKt hk) (hφt hy.1) hky
    exact disjoint_left.1 hout ⟨y, ⟨hsub hy.1, hy.2⟩, rfl⟩ (hkeq ▸ hk)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hK z hz
  have hzs : Global.scal (B.metric B.start) (old.symm z) = Global.scal (A.metric A.finish) z := by
    rw [Global.scal_comp_eq h.contMDiffOn_old h.isometry (old.map_target (hKt hz)),
      old.right_inv (hKt hz)]
  refine ⟨hzs.symm ▸ h1, hzs.symm ▸ h2, ?_⟩
  -- the distance inside the new cap
  let _ : RiemannianBundle (fun x : B.space.carrier => TangentSpace (𝓡 3) x) :=
    ⟨(B.metric B.start).toRiemannianMetric⟩
  obtain ⟨γ, hγ0, hγ1, hγ, hγL⟩ := Manifold.exists_lt_of_riemannianEDist_lt h3
  show Manifold.riemannianEDist (𝓡 3) x (old.symm z) < ENNReal.ofReal (C / √Q)
  refine lt_of_le_of_lt ?_ hγL
  have hσ0 : old.symm (γ 0) = x := by rw [hγ0, old.left_inv hx]
  by_cases hall : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ N
  · have := h.riemannianEDist_symm_le zero_le_one hγ fun t ht => hN (hall t ht)
    rwa [hσ0, hγ1] at this
  push Not at hall
  obtain ⟨s, hs, hsN⟩ := hall
  have hγc := hγ.continuousOn
  have hsK : γ s ∉ K := fun hh => hsN (Or.inl hh)
  obtain ⟨t₁, ht₁, ht₁f, ht₁K⟩ := exists_first_frontier hKc.isClosed hs.1
    (hγc.mono (Icc_subset_Icc le_rfl hs.2)) (hγ0.symm ▸ hxK) hsK
  -- and a last time
  obtain ⟨t₂, ht₂, ht₂f, ht₂K⟩ : ∃ t ∈ Icc s 1, γ t ∈ frontier K ∧ MapsTo γ (Icc t 1) K := by
    by_cases hzi : z ∈ interior K
    · obtain ⟨t, ht, htf, htK⟩ := exists_first_frontier (f := fun u => γ (-u)) (a := -1) (s := -s)
        hKc.isClosed (neg_le_neg hs.2)
        (hγc.comp continuous_neg.continuousOn fun u hu =>
          ⟨by linarith [hu.2, hs.1], by linarith [hu.1]⟩)
        (by rw [neg_neg, hγ1]; exact hzi) (by rwa [neg_neg])
      refine ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, htf, fun u hu => ?_⟩
      have := htK (x := -u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simpa using this
    · refine ⟨1, right_mem_Icc.2 hs.2, hγ1.symm ▸ hKc.isClosed.frontier_eq ▸ ⟨hz, hzi⟩, ?_⟩
      rw [Icc_self]
      rintro u rfl
      exact hγ1.symm ▸ hz
  obtain ⟨a₁, ha₁, ha₁e⟩ := hfr ht₁f
  obtain ⟨a₂, ha₂, ha₂e⟩ := hfr ht₂f
  have ha₁1 := mem_sphere_zero_iff_norm.1 ha₁
  have ha₂1 := mem_sphere_zero_iff_norm.1 ha₂
  have hfar : ENNReal.ofReal (9 / √Q) ≤ Manifold.pathELength (𝓡 3) γ t₁ t₂ := by
    refine le_trans ?_ (Manifold.pathELength_mono le_rfl ht₂.1)
    refine le_trans ?_ (Manifold.riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc ht₁.1 hs.2)) rfl rfl ht₁.2)
    refine le_of_not_gt fun hlt => hsN (Or.inr ?_)
    obtain ⟨b, hb, hbe, -⟩ := (hφ.mono hεle).exists_abs_log_le_of_mem_ball (by linarith)
      (a := a₁) (ne_zero_of_mem_shell (mem_shell_of_norm_eq_one hi ha₁1)) (L := 9)
      (by rw [ha₁1, Real.log_one, abs_zero]; linarith) (z := γ s) (by
        show Manifold.riemannianEDist (𝓡 3) (φ a₁) (γ s) < ENNReal.ofReal (9 / √Q)
        rw [ha₁e]
        exact hlt)
    exact ⟨b, hb, hbe⟩
  have hmid : Manifold.riemannianEDist (𝓡 3) (old.symm (γ t₁)) (old.symm (γ t₂)) ≤
      ENNReal.ofReal (8 / √Q) := by
    rw [← ha₁e, ← ha₂e]
    exact hneck.riemannianEDist_le_of_norm_eq (by linarith)
      (ne_zero_of_mem_shell (mem_shell_of_norm_eq_one hi ha₁1)) (ha₂1.trans ha₁1.symm)
      (by rw [ha₁1, Real.log_one, abs_zero]; linarith)
  have hfirst := h.riemannianEDist_symm_le ht₁.1
    (hγ.mono (Icc_subset_Icc le_rfl (ht₁.2.trans hs.2))) fun t ht => hKt (ht₁K ht)
  have hlast := h.riemannianEDist_symm_le ht₂.2
    (hγ.mono (Icc_subset_Icc (hs.1.trans ht₂.1) le_rfl)) fun t ht => hKt (ht₂K ht)
  rw [hσ0] at hfirst
  rw [hγ1] at hlast
  calc Manifold.riemannianEDist (𝓡 3) x (old.symm z)
      ≤ Manifold.riemannianEDist (𝓡 3) x (old.symm (γ t₁)) +
          (Manifold.riemannianEDist (𝓡 3) (old.symm (γ t₁)) (old.symm (γ t₂)) +
            Manifold.riemannianEDist (𝓡 3) (old.symm (γ t₂)) (old.symm z)) :=
        Manifold.riemannianEDist_triangle.trans
          (add_le_add le_rfl Manifold.riemannianEDist_triangle)
    _ ≤ Manifold.pathELength (𝓡 3) γ 0 t₁ +
          (Manifold.pathELength (𝓡 3) γ t₁ t₂ + Manifold.pathELength (𝓡 3) γ t₂ 1) :=
        add_le_add hfirst (add_le_add ((hmid.trans (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (by norm_num) hsQ.le))).trans hfar) hlast)
    _ = Manifold.pathELength (𝓡 3) γ 0 1 := by
        rw [Manifold.pathELength_add (ht₁.2.trans ht₂.1) ht₂.2,
          Manifold.pathELength_add ht₁.1 (ht₁.2.trans hs.2)]

/-- A component of positive curvature in the common part is one of the new metric. -/
theorem IsSurgery.isPositiveComponentPoint_or_near_boundary (h : IsSurgery P A B old)
    (hx : x ∈ old.source) (hε'0 : 0 < ε') (hpos : 0 < Global.scal (B.metric B.start) x)
    (hc : IsPositiveComponentPoint (A.metric A.finish) C (old x)) :
    IsPositiveComponentPoint (B.metric B.start) C x ∨
      ∃ (q : A.space.carrier) (Q₀ : ℝ), 0 < Q₀ ∧ q ∈ closure old.target ∧ q ∉ old.target ∧
        Global.scal (A.metric A.finish) q ≤ (|C| + 2) * Q₀ ∧
        q ∈ Riemannian.ball (A.metric A.finish) (old x) ((|C| + 2 * ε'⁻¹ + 9) / √Q₀) := by
  have hsx := Global.scal_comp_eq h.contMDiffOn_old h.isometry hx
  have hR : 0 < Global.scal (A.metric A.finish) (old x) := hsx ▸ hpos
  by_cases hN : connectedComponent (old x) ⊆ old.target
  swap
  · obtain ⟨q, hqN, hq1, hq2⟩ := exists_mem_closure_diff_of_not_subset
      isPreconnected_connectedComponent old.open_target
      ⟨old x, mem_connectedComponent, old.map_source hx⟩ hN
    obtain ⟨-, -, h2, h3⟩ := hc q hqN
    exact Or.inr ⟨q, _, hR, hq1, hq2,
      h2.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hR.le),
      ball_subset_ball (div_le_div_of_nonneg_right
        (by linarith [le_abs_self C, inv_pos.2 hε'0]) (Real.sqrt_nonneg _)) h3⟩
  have : LocallyConnectedSpace A.space.carrier := ChartedSpace.locallyConnectedSpace (Space 3) _
  have hT : IsClopen (old.symm '' connectedComponent (old x)) :=
    ⟨(isClosed_connectedComponent.isCompact.image_of_continuousOn
      (old.continuousOn_symm.mono hN)).isClosed,
      old.symm.isOpen_image_of_subset_source isOpen_connectedComponent hN⟩
  refine Or.inl fun z hz => ?_
  obtain ⟨w, hw, rfl⟩ := hT.connectedComponent_subset
    ⟨old x, mem_connectedComponent, old.left_inv hx⟩ hz
  obtain ⟨h0, h1, h2, h3⟩ := hc w hw
  have hws : old.symm w ∈ old.source := old.map_target (hN hw)
  have hwe := old.right_inv (hN hw)
  have hsw : Global.scal (B.metric B.start) (old.symm w) = Global.scal (A.metric A.finish) w := by
    rw [Global.scal_comp_eq h.contMDiffOn_old h.isometry hws, hwe]
  refine ⟨Global.ricciTensor_pos_of_comp h.contMDiffOn_old h.isometry hws (by rwa [hwe]),
    by rwa [hsx, hsw], by rwa [hsx, hsw], ?_⟩
  let _ : RiemannianBundle (fun x : B.space.carrier => TangentSpace (𝓡 3) x) :=
    ⟨(B.metric B.start).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : A.space.carrier => TangentSpace (𝓡 3) x) :=
    ⟨(A.metric A.finish).toRiemannianMetric⟩
  rw [hsx]
  obtain ⟨γ, hγ0, hγ1, hγ, hγL⟩ := Manifold.exists_lt_of_riemannianEDist_lt h3
  have hmem : MapsTo γ (Icc 0 1) old.target := fun t ht => hN (by
    have hpre := isPreconnected_Icc.image γ hγ.continuousOn
    exact hpre.subset_connectedComponent ⟨0, left_mem_Icc.2 zero_le_one, hγ0⟩
      (mem_image_of_mem γ ht))
  have := h.riemannianEDist_symm_le zero_le_one hγ hmem
  rw [hγ0, hγ1, old.left_inv hx] at this
  exact this.trans_lt hγL

end Shapes

/-- **Canonical neighbourhoods of old points cross a surgery.** For small `ε'`, with
`1/ε' + 2 ≤ 1/ε`, and surgeries of small quality: a point of the common part that has a canonical
neighbourhood of parameters `ε`, `C` before the surgery has one of parameters `ε'`, `C` after it,
unless it lies in a new cap within a bounded coordinate radius. -/
theorem IsSurgery.exists_isCanonicalAt_or_cap :
    ∃ ε₀ > (0 : ℝ), ∀ ε ε' C : ℝ, 0 < ε → 0 < ε' → ε' ≤ ε₀ → ε'⁻¹ + 2 ≤ ε⁻¹ →
      ∃ δ₀ > (0 : ℝ), ∃ L : ℝ, ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        ∀ {A B : Stage.{u}} {old : OpenPartialHomeomorph B.space.carrier A.space.carrier},
          IsSurgery P A B old → ∀ x ∈ old.source, 0 < Global.scal (B.metric B.start) x →
          IsCanonicalAt (A.metric A.finish) ε C (old x) →
          IsCanonicalAt (B.metric B.start) ε' C x ∨
            ∃ (Q : ℝ) (ψ : Space 3 → B.space.carrier) (z : Space 3),
              (P.h ^ 2)⁻¹ / 2 ≤ Q ∧ Q ≤ 2 * (P.h ^ 2)⁻¹ ∧
              IsSurgeryCap (B.metric B.start) P.δ Q ψ ∧ ‖z‖ ≤ L ∧ ψ z = x := by
  obtain ⟨ε₁, hε₁, hscal⟩ := exists_scal_near_neck.{u} (η := 1) one_pos
  refine ⟨min ε₁ (1 / 20), lt_min hε₁ (by norm_num), fun ε ε' C hε hε'0 hε'le hεε' => ?_⟩
  obtain ⟨δ₀, hδ₀, L, hL⟩ :=
    IsSurgery.exists_cap_near_boundary.{u} (|C| + 2) (|C| + 2 * ε'⁻¹ + 9)
  refine ⟨δ₀, hδ₀, L, fun {P} hδ hδle hh {A B old} h x hx hR hcan => ?_⟩
  have hεle : ε ≤ ε₁ :=
    ((inv_le_inv₀ hε'0 hε).1 (by linarith)).trans (hε'le.trans (min_le_left _ _))
  have h20 : ε' ≤ 1 / 20 := hε'le.trans (min_le_right _ _)
  have hsc : ∀ {Q : ℝ} {φ : Space 3 → A.space.carrier}, IsNeck (A.metric A.finish) ε Q φ →
      ∀ z ∈ shell 3 ε⁻¹, Global.scal (A.metric A.finish) (φ z) ≤ 2 * Q := fun hφ z hz => by
    linarith [(abs_le.1 (hscal _ hφ hεle z hz)).2]
  obtain ⟨hshape, hgrad, htime⟩ := hcan
  have hev : Global.scal (B.metric B.start) =ᶠ[𝓝 x] Global.scal (A.metric A.finish) ∘ old :=
    eventually_of_mem (old.open_source.mem_nhds hx) fun y hy =>
      Global.scal_comp_eq h.contMDiffOn_old h.isometry hy
  have hsmooth := Global.contMDiff_scal (A.metric A.finish)
  have hg := Global.gradInner_comp_eq h.contMDiffOn_old h.isometry hx
    ((hsmooth.of_le (by simp)).contMDiffAt) hev
  have hl := Global.lap_comp_eq h.contMDiffOn_old h.isometry hx hsmooth hev
  have hn := Global.ricNormSq_comp_eq h.contMDiffOn_old h.isometry hx
  have hsx := Global.scal_comp_eq h.contMDiffOn_old h.isometry hx
  have main : (IsNeckCentre (B.metric B.start) ε' x ∨ IsCapPoint (B.metric B.start) ε' C x ∨
      IsPositiveComponentPoint (B.metric B.start) C x) ∨
      ∃ (q : A.space.carrier) (Q₀ : ℝ), 0 < Q₀ ∧ q ∈ closure old.target ∧ q ∉ old.target ∧
        Global.scal (A.metric A.finish) q ≤ (|C| + 2) * Q₀ ∧
        q ∈ Riemannian.ball (A.metric A.finish) (old x) ((|C| + 2 * ε'⁻¹ + 9) / √Q₀) := by
    rcases hshape with hc | hc | hc
    · exact (h.isNeckCentre_or_near_boundary (C := C) hx hε h20 hεε' hε'0 hsc hc).imp_left Or.inl
    · exact (h.isCapPoint_or_near_boundary hx hε h20 hεε' hε'0 hsc hc).imp_left
        fun hh => Or.inr (Or.inl hh)
    · exact (h.isPositiveComponentPoint_or_near_boundary hx hε'0 hR hc).imp_left
        fun hh => Or.inr (Or.inr hh)
  rcases main with hs | ⟨q, Q₀, hQ₀, hq1, hq2, hq3, hq4⟩
  · exact Or.inl ⟨hs, by rw [hg, hsx]; exact hgrad, by rw [hl, hn, hsx]; exact htime⟩
  · exact Or.inr (hL hδ hδle hh h hQ₀ hq1 hq2 hq3 hq4)

end Riemannian.Surgery
