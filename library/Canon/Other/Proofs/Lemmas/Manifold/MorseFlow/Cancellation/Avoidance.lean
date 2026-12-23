import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.Skeleton
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Cancellation.Axis
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Cancellation.Chart
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Equivariant
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SourcePairs

/-!
# The thin tube of a cancellation

In a chart about a branch from a source to a saddle of index one there is a thin tube about the
branch whose face beyond the saddle is fed from the other source by orbits that never met the tube.

## Main definitions

* `CancellingChart.core P δ`: the thin tube in coordinates;
* `CancellingChart.region P δ`: the thin tube in the manifold.

## Main results

* `CancellingChart.exists_avoiding`: backward orbits from beyond the saddle avoid the branch;
* `CancellingChart.exists_size`: the radius of the thin tube.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon

open MorseDynamics

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

namespace LinearZeroFlow

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}

/-- An orbit returning to its start is that of a rest point, if it has a limit in the future. -/
theorem eq_of_flow_eq_self {x p : M.carrier} {T : ℝ} (hT : T ≠ 0) (hx : H.flow T x = x)
    (hlim : Tendsto (fun t => H.flow t x) atTop (𝓝 p)) : x = p := by
  obtain ⟨T, hT, hx⟩ : ∃ T, 0 < T ∧ H.flow T x = x := by
    rcases lt_or_gt_of_ne hT with h | h
    · refine ⟨-T, by linarith, ?_⟩
      conv_lhs => rw [← hx]
      rw [← H.isFlow.map_add, neg_add_cancel, H.isFlow.map_zero]
    · exact ⟨T, h, hx⟩
  have h : ∀ k : ℕ, H.flow (k * T) x = x := by
    intro k
    induction k with
    | zero => simp [H.isFlow.map_zero]
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, H.isFlow.map_add, hx, ih]
  exact tendsto_nhds_unique (f := fun k : ℕ => H.flow (k * T) x) (l := atTop)
    (by simp [h]) (hlim.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hT))

end LinearZeroFlow

namespace CancellingChart

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M} {p q p' : M.carrier}
  (P : CancellingChart H p q p')

/-- An axis point of the tube. -/
theorem single_mem_tube {u : ℝ} (hu : u ∈ Icc (-P.radius) (4 + P.radius)) :
    (EuclideanSpace.single 0 u : Space) ∈ cancellingTube P.radius := by
  simpa [cancellingTube] using And.intro hu P.radius_pos.le

/-- In the tube the field vanishes only at the source and at the saddle. -/
theorem eq_or_eq_of_field_eq_zero {y : Space} (hy : y ∈ cancellingTube P.radius)
    (h0 : H.field (P.chart.symm y) = 0) : P.chart.symm y = p ∨ P.chart.symm y = q := by
  have hv : chartVelocity P.chart H.field y = 0 := by
    rw [chartVelocity, h0, map_zero]
  have hw : perp y = 0 := by
    by_contra hw
    have := P.inner_pos y hy hw
    simp [hv, perp] at this
  rcases lt_trichotomy (y 0) 4 with h | h | h
  · refine Or.inl (tendsto_nhds_unique ?_ (P.tendsto_axis y hy hw h))
    simp [H.isFlow.eq_self_of_field_eq_zero H.contMDiff_field h0]
  · refine Or.inr ((congrArg P.chart.symm ?_).trans P.symm_saddle)
    simpa [hw, h, smul_single_one] using (smul_single_add_perp y).symm
  · have := P.velocity_neg y hy hw (Or.inr h)
    simp [hv] at this

/-- The backward orbits of the points near the far end of the axis avoid a neighbourhood of the
rest of it and go to the other source. -/
theorem exists_avoiding (hq : q ∈ H.zeros 1) (hp' : p' ∈ H.zeros 0) (hne : p ≠ p') :
    ∃ V N : Set M.carrier, IsOpen V ∧
      (∀ u ∈ Icc (-P.radius) (4 + P.radius / 2), P.chart.symm (EuclideanSpace.single 0 u) ∈ V) ∧
      N ∈ 𝓝 (P.chart.symm (EuclideanSpace.single 0 (4 + P.radius))) ∧
      ∀ x ∈ N, Tendsto (fun t => H.flow t x) atBot (𝓝 p') ∧ ∀ r ≤ 0, H.flow r x ∉ V := by
  have hη := P.radius_pos
  set ax : ℝ → Space := fun u => EuclideanSpace.single 0 u
  have hax : ∀ u, perp (ax u) = 0 := fun u => perp_single u
  set I := Icc (-P.radius) (4 + P.radius / 2)
  have hI : ∀ u ∈ I, ax u ∈ cancellingTube P.radius := fun u hu =>
    P.single_mem_tube ⟨hu.1, by linarith [hu.2]⟩
  set A := (fun u => P.chart.symm (ax u)) '' I
  have hA : IsCompact A := isCompact_Icc.image_of_continuousOn
    (P.chart.continuousOn_symm.comp continuous_single_zero.continuousOn
      fun u hu => P.tube_subset (hI u hu))
  set a := P.chart.symm (ax (4 + P.radius))
  have haT := P.single_mem_tube (u := 4 + P.radius) ⟨by linarith, le_rfl⟩
  have hlima := P.tendsto_beyond _ haT (hax _) (by simp; linarith)
  have hqp' : q ≠ p' := fun h =>
    LinearZeroFlow.ne_of_mem_zeros_zero_of_mem_zeros_one hp' (h ▸ hq) rfl
  have hfix : ∀ {i : ℕ} {z w : M.carrier}, z ∈ H.zeros i →
      Tendsto (fun t => H.flow t z) atBot (𝓝 w) → z = w := fun {i z w} hz h =>
    tendsto_nhds_unique (by simp [H.flow_zero_eq hz]) h
  have hfield : ∀ {y : Space}, chartVelocity P.chart H.field y 0 < 0 → P.chart.symm y ≠ p' :=
    fun {y} hv h => by simp [chartVelocity, h, (H.isLinearZero _ _ hp').field_eq_zero] at hv
  have hap' : a ≠ p' := hfield (P.velocity_neg _ haT (hax _) (Or.inr (by simp [ax]; linarith)))
  have hpA : p' ∉ A := by
    rintro ⟨u, hu, hup⟩
    rcases lt_trichotomy u 4 with h | h | h
    · exact hne (hfix hp' (hup ▸ P.tendsto_axis _ (hI u hu) (hax u) (by simpa [ax] using h))).symm
    · exact hqp' (by rw [← hup, h]; exact P.symm_saddle.symm)
    · exact hfield (P.velocity_neg _ (hI u hu) (hax u) (Or.inr (by simpa [ax] using h))) hup
  -- a small box about `p'`, invariant backwards
  obtain ⟨φ, hφ⟩ := (H.isLinearZero 0 p' hp').exists_chart
  have h0 : (0 : Space) ∈ φ.target := hφ.map_center ▸ φ.map_source hφ.mem_source
  have hs0 : φ.symm 0 = p' := by rw [← hφ.map_center, φ.left_inv hφ.mem_source]
  obtain ⟨r, hr, hsub⟩ := exists_coordBox_subset (Filter.inter_mem (φ.open_target.mem_nhds h0)
    ((φ.continuousAt_symm h0).preimage_mem_nhds (hA.isClosed.isOpen_compl.mem_nhds (hs0 ▸ hpA))))
  have hrt : coordBox r ⊆ φ.target := fun y hy => (hsub hy).1
  have hB : IsCompact (φ.symm '' coordBox r) := by
    refine IsCompact.image_of_continuousOn ?_ (φ.continuousOn_symm.mono hrt)
    refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall
      (x := (0 : Space)) (r := 3 * r)).subset fun y hy => mem_closedBall_zero_iff.2 ?_)
    · simp only [coordBox, ofPred_forall]
      exact isClosed_iInter fun l => isClosed_le (by fun_prop) continuous_const
    · rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      simp only [Fin.sum_univ_three, Real.norm_eq_abs]
      nlinarith [hy 0, hy 1, hy 2, abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2)]
  have hgood : φ.source ∩ φ ⁻¹' coordBox r ∈ 𝓝 p' :=
    Filter.inter_mem (φ.open_source.mem_nhds hφ.mem_source)
      ((φ.continuousAt hφ.mem_source).preimage_mem_nhds
        (hφ.map_center ▸ coordBox_mem_nhds hr))
  obtain ⟨U, hUgood, hUo, hpU⟩ := mem_nhds_iff.1 hgood
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.1 (hlima.eventually (hUo.mem_nhds hpU))
  set T := min T₀ 0
  have hstay : ∀ x, H.flow T x ∈ U → Tendsto (fun t => H.flow t x) atBot (𝓝 p') ∧
      ∀ s ≤ T, H.flow s x ∈ φ.symm '' coordBox r := by
    intro x hx
    obtain ⟨hxs, hxr⟩ := hUgood hx
    refine ⟨(H.tendsto_atBot_flow_iff T).1 ((hφ.tendsto_atBot_iff H.isFlow H.contMDiff_field hr
      hrt).2 ⟨0, ?_⟩), fun s hs => ?_⟩
    · rw [H.isFlow.map_zero]
      exact ⟨hxs, hxr, fun l hl => absurd (morseSign_eq_neg_one_iff.1 hl) (by omega)⟩
    · have hm : linFlow 0 (s - T) (φ (H.flow T x)) ∈ coordBox r := fun l => by
        refine le_trans ?_ (hxr l)
        rw [linFlow_apply, abs_mul, Real.abs_exp]
        refine mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
        rw [morseSign_eq_one_iff.2 (Nat.zero_le _), one_mul]
        linarith
      refine ⟨_, hm, ?_⟩
      rw [← hφ.flow_eq H.isFlow H.contMDiff_field hrt hxs hxr hm, ← H.isFlow.map_add,
        sub_add_cancel]
  -- the orbit piece before reaching that box
  have hseg : Disjoint ((fun s => H.flow s a) '' Icc T 0) A := by
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨u, hu, hus⟩
    have hlims : Tendsto (fun t => H.flow t (H.flow s a)) atBot (𝓝 p') :=
      (H.tendsto_atBot_flow_iff s).2 hlima
    rcases lt_trichotomy u 4 with h | h | h
    · exact hne (tendsto_nhds_unique
        (P.tendsto_axis _ (hI u hu) (hax u) (by simpa [ax] using h))
        (show Tendsto (fun t => H.flow t (P.chart.symm (ax u))) atBot (𝓝 p') by
          rw [show P.chart.symm (ax u) = H.flow s a from hus]; exact hlims))
    · refine hqp' (hfix hq ?_)
      rwa [← show P.chart.symm (ax u) = H.flow s a from hus, h,
        show P.chart.symm (ax 4) = q from P.symm_saddle] at hlims
    · set σ := Real.log ((u - 4) / P.radius)
      have hσ : σ < 0 := Real.log_neg (div_pos (by linarith) hη)
        (by rw [div_lt_one hη]; linarith [hu.2])
      have hexp : (u - 4) * Real.exp (-σ) = P.radius := by
        rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) hη), inv_div, mul_div_assoc',
          mul_comm, mul_div_assoc, div_self (by linarith : u - 4 ≠ 0), mul_one]
      have hend := P.flow_end _ (hI u hu) (by simpa [ax] using h) σ hσ.le
        (le_of_eq (by simpa [ax] using hexp))
      simp only [show P.chart.symm (ax u) = H.flow s a from hus,
        show (ax u) 0 = u by simp [ax], hexp, hax, smul_zero, add_zero, ← H.isFlow.map_add] at hend
      obtain ⟨p'', _, hlim⟩ := H.exists_tendsto_atTop a
      have he := LinearZeroFlow.eq_of_flow_eq_self (x := a) (T := σ + s)
        (by linarith [hs.2]) hend hlim
      refine hap' (tendsto_nhds_unique ?_ hlima)
      have hfa : H.field a = 0 := by rw [he]; assumption
      change Tendsto (fun t => H.flow t a) atBot (𝓝 a)
      simp [H.isFlow.eq_self_of_field_eq_zero H.contMDiff_field hfa]
  obtain ⟨V₁, W₁, hV₁, hW₁, hAV, hsW, hVW⟩ :=
    SeparatedNhds.of_isCompact_isCompact hA (isCompact_Icc.image (H.isFlow.contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))) hseg.symm
  refine ⟨V₁ ∩ (φ.symm '' coordBox r)ᶜ, {x | H.flow T x ∈ U ∧ ∀ s ∈ Icc T 0, H.flow s x ∈ W₁},
    hV₁.inter hB.isClosed.isOpen_compl, fun u hu => ⟨hAV ⟨u, hu, rfl⟩, ?_⟩, ?_, fun x hx => ?_⟩
  · rintro ⟨y, hy, hyu⟩
    exact (hsub hy).2 ⟨u, hu, hyu.symm⟩
  · refine Filter.inter_mem ((hUo.preimage (H.isFlow.contMDiff_time T).continuous).mem_nhds
      (hT₀ T (min_le_left _ _))) ?_
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    exact (H.isFlow.contMDiff.continuous.comp
      (continuous_snd.prodMk continuous_fst)).continuousAt.preimage_mem_nhds
      (hW₁.mem_nhds (hsW ⟨s, hs, rfl⟩))
  · refine ⟨(hstay x hx.1).1, fun s hs hsV => ?_⟩
    rcases le_total s T with h | h
    · exact hsV.2 ((hstay x hx.1).2 s h)
    · exact hVW.le_bot ⟨hsV.1, hx.2 s ⟨h, hs⟩⟩

/-- The thin tube in coordinates. -/
def core (δ : ℝ) : Set Space :=
  {y | y 0 ∈ Icc (-(P.radius / 2)) (4 + P.radius / 2) ∧ ‖perp y‖ ≤ δ}

/-- The thin tube in the manifold. -/
def region (δ : ℝ) : Set M.carrier := P.chart.symm '' P.core δ

variable {δ : ℝ}

/-- The thin tube lies in the tube of the chart. -/
theorem core_subset_tube (hδ : δ ≤ P.radius) : P.core δ ⊆ cancellingTube P.radius := fun y hy =>
  ⟨⟨by linarith [hy.1.1, P.radius_pos], by linarith [hy.1.2, P.radius_pos]⟩, hy.2.trans hδ⟩

/-- The thin tube lies in the target of the chart. -/
theorem core_subset_target (hδ : δ ≤ P.radius) : P.core δ ⊆ P.chart.target :=
  (P.core_subset_tube hδ).trans P.tube_subset

/-- The thin tube is compact. -/
theorem isCompact_core : IsCompact (P.core δ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall
    (x := (0 : Space)) (r := 4 + P.radius + δ)).subset fun y hy => mem_closedBall_zero_iff.2 ?_)
  · exact (isClosed_Icc.preimage (by fun_prop : Continuous fun y : Space => y 0)).inter
      (isClosed_le continuous_perp.norm continuous_const)
  · rw [← smul_single_add_perp y]
    refine (norm_add_le _ _).trans (add_le_add ?_ hy.2)
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hy.1.1, P.radius_pos], by linarith [hy.1.2, P.radius_pos]⟩

/-- The thin tube in the manifold is compact. -/
theorem isCompact_region (hδ : δ ≤ P.radius) : IsCompact (P.region δ) :=
  P.isCompact_core.image_of_continuousOn
    (P.chart.continuousOn_symm.mono (P.core_subset_target hδ))

/-- The thin tube, read in the chart. -/
theorem mem_region_iff (hδ : δ ≤ P.radius) {x : M.carrier} :
    x ∈ P.region δ ↔ x ∈ P.chart.source ∧ P.chart x ∈ P.core δ := by
  refine ⟨?_, fun h => ⟨P.chart x, h.2, P.chart.left_inv h.1⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨P.chart.map_target (P.core_subset_target hδ hy),
    by rwa [P.chart.right_inv (P.core_subset_target hδ hy)]⟩

/-- The thin tube is a neighbourhood of both ends of the branch. -/
theorem region_mem_nhds (hδ₀ : 0 < δ) (hδ : δ ≤ P.radius) :
    P.region δ ∈ 𝓝 p ∧ P.region δ ∈ 𝓝 q := by
  have hη := P.radius_pos
  have h : ∀ u ∈ Ioo (-(P.radius / 2)) (4 + P.radius / 2),
      P.region δ ∈ 𝓝 (P.chart.symm (EuclideanSpace.single 0 u)) := by
    intro u hu
    set O : Set Space := {y | y 0 ∈ Ioo (-(P.radius / 2)) (4 + P.radius / 2) ∧ ‖perp y‖ < δ}
    have hO : IsOpen O :=
      (isOpen_Ioo.preimage (by fun_prop : Continuous fun y : Space => y 0)).inter
        (isOpen_lt continuous_perp.norm continuous_const)
    have hOK : O ⊆ P.core δ := fun y hy => ⟨⟨hy.1.1.le, hy.1.2.le⟩, hy.2.le⟩
    exact mem_of_superset ((P.chart.isOpen_image_symm_of_subset_target hO
      (hOK.trans (P.core_subset_target hδ))).mem_nhds
      ⟨_, ⟨by simpa using hu, by simp [hδ₀]⟩, rfl⟩) (image_mono hOK)
  have h4 := h 4 ⟨by linarith, by linarith⟩
  rw [P.symm_saddle] at h4
  refine ⟨?_, h4⟩
  have h0 := h 0 ⟨by linarith, by linarith⟩
  rwa [show (EuclideanSpace.single 0 (0 : ℝ) : Space) = 0 by ext l; simp, P.symm_source] at h0

/-- A radius for which the field points down the axis at the near face and the far face is fed
from the other source by orbits that have not met the tube. -/
theorem exists_size (hq : q ∈ H.zeros 1) (hp' : p' ∈ H.zeros 0) (hne : p ≠ p') :
    ∃ δ, 0 < δ ∧ δ ≤ P.radius ∧
      (∀ y ∈ P.core δ, y 0 = -(P.radius / 2) → chartVelocity P.chart H.field y 0 < 0) ∧
      ∀ z ∈ P.region δ, P.chart z 0 = 4 + P.radius / 2 →
        Tendsto (fun t => H.flow t z) atBot (𝓝 p') ∧ ∀ r < 0, H.flow r z ∉ P.region δ := by
  set e := P.chart
  set η := P.radius
  have hη := P.radius_pos
  set v := chartVelocity e H.field
  have hvc : ContinuousOn v e.target := continuousOn_chartVelocity P.mem_atlas H.contMDiff_field
  obtain ⟨V, N, hV, hAV, hN, hNs⟩ := P.exists_avoiding hq hp' hne
  -- the size of the tube of the change
  have hfront : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y : Space, y 0 ∈ Icc (-(η / 2)) (-(η / 2)) →
      ‖perp y‖ ≤ δ → y ∈ e.target ∩ v ⁻¹' {z | z 0 < 0} := by
    refine exists_tube_subset (hvc.isOpen_inter_preimage e.open_target
      (isOpen_lt (by fun_prop) continuous_const)) fun u hu => ?_
    have hm := P.single_mem_tube (u := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨P.tube_subset hm, P.velocity_neg _ hm (perp_single u)
      (Or.inl (by simp; linarith [hu.2]))⟩
  have hV' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y : Space, y 0 ∈ Icc (-(η / 2)) (4 + η / 2) →
      ‖perp y‖ ≤ δ → y ∈ e.target ∩ e.symm ⁻¹' V := by
    refine exists_tube_subset (e.isOpen_inter_preimage_symm hV) fun u hu => ?_
    exact ⟨P.tube_subset (P.single_mem_tube ⟨by linarith [hu.1], by linarith [hu.2]⟩),
      hAV u ⟨by linarith [hu.1], hu.2⟩⟩
  obtain ⟨N', hN'N, hN'o, hN'a⟩ := mem_nhds_iff.1 hN
  have hface : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y : Space, y 0 ∈ Icc (4 + η) (4 + η) →
      ‖perp y‖ ≤ δ → y ∈ e.target ∩ e.symm ⁻¹' N' := by
    refine exists_tube_subset (e.isOpen_inter_preimage_symm hN'o) fun u hu => ?_
    obtain rfl : u = 4 + η := le_antisymm hu.2 hu.1
    exact ⟨P.tube_subset (P.single_mem_tube ⟨by linarith, le_rfl⟩), hN'a⟩
  obtain ⟨δ, hδ, ⟨hfr, hKV, hfc⟩, hδη⟩ := (eventually_mem_nhdsWithin.and
    ((hfront.and (hV'.and hface)).and
      (nhdsWithin_le_nhds (Iic_mem_nhds hη)))).exists
  rw [mem_Ioi] at hδ
  refine ⟨δ, hδ, hδη, fun y hy h0 => (hfr y ⟨h0.ge, h0.le⟩ hy.2).2, fun z hz hend => ?_⟩
  obtain ⟨hzs, hzK⟩ := (P.mem_region_iff hδη).1 hz
  set u := e z
  have hut : u ∈ cancellingTube η := P.core_subset_tube hδη hzK
  have hflow : ∀ r < 0, H.flow r z ∉ P.region δ := by
    intro r hr hrK
    set σ := Real.log (1 / 2)
    have hσ : σ < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hexp : Real.exp (-σ) = 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rcases le_total σ r with h | h
    · have hfe := P.flow_end u hut (by linarith) r hr.le (by
        rw [hend]
        have : Real.exp (-r) ≤ 2 := hexp ▸ Real.exp_le_exp.2 (by linarith)
        nlinarith)
      rw [show e.symm u = z from e.left_inv hzs] at hfe
      have hin : EuclideanSpace.single 0 (4 + (u 0 - 4) * Real.exp (-r)) +
          Real.exp r • perp u ∈ e.target := P.tube_subset
        ⟨by
          have h2 : Real.exp (-r) ≤ 2 := hexp ▸ Real.exp_le_exp.2 (by linarith)
          have h1 : 1 ≤ Real.exp (-r) := Real.one_le_exp (by linarith)
          rw [single_add_apply_zero, hend]
          constructor <;> nlinarith, by
          have h1 : Real.exp r ≤ 1 := Real.exp_le_one_iff.2 hr.le
          rw [perp_single_add, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos r)]
          exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hzK.2.trans hδη)⟩
      have hk := ((P.mem_region_iff hδη).1 hrK).2.1.2
      rw [hfe, e.right_inv hin] at hk
      rw [single_add_apply_zero, hend] at hk
      have h1 : 1 < Real.exp (-r) := Real.one_lt_exp_iff.2 (by linarith)
      nlinarith
    · obtain ⟨hN₁, hN₂⟩ := hNs _ (hN'N (hfc
        (EuclideanSpace.single 0 (4 + η) + (1 / 2 : ℝ) • perp u)
        (by rw [single_add_apply_zero]; exact ⟨le_rfl, le_rfl⟩) (by
          rw [perp_single_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith [norm_nonneg (perp u), hzK.2, hδ])).2)
      have hfe := P.flow_end u hut (by linarith) σ hσ.le (by rw [hend, hexp]; linarith)
      rw [show e.symm u = z from e.left_inv hzs, hend, hexp, Real.exp_log (by norm_num),
        show 4 + (4 + η / 2 - 4) * 2 = 4 + η by ring] at hfe
      refine hN₂ (r - σ) (by linarith) ?_
      rw [← hfe, ← H.isFlow.map_add, sub_add_cancel]
      obtain ⟨y', hy', hyr⟩ := hrK
      rw [← hyr]
      exact (hKV y' hy'.1 hy'.2).2
  have hzlim : Tendsto (fun t => H.flow t z) atBot (𝓝 p') := by
    set σ := Real.log (1 / 2)
    obtain ⟨hN₁, -⟩ := hNs _ (hN'N (hfc
      (EuclideanSpace.single 0 (4 + η) + (1 / 2 : ℝ) • perp u)
      (by rw [single_add_apply_zero]; exact ⟨le_rfl, le_rfl⟩) (by
          rw [perp_single_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith [norm_nonneg (perp u), hzK.2, hδ])).2)
    have hexp : Real.exp (-σ) = 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hfe := P.flow_end u hut (by linarith) σ
      (Real.log_neg (by norm_num) (by norm_num)).le (by rw [hend, hexp]; linarith)
    rw [show e.symm u = z from e.left_inv hzs, hend, hexp, Real.exp_log (by norm_num),
      show 4 + (4 + η / 2 - 4) * 2 = 4 + η by ring] at hfe
    rw [← hfe] at hN₁
    exact (H.tendsto_atBot_flow_iff σ).1 hN₁
  exact ⟨hzlim, hflow⟩

end CancellingChart

end Canon
