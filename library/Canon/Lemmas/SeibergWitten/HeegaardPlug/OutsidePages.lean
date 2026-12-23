/-
The part of a manifold with a Heegaard plug outside the pages is connected.
-/
import Canon.Lemmas.Manifold.IntegralCurve.Compact
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortOrbit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TrajectoryTime

/-!
# The set outside the pages

The zeros of a field of the plug lie before and behind the pages. From each of them one comes along
a line of the field, at a fixed distance from the short orbit, to the region outside the plug, which
is connected. So the zeros lie in a connected open set that does not meet the pages. This set can be
chosen so that it avoids a given compact set of points on the lines through the surface.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_forall_winding_eq`: the complex time on a trajectory.
* `SeibergWitten.HeegaardPlug.PlugField.exists_isPreconnected_disjoint`: the connected set.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} (F : PlugField o ι a b c thin T L)

/-- Along a trajectory off the handles the complex time turns, and its distance from zero stays the
same. -/
theorem exists_forall_winding_eq [T2Space M] [CompactSpace M] (y : M) {J : Set ℝ}
    (hJ : IsPreconnected J) (h0 : 0 ∈ J)
    (h : ∀ s ∈ J, ∀ x ∈ F.handles, F.winding x ≠ exp (2 * π / T * (s * I)) * F.winding y) :
    ∃ γ : ℝ → M, Continuous γ ∧ γ 0 = y ∧
      ∀ s ∈ J, F.winding (γ s) = exp (2 * π / T * (s * I)) * F.winding y := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  obtain ⟨γ, rfl, hγ⟩ := exists_isMIntegralCurve_of_compactSpace
    (F.contMDiff_vector.of_le (by norm_num)) y
  let D (t : ℝ) : ℂ := exp (-(2 * π / T * (t * I))) * F.winding (γ t)
  have hD (t : ℝ) : F.winding (γ t) = exp (2 * π / T * (t * I)) * D t := by
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hD0 : D 0 = F.winding (γ 0) := by simp [D]
  have hc : Continuous D := by
    have h1 := F.contMDiff_winding.continuous.comp hγ.continuous
    exact Continuous.mul (by fun_prop) h1
  have hd (t : ℝ) (ht : γ t ∉ F.handles) : HasDerivAt D 0 t := by
    have h1 := ExactField.IsTrajectory.hasDerivAt (F := F.toExactField) hγ
      (F.contMDiff_winding.mdifferentiableAt (by simp) (x := γ t))
    have h2 := F.mfderiv_winding (γ t) ht (F.field (γ t))
    have h3 : F.vector (F.field (γ t) ⨯₃ F.field (γ t)) (γ t) = 0 := by simp [ExactField.vector]
    rw [h3, map_zero, F.dotProduct_self _ ht] at h2
    refine (((((ofRealCLM.hasDerivAt (x := t)).mul_const I).const_mul
      (2 * π / T : ℂ)).neg.cexp).mul h1).congr_deriv ?_
    have h4 (e w z : ℂ) (h : 0 = I * w + 2 * π / T * (1 : ℝ) * z) :
        e * -(2 * π / T * (1 * I)) * z + e * w = 0 := by
      rw [ofReal_one] at h
      linear_combination e * I * h + e * w * I_sq
    exact h4 _ _ _ h2
  let u : Set ℝ := {t | ∀ᶠ s in 𝓝 t, D s = D 0}
  have hu (t : ℝ) (ht : t ∈ J) (ht' : D t = D 0) : t ∈ u := by
    have h1 : γ t ∉ F.handles := fun h1 => h t ht _ h1 (by rw [hD, ht', hD0])
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1
      (hγ.continuous.continuousAt.eventually (F.isClosed_handles.isOpen_compl.mem_nhds h1))
    filter_upwards [ball_mem_nhds t hε] with s hs
    exact (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected
      (fun r hr => (hd r (h2 r hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => (hd r (h2 r hr)).deriv) hs (mem_ball_self hε)).trans ht'
  have h1 : J ⊆ u := hJ.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
    ⟨0, h0, hu 0 h0 rfl⟩ fun t ht => hu t ht.2 <| closure_minimal
      (fun s hs => Eventually.self_of_nhds hs) (isClosed_eq hc continuous_const) ht.1
  exact ⟨γ, hγ.continuous, rfl, fun s hs => by rw [hD, (h1 hs).self_of_nhds, hD0]⟩

/-- The field has no zeros in the pages. -/
theorem field_page_ne_zero {q : S × ℝ} (hq : q ∈ F.page.source) : F.field (F.page q) ≠ 0 := by
  intro h0
  obtain ⟨k, hk, hv⟩ := F.vector_page q hq
  let A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page q
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ :=
    mfderiv (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) F.page.symm (F.page q)
  have h1 : F.vector (F.field (F.page q)) (F.page q) = 0 := by simp [h0, ExactField.vector]
  have h2 : A (0, 1) = 0 := (smul_eq_zero.1 (hv.symm.trans h1)).resolve_left hk.ne'
  have h3 : B (A (0, 1)) = (0, 1) := congrArg (fun B => B ((0 : ℂ), (1 : ℝ)))
    (F.isSmoothChart_page.mdifferentiable.symm_comp_deriv hq)
  rw [h2, map_zero] at h3
  exact zero_ne_one (congrArg Prod.snd h3)

/-- Lines near one that does not meet a compact set do not meet it. -/
theorem eventually_page_notMem [T2Space M] {C : Set M} (hC : IsCompact C)
    (hCF : C ⊆ F.page.target) {J : Set ℝ} (hJ : IsClosed J) {p : S} (hp : p ≠ c.symm 0)
    (h : ∀ t ∈ J, (p, t) ∈ F.page.source → F.page (p, t) ∉ C) :
    ∀ᶠ q in 𝓝 p, ∀ t ∈ J, (q, t) ∈ F.page.source → F.page (q, t) ∉ C := by
  have hm {q : S} (hq : q ≠ c.symm 0) : (q, (3 / 2 : ℝ)) ∈ F.page.source := by
    rw [F.page_source]
    exact ⟨hq, by norm_num, by norm_num, by norm_num⟩
  have h0 {x : M} (hx : x ∈ C) : (F.page.symm x).1 ≠ c.symm 0 :=
    (F.page_source ▸ F.page.map_target (hCF hx)).1
  -- the middle points of the lines that meet the set
  let m (x : M) : M := F.page ((F.page.symm x).1, 3 / 2)
  have h1 : ContinuousOn F.page.symm C := F.page.continuousOn_symm.mono hCF
  have h2 : IsCompact (m '' (C ∩ F.page.symm ⁻¹' {q | q.2 ∈ J})) :=
    (hC.of_isClosed_subset (h1.preimage_isClosed_of_isClosed hC.isClosed
      (hJ.preimage continuous_snd)) inter_subset_left).image_of_continuousOn
      (F.page.continuousOn.comp ((h1.mono inter_subset_left).fst.prodMk continuousOn_const)
        fun x hx => hm (h0 hx.1))
  have h3 : F.page (p, 3 / 2) ∉ m '' (C ∩ F.page.symm ⁻¹' {q | q.2 ∈ J}) := by
    rintro ⟨x, ⟨hx, hxJ⟩, h3⟩
    obtain rfl := congrArg Prod.fst (F.page.injOn (hm (h0 hx)) (hm hp) h3)
    exact h _ hxJ (F.page.map_target (hCF hx)) ((F.page.right_inv (hCF hx)).symm ▸ hx)
  have h4 : ContinuousAt (fun q => F.page (q, 3 / 2)) p :=
    (F.page.continuousAt (hm hp)).comp (f := fun q => (q, (3 / 2 : ℝ))) (by fun_prop)
  filter_upwards [h4.eventually (h2.isClosed.isOpen_compl.mem_nhds h3)] with q hq t ht hqt hqC
  refine hq ⟨_, ⟨hqC, ?_⟩, ?_⟩
  · rwa [mem_preimage, F.page.left_inv hqt]
  · simp only [m, F.page.left_inv hqt]

/-- **The set outside the pages.** A connected open set contains all zeros of the field, but no
point near the short orbit, none with a time between `1 + ε` and `2 - ε`, and none of a given
compact set in the pages. -/
theorem exists_isPreconnected_disjoint [T2Space M] [CompactSpace M] (hT : 6 < T)
    (hct : closedBall 0 2 ⊆ c.target) (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2))
    (ha : Dense (⋃ i, range (a i))ᶜ) (hb : Dense (⋃ i, range (b i))ᶜ) {ε : ℝ} (hε : 0 < ε)
    {C : Set M} (hC : IsCompact C) (hCF : C ⊆ F.page.target) :
    ∃ κ > 0, ∃ V : Set M, IsOpen V ∧ IsPreconnected V ∧ Disjoint V C ∧
      (∀ i, F.lower i 0 ∈ V ∧ F.upper i 0 ∈ V) ∧
      ∀ x ∈ V, κ < ‖F.winding x‖ ∧
        ∀ w : ℂ, F.winding x = exp (2 * π / T * w) → w.im ∉ Icc (1 + ε) (2 - ε) := by
  have hT0 : 0 < T := by linarith
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have h0s {r : ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) M}
      (hf : F.IsFlatZero r F.scale f) : (0 : ℂ × ℝ) ∈ f.source := by simp [hf.source_eq]
  -- the zeros do not lie in the compact set, and neither do the ends of their lines
  have hCf {r : ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : F.IsFlatZero r F.scale f) :
      Cᶜ ∈ 𝓝 (f 0) := hC.isClosed.isOpen_compl.mem_nhds fun h =>
    F.field_page_ne_zero (F.page.map_target (hCF h)) <| by
      rw [F.page.right_inv (hCF h), hf.field_apply 0 (h0s hf)]
      simp
  have hC0 (i : Fin g) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), F.page (a i 1, 1 + δ) ∉ C ∧
      F.page (b i 1, 2 - δ) ∉ C := by
    have h1 : Tendsto (fun δ : ℝ => 1 + δ) (𝓝[>] 0) (𝓝[>] 1) :=
      map_add_left_nhdsGT.trans_le (by rw [add_zero])
    have h2 : Tendsto (fun δ : ℝ => 2 - δ) (𝓝[>] 0) (𝓝[<] 2) :=
      map_subLeft_nhdsGT.trans_le (by rw [sub_zero])
    exact (h1.eventually (F.tendsto_lower i _ (mem_range_self 1) (hCf (F.isFlatZero_lower i)))).and
      (h2.eventually (F.tendsto_upper i _ (mem_range_self 1) (hCf (F.isFlatZero_upper i))))
  obtain ⟨δ, hδ, hδC⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((eventually_all.2 hC0).and (Ioc_mem_nhdsGT (lt_min hε (show (0 : ℝ) < 1 / 4 by norm_num))))
  have hδ0 : 0 < δ := hδ
  have hδ1 : δ ≤ 1 / 4 := (hδC ⟨hδ, le_rfl⟩).2.2.trans (min_le_right _ _)
  have hδε : δ ≤ ε := (hδC ⟨hδ, le_rfl⟩).2.2.trans (min_le_left _ _)
  have hW := F.contMDiff_winding.continuous
  let ρ (h : ℝ) : ℝ := Real.exp (2 * π / T * h)
  have hρ (h t : ℝ) : ‖exp (2 * π / T * (h + t * I))‖ = ρ h := norm_exp_time h t
  -- a ball with all points outside the plug that are far from the short orbit
  obtain ⟨R, hR⟩ : ∃ R, ∀ w, 1 / 2 ≤ ρ (F.backHeight w) → ‖w‖ ≤ R := by
    have h1 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ρ (F.backHeight q⁻¹) < 1 / 2 :=
      (Real.tendsto_exp_atBot.comp ((F.tendsto_backHeight hct hT).const_mul_atBot
        (by positivity))).eventually_lt_const (by norm_num)
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h1)
    refine ⟨r⁻¹, fun w hw => not_lt.1 fun h => ?_⟩
    have h3 := h2 w⁻¹ (by
      rw [mem_ball_zero_iff, norm_inv]
      exact inv_lt_of_inv_lt₀ hr h) (inv_ne_zero (norm_pos_iff.1 ((inv_pos.2 hr).trans h)))
    rw [inv_inv] at h3
    exact h3.not_ge hw
  have hsource {w : ℂ} {t : ℝ} (ht : t ∈ Ioo (5 / 2) (T + 1 / 2)) : (w, t) ∈ F.back.source := by
    rw [F.back_source]
    exact ⟨⟨by linarith [ht.1], ht.2⟩, fun h => absurd ht.1 (not_lt.2 h)⟩
  have h3 : (3 : ℝ) ∈ Ioo (5 / 2) (T + 1 / 2) := ⟨by norm_num, by linarith⟩
  have hheight : Continuous F.backHeight := continuous_iff_continuousAt.2 fun w =>
    (F.isProductAt_back (w, 3) (hsource h3)).contMDiffAt.continuousAt
  obtain ⟨κ₀, hκ₀, hκR⟩ := (isCompact_closedBall (0 : ℂ) R).exists_forall_le'
    (f := fun w => ρ (F.backHeight w)) (by fun_prop) (a := 0) fun w _ => Real.exp_pos _
  obtain ⟨κ, hκ, hκ1, hκ2⟩ : ∃ κ > 0, κ < κ₀ ∧ κ < 1 / 2 :=
    ⟨min κ₀ (1 / 2) / 2, by positivity, (half_lt_self (by positivity)).trans_le (min_le_left _ _),
      (half_lt_self (by positivity)).trans_le (min_le_right _ _)⟩
  -- the points of the compact set have times of the pages
  have hCt {x : M} {h t : ℝ} (ht : t ∈ Icc (9 / 4) (T + 3 / 4))
      (hx : F.winding x = exp (2 * π / T * (h + t * I))) : x ∉ C := fun hxC => by
    have h1 := F.page.map_target (hCF hxC)
    have h2 := F.winding_page _ h1
    rw [F.page.right_inv (hCF hxC), hx] at h2
    have h4 : (F.page.symm x).2 ∈ Ioo (3 / 4 : ℝ) (9 / 4) := (F.page_source ▸ h1).2.1
    linarith [eq_of_exp_eq hT0 (abs_lt.2 ⟨by linarith [ht.1, h4.2], by linarith [ht.2, h4.1]⟩) h2,
      ht.1, h4.2]
  -- the open set of the points outside the pages, and one of its components
  let O : Set M := {x | κ < ‖F.winding x‖} ∩ (F.slab (1 + δ) (2 - δ) ∪ C)ᶜ
  have hO : IsOpen O := (isOpen_lt continuous_const hW.norm).inter
    ((F.isCompact_slab _ _).union hC).isClosed.isOpen_compl
  have hmem {x : M} {h t : ℝ} (hh : κ < ρ h) (ht : t ∈ Ioo (2 - δ) (T + 1 + δ)) (hxC : x ∉ C)
      (hx : F.winding x = exp (2 * π / T * (h + t * I))) : x ∈ O := by
    refine ⟨hh.trans_eq (by rw [hx, hρ]), fun h1 => h1.elim (fun h1 => ?_) hxC⟩
    obtain ⟨h', t', ht', h2⟩ := F.exists_winding_eq hT0 h1 (hx ▸ exp_ne_zero _)
    have h4 := eq_of_exp_eq hT0 (abs_lt.2 ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩)
      (hx.symm.trans h2)
    linarith [ht.1, ht'.2]
  let V : Set M := connectedComponentIn O (F.back (0, 3))
  have hV : IsOpen V := hO.connectedComponentIn
  have hconn {P : Set M} (hP : IsPreconnected P) (hPO : P ⊆ O) {x : M} (hx : x ∈ P)
      (hxV : x ∈ V) : P ⊆ V :=
    (hP.subset_connectedComponentIn hx hPO).trans_eq (connectedComponentIn_eq hxV).symm
  have hback (w : ℂ) (hw : ‖w‖ ≤ R) : F.back (w, 3) ∈ V := by
    have hP : IsPreconnected ((fun w => F.back (w, 3)) '' closedBall 0 R) :=
      (convex_closedBall 0 R).isPreconnected.image _
        (F.back.continuousOn.comp (by fun_prop) fun w _ => hsource h3)
    refine hP.subset_connectedComponentIn (mem_image_of_mem _ (mem_closedBall_self
      ((norm_nonneg w).trans hw))) ?_ (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hw))
    rintro _ ⟨w, hw, rfl⟩
    have h4 := F.winding_back _ (hsource (w := w) h3)
    exact hmem (hκ1.trans_le (hκR w hw)) ⟨by linarith, by linarith⟩
      (hCt ⟨by norm_num, by linarith⟩ h4) h4
  -- along a line one comes to the region outside the plug
  have hline {y : M} {h τ : ℝ} (hh : 1 / 2 < ρ h) (hτ : τ ∈ Icc (9 / 4) (T + 3 / 4))
      (hy : F.winding y = exp (2 * π / T * (h + τ * I))) : y ∈ V := by
    have hJ {s : ℝ} (hs : s ∈ uIcc 0 (3 - τ)) : τ + s ∈ Icc (9 / 4) (T + 3 / 4) := by
      rcases mem_uIcc.1 hs with h | h
      · exact ⟨by linarith [hτ.1], by linarith⟩
      · exact ⟨by linarith, by linarith [hτ.2]⟩
    have hs (s : ℝ) : exp (2 * π / T * (s * I)) * F.winding y =
        exp (2 * π / T * (h + (τ + s : ℝ) * I)) := by
      rw [hy, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    obtain ⟨γ, hγ, rfl, h4⟩ := F.exists_forall_winding_eq y isPreconnected_uIcc left_mem_uIcc
      (J := uIcc 0 (3 - τ)) fun s hsJ x hx hxy => by
        obtain ⟨t, ht, hxt⟩ := F.winding_handles x hx
        have h5 := eq_of_exp_eq hT0 (h := 0) (h' := h) (t := t) (t' := τ + s)
          (abs_lt.2 ⟨by linarith [ht.1, (hJ hsJ).2], by linarith [ht.2, (hJ hsJ).1]⟩)
          (by rw [ofReal_zero, zero_add, ← hxt, hxy, hs])
        linarith [ht.2, (hJ hsJ).1]
    have h5 {s : ℝ} (hsJ : s ∈ uIcc 0 (3 - τ)) := (h4 s hsJ).trans (hs s)
    have h6 := h5 right_mem_uIcc
    rw [add_sub_cancel] at h6
    obtain ⟨⟨w, t⟩, hq, ht, hw⟩ := F.exists_back_eq hT h3.1 h3.2
      (F.mem_slab (left_mem_Icc.2 le_rfl) h6) (h6 ▸ exp_ne_zero _)
    obtain rfl : t = 3 := le_antisymm ht.2 ht.1
    refine hconn (isPreconnected_uIcc.image γ hγ.continuousOn) ?_
      (mem_image_of_mem γ right_mem_uIcc) (hw ▸ hback w (hR w ?_))
      (mem_image_of_mem γ left_mem_uIcc)
    · rintro _ ⟨s, hsJ, rfl⟩
      exact hmem (hκ2.trans hh) ⟨by linarith [(hJ hsJ).1], by linarith [(hJ hsJ).2]⟩
        (hCt (hJ hsJ) (h5 hsJ)) (h5 hsJ)
    · rw [← hρ _ 3, ← F.winding_back _ hq, hw, h6, hρ]
      exact hh.le
  -- near a zero there are pages that lead to the region outside the plug
  have key {p : M} {p₀ : S} {l : Filter ℝ} [l.NeBot] {τ e m : ℝ} {J : Set ℝ} {D : Set S}
      (hl : l ≤ 𝓝 τ) (hp : Tendsto (fun t => F.page (p₀, t)) l (𝓝 p)) (hph : p ∈ F.handles)
      (hpC : p ∉ C) (hJC : ∀ t ∈ closure J, (p₀, t) ∈ F.page.source → F.page (p₀, t) ∉ C)
      (hD : Dense D) (hJ : IsPreconnected J) (he : e ∈ closure J)
      (hm : ∀ h t : ℝ, exp (2 * π / T * (h + t * I)) = exp (2 * π / T * (h + (t + m : ℝ) * I)))
      (hτ : τ + m ∈ Ioo (2 - δ) (T + 1 + δ)) (hJm : ∀ t ∈ J, t + m ∈ Ioo (2 - δ) (T + 1 + δ))
      (hem : e + m ∈ Icc (9 / 4) (T + 3 / 4))
      (hlJ : ∀ᶠ t in l, t ∈ J ∧ (p₀, t) ∈ F.page.source)
      (hDJ : ∀ q ∈ D, ∀ t ∈ J, (q, t) ∈ F.page.source → ∀ t ∈ J, (q, t) ∈ F.page.source) :
      p ∈ V := by
    have hc (h : ℝ) : Continuous fun t : ℝ => exp (2 * π / T * (h + t * I)) := by fun_prop
    have hWp : F.winding p = exp (2 * π / T * (F.height p₀ + τ * I)) :=
      tendsto_nhds_unique ((hW.tendsto p).comp hp) ((((hc _).tendsto τ).mono_left hl).congr'
        (hlJ.mono fun t ht => (F.winding_page _ ht.2).symm))
    have h1 := F.norm_winding_of_mem_handles hph
    have hpO : p ∈ O := hmem (by rw [← hρ _ τ, ← hWp]; linarith) hτ hpC (hWp.trans (hm _ _))
    have hN : IsOpen (connectedComponentIn O p ∩ {x | 1 / 2 < ‖F.winding x‖}) :=
      hO.connectedComponentIn.inter (isOpen_lt continuous_const hW.norm)
    have hpN : p ∈ connectedComponentIn O p ∩ {x | 1 / 2 < ‖F.winding x‖} :=
      ⟨mem_connectedComponentIn hpO, by rw [mem_ofPred_eq, h1]; norm_num⟩
    obtain ⟨t₁, htN, ht₁, ht₁s⟩ := ((hp.eventually (hN.mem_nhds hpN)).and hlJ).exists
    obtain ⟨q, hqD, ⟨hqs, hqC⟩, hq, hqW⟩ := hD.inter_nhds_nonempty (x := p₀)
      ((((Continuous.prodMk_left t₁).continuousAt.eventually (F.page.open_source.mem_nhds ht₁s)).and
        (F.eventually_page_notMem hC hCF isClosed_closure (F.page_source ▸ ht₁s).1 hJC)).and
        ((ContinuousAt.comp (g := F.page) (f := fun q => (q, t₁)) (F.page.continuousAt ht₁s)
          (by fun_prop)).eventually (hN.mem_nhds htN)))
    have h2 := hDJ q hqD t₁ ht₁ hqs
    have h4 (t : ℝ) (ht : t ∈ J) := F.winding_page (q, t) (h2 t ht)
    rw [mem_ofPred_eq, Function.comp_apply, h4 t₁ ht₁, hρ] at hqW
    -- a limit of the page before or behind the handles
    have := mem_closure_iff_nhdsWithin_neBot.1 he
    obtain ⟨y, hy⟩ : ∃ y, MapClusterPt y (𝓝[J] e) fun t => F.page (q, t) :=
      exists_clusterPt_of_compactSpace _
    have hWy : (𝓝 (F.winding y) ⊓ 𝓝 (exp (2 * π / T * (F.height q + e * I)))).NeBot :=
      ClusterPt.mono (hy.tendsto_comp (hW.tendsto y)) <|
        (((hc _).tendsto e).mono_left nhdsWithin_le_nhds).congr' <|
          eventually_nhdsWithin_of_forall fun t ht => (h4 t ht).symm
    obtain ⟨t, htV, ht⟩ := ((hy.frequently (hV.mem_nhds (hline hqW hem
      ((eq_of_nhds_neBot hWy).trans (hm _ _))))).and_eventually self_mem_nhdsWithin).exists
    refine hconn isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hq
      (hconn (hJ.image _ (F.page.continuousOn.comp (by fun_prop) h2)) ?_ (mem_image_of_mem _ ht) htV
        (mem_image_of_mem _ ht₁)) (mem_connectedComponentIn hpO)
    rintro _ ⟨t, ht, rfl⟩
    exact hmem (hκ2.trans hqW) (hJm t ht) (hqC t (subset_closure ht) (h2 t ht))
      ((h4 t ht).trans (hm _ _))
  have h0 : c.symm 0 ∈ c.symm '' closedBall 0 2 :=
    mem_image_of_mem _ (mem_closedBall_self zero_le_two)
  refine ⟨κ, hκ, V, hV, isPreconnected_connectedComponentIn, disjoint_left.2 fun x hx hxC =>
    (connectedComponentIn_subset _ _ hx).2 (.inr hxC), fun i => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · refine key (τ := 1) (e := 3 / 4) (m := T) (J := Ioo (3 / 4) (1 + δ)) nhdsWithin_le_nhds
      (F.tendsto_lower i _ (mem_range_self 1))
      (F.balls_subset i (.inl ((F.lower i).map_source (h0s (F.isFlatZero_lower i)))))
      (mem_of_mem_nhds (hCf (F.isFlatZero_lower i))) (fun t ht hs => ?_) ha isPreconnected_Ioo ?_
      (fun h t => exp_eq_exp_iff_exists_int.2 ⟨-1, ?_⟩) ⟨by linarith, by linarith⟩
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) ⟨by linarith, by linarith⟩ ?_
      fun q hq t ht hs t' ht' => ?_
    · rw [closure_Ioo (by linarith)] at ht
      rw [F.page_source] at hs
      have h1 : 1 < t := not_le.1 fun h => hs.2.2.1 h i (mem_range_self 1)
      have h2 := ((hδC (show t - 1 ∈ Ioc 0 δ from ⟨by linarith, by linarith [ht.2]⟩)).1 i).1
      rwa [add_sub_cancel] at h2
    · rw [closure_Ioo (by linarith)]
      exact left_mem_Icc.2 (by linarith)
    · have h4 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT0.ne'
      push_cast
      field_simp
      ring
    · filter_upwards [Ioo_mem_nhdsGT (show 1 < 1 + δ by linarith)] with t ht
      refine ⟨⟨by linarith [ht.1], ht.2⟩, ?_⟩
      rw [F.page_source]
      exact ⟨fun h => disjoint_left.1 (hca i) (mem_range_self 1) ((show a i 1 = _ from h) ▸ h0),
        ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => absurd ht.1 (not_lt.2 h),
        fun h => by linarith [ht.2]⟩
    · rw [F.page_source] at hs ⊢
      exact ⟨hs.1, ⟨ht'.1, by linarith [ht'.2]⟩, fun _ j hj => hq (mem_iUnion_of_mem j hj),
        fun h => by linarith [ht'.2]⟩
  · refine key (τ := 2) (e := 9 / 4) (m := 0) (J := Ioo (2 - δ) (9 / 4)) nhdsWithin_le_nhds
      (F.tendsto_upper i _ (mem_range_self 1))
      (F.balls_subset i (.inr ((F.upper i).map_source (h0s (F.isFlatZero_upper i)))))
      (mem_of_mem_nhds (hCf (F.isFlatZero_upper i))) (fun t ht hs => ?_) hb isPreconnected_Ioo ?_
      (fun h t => by rw [add_zero]) ⟨by linarith, by linarith⟩
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) ⟨by linarith, by linarith⟩ ?_
      fun q hq t ht hs t' ht' => ?_
    · rw [closure_Ioo (by linarith)] at ht
      rw [F.page_source] at hs
      have h1 : t < 2 := not_le.1 fun h => hs.2.2.2 h i (mem_range_self 1)
      have h2 := ((hδC (show 2 - t ∈ Ioc 0 δ from ⟨by linarith, by linarith [ht.1]⟩)).1 i).2
      rwa [sub_sub_cancel] at h2
    · rw [closure_Ioo (by linarith)]
      exact right_mem_Icc.2 (by linarith)
    · filter_upwards [Ioo_mem_nhdsLT (show 2 - δ < 2 by linarith)] with t ht
      refine ⟨⟨ht.1, by linarith [ht.2]⟩, ?_⟩
      rw [F.page_source]
      exact ⟨fun h => disjoint_left.1 (hcb i) (mem_range_self 1) ((show b i 1 = _ from h) ▸ h0),
        ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => by linarith [ht.1],
        fun h => absurd ht.2 (not_lt.2 h)⟩
    · rw [F.page_source] at hs ⊢
      exact ⟨hs.1, ⟨by linarith [ht'.1], ht'.2⟩, fun h => by linarith [ht'.1],
        fun _ j hj => hq (mem_iUnion_of_mem j hj)⟩
  · have h4 := connectedComponentIn_subset _ _ hx
    refine ⟨h4.1, fun w hw hwI => h4.2 (.inl (F.mem_slab (h := w.re) (t' := w.im)
      ⟨by linarith [hwI.1], by linarith [hwI.2]⟩ ?_))⟩
    rw [hw, re_add_im]

end SeibergWitten.HeegaardPlug.PlugField
