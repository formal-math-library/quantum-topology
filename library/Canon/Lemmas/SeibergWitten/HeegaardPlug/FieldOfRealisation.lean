/-
Fields of the plug from an ellipsoid.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Outside
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedField

/-!
# Fields of the plug

The field of an ellipsoid with a Heegaard plug has the properties that we ask of a field of the
plug, if its short orbits are the expected ones.

## Main results

* `SeibergWitten.HeegaardPlug.Realisation.exists_plugField`.
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory Metric Set Topology
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Height

variable {X S : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] {o' : Manifold.Orientation (𝓡 3) X} {T s : ℝ}
  {E : Ellipsoid o' T} {c : OpenPartialHomeomorph S ℂ}

/-- The function `h` of the lines of the plug. -/
def pageHeight (E : Ellipsoid o' T) (s : ℝ) (c : OpenPartialHomeomorph S ℂ) (p : S) : ℝ :=
  open Classical in if p ∈ c.symm '' ball 0 1 then E.height (1 / 2 + s * (c p)⁻¹) else 0

/-- The formula holds in the whole domain of the coordinate. -/
theorem pageHeight_apply (hs : 0 < s) (hs1 : s < 1 / 8) {p : S} (hp : p ∈ c.source) :
    pageHeight E s c p = E.height (1 / 2 + s * (c p)⁻¹) := by
  rw [pageHeight]
  split_ifs with h
  · rfl
  · refine (E.height_eq_zero _ ?_).symm
    have h1 : 1 ≤ ‖c p‖ := by
      by_contra! h1
      exact h ⟨c p, by simpa using h1, c.left_inv hp⟩
    have h2 : ‖(c p)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ h1
    calc ‖1 / 2 + s * (c p)⁻¹‖ ≤ 1 / 2 + s * 1 := by
          refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
          rw [norm_mul, norm_real, Real.norm_of_nonneg hs.le]
          gcongr
      _ < 1 := by linarith

end Height

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T s u L : ℝ} {E : Ellipsoid o' T} {P : Plug o ι a b c μ β} {thin : Set (S × ℝ)}

/-- A realisation with charts of its lines is a field of the plug. -/
theorem Realisation.exists_plugField [T2Space M] [CompactSpace M] [CompactSpace X]
    (R : Realisation E P u thin) (hu : 0 < u) (hT : 6 < T) (hs : 0 < s) (hs1 : s < 1 / 8)
    (hβ : E.IsBox s β) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hct : closedBall 0 2 ⊆ c.target)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2)) (hμ : IsAreaPrimitive a b c μ)
    {page : OpenPartialHomeomorph (S × ℝ) M} (hp : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) page)
    (hps : page.source = pageDomain a b {c.symm 0} (3 / 4) (9 / 4))
    (hpq : ∀ q ∈ P.strip.source, q.2 ∈ Ioo (3 / 4) (9 / 4) → page q = P.strip q)
    (hpw : ∀ w ≠ 0, ‖w‖ < 2 → ∀ t ∈ Ioo (3 / 4) (9 / 4),
      page (c.symm w, t) = P.outer (E.line (1 / 2 + s * w⁻¹, t)))
    {back : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hb : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) back)
    (hbs : back.source = {q | q.2 ∈ Ioo (1 / 2) (T + 1 / 2) ∧ (q.2 ≤ 5 / 2 → 1 < ‖q.1‖)})
    (hbq : ∀ q ∈ back.source, back q = P.outer (E.line (1 / 2 + s * q.1, q.2)))
    {W : M → ℂ} (hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ W)
    (hWc : ∀ x ∈ core β P.outer, W x = exp (2 * π / T * (P.time x * I)))
    (hWo : ∀ x ∈ P.outer.source, W (P.outer x) = E.winding x)
    (hclosed : ∀ γ, R.IsTrajectory γ → R.field (γ 0) ≠ 0 → ∀ t > 0, γ t = γ 0 →
      ∫ τ in 0..t, R.density (γ τ) ≤ L →
        ∃ τ, γ 0 = P.outer (E.short (τ, 0)) ∨ γ 0 = P.outer (E.long (τ, 0)))
    (hlines : ∀ γ, R.IsTrajectory γ → R.field (γ 0) ≠ 0 → ∀ x y, Tendsto γ atBot (𝓝 x) →
      Tendsto γ atTop (𝓝 y) → R.field x = 0 → R.field y = 0 → ∫ τ, R.density (γ τ) ≤ L →
        ∃ i j, ∃ p ∈ range (a i) ∩ range (b j), P.strip (p, 3 / 2) ∈ range γ)
    (henergy : ∃ K k : ℝ, 0 < k ∧ ∀ ε > 0, ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ x, ∀ v : Fin 3 → ℝ, v ⬝ᵥ v ≤ 1 →
        let l (v : Fin 3 → ℝ) : ℝ := R.form x (fun _ => R.vector v x) +
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (R.vector v x))
        |l v| ≤ K ∧ k * √(R.field x ⬝ᵥ R.field x) - ε ≤ l (R.field x)) :
    ∃ A : PlugField o ι a b c thin T L, A.toExactField = R.toExactField ∧ A.handles = R.handles ∧
      A.page = page ∧ A.height = pageHeight E s c ∧ A.back = back ∧
        A.backHeight = (fun q => E.height (1 / 2 + s * q)) ∧ A.winding = W ∧
          A.short.radius = R.short.radius ∧ ∀ p, A.short p = R.short p := by
  have hβs := hβ.cylinder_subset hs hs1
  have hsub : cylinder (2 / 3) (2 / 3) (7 / 3) ⊆ ball 0 1 ×ˢ Ioo 0 3 :=
    prod_mono (closedBall_subset_ball (by norm_num)) (Icc_subset_Ioo (by norm_num) (by norm_num))
  have hK : IsClosed (c.symm '' closedBall 0 1) := ((isCompact_closedBall 0 1).image_of_continuousOn
    (c.continuousOn_symm.mono ((closedBall_subset_closedBall (by norm_num)).trans hct))).isClosed
  have hstrip (q) (hq : q ∈ page.source) (hn : q.1 ∉ c.symm '' closedBall 0 1) :
      q ∈ P.strip.source ∧ q.2 ∈ Ioo (3 / 4) (9 / 4) := by
    rw [hps] at hq
    rw [P.strip_source]
    exact ⟨⟨hn, ⟨by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩, hq.2.2⟩, hq.2.1⟩
  have hnear (q) (hq : q ∈ page.source) (hn : q.1 ∉ c.symm '' closedBall 0 1) :
      page =ᶠ[𝓝 q] P.strip := by
    filter_upwards [P.strip.open_source.mem_nhds (hstrip q hq hn).1,
      continuousAt_snd (Ioo_mem_nhds (hstrip q hq hn).2.1 (hstrip q hq hn).2.2)] with q' h1 h2
    exact hpq q' h1 h2
  have hzero (p) (hn : p ∉ c.symm '' closedBall 0 1) : pageHeight E s c p = 0 :=
    if_neg fun h => hn (image_mono ball_subset_closedBall h)
  have hdisc (q) (hq : q ∈ page.source) (hn : q.1 ∈ c.symm '' closedBall 0 1) :
      q.1 ∈ c.source ∧ c q.1 ≠ 0 ∧ ‖c q.1‖ ≤ 1 ∧ q.2 ∈ Ioo (3 / 4) (9 / 4) := by
    rw [hps] at hq
    obtain ⟨w, hw, hwq⟩ := hn
    have hwt : w ∈ c.target := hct (closedBall_subset_closedBall (by norm_num) hw)
    rw [← hwq, c.right_inv hwt]
    refine ⟨c.map_target hwt, ?_, by simpa using hw, hq.2.1⟩
    rintro rfl
    exact hq.1 hwq.symm
  have hdnear (q) (hq : q ∈ page.source) (hn : q.1 ∈ c.symm '' closedBall 0 1) :
      page =ᶠ[𝓝 q] fun q => P.outer (E.line (1 / 2 + s * (c q.1)⁻¹, q.2)) := by
    obtain ⟨h1, h2, h3, h4⟩ := hdisc q hq hn
    have h5 : ∀ᶠ p in 𝓝 q.1, p ∈ c.source ∧ c p ∈ ball 0 2 \ {0} :=
      (c.open_source.eventually_mem h1).and ((c.continuousAt h1).eventually
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨by simp; linarith, h2⟩))
    filter_upwards [continuousAt_fst.eventually h5,
      continuousAt_snd (Ioo_mem_nhds h4.1 h4.2)] with q' h6 h7
    have h8 := hpw (c q'.1) h6.2.2 (by simpa using h6.2.1) q'.2 h7
    rwa [c.left_inv h6.1] at h8
  have hdpage (q) (hq : q ∈ page.source) (hn : q.1 ∈ c.symm '' closedBall 0 1) :
      R.IsProductAt (pageHeight E s c) page q := by
    obtain ⟨h1, h2, h3, h4⟩ := hdisc q hq hn
    have h5 : 1 ≤ ‖(c q.1)⁻¹‖ := by
      rw [norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.2 h2)).2 h3
    have h6 := P.line_mem_source_diff hT hs hs1 hβ (q := ((c q.1)⁻¹, q.2))
      ⟨by linarith [h4.1], by linarith [h4.2]⟩ fun _ => h5
    refine R.isProductAt_comp (φ := fun p => 1 / 2 + s * (c p)⁻¹) ?_ ?_ (hdnear q hq hn) h6.1 h6.2
    · have h7 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ c q.1 := ((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt
        (c.open_source.mem_nhds h1)).of_le (by simp)
      have h8 : ContDiffAt ℂ ∞ (fun z : ℂ => 1 / 2 + s * z⁻¹) (c q.1) :=
        contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_inv ℂ h2))
      exact h8.contMDiffAt.comp q.1 h7
    · filter_upwards [c.open_source.mem_nhds h1] with p hp
      exact pageHeight_apply hs hs1 hp
  have hT0 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have hexp (w w' : ℂ) (h : exp (2 * π / T * w) = exp (2 * π / T * w')) :
      ∃ k : ℤ, w = w' + k * T * I := by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    refine ⟨k, ?_⟩
    have h1 : (2 * π / T : ℂ) ≠ 0 := div_ne_zero (by simp [Real.pi_ne_zero]) hT0
    refine mul_left_cancel₀ h1 (hk.trans ?_)
    field_simp
  have htime (x) (hx : x ∈ core β P.outer) (w : ℂ) (h : W x = exp (2 * π / T * w)) :
      ∃ k : ℤ, P.time x = w.im + k * T := by
    rw [hWc x hx] at h
    obtain ⟨k, hk⟩ := hexp _ _ h
    refine ⟨k, ?_⟩
    simpa using congrArg im hk
  have hline (x : X) (w : ℂ) (h : E.winding x = exp (2 * π / T * w)) :
      ∃ q : ℂ, x = E.line (1 / 2 + s * q, w.im) := by
    obtain ⟨p, rfl⟩ := E.mem_range_line x (by rw [h]; exact exp_ne_zero _)
    rw [E.winding_line] at h
    obtain ⟨k, hk⟩ := hexp _ _ h
    have h1 : p.2 = w.im + k * T := by simpa using congrArg im hk
    refine ⟨(exp (-(2 * π * (-k : ℤ) * T * I)) * p.1 - 1 / 2) / s, ?_⟩
    rw [mul_div_cancel₀ _ (ofReal_ne_zero.2 hs.ne'), add_sub_cancel, E.line_eq_iff]
    refine ⟨-k, Prod.ext rfl ?_⟩
    simp [h1]
  exact ⟨{
    toExactField := R.toExactField
    handles := R.handles
    page := page
    height := pageHeight E s c
    back := back
    backHeight := fun q => E.height (1 / 2 + s * q)
    winding := W
    short := R.short
    long := R.long
    scale := R.scale
    lower := R.lower
    upper := R.upper
    isClosed_handles := R.isClosed_handles
    dotProduct_self := fun x hx => by
      by_cases hxc : x ∈ core β P.outer
      · exact R.dotProduct_self x hxc hx
      · obtain ⟨x', hx', hxb, rfl⟩ := P.exists_of_notMem_interior_core hβs
          fun h => hxc (interior_subset h)
        exact R.dotProduct_self_outer hx' fun h => hxb (image_mono hsub h)
    page_source := hps
    isSmoothChart_page := hp
    isProductAt_page := fun q hq ht => by
      by_cases hn : q.1 ∈ c.symm '' closedBall 0 1
      · exact hdpage q hq hn
      have h1 := hnear q hq hn
      obtain ⟨h2, h3⟩ := hstrip q hq hn
      have h4 : pageHeight E s c =ᶠ[𝓝 q.1] fun _ => (0 : ℝ) := by
        filter_upwards [hK.isOpen_compl.mem_nhds hn] with p hp using hzero p hp
      refine ⟨contMDiffAt_const.congr_of_eventuallyEq h4, ?_, fun w => ?_⟩
      · rw [h1.mfderiv_eq, h1.self_of_nhds]
        exact (R.vector_strip h2 hu hμ ht)
      · have h5 := R.leftMul_strip q h2 h3 ht w
        have h6 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun _ : S => (0 : ℝ)) q.1 = 0 := mfderiv_const
        rw [h1.mfderiv_eq, h1.self_of_nhds, h4.mfderiv_eq, h6]
        have h7 (w : ℂ) : (-(show ℝ from (0 : ℂ →L[ℝ] ℝ) w)) = 0 := neg_zero
        refine Eq.trans ?_ (h5.trans ?_)
        · exact congrArg (leftMul R.isFrame R.field (P.strip q)) (Prod.ext (h7 w) rfl)
        · exact Prod.ext (h7 (I * w)).symm rfl
    page_apply := fun p hp => by
      refine (hpq (p, 3 / 2) ?_ ⟨by norm_num, by norm_num⟩).trans (P.strip_apply p hp)
      rw [P.strip_source]
      exact ⟨hp, ⟨by norm_num, by norm_num⟩, fun h => by norm_num at h, fun h => by norm_num at h⟩
    page_preimage_handles := fun q hq => by
      by_cases hn : q.1 ∈ c.symm '' closedBall 0 1
      · obtain ⟨h1, h2, h3, h4⟩ := hdisc q hq.1 hn
        have h5 := (R.handles_subset hq.2).1
        rw [(hdnear q hq.1 hn).self_of_nhds] at h5
        refine absurd h5 (P.line_notMem_interior_core hT hs hs1 hβ (q := ((c q.1)⁻¹, q.2))
          ⟨by linarith [h4.1], by linarith [h4.2]⟩ ?_)
        rw [norm_inv]
        exact (one_le_inv₀ (norm_pos_iff.2 h2)).2 h3
      · refine R.strip_preimage_handles ⟨(hstrip q hq.1 hn).1, ?_⟩
        rw [mem_preimage, ← (hnear q hq.1 hn).self_of_nhds]
        exact hq.2
    vector_page := fun q hq => by
      by_cases hn : q.1 ∈ c.symm '' closedBall 0 1
      · refine ⟨1, one_pos, ?_⟩
        rw [one_smul]
        exact (hdpage q hq hn).mfderiv_apply.symm
      · rw [(hnear q hq hn).mfderiv_eq, (hnear q hq hn).self_of_nhds]
        exact R.exists_vector_strip (hstrip q hq hn).1 hu hμ
    height_eq_zero := hzero
    tendsto_height := by
      have h0 : (0 : ℂ) ∈ c.target := hct (by simp)
      have h1 : Tendsto c (𝓝[≠] c.symm 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h2 := (c.continuousAt (c.map_target h0)).tendsto
          rw [c.right_inv h0] at h2
          exact h2.mono_left nhdsWithin_le_nhds
        · filter_upwards [nhdsWithin_le_nhds (c.open_source.mem_nhds (c.map_target h0)),
            self_mem_nhdsWithin] with p hp hp' h
          exact hp' (by rw [mem_singleton_iff, ← (mem_singleton_iff.1 h), c.left_inv hp])
      have h2 : Tendsto (fun z : ℂ => 1 / 2 + s * z) (Bornology.cobounded ℂ) (cocompact ℂ) := by
        rw [Metric.cobounded_eq_cocompact]
        exact ((Homeomorph.mulLeft₀ (s : ℂ) (ofReal_ne_zero.2 hs.ne')).trans
          (Homeomorph.addLeft (1 / 2))).isClosedEmbedding.tendsto_cocompact
      refine (E.tendsto_height.comp (h2.comp (tendsto_inv₀_nhdsNE_zero.comp h1))).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (c.open_source.mem_nhds (c.map_target h0))] with p hp
      exact (pageHeight_apply hs hs1 hp).symm
    back_source := hbs
    isSmoothChart_back := hb
    isProductAt_back := fun q hq => by
      have h1 : back =ᶠ[𝓝 q] fun q => P.outer (E.line (1 / 2 + s * q.1, q.2)) :=
        Filter.eventually_of_mem (back.open_source.mem_nhds hq) hbq
      rw [hbs] at hq
      have h2 := P.line_mem_source_diff hT hs hs1 hβ hq.1 fun h => (hq.2 h).le
      refine R.isProductAt_comp (φ := fun z => 1 / 2 + s * z) ?_ EventuallyEq.rfl h1 h2.1 h2.2
      exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.contMDiffAt
    page_eq_back := fun w h0 hw t ht => by
      refine (hpw w h0 (hw.trans (by norm_num)) t ht).trans (hbq (w⁻¹, t) ?_).symm
      rw [hbs]
      refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, fun _ => ?_⟩
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.2 h0)).2 hw
    contMDiff_winding := hW
    winding_eq_zero_iff := fun x => by
      constructor
      · intro h
        have h1 : x ∉ core β P.outer := fun h1 => by
          rw [hWc x h1] at h
          exact exp_ne_zero _ h
        obtain ⟨x', hx', -, rfl⟩ := P.exists_of_notMem_interior_core hβs
          fun h => h1 (interior_subset h)
        rw [hWo x' hx', E.winding_eq_zero_iff] at h
        obtain ⟨t, rfl⟩ := h
        exact ⟨t, (R.short_apply t).symm⟩
      · rintro ⟨t, rfl⟩
        have h1 : E.winding (E.short (t, 0)) = 0 := (E.winding_eq_zero_iff _).2 ⟨t, rfl⟩
        rw [R.short_apply, hWo _ ?_, h1]
        rw [P.outer_source]
        rintro ⟨p, hp, hpt⟩
        have h2 : p ∈ β.source := hβs (prod_mono (closedBall_subset_closedBall (by norm_num))
          (Icc_subset_Icc (by norm_num) (by norm_num)) hp)
        rw [← hpt, hβ.apply p h2, E.winding_line] at h1
        exact exp_ne_zero _ h1
    winding_page := fun q hq => by
      by_cases hn : q.1 ∈ c.symm '' closedBall 0 1
      · obtain ⟨h1, h2, h3, h4⟩ := hdisc q hq hn
        have h5 : 1 ≤ ‖(c q.1)⁻¹‖ := by
          rw [norm_inv]
          exact (one_le_inv₀ (norm_pos_iff.2 h2)).2 h3
        rw [(hdnear q hq hn).self_of_nhds, hWo _ (P.line_mem_source_diff hT hs hs1 hβ
          (q := ((c q.1)⁻¹, q.2)) ⟨by linarith [h4.1], by linarith [h4.2]⟩ fun _ => h5).1,
          E.winding_line, pageHeight_apply hs hs1 h1]
      · obtain ⟨h1, h2⟩ := hstrip q hq hn
        rw [(hnear q hq hn).self_of_nhds, hWc _ (interior_subset (P.strip_target
          (P.strip.map_source h1))), P.time_strip q h1, hzero _ hn, ofReal_zero, zero_add]
    winding_back := fun q hq => by
      rw [hbq q hq]
      rw [hbs] at hq
      rw [hWo _ (P.line_mem_source_diff hT hs hs1 hβ hq.1 fun h => (hq.2 h).le).1, E.winding_line]
    winding_handles := fun x hx => ⟨P.time x, (R.handles_subset hx).2,
      hWc x (interior_subset (R.handles_subset hx).1)⟩
    mem_page := fun x w hw h => by
      by_cases hx : x ∈ interior (core β P.outer)
      · obtain ⟨k, hk⟩ := htime x (interior_subset hx) w h
        have h1 := P.time_mem_Icc_of_mem_core R.isPositiveFrame hβs (interior_subset hx)
        have h2 : k = 0 := by
          rw [hk] at h1
          by_contra h2
          rcases Int.lt_or_gt_of_ne h2 with h3 | h3
          · have h4 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h3
            nlinarith [hw.2, h1.1]
          · have h4 : (1 : ℝ) ≤ k := by exact_mod_cast h3
            nlinarith [hw.1, h1.2]
        rw [h2, Int.cast_zero, zero_mul, add_zero] at hk
        have h3 := P.mem_strip x hx (hk ▸ hw)
        have h4 := P.strip.map_target h3
        have h5 : (P.strip.symm x).2 = w.im := by
          rw [← P.time_strip _ h4, P.strip.right_inv h3, hk]
        have h6 : (P.strip.symm x).2 ∈ Ioo (3 / 4 : ℝ) (9 / 4) := by
          rw [h5]
          exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
        rw [← P.strip.right_inv h3, ← hpq _ h4 h6]
        refine page.map_source ?_
        rw [hps]
        rw [P.strip_source] at h4
        exact ⟨fun h => h4.1 ⟨0, by simp, h.symm⟩, h6, h4.2.2⟩
      · obtain ⟨x', hx', hxb, rfl⟩ := P.exists_of_notMem_interior_core hβs hx
        rw [hWo x' hx'] at h
        obtain ⟨q, rfl⟩ := hline x' w h
        have h1 : 1 ≤ ‖q‖ := by
          by_contra! h1
          have h2 : (q, w.im) ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 3 :=
            ⟨by simpa using h1, by linarith [hw.1], by linarith [hw.2]⟩
          exact hxb ⟨_, h2, hβ.apply _ (hβs (prod_mono ball_subset_closedBall
            Ioo_subset_Icc_self h2))⟩
        have h2 : q⁻¹ ≠ 0 := inv_ne_zero (norm_pos_iff.1 (by linarith))
        have h3 : ‖q⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          exact inv_le_one_of_one_le₀ h1
        have h4 : w.im ∈ Ioo (3 / 4 : ℝ) (9 / 4) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
        have h5 := hpw q⁻¹ h2 (by linarith) w.im h4
        rw [inv_inv] at h5
        rw [← h5]
        refine page.map_source ?_
        rw [hps]
        refine ⟨fun h => h2 ?_, h4, fun h => absurd h (not_le.2 hw.1),
          fun h => absurd h (not_le.2 hw.2)⟩
        exact c.symm.injOn (hct (by simpa using h3.trans (by norm_num))) (hct (by simp)) h
    mem_back := fun x w hw h => by
      by_cases hx : x ∈ P.outer.target
      · rw [← P.outer.right_inv hx] at h ⊢
        rw [hWo _ (P.outer.map_target hx)] at h
        obtain ⟨q, hq⟩ := hline _ w h
        have h1 : (q, w.im) ∈ back.source := by
          rw [hbs]
          exact ⟨⟨by linarith [hw.1], hw.2⟩, fun h => absurd h (not_le.2 hw.1)⟩
        rw [hq, ← hbq _ h1]
        exact back.map_source h1
      · exfalso
        obtain ⟨k, hk⟩ := htime x (P.compl_target_subset hx) w h
        have h1 := P.time_mem_Icc R.isPositiveFrame hβs hx
        rw [hk] at h1
        rcases Int.lt_or_le k 0 with h3 | h3
        · have h4 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h3
          nlinarith [hw.2, h1.1]
        · have h4 : (0 : ℝ) ≤ k := by exact_mod_cast h3
          nlinarith [hw.1, h1.2]
    mfderiv_winding := fun x hx v => by
      by_cases hxi : x ∈ interior (core β P.outer)
      · have h1 : W =ᶠ[𝓝 x] (fun t : ℝ => exp (2 * π / T * (t * I))) ∘ P.time :=
          Filter.eventually_of_mem (isOpen_interior.mem_nhds hxi)
            fun y hy => hWc y (interior_subset hy)
        have h2 : HasDerivAt (fun t : ℝ => exp (2 * π / T * (t * I)))
            (exp (2 * π / T * (P.time x * I)) * (2 * π / T * (1 * I))) (P.time x) :=
          (((hasDerivAt_id (P.time x)).ofReal_comp.mul_const I).const_mul (2 * π / T : ℂ)).cexp
        have h3 := (h2.hasFDerivAt.hasMFDerivAt.comp x (P.contMDiff_time.mdifferentiableAt
          (by simp) (x := x)).hasMFDerivAt).congr_of_eventuallyEq h1
        have h4 (v : Fin 3 → ℝ) : (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) W x (R.vector v x)) =
            (R.field x ⬝ᵥ v : ℝ) * (W x * (2 * π / T * I)) := by
          rw [h3.mfderiv, ← R.mfderiv_time x (interior_subset hxi) hx v,
            hWc x (interior_subset hxi)]
          refine Eq.trans (real_smul (x := show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x _)) ?_
          rw [one_mul]
        rw [h4, h4, dot_self_cross]
        push_cast
        linear_combination (R.field x ⬝ᵥ v : ℝ) * W x * (2 * π / T) * (-I_mul_I)
      · obtain ⟨x', hx', hxb, rfl⟩ := P.exists_of_notMem_interior_core hβs hxi
        have hx2 : x' ∉ β '' cylinder (2 / 3) (2 / 3) (7 / 3) := fun h => hxb (image_mono hsub h)
        obtain ⟨w, hw⟩ :=
          P.isSmoothChart_outer.mdifferentiable.mfderiv_surjective hx' (R.vector v _)
        have h1 := R.leftMul_coord hx' hx2 0 (E.coord x' w)
        have h2 : W ∘ P.outer =ᶠ[𝓝 x'] E.winding :=
          Filter.eventually_of_mem (P.outer.open_source.mem_nhds hx') hWo
        have h3 := mfderiv_comp x' (hW.mdifferentiableAt (by simp))
          (P.isSmoothChart_outer.mdifferentiable.mdifferentiableAt hx')
        rw [h2.mfderiv_eq] at h3
        rw [E.vector_coord, hw, R.coord_vector] at h1
        simp only [zero_smul, zero_add] at h1
        have h4 := E.mfderiv_winding x' (E.coord x' w)
        rw [h3, E.vector_coord] at h4
        rw [h1.1, h1.2, ← hw, hWo x' hx']
        exact h4
    short_period := R.short_period
    long_period := R.long_period
    field_short := R.field_short
    field_long := R.field_long
    short_shear := R.short_shear
    long_shear := R.long_shear
    short_rotation := R.short_rotation
    long_rotation := R.long_rotation
    scale_pos := R.scale_pos
    isFlatZero_lower := R.isFlatZero_lower
    isFlatZero_upper := R.isFlatZero_upper
    balls_subset := R.balls_subset
    eq_of_field_eq_zero := fun x hx => R.eq_of_field_eq_zero hu hβs hx
    tendsto_lower := fun i p hp => by
      have hn : p ∉ c.symm '' closedBall 0 1 := fun h => disjoint_left.1 (hca i) hp
        (image_mono (closedBall_subset_closedBall (by norm_num)) h)
      rw [R.lower_zero]
      refine ((P.tendsto_lower i p hn).2 hp).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with t ht
      refine (hpq (p, t) ?_ ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm
      rw [P.strip_source]
      exact ⟨hn, ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => absurd h (not_le.2 ht.1),
        fun h => absurd h (not_le.2 ht.2)⟩
    tendsto_upper := fun i p hp => by
      have hn : p ∉ c.symm '' closedBall 0 1 := fun h => disjoint_left.1 (hcb i) hp
        (image_mono (closedBall_subset_closedBall (by norm_num)) h)
      rw [R.upper_zero]
      refine ((P.tendsto_upper i p hn).2 hp).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) < 2 by norm_num)] with t ht
      refine (hpq (p, t) ?_ ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm
      rw [P.strip_source]
      exact ⟨hn, ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => absurd h (not_le.2 ht.1),
        fun h => absurd h (not_le.2 ht.2)⟩
    closed_orbits := fun γ hγ h0 t ht h hL => by
      simp_rw [R.short_apply, R.long_apply]
      exact hclosed γ hγ h0 t ht h hL
    lines := fun γ hγ h0 x y hx hy hx0 hy0 hL => by
      obtain ⟨i, j, p, hp, h⟩ := hlines γ hγ h0 x y hx hy hx0 hy0 hL
      refine ⟨i, j, p, hp, ?_⟩
      rwa [hpq (p, 3 / 2) ?_ ⟨by norm_num, by norm_num⟩]
      rw [P.strip_source]
      exact ⟨fun h => disjoint_left.1 (hca i) hp.1
        (image_mono (closedBall_subset_closedBall (by norm_num)) h), ⟨by norm_num, by norm_num⟩,
        fun h => by norm_num at h, fun h => by norm_num at h⟩
    exists_energy := henergy }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

end SeibergWitten.HeegaardPlug
