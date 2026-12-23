import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.SheetMove
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ChartFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.Least
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.RayPush

/-!
# Two sections cancelled across a returning arc

A returning arc between adjacent levels of a ray lets the finger be pushed off the sheet there:
first the band between the two levels is squeezed to the ray, then the ray is pushed across the
bigon. The sheet so moved meets the core in two cross-sections fewer.

## Main results

* `Canon.Sutured.Frame.IsFingerChart.exists_cancel`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.IsFingerChart

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {i : Fin F.card} {M : Finset ℂ}
  {Lv : Finset ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}

/-- A band of the finger is squeezed towards a ray by a motion in the chart that keeps the
coordinate along the finger and moves nothing outside a slightly larger band. -/
private theorem exists_squeeze {v : ℂ} (hv : ‖v‖ = 1) {a b ε ρ : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hρ : 0 < ρ) :
    ∃ g : ℝ → ((ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)), Continuous (fun q : ℝ × (ℂ × ℝ) => g q.1 q.2) ∧
      (∀ p, g 0 p = p) ∧
      (∀ s, ∀ p ∉ closedBall (0 : ℂ) 3 ×ˢ Icc (a - 2 * ε) (b + 2 * ε), g s p = p) ∧
      (∀ s p, (g s p).2 = p.2) ∧
      ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 → p.2 ∈ Icc (a - ε) (b + ε) → ‖(g 1 p).1 - v‖ < ρ := by
  let χ : ContDiffBump (0 : ℂ) := ⟨2, 3, two_pos, by norm_num⟩
  let μ : ContDiffBump ((a + b) / 2 : ℝ) :=
    ⟨(b - a) / 2 + ε, (b - a) / 2 + 3 / 2 * ε, by linarith, by linarith⟩
  set V : ℂ × ℝ → ℂ × ℝ := fun p => ((μ p.2 * χ p.1) • (v - p.1), 0)
  have hμc : ContDiff ℝ ∞ μ := μ.contDiff
  have hχc : ContDiff ℝ ∞ χ := χ.contDiff
  have hV : ContDiff ℝ ∞ V := (((hμc.comp contDiff_snd).mul (hχc.comp contDiff_fst)).smul
    (contDiff_const.sub contDiff_fst)).prodMk contDiff_const
  have hsupp : support V ⊆ closedBall (0 : ℂ) 3 ×ˢ Icc (a - 2 * ε) (b + 2 * ε) := fun p hp => by
    by_contra h
    refine hp (Prod.ext ?_ rfl)
    show (μ p.2 * χ p.1) • (v - p.1) = 0
    rcases not_and_or.1 h with h | h
    · rw [χ.zero_of_le_dist (not_le.1 (mt mem_closedBall.2 h)).le, mul_zero, zero_smul]
    · rw [μ.zero_of_le_dist ?_, zero_mul, zero_smul]
      show (b - a) / 2 + 3 / 2 * ε ≤ |p.2 - (a + b) / 2|
      by_contra hlt
      exact h ⟨by linarith [(abs_lt.1 (not_le.1 hlt)).1], by linarith [(abs_lt.1 (not_le.1 hlt)).2]⟩
  have hKc : IsCompact (closedBall (0 : ℂ) 3 ×ˢ Icc (a - 2 * ε) (b + 2 * ε)) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨g, hg, hg0, -, hgd, hgfix, hgcur⟩ :=
    exists_fieldFlow hV (HasCompactSupport.of_support_subset_isCompact hKc hsupp)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, 0 ≤ T ∧ 2 * Real.exp (-T) < ρ := by
    refine ⟨max 0 (Real.log (2 / ρ) + 1), le_max_left _ _, ?_⟩
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), ← div_lt_iff₀' hρ,
      ← Real.log_lt_iff_lt_exp (by positivity)]
    exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  refine ⟨fun s => g (s * T), hg.continuous.comp (Continuous.prodMk
    (continuous_fst.mul continuous_const) continuous_snd), fun p => by simp [hg0], fun s p hp =>
    hgfix _ _ fun h => hp (closure_minimal hsupp hKc.isClosed h), fun s p =>
      ?_, fun p hp1 hp2 => ?_⟩
  · have hd : ∀ t, HasDerivAt (fun t => (g t p).2) 0 t := fun t => by
      exact (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t (hgd p t)
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
      (s * T) 0
    rwa [hg0] at this
  · set c : ℝ → ℂ × ℝ := fun s => (v + Real.exp (-s) • (p.1 - v), p.2)
    have hc : ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt c (V (c s)) s := fun s hs => by
      have he1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hs.1])
      have hin : v + Real.exp (-s) • (p.1 - v) ∈ closedBall (0 : ℂ) 2 := by
        refine closedBall_subset_closedBall one_le_two
          ((convex_closedBall (0 : ℂ) 1).add_smul_sub_mem
          (mem_closedBall_zero_iff.2 hv.le) (mem_closedBall_zero_iff.2 hp1)
          ⟨(Real.exp_pos _).le, he1⟩)
      have hμ : μ p.2 = 1 := μ.one_of_mem_closedBall <| by
        rw [mem_closedBall, Real.dist_eq, abs_le]
        show -((b - a) / 2 + ε) ≤ _ ∧ _ ≤ (b - a) / 2 + ε
        exact ⟨by linarith [hp2.1], by linarith [hp2.2]⟩
      refine HasDerivAt.prodMk (((hasDerivAt_id s).neg.exp.smul_const (p.1 - v)).const_add v
        |>.congr_deriv ?_) (hasDerivAt_const s p.2)
      show _ = (μ p.2 * χ (v + Real.exp (-s) • (p.1 - v))) • (v - (v + Real.exp (-s) • (p.1 - v)))
      rw [hμ, χ.one_of_mem_closedBall hin, one_mul, one_smul]
      simp [sub_eq_add_neg, add_comm]
    have hc0 : c 0 = p := by simp [c]
    have := hgcur c T hT.1 hc
    rw [hc0] at this
    show ‖(g (1 * T) p).1 - v‖ < ρ
    rw [one_mul, this, show (c T).1 - v = Real.exp (-T) • (p.1 - v) from add_sub_cancel_left _ _,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have : ‖p.1 - v‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    nlinarith [Real.exp_pos (-T), hT.2]

/-- **Cancelling two sections.** If an arc of the sheet returns between adjacent levels of a ray,
the sheet moved across the bigon crosses, after a move of the frame, a frame of the same measure in
fewer sections. -/
theorem exists_cancel (he : F.IsFingerChart φ i M Lv e) (h : F.IsCrossed φ) (hφ : P.IsSheet φ)
    (hm : P.MeetsEdge φ) {v : ℂ} (hv : v ∈ M) {a b : ℝ} (ha : a ∈ Lv) (hb : b ∈ Lv) (hab : a < b)
    (hadj : ∀ x ∈ Lv, x ∉ Ioo a b)
    (hret : e (v, b) ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, a)))
    (hedge : Disjoint (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, a)))
      P.edge) :
    ∃ (φ₁ : N → ℂ) (F' : Frame O P), P.IsSwapOf φ φ₁ ∧ F'.measure = F.measure ∧
      F'.IsCrossed φ₁ ∧ F'.sectionCount φ₁ < F.sectionCount φ := by
  classical
  obtain ⟨ε, hε, hε0, hε1, hsep, Θ, C, hΘc, hΘ0, hC, hCpos, hΘfix, hCneg, hCcore, hCout, hmove⟩ :=
    he.exists_rayPush hφ h.transverse hv ha hb hab hadj hret hedge
  have hv1 := he.norm_ray v hv
  have hbox : ∀ {z : ℂ} {x : ℝ}, ‖z‖ ≤ 4 → x ∈ Icc (a - 2 * ε) (b + 2 * ε) →
      (z, x) ∈ fingerBox := fun hz hx =>
    ⟨hz, abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  -- the ray stays off the sheet in a neighbourhood
  set U : Set (ℂ × ℝ) := e.source ∩ e ⁻¹' {y | φ (Θ 1 y) ≠ 1}
  have hU : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source
    (isOpen_ne_fun (hφ.contMDiff.continuous.comp (Θ 1).continuous) continuous_const)
  obtain ⟨u, w, hu, -, hvu, hIw, huw⟩ := generalized_tube_lemma (isCompact_singleton (x := v))
    (isCompact_Icc (a := a - ε) (b := b + ε)) hU (fun p hp => by
      obtain ⟨z, x⟩ := p
      obtain ⟨rfl : z = v, hx : x ∈ Icc (a - ε) (b + ε)⟩ := hp
      exact ⟨he.box_subset (hbox (hv1.le.trans (by norm_num))
        ⟨by linarith [hx.1], by linarith [hx.2]⟩), hmove x hx⟩)
  obtain ⟨ρ, hρ, hρu⟩ := Metric.isOpen_iff.1 hu v (hvu rfl)
  -- the squeeze
  obtain ⟨g, hgc, hg0, hgfix, hgsnd, hgsq⟩ := exists_squeeze hv1 hab.le hε hρ
  set K : Set (ℂ × ℝ) := closedBall (0 : ℂ) 3 ×ˢ Icc (a - 2 * ε) (b + 2 * ε)
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKbox : K ⊆ fingerBox := fun p hp =>
    hbox ((mem_closedBall_zero_iff.1 hp.1).trans (by norm_num)) hp.2
  obtain ⟨Ψ, hΨc, hΨ0, hΨe, hΨfix⟩ := Chartwise.exists_family_supported e
    he.isLevelChart.contMDiffOn he.isLevelChart.contMDiffOn_symm g hgc hg0 hKc
    (hKbox.trans he.box_subset) hgfix
  have hKpos : ∀ y ∈ e '' K, 0 < P.height y := fun y ⟨p, hp, hpy⟩ => hpy ▸
    (he.isLevelChart.pos_iff _ (he.box_subset (hKbox hp))).2 (by linarith [hp.2.1])
  -- the moved sheet
  have hfree : SphereFree (P.sheet φ) := fun x hx => ⟨fun f => by
    obtain ⟨y, hy, hye⟩ := hm x hx
    exact hφ.height_ne_zero_of_sphere hy f hye⟩
  set C' : Set N := C ∪ e '' K
  have hC' : IsClosed C' := hC.union
    (hKc.image_of_continuousOn (e.continuousOn.mono (hKbox.trans he.box_subset))).isClosed
  set Φ : ℝ → (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) := fun s => (Ψ s).trans (Θ s)
  have hΦfix : ∀ s, ∀ y ∉ C', Φ s y = y := fun s y hy => by
    show Θ s (Ψ s y) = y
    rw [hΨfix s y fun h' => hy (.inr h'), hΘfix s y fun h' => hy (.inl h')]
  obtain ⟨hφ₁, hm₁, hfree₁, hedge₁, hθ, hχ⟩ := hφ.comp_move hm hfree (Θ := Φ)
    (hΘc.comp (continuous_fst.prodMk hΨc)) (fun y => by
      show Θ 0 (Ψ 0 y) = y
      rw [hΨ0, hΘ0]) hC' (union_subset hCpos hKpos) hΦfix
  set φ₁ : N → ℂ := φ ∘ Φ 1
  -- on the cores it is the old one away from the band and misses the band
  have key : ∀ j y, 0 ≤ P.height y → 0 ≤ F.core j y → φ₁ y = 1 →
      y ∉ C' ∧ (j = i → ∀ p ∈ fingerBox, e p = y → p.2 ∉ Icc (a - 2 * ε) (b + 2 * ε)) := by
    intro j y h0 hj h1
    rcases eq_or_ne j i with rfl | hji
    swap
    · refine ⟨?_, fun e' => absurd e' hji⟩
      rintro (hy | ⟨p, hp, rfl⟩)
      · exact (hCneg y hy j hji).not_ge hj
      · exact (he.core_neg j hji p (hKbox hp) (by linarith [hp.2.1])).not_ge hj
    have hband : ∀ p ∈ fingerBox, e p = y → p.2 ∉ Icc (a - 2 * ε) (b + 2 * ε) := by
      rintro p hp rfl hx
      have hp0 : 0 ≤ p.2 := by linarith [hx.1]
      have hn : ‖p.1‖ ≤ 1 := (he.core_iff p hp hp0).1.1 hj
      have hpK : p ∈ K := ⟨mem_closedBall_zero_iff.2 (hn.trans (by norm_num)), hx⟩
      have hq : g 1 p ∈ K := by
        by_contra hq
        exact hq (((g 1).injective (hgfix 1 _ hq)).symm ▸ hpK)
      have hq2 : (g 1 p).2 = p.2 := hgsnd 1 p
      have h1' : φ (Θ 1 (e (g 1 p))) = 1 := by
        rw [← hΨe 1 p (he.box_subset hp)]; exact h1
      by_cases hin : p.2 ∈ Icc (a - ε) (b + ε)
      · exact (huw (show g 1 p ∈ u ×ˢ w from ⟨hρu (mem_ball_iff_norm.2 (hgsq p hn hin)),
          hIw (hq2.symm ▸ hin)⟩)).2 h1'
      · rw [hΘfix 1 _ (hCout _ (hKbox hq) (hq2.symm ▸ hp0)
          fun h' => hin (Ioo_subset_Icc_self (hq2 ▸ h')))] at h1'
        have hL := (he.sheet_iff _ (hKbox hq) (hq2.symm ▸ hp0)).1 h1'
        rw [hq2] at hL
        rcases hsep p.2 hL ⟨by linarith [hx.1], by linarith [hx.2]⟩ with e' | e'
        · exact hin ⟨by linarith, by linarith⟩
        · exact hin ⟨by linarith, by linarith⟩
    refine ⟨?_, fun _ => hband⟩
    rintro (hy | ⟨p, hp, rfl⟩)
    · obtain ⟨p, ⟨hp, hpx⟩, rfl⟩ := hCcore y hy hj
      exact hband p hp rfl ⟨by linarith [hpx.1], by linarith [hpx.2]⟩
    · exact hband p (hKbox hp) rfl hp.2
  have hev : ∀ j y, 0 ≤ P.height y → 0 ≤ F.core j y → φ₁ y = 1 → φ₁ =ᶠ[𝓝 y] φ :=
    fun j y h0 hj h1 => eventually_of_mem (hC'.isOpen_compl.mem_nhds (key j y h0 hj h1).1)
      fun z hz => congrArg φ (hΦfix 1 z hz)
  have hsec := fun j => (h.sectioned j).of_eventuallyEq hφ₁.contMDiff.continuous (hev j)
  -- a level of the band is no section any more
  have hlt : (P.height '' {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x ∧ φ₁ x = 1}).ncard <
      (P.height '' {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x ∧ φ x = 1}).ncard := by
    obtain ⟨-, -, -, -, T, -, hiff, -⟩ := h.sectioned i
    have hva : (v, a) ∈ fingerBox := hbox (hv1.le.trans (by norm_num)) ⟨by linarith, by linarith⟩
    have ha0 : 0 ≤ a := (he.levels ha).1.le
    have hsub : {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x ∧ φ₁ x = 1} ⊆
        {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x ∧ φ x = 1} := fun y ⟨h0, hi, h1⟩ =>
      ⟨h0, hi, (hev i y h0 hi h1).eq_of_nhds.symm.trans h1⟩
    refine ncard_lt_ncard ((ssubset_iff_of_subset (image_mono hsub)).2 ⟨P.height (e (v, a)),
      mem_image_of_mem _ ⟨((he.isLevelChart.pos_iff _ (he.box_subset hva)).2 (he.levels ha).1).le,
        (he.core_iff _ hva ha0).1.2 hv1.le, (he.sheet_iff _ hva ha0).2 ha⟩, ?_⟩)
      (T.finite_toSet.subset (by
        rintro _ ⟨x, ⟨h0, hi, h1⟩, rfl⟩
        exact (hiff x h0 hi).1 h1))
    rintro ⟨y, ⟨h0, hi, h1⟩, hya⟩
    have h1' : φ y = 1 := (hev i y h0 hi h1).eq_of_nhds.symm.trans h1
    obtain ⟨p, hp, rfl⟩ := he.sections_subset y h0 hi h1'
    have hp0 : 0 ≤ p.2 := h0.lt_or_eq.elim
      (fun h => ((he.isLevelChart.pos_iff _ (he.box_subset hp)).1 h).le)
      fun h => ((he.isLevelChart.eq_zero_iff _ (he.box_subset hp)).1 h.symm).ge
    have hpa : p.2 = a := he.height_inj _ hp _ hva ((he.core_iff p hp hp0).1.1 hi) hv1.le
      ((he.sheet_iff _ hp hp0).1 h1') ha hya
    exact (key i _ h0 hi h1).2 rfl p hp rfl ⟨by linarith, by linarith⟩
  obtain ⟨F', hF', -, hcr, hcount⟩ := exists_isCrossed hφ₁ fun j => (hsec j).1
  exact ⟨φ₁, F', ⟨hφ₁, hm₁, fun x hx => (hedge₁ x hx).eq_of_nhds, hθ, .inr hfree₁, hχ.le⟩, hF',
    hcr, hcount.trans_lt (Finset.sum_lt_sum (fun j _ => (hsec j).2) ⟨i, Finset.mem_univ i, hlt⟩)⟩

end Canon.Sutured.Frame.IsFingerChart

end
