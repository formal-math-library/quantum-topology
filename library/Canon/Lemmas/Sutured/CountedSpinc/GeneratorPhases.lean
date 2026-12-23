/-
Complex functions about the points of two generators and the rotation between them.
-/
import Canon.Lemmas.Sutured.CountedSpinc.GeneratorField
import Canon.Lemmas.Sutured.CountedSpinc.Readout

/-!
# The phases of two generators

Let `A` have its zeros at the points of one of two generators alone, positive at the first and
negative at the second.  With coordinates at the points of both, `A` makes functions with
positive zeros for each generator, and the rotation by its conjugate and the difference of the
bumps takes the bubbles of the first to those of the second.

## Main result

* `Sutured.CountedSpinc.exists_generatorPhases`.
-/

open Set Filter Topology Function ComplexConjugate
open scoped Manifold

noncomputable section

namespace Sutured.CountedSpinc

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {p q : Fin d → S}
  {U : S → Set S} {b : S → S → ℝ}

private theorem discSum_eq_zero (hdisc : ∀ k, IsDisc (p k) (U (p k)) (b (p k))) {w : S}
    (h : ∀ k, w ∉ U (p k)) : discSum b p w = 0 :=
  Finset.sum_eq_zero fun k _ =>
    image_eq_zero_of_notMem_tsupport fun hk => h k ((hdisc k).tsupport_subset hk)

private theorem bubble_zero (a : ℂ) : bubble a 0 = (1, 0) := by simp [bubble]

/-- **The phases of two generators.** -/
theorem exists_generatorPhases (hp : Injective p) (hq : Injective q)
    (hpq : ∀ k l, p k = q l → k = l)
    (hdisc : ∀ z ∈ range p ∪ range q, IsDisc z (U z) (b z))
    (hUd : ∀ z ∈ range p ∪ range q, ∀ z' ∈ range p ∪ range q, ∀ w, w ∈ U z → w ∈ U z' → z = z')
    {T ε : ℝ} (hεT : ε < T + 1) {A : ℝ × S → ℂ} (hAc : Continuous A)
    (hA0 : ∀ t z, A (t, z) = 0 ↔ ∃ k, p k ≠ q k ∧ (z = p k ∨ z = q k))
    (hAd : ∀ k t, p k ≠ q k → ε < |t| →
      (∃ L : ℂ →L[ℝ] ℂ, 0 < L.det ∧ HasFDerivAt
        (fun u : ℝ × ℂ => A (u.1, (chartAt ℂ (p k)).symm u.2))
        (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, chartAt ℂ (p k) (p k))) ∧
      ∃ L : ℂ →L[ℝ] ℂ, L.det < 0 ∧ HasFDerivAt
        (fun u : ℝ × ℂ => A (u.1, (chartAt ℂ (q k)).symm u.2))
        (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, chartAt ℂ (q k) (q k))) :
    ∃ aX aY : ℝ × S → ℂ,
      ((∀ k, ContinuousOn aX (univ ×ˢ U (p k))) ∧
        (∀ k, ∀ t, ∀ w ∈ U (p k), aX (t, w) = 0 → w = p k) ∧
        ∀ k, ∀ t : ℝ, |t| = T + 1 → aX (t, p k) = 0 ∧ ∃ L : ℂ →L[ℝ] ℂ, 0 < L.det ∧
          HasFDerivAt (fun u : ℝ × ℂ => aX (u.1, (chartAt ℂ (p k)).symm u.2))
            (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, chartAt ℂ (p k) (p k))) ∧
      ((∀ k, ContinuousOn aY (univ ×ˢ U (q k))) ∧
        (∀ k, ∀ t, ∀ w ∈ U (q k), aY (t, w) = 0 → w = q k) ∧
        ∀ k, ∀ t : ℝ, |t| = T + 1 → aY (t, q k) = 0 ∧ ∃ L : ℂ →L[ℝ] ℂ, 0 < L.det ∧
          HasFDerivAt (fun u : ℝ × ℂ => aY (u.1, (chartAt ℂ (q k)).symm u.2))
            (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, chartAt ℂ (q k) (q k))) ∧
      ∀ t w, |t| ≤ T →
        (conj (A (t, w)) ≠ 0 ∨ discSum b q w - discSum b p w ≠ 0) ∧
        turn (conj (A (t, w)), ((discSum b q w - discSum b p w : ℝ) : ℂ))
            (bubbleField (window T t) (aX (t, w)) (discSum b p w)) =
          bubbleField (window T t) (aY (t, w)) (discSum b q w) := by
  classical
  have hdp : ∀ k, IsDisc (p k) (U (p k)) (b (p k)) := fun k => hdisc _ (Or.inl ⟨k, rfl⟩)
  have hdq : ∀ k, IsDisc (q k) (U (q k)) (b (q k)) := fun k => hdisc _ (Or.inr ⟨k, rfl⟩)
  have hUp : ∀ k l, k ≠ l → Disjoint (U (p k)) (U (p l)) := fun k l hkl => disjoint_left.2
    fun w h1 h2 => hkl (hp (hUd _ (Or.inl ⟨k, rfl⟩) _ (Or.inl ⟨l, rfl⟩) w h1 h2))
  have hUq : ∀ k l, k ≠ l → Disjoint (U (q k)) (U (q l)) := fun k l hkl => disjoint_left.2
    fun w h1 h2 => hkl (hq (hUd _ (Or.inr ⟨k, rfl⟩) _ (Or.inr ⟨l, rfl⟩) w h1 h2))
  set z₀ : S → S → ℂ := fun z w => chartAt ℂ z w - chartAt ℂ z z with hz₀
  set cl : ℝ → ℝ := fun t => max (-T) (min T t) with hcl
  set c : ℝ × S → ℂ := fun y =>
    (conj (A (cl y.1, y.2)) / (‖conj (A (cl y.1, y.2))‖ : ℂ)) ^ 2 with hc
  set aX : ℝ × S → ℂ := fun y => if h : ∃ k, p k = q k ∧ y.2 ∈ U (p k) then
    z₀ (p h.choose) y.2 else A y with haX
  set aY : ℝ × S → ℂ := fun y => if h : ∃ k, p k = q k ∧ y.2 ∈ U (p k) then
    c y * z₀ (p h.choose) y.2 else conj (A y) with haY
  have hshared : ∀ k, p k = q k → ∀ t, ∀ w ∈ U (p k),
      aX (t, w) = z₀ (p k) w ∧ aY (t, w) = c (t, w) * z₀ (p k) w := fun k hk t w hw => by
    have h : ∃ l, p l = q l ∧ w ∈ U (p l) := ⟨k, hk, hw⟩
    have e : p h.choose = p k := hUd _ (Or.inl ⟨_, rfl⟩) _ (Or.inl ⟨k, rfl⟩) w h.choose_spec.2 hw
    simp only [haX, haY, dif_pos h, e, and_self]
  have hother : ∀ k, p k ≠ q k → ∀ t w, w ∈ U (p k) ∨ w ∈ U (q k) →
      aX (t, w) = A (t, w) ∧ aY (t, w) = conj (A (t, w)) := fun k hk t w hw => by
    have h : ¬∃ l, p l = q l ∧ w ∈ U (p l) := by
      rintro ⟨l, hl, hwl⟩
      rcases hw with hw | hw
      · exact hk (by rwa [← hp (hUd _ (Or.inl ⟨l, rfl⟩) _ (Or.inl ⟨k, rfl⟩) w hwl hw)])
      · have e := hUd _ (Or.inl ⟨l, rfl⟩) _ (Or.inr ⟨k, rfl⟩) w hwl hw
        exact hk (by rwa [← hpq l k e])
    simp only [haX, haY, dif_neg h, and_self]
  have hAne : ∀ k, p k = q k → ∀ t, ∀ w ∈ U (p k), A (t, w) ≠ 0 := fun k hk t w hw h0 => by
    obtain ⟨l, hl, rfl | rfl⟩ := (hA0 t w).1 h0
    · exact hl (by rw [hp (hUd _ (Or.inl ⟨l, rfl⟩) _ (Or.inl ⟨k, rfl⟩) _ (hdp l).mem hw)]; exact hk)
    · have e := hpq _ _ (hUd _ (Or.inl ⟨k, rfl⟩) _ (Or.inr ⟨l, rfl⟩) _ hw (hdq l).mem)
      exact hl (e ▸ hk)
  have hzero : ∀ z ∈ range p ∪ range q, ∀ t, ∀ w ∈ U z, A (t, w) = 0 → w = z :=
    fun z hz t w hw h0 => by
      obtain ⟨l, -, rfl | rfl⟩ := (hA0 t w).1 h0
      exacts [hUd _ (Or.inl ⟨l, rfl⟩) _ hz _ (hdp l).mem hw,
        hUd _ (Or.inr ⟨l, rfl⟩) _ hz _ (hdq l).mem hw]
  have hc0 : ∀ k, p k = q k → ∀ t, ∀ w ∈ U (p k), c (t, w) ≠ 0 := fun k hk t w hw => by
    simp [hc, hAne k hk (cl t) w hw]
  have hclc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hcc : ∀ k, p k = q k → ContinuousOn c (univ ×ˢ U (p k)) := fun k hk => by
    have h1 : Continuous fun y : ℝ × S => conj (A (cl y.1, y.2)) :=
      Complex.continuous_conj.comp (hAc.comp ((hclc.comp continuous_fst).prodMk continuous_snd))
    exact (h1.continuousOn.div (Complex.continuous_ofReal.comp h1.norm).continuousOn
      fun y hy => by simp [hAne k hk (cl y.1) y.2 hy.2]).pow 2
  have hzc : ∀ k, ContinuousOn (fun y : ℝ × S => z₀ (p k) y.2) (univ ×ˢ U (p k)) := fun k =>
    (((chartAt ℂ (p k)).continuousOn.mono (hdp k).subset_source).comp continuous_snd.continuousOn
      fun y hy => hy.2).sub continuousOn_const
  have hz₀0 : ∀ k, ∀ w ∈ U (p k), z₀ (p k) w = 0 → w = p k := fun k w hw h0 =>
    (chartAt ℂ (p k)).injOn ((hdp k).subset_source hw) (mem_chart_source ℂ _) (sub_eq_zero.1 h0)
  have hev : ∀ z ∈ range p ∪ range q, ∀ t : ℝ, ∀ᶠ u in 𝓝 (t, chartAt ℂ z z),
      (chartAt ℂ z).symm u.2 ∈ U z ∧ u.2 ∈ (chartAt ℂ z).target := fun z hz t => by
    have h1 := (hdisc z hz)
    exact (continuous_snd.tendsto (t, chartAt ℂ z z)).eventually
      ((((chartAt ℂ z).tendsto_symm (mem_chart_source ℂ _)).eventually
        (h1.isOpen.mem_nhds h1.mem)).and
        ((chartAt ℂ z).open_target.mem_nhds (mem_chart_target ℂ _)))
  have hd0 : ∀ k (t : ℝ), HasFDerivAt
      (fun u : ℝ × ℂ => z₀ (p k) ((chartAt ℂ (p k)).symm u.2))
      ((ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
      (t, chartAt ℂ (p k) (p k)) := fun k t => by
    refine ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)).sub_const
      (chartAt ℂ (p k) (p k))).congr_of_eventuallyEq ?_
    filter_upwards [hev _ (Or.inl ⟨k, rfl⟩) t] with u hu
    simp only [hz₀, (chartAt ℂ (p k)).right_inv hu.2]
  refine ⟨aX, aY, ⟨fun k => ?_, fun k t w hw h0 => ?_, fun k t ht => ?_⟩,
    ⟨fun k => ?_, fun k t w hw h0 => ?_, fun k t ht => ?_⟩, fun t w ht => ?_⟩
  · by_cases hk : p k = q k
    · exact (hzc k).congr fun y hy => (hshared k hk y.1 y.2 hy.2).1
    · exact hAc.continuousOn.congr fun y hy => (hother k hk y.1 y.2 (Or.inl hy.2)).1
  · by_cases hk : p k = q k
    · exact hz₀0 k w hw ((hshared k hk t w hw).1 ▸ h0)
    · exact hzero _ (Or.inl ⟨k, rfl⟩) t w hw ((hother k hk t w (Or.inl hw)).1 ▸ h0)
  · by_cases hk : p k = q k
    · refine ⟨((hshared k hk t _ (hdp k).mem).1).trans (by simp [hz₀]),
        ContinuousLinearMap.id ℝ ℂ, by rw [det_eq_area]; simp, (hd0 k t).congr_of_eventuallyEq ?_⟩
      filter_upwards [hev _ (Or.inl ⟨k, rfl⟩) t] with u hu
      exact (hshared k hk u.1 _ hu.1).1
    · obtain ⟨L, hL, hd⟩ := (hAd k t hk (ht ▸ hεT)).1
      refine ⟨((hother k hk t _ (Or.inl (hdp k).mem)).1).trans ((hA0 _ _).2 ⟨k, hk, Or.inl rfl⟩),
        L, hL, hd.congr_of_eventuallyEq ?_⟩
      filter_upwards [hev _ (Or.inl ⟨k, rfl⟩) t] with u hu
      exact (hother k hk u.1 _ (Or.inl hu.1)).1
  · by_cases hk : p k = q k
    · rw [← hk]
      exact ((hcc k hk).mul (hzc k)).congr fun y hy => (hshared k hk y.1 y.2 hy.2).2
    · exact (Complex.continuous_conj.comp hAc).continuousOn.congr
        fun y hy => (hother k hk y.1 y.2 (Or.inr hy.2)).2
  · by_cases hk : p k = q k
    · rw [← hk] at hw ⊢
      rw [(hshared k hk t w hw).2, mul_eq_zero] at h0
      exact hz₀0 k w hw (h0.resolve_left (hc0 k hk t w hw))
    · rw [(hother k hk t w (Or.inr hw)).2, map_eq_zero] at h0
      exact hzero _ (Or.inr ⟨k, rfl⟩) t w hw h0
  · by_cases hk : p k = q k
    · rw [← hk]
      refine ⟨((hshared k hk t _ (hdp k).mem).2).trans (by simp [hz₀]), ?_⟩
      set φ := chartAt ℂ (p k)
      set F : ℝ × ℂ → ℂ →L[ℝ] ℂ := fun u => ContinuousLinearMap.mul ℝ ℂ (c (u.1, φ.symm u.2))
      have hsymm : φ.symm (φ (p k)) = p k := φ.left_inv (mem_chart_source ℂ _)
      have hF : ContinuousAt F (t, φ (p k)) := by
        refine (ContinuousLinearMap.mul ℝ ℂ).continuous.continuousAt.comp ?_
        refine ContinuousAt.comp_of_eq ((hcc k hk).continuousAt
          ((isOpen_univ.prod (hdp k).isOpen).mem_nhds ⟨mem_univ _, (hdp k).mem⟩))
          (continuousAt_fst.prodMk ((φ.continuousAt_symm (mem_chart_target ℂ _)).comp_of_eq
            continuousAt_snd rfl)) (y := (t, p k)) (by simp [hsymm])
      refine ⟨F (t, φ (p k)), ?_, ((hasFDerivAt_clm_apply_zero hF (hd0 k t)
        (show z₀ (p k) (φ.symm (φ (p k))) = 0 by rw [hsymm]; simp [hz₀])).congr_of_eventuallyEq ?_).congr_fderiv (by ext <;> simp)⟩
      · have := Complex.normSq_pos.2 (hc0 k hk t (p k) (hdp k).mem)
        rw [Complex.normSq_apply] at this
        rw [det_eq_area]
        simp only [F, hsymm, ContinuousLinearMap.mul_apply', mul_one, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_sub]
        linarith
      · filter_upwards [hev _ (Or.inl ⟨k, rfl⟩) t] with u hu
        exact (hshared k hk u.1 _ hu.1).2
    · obtain ⟨L, hL, hd⟩ := (hAd k t hk (ht ▸ hεT)).2
      refine ⟨((hother k hk t _ (Or.inr (hdq k).mem)).2).trans
        (by rw [(hA0 _ _).2 ⟨k, hk, Or.inr rfl⟩, map_zero]),
        Complex.conjCLE.toContinuousLinearMap.comp L, ?_,
        (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp _ hd).congr_of_eventuallyEq ?_⟩
      · rw [det_eq_area] at hL ⊢
        simp
        linarith
      · filter_upwards [hev _ (Or.inr ⟨k, rfl⟩) t] with u hu
        exact (hother k hk u.1 _ (Or.inr hu.1)).2
  · have hw1 : window T t = 1 := window_of_abs_le ht
    have hb1 : ∀ a e, bubbleField 1 a e = bubble a e := fun a e => by simp [bubbleField]
    rw [hw1, hb1, hb1]
    by_cases hP : ∃ k, w ∈ U (p k)
    · obtain ⟨k, hw⟩ := hP
      by_cases hk : p k = q k
      · have hα : conj (A (t, w)) ≠ 0 := by simpa using hAne k hk t w hw
        have hsum : discSum b q w = discSum b p w := by
          rw [discSum_of_mem hdp hUp hw, discSum_of_mem hdq hUq (hk ▸ hw : w ∈ U (q k)), hk]
        refine ⟨Or.inl hα, ?_⟩
        have hclt : cl t = t := by
          simp only [hcl, min_eq_right (abs_le.1 ht).2, max_eq_right (abs_le.1 ht).1]
        rw [hsum, sub_self, Complex.ofReal_zero, turn_bubble_of_snd_eq_zero hα,
          (hshared k hk t w hw).1, (hshared k hk t w hw).2]
        simp only [hc, hclt]
      · have hq0 : discSum b q w = 0 := discSum_eq_zero hdq fun l hl => by
          have e := hUd _ (Or.inl ⟨k, rfl⟩) _ (Or.inr ⟨l, rfl⟩) w hw hl
          exact hk (e.trans (congrArg q (hpq k l e).symm))
        have hne : A (t, w) ≠ 0 ∨ discSum b p w ≠ 0 := by
          by_cases h0 : A (t, w) = 0
          · right
            rw [discSum_of_mem hdp hUp hw, hzero _ (Or.inl ⟨k, rfl⟩) t w hw h0,
              (hdp k).eventually_one.self_of_nhds]
            exact one_ne_zero
          · exact Or.inl h0
        refine ⟨hne.imp (fun h => by simpa using h) (fun h => by simpa [hq0] using h), ?_⟩
        rw [hq0, zero_sub, Complex.ofReal_neg, (hother k hk t w (Or.inl hw)).1,
          turn_conj_bubble hne, bubble_zero]
    simp only [not_exists] at hP
    rw [discSum_eq_zero hdp hP, sub_zero, bubble_zero]
    by_cases hQ : ∃ k, w ∈ U (q k)
    · obtain ⟨k, hw⟩ := hQ
      have hk : p k ≠ q k := fun e => hP k (e ▸ hw)
      have hne : conj (A (t, w)) ≠ 0 ∨ discSum b q w ≠ 0 := by
        by_cases h0 : A (t, w) = 0
        · right
          rw [discSum_of_mem hdq hUq hw, hzero _ (Or.inr ⟨k, rfl⟩) t w hw h0,
            (hdq k).eventually_one.self_of_nhds]
          exact one_ne_zero
        · exact Or.inl (by simpa using h0)
      exact ⟨hne, by rw [turn_north hne, (hother k hk t w (Or.inr hw)).2]⟩
    simp only [not_exists] at hQ
    have hα : conj (A (t, w)) ≠ 0 := by
      intro h0
      rw [map_eq_zero] at h0
      obtain ⟨l, -, rfl | rfl⟩ := (hA0 t w).1 h0
      exacts [hP l (hdp l).mem, hQ l (hdq l).mem]
    rw [discSum_eq_zero hdq hQ]
    exact ⟨Or.inl hα, by rw [turn_north (Or.inl hα), bubble_zero, bubble_zero]⟩

end Sutured.CountedSpinc
