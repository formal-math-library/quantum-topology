/-
A periodic curve that crosses a strip in arcs is made vertical around the strip.
-/
import Canon.Lemmas.Sutured.VerticalArcs.FirstArc
import Canon.Lemmas.Sutured.VerticalArcs.GapArc

/-!
# Straightening systems of arcs

Finitely many disjoint arcs across the strip are made vertical one after the other, each in the
gap between those already vertical.  If they are what a closed periodic set has in the strip, and
near their ends the set is the arcs carried on, a further motion makes the set vertical on a
neighbourhood of the strip, which is stretched to the heights up to three.

## Main definitions

* `Sutured.IsStripSystem u`

## Main results

* `Sutured.IsStripSystem.exists_motion_straight`
* `Sutured.exists_stripMotion_vertical`
-/

open Complex Set Filter Function
open scoped Real ContDiff Topology

noncomputable section

namespace Sutured

variable {ι : Type*}

/-- Disjoint arcs across the strip, also from each other's translates by turns. -/
structure IsStripSystem (u : ι → ℝ → ℂ) : Prop where
  arc : ∀ i, IsStripArc (u i)
  disjoint : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : ℤ,
    u i s = u j t + k * (2 * π : ℝ) → i = j

namespace IsStripSystem

variable {u : ι → ℝ → ℂ}

/-- A strip motion carries systems to systems. -/
theorem map (h : IsStripSystem u) {G : ℝ → ℂ → ℂ} (hG : IsStripMotion G) (τ : ℝ) :
    IsStripSystem fun i => G τ ∘ u i :=
  ⟨fun i => (h.arc i).map hG τ, fun i j s hs t ht k e => by
    rw [comp_apply, comp_apply, ← hG.periodic_int] at e
    exact h.disjoint i j s hs t ht k ((hG.bijective τ).1 e)⟩

/-- An arc that is not straight lies in a gap between those that are. -/
private theorem exists_gap (h : IsStripSystem u) {T : Finset ι} (hT : T.Nonempty)
    (hstr : ∀ i ∈ T, IsStraightArc (u i)) {j : ι} (hj : j ∉ T) :
    ∃ α β : ℝ, β ≤ α + 2 * π ∧ (∀ s ∈ Icc (0 : ℝ) 1, (u j s).re ∈ Ioo α β) ∧
      ∀ i ∈ T, ∀ k : ℤ, (u i 0).re + k * (2 * π) ∉ Ioo α β := by
  have hp : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have havoid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i ∈ T, ∀ k : ℤ, (u j s).re ≠ (u i 0).re + k * (2 * π) := by
    intro s hs i hi k hk
    obtain ⟨t, ht, hte⟩ : u j s - k * (2 * π : ℝ) ∈ u i '' Icc 0 1 := by
      rw [(h.arc i).image_eq (hstr i hi)]
      exact ⟨by simp [hk], by simpa using (h.arc j).abs_im_le hs⟩
    exact hj (h.disjoint j i s hs t ht k (by rw [hte]; ring) ▸ hi)
  set x := (u j 0).re
  set m : ι → ℝ := fun i => (u i 0).re + ⌊(x - (u i 0).re) / (2 * π)⌋ * (2 * π) with hm
  have hlt : ∀ i ∈ T, m i < x ∧ x < m i + 2 * π := fun i hi => by
    have h1 := Int.floor_le ((x - (u i 0).re) / (2 * π))
    have h2 := Int.lt_floor_add_one ((x - (u i 0).re) / (2 * π))
    rw [le_div_iff₀ hp] at h1
    rw [div_lt_iff₀ hp] at h2
    exact ⟨lt_of_le_of_ne (by simp only [hm]; linarith)
      (havoid 0 (left_mem_Icc.2 zero_le_one) i hi _).symm, by simp only [hm]; linarith⟩
  obtain ⟨i₀, hi₀, hmax⟩ := T.exists_max_image m hT
  obtain ⟨i₁, hi₁, hmin⟩ := T.exists_min_image m hT
  have hgap : ∀ i ∈ T, ∀ k : ℤ, (u i 0).re + k * (2 * π) ∉ Ioo (m i₀) (m i₁ + 2 * π) := by
    intro i hi k hk
    have h1 := hmax i hi
    have h2 := hmin i hi
    have hk1 : ((⌊(x - (u i 0).re) / (2 * π)⌋ : ℤ) : ℝ) < k := by
      refine lt_of_mul_lt_mul_right ?_ hp.le
      simp only [hm] at h1
      linarith [hk.1]
    have hk2 : (k : ℝ) < ((⌊(x - (u i 0).re) / (2 * π)⌋ + 1 : ℤ) : ℝ) := by
      refine lt_of_mul_lt_mul_right ?_ hp.le
      simp only [hm] at h2
      push_cast
      linarith [hk.2]
    have hk1' : ⌊(x - (u i 0).re) / (2 * π)⌋ < k := by exact_mod_cast hk1
    have hk2' : k < ⌊(x - (u i 0).re) / (2 * π)⌋ + 1 := by exact_mod_cast hk2
    omega
  refine ⟨m i₀, m i₁ + 2 * π, by linarith [hmin i₀ hi₀], fun s hs => ?_, hgap⟩
  have hc : ContinuousOn (fun s => (u j s).re) (Icc 0 1) :=
    continuous_re.comp_continuousOn (h.arc j).continuousOn
  have hI := (isPreconnected_Icc.image _ hc).ordConnected
  refine ⟨not_le.1 fun hle => ?_, not_le.1 fun hle => ?_⟩
  · obtain ⟨r, hr, hre⟩ := hI.out ⟨s, hs, rfl⟩ ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
      ⟨hle, (hlt i₀ hi₀).1.le⟩
    exact havoid r hr i₀ hi₀ _ hre
  · obtain ⟨r, hr, hre⟩ := hI.out ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ ⟨s, hs, rfl⟩
      ⟨(hlt i₁ hi₁).2.le, hle⟩
    refine havoid r hr i₁ hi₁ (⌊(x - (u i₁ 0).re) / (2 * π)⌋ + 1) ?_
    simp only [hm] at hre
    push_cast
    linarith

/-- Finitely many disjoint arcs are made straight by one strip motion. -/
theorem exists_motion_straight [Finite ι] (h : IsStripSystem u) :
    ∃ G, IsStripMotion G ∧ ∀ i, IsStraightArc (G 1 ∘ u i) := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ T : Finset ι, ∃ G, IsStripMotion G ∧ ∀ i ∈ T, IsStraightArc (G 1 ∘ u i) by
    obtain ⟨G, hG, hs⟩ := H Finset.univ
    exact ⟨G, hG, fun i => hs i (Finset.mem_univ i)⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨_, .refl, by simp⟩
  | @insert j T hj ih =>
    obtain ⟨G, hG, hs⟩ := ih
    have hv := h.map hG 1
    rcases T.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨F, hF, hFs⟩ := (hv.arc j).exists_motion_straight_first
      exact ⟨_, hF.comp hG, by simpa [comp_def] using hFs⟩
    obtain ⟨α, β, hb, hα, hout⟩ := hv.exists_gap hne hs hj
    obtain ⟨F, hF, hfix, hFs⟩ := (hv.arc j).exists_motion_straight_gap hb hα
    refine ⟨_, hF.comp hG, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hFs
    have hrest : ∀ s ∈ Icc (0 : ℝ) 1, F 1 (G 1 (u i s)) = G 1 (u i s) := fun s hs' =>
      hfix 1 _ fun k => by
        rw [show (G 1 (u i s)).re = ((G 1 ∘ u i) 0).re from hs i hi s hs']
        exact hout i hi k
    intro s hs'
    show (F 1 (G 1 (u i s))).re = (F 1 (G 1 (u i 0))).re
    rw [hrest s hs', hrest 0 (left_mem_Icc.2 zero_le_one)]
    exact hs i hi s hs'

end IsStripSystem

/-- Vertical around the strip: the curve of a straight arc is a graph over the height there. -/
private theorem exists_graph_of_straight {v : ℝ → ℂ} (hv : IsStripArc v)
    (hstr : IsStraightArc v) {Γ : Set ℂ}
    (hin : ∀ p ∈ ({0, 1} : Set ℝ), ∀ᶠ s in 𝓝 p, v s ∈ Γ)
    (hseg : v '' Icc 0 1 ⊆ Γ)
    (hnear : ∀ p ∈ ({0, 1} : Set ℝ), ∀ V ∈ 𝓝 p, ∀ᶠ z in 𝓝 (v p), z ∈ Γ → z ∈ v '' V) :
    ∃ (η : ℝ) (g : ℝ → ℝ), 0 < η ∧ ContDiffOn ℝ ∞ g (Ioo (-(1 + η)) (1 + η)) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, g t = (v 0).re) ∧
      (∀ t ∈ Ioo (-(1 + η)) (1 + η), (g t : ℂ) + t * I ∈ Γ) ∧
      ∀ p ∈ ({0, 1} : Set ℝ), ∀ᶠ z in 𝓝 (v p), z ∈ Γ → z.re = g z.im := by
  set a := (v 0).re
  obtain ⟨U, hU, hsub, hvs⟩ := hv.smooth
  -- the curve is a graph near either end
  have hend : ∀ p ∈ ({0, 1} : Set ℝ), ∃ (γ : ℝ → ℝ) (r : ℝ), 0 < r ∧
      ContDiffOn ℝ ∞ γ (Ioo ((v p).im - r) ((v p).im + r)) ∧
      (∀ t ∈ Ioo ((v p).im - r) ((v p).im + r), ((γ t : ℂ) + t * I ∈ Γ) ∧
        (|t| ≤ 1 → γ t = a)) ∧
      ∀ᶠ z in 𝓝 (v p), z ∈ Γ → z.re = γ z.im := by
    intro p hp
    have hpI : p ∈ Icc (0 : ℝ) 1 := by rcases hp with rfl | rfl <;> simp
    have htr : (deriv v p).im ≠ 0 := by
      rcases hp with rfl | rfl
      exacts [hv.transverse_zero, hv.transverse_one]
    set e := (v p).im with he
    obtain ⟨f, W, hW, hW0, hf, hf0, hev⟩ := Port.PlaneCurves.exists_graph_of_transverse
      (u := fun t => v t - e * I) hU (hsub hpI) (hvs.sub contDiffOn_const) (by simp [he]) (by
        rw [deriv_sub_const]
        exact htr)
    have hev' : ∀ᶠ s in 𝓝 p, (v s).re = f ((v s).im - e) ∧ v s ∈ Γ := by
      filter_upwards [hev, hin p hp] with s hs hsΓ
      exact ⟨by simpa using congrArg Complex.re hs, hsΓ⟩
    obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 hev'
    -- heights near `e` are taken near `p`
    have hh : HasStrictDerivAt (fun s => (v s).im) (deriv v p).im p := by
      have h1 : ContDiffAt ℝ ∞ (fun s => (v s).im) p :=
        imCLM.contDiff.contDiffAt.comp p (hv.contDiffAt hpI)
      exact h1.hasStrictDerivAt' (imCLM.hasFDerivAt.comp_hasDerivAt p (hv.hasDerivAt hpI))
        (by simp)
    have hW' : (fun t => t - e) ⁻¹' W ∈ 𝓝 e :=
      (hW.preimage (by fun_prop)).mem_nhds (show e - e ∈ W by rw [sub_self]; exact hW0)
    have himg : (fun s => (v s).im) '' Metric.ball p d ∈ 𝓝 e := by
      rw [he, ← hh.map_nhds_eq htr]
      exact image_mem_map (Metric.ball_mem_nhds p hd)
    have hgr : ∀ᶠ z in 𝓝 (v p), z ∈ Γ → z.re = f (z.im - e) := by
      filter_upwards [hnear p hp _ (Metric.ball_mem_nhds p hd)] with z hz hzΓ
      obtain ⟨s, hs, rfl⟩ := hz hzΓ
      exact (hball hs).1
    -- the points of the segment near the end lie on the graph
    have hline : ∀ᶠ t in 𝓝 e, |t| ≤ 1 → f (t - e) = a := by
      have hc : Continuous fun t : ℝ => (a : ℂ) + t * I := by fun_prop
      have he' : (a : ℂ) + e * I = v p :=
        Complex.ext (by simpa using (hstr p hpI).symm) (by simp [he])
      filter_upwards [(hc.tendsto' e _ he').eventually hgr] with t ht ht1
      have hmem : (a : ℂ) + t * I ∈ v '' Icc 0 1 := by
        rw [hv.image_eq hstr]
        exact ⟨by simp [a], by simpa using ht1⟩
      simpa using (ht (hseg hmem)).symm
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hW' himg) hline)
    refine ⟨fun t => f (t - e), r, hr, hf.comp (contDiff_id.sub contDiff_const).contDiffOn
      fun t ht => (hrsub (by rwa [Real.ball_eq_Ioo])).1.1, fun t ht => ?_, hgr⟩
    obtain ⟨⟨-, s, hs, hst⟩, hsegt⟩ := hrsub (by rwa [Real.ball_eq_Ioo])
    obtain ⟨h1, h2⟩ := hball hs
    simp only at hst
    rw [hst] at h1
    refine ⟨?_, hsegt⟩
    show ((f (t - e) : ℝ) : ℂ) + t * I ∈ Γ
    rwa [← h1, show ((v s).re : ℂ) + t * I = v s from Complex.ext (by simp) (by simp [hst])]
  obtain ⟨γ₀, r₀, hr₀, hγ₀, hin₀, hnear₀⟩ := hend 0 (by simp)
  obtain ⟨γ₁, r₁, hr₁, hγ₁, hin₁, hnear₁⟩ := hend 1 (by simp)
  rw [hv.im_zero] at hγ₀ hin₀
  rw [hv.im_one] at hγ₁ hin₁
  set η := min (min r₀ r₁) 1
  have hη₀ : η ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hη₁ : η ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hη1 : η ≤ 1 := min_le_right _ _
  set g : ℝ → ℝ := fun t => if t ≤ -1 then γ₀ t else if t < 1 then a else γ₁ t with hg
  have hgl : ∀ t ∈ Ioo (-1 - η) (-1 + η), g t = γ₀ t := fun t ht => by
    rcases le_or_gt t (-1) with h | h
    · simp [hg, h]
    · rw [hg]
      simp only [not_le.2 h, if_false, if_pos (show t < 1 by linarith [ht.2])]
      exact ((hin₀ t ⟨by linarith, by linarith [ht.2]⟩).2
        (abs_le.2 ⟨h.le, by linarith [ht.2]⟩)).symm
  have hgr' : ∀ t ∈ Ioo (1 - η) (1 + η), g t = γ₁ t := fun t ht => by
    rcases lt_or_ge t 1 with h | h
    · rw [hg]
      simp only [not_le.2 (show (-1 : ℝ) < t by linarith [ht.1]), if_false, if_pos h]
      exact ((hin₁ t ⟨by linarith [ht.1], by linarith⟩).2
        (abs_le.2 ⟨by linarith [ht.1], h.le⟩)).symm
    · simp [hg, not_le.2 (show (-1 : ℝ) < t by linarith), not_lt.2 h]
  have hgm : ∀ t ∈ Ioo (-1 : ℝ) 1, g t = a := fun t ht => by simp [hg, not_le.2 ht.1, ht.2]
  have hcases : ∀ t ∈ Ioo (-(1 + η)) (1 + η),
      t ∈ Ioo (-1 - η) (-1 + η) ∨ t ∈ Ioo (1 - η) (1 + η) ∨ t ∈ Ioo (-1 : ℝ) 1 := fun t ht => by
    rcases le_or_gt t (-1) with h | h
    · exact .inl ⟨by linarith [ht.1], by linarith [lt_min (lt_min hr₀ hr₁) one_pos]⟩
    rcases lt_or_ge t 1 with h' | h'
    · exact .inr (.inr ⟨h, h'⟩)
    · exact .inr (.inl ⟨by linarith [lt_min (lt_min hr₀ hr₁) one_pos], ht.2⟩)
  refine ⟨η, g, lt_min (lt_min hr₀ hr₁) one_pos, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    ?_⟩
  · refine ContDiffAt.contDiffWithinAt ?_
    rcases hcases t ht with h | h | h
    · refine (hγ₀.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [h.1], by linarith [h.2]⟩))
        |>.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds h] with s hs using hgl s hs
    · refine (hγ₁.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [h.1], by linarith [h.2]⟩))
        |>.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds h] with s hs using hgr' s hs
    · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => a) ?_
      filter_upwards [isOpen_Ioo.mem_nhds h] with s hs using hgm s hs
  · have hηp := lt_min (lt_min hr₀ hr₁) one_pos
    rcases eq_or_lt_of_le ht.1 with rfl | h
    · rw [hgl _ ⟨by linarith, by linarith⟩]
      exact (hin₀ _ ⟨by linarith, by linarith⟩).2 (by simp)
    rcases eq_or_lt_of_le ht.2 with rfl | h'
    · rw [hgr' _ ⟨by linarith, by linarith⟩]
      exact (hin₁ _ ⟨by linarith, by linarith⟩).2 (by simp)
    exact hgm t ⟨h, h'⟩
  · rcases hcases t ht with h | h | h
    · rw [hgl t h]
      exact (hin₀ t ⟨by linarith [h.1], by linarith [h.2]⟩).1
    · rw [hgr' t h]
      exact (hin₁ t ⟨by linarith [h.1], by linarith [h.2]⟩).1
    · rw [hgm t h]
      refine hseg ?_
      rw [hv.image_eq hstr]
      exact ⟨by simp [a], by simpa using abs_le.2 ⟨h.1.le, h.2.le⟩⟩
  · have hηp : (0 : ℝ) < η := lt_min (lt_min hr₀ hr₁) one_pos
    rintro p (rfl | rfl)
    · have hw : ∀ᶠ z in 𝓝 (v 0), z.im ∈ Ioo (-1 - η) (-1 + η) :=
        continuous_im.continuousAt.eventually_mem
          (isOpen_Ioo.mem_nhds (by rw [hv.im_zero]; constructor <;> linarith))
      filter_upwards [hnear₀, hw] with z hz hzw hzΓ
      rw [hgl _ hzw, hz hzΓ]
    · have hw : ∀ᶠ z in 𝓝 (v 1), z.im ∈ Ioo (1 - η) (1 + η) :=
        continuous_im.continuousAt.eventually_mem
          (isOpen_Ioo.mem_nhds (by rw [hv.im_one]; constructor <;> linarith))
      filter_upwards [hnear₁, hw] with z hz hzw hzΓ
      rw [hgr' _ hzw, hz hzΓ]

/-- Between distinct classes modulo turns there is a positive distance. -/
private theorem exists_separation [Finite ι] {a : ι → ℝ}
    (ha : ∀ i j, ∀ k : ℤ, a i + k * (2 * π) = a j → i = j ∧ k = 0) :
    ∃ δ > 0, δ ≤ π ∧ ∀ i j, ∀ k : ℤ, (i ≠ j ∨ k ≠ 0) → 2 * δ ≤ |a i + k * (2 * π) - a j| := by
  have hp : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have key : ∀ x : ι × ι, ∃ d > 0, ∀ k : ℤ, (x.1 ≠ x.2 ∨ k ≠ 0) →
      d ≤ |a x.1 + k * (2 * π) - a x.2| := by
    rintro ⟨i, j⟩
    set y := (a i - a j) / (2 * π) with hy
    have hyk : ∀ k : ℤ, |a i + k * (2 * π) - a j| = 2 * π * |y + k| := fun k => by
      rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, hy, mul_add, mul_div_cancel₀ _ hp.ne']
      ring_nf
    rcases eq_or_ne (Int.fract y) 0 with h0 | h0
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, y = m := ⟨⌊y⌋, by linarith [Int.fract_add_floor y]⟩
      refine ⟨2 * π, hp, fun k hk => ?_⟩
      rw [hyk]
      refine le_mul_of_one_le_right hp.le ?_
      rw [hm, ← Int.cast_add, ← Int.cast_abs]
      refine Int.cast_one_le_of_pos (abs_pos.2 fun hmk => ?_)
      obtain ⟨hij, hm0⟩ := ha i j (-m) (by
        push_cast
        rw [← hm, hy]
        field_simp
        ring)
      rcases hk with hk | hk
      exacts [hk hij, hk (by omega)]
    · have h1 := Int.fract_lt_one y
      have h2 : 0 < Int.fract y := lt_of_le_of_ne (Int.fract_nonneg y) (Ne.symm h0)
      refine ⟨2 * π * min (Int.fract y) (1 - Int.fract y),
        mul_pos hp (lt_min h2 (by linarith)), fun k _ => ?_⟩
      rw [hyk]
      refine mul_le_mul_of_nonneg_left ?_ hp.le
      rw [show y + k = Int.fract y + ((⌊y⌋ + k : ℤ) : ℝ) by
        push_cast; linarith [Int.fract_add_floor y]]
      rcases le_or_gt 0 (⌊y⌋ + k) with h | h
      · have h' : (0 : ℝ) ≤ ((⌊y⌋ + k : ℤ) : ℝ) := by exact_mod_cast h
        exact (min_le_left _ _).trans ((le_add_of_nonneg_right h').trans (le_abs_self _))
      · have h' : ((⌊y⌋ + k : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        exact (min_le_right _ _).trans
          (by linarith [neg_le_abs (Int.fract y + ((⌊y⌋ + k : ℤ) : ℝ))])
  choose d hd hdk using key
  obtain ⟨δ, hδ, hδle⟩ := ((eventually_all.2 fun x => Ioo_mem_nhdsGT (half_pos (hd x))).and
    (Ioo_mem_nhdsGT Real.pi_pos)).exists
  exact ⟨δ, hδle.1, hδle.2.le, fun i j k hk =>
    le_trans (by linarith [(hδ (i, j)).2]) (hdk (i, j) k hk)⟩

/-- A closed periodic set that crosses the strip in arcs, and near their ends is these arcs
carried on, is moved to one that is vertical up to height three. -/
theorem exists_stripMotion_vertical [Finite ι] {u : ι → ℝ → ℂ} (hu : IsStripSystem u)
    {Γ : Set ℂ} (hclosed : IsClosed Γ) (hper : ∀ z ∈ Γ, ∀ k : ℤ, z + k * (2 * π : ℝ) ∈ Γ)
    (hseg : ∀ i, u i '' Icc 0 1 ⊆ Γ)
    (hstrip : ∀ z ∈ Γ, |z.im| ≤ 1 → ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, ∃ k : ℤ,
      z = u i s + k * (2 * π : ℝ))
    (hin : ∀ i, ∀ p ∈ ({0, 1} : Set ℝ), ∀ᶠ s in 𝓝 p, u i s ∈ Γ)
    (hnear : ∀ i, ∀ p ∈ ({0, 1} : Set ℝ), ∀ V ∈ 𝓝 p,
      ∀ᶠ z in 𝓝 (u i p), z ∈ Γ → z ∈ u i '' V) :
    ∃ G, IsStripMotion G ∧ ∀ z z' : ℂ, |z.im| ≤ 3 → |z'.im| ≤ 3 → z.re = z'.re →
      z ∈ G 1 '' Γ → z' ∈ G 1 '' Γ := by
  classical
  have := Fintype.ofFinite ι
  have hp : (0 : ℝ) < 2 * π := Real.two_pi_pos
  obtain ⟨G₀, hG₀, hstr⟩ := hu.exists_motion_straight
  obtain ⟨G₀', hG₀', hi₀⟩ := hG₀.exists_symm
  set v : ι → ℝ → ℂ := fun i => G₀ 1 ∘ u i
  set Γ₁ := G₀ 1 '' Γ
  have hv : IsStripSystem v := hu.map hG₀ 1
  have hmem₁ : ∀ z, z ∈ Γ₁ ↔ G₀' 1 z ∈ Γ := fun z =>
    ⟨fun ⟨w, hw, he⟩ => by rw [← he, (hi₀ 1 w).1]; exact hw, fun h => ⟨_, h, (hi₀ 1 z).2⟩⟩
  have hclosed₁ : IsClosed Γ₁ := by
    rw [show Γ₁ = G₀' 1 ⁻¹' Γ from Set.ext hmem₁]
    exact hclosed.preimage (hG₀'.contDiff_stage 1).continuous
  have hper₁ : ∀ z ∈ Γ₁, ∀ k : ℤ, z + k * (2 * π : ℝ) ∈ Γ₁ := by
    rintro _ ⟨w, hw, rfl⟩ k
    exact ⟨_, hper w hw k, hG₀.periodic_int 1 w k⟩
  -- the graphs
  set a : ι → ℝ := fun i => (v i 0).re with ha
  have hgraph : ∀ i, ∃ (η : ℝ) (g : ℝ → ℝ), 0 < η ∧
      ContDiffOn ℝ ∞ g (Ioo (-(1 + η)) (1 + η)) ∧ (∀ t ∈ Icc (-1 : ℝ) 1, g t = a i) ∧
      (∀ t ∈ Ioo (-(1 + η)) (1 + η), (g t : ℂ) + t * I ∈ Γ₁) ∧
      ∀ p ∈ ({0, 1} : Set ℝ), ∀ᶠ z in 𝓝 (v i p), z ∈ Γ₁ → z.re = g z.im := by
    refine fun i => exists_graph_of_straight (hv.arc i) (hstr i) (fun p hp' => ?_) ?_
      fun p hp' V hV => ?_
    · filter_upwards [hin i p hp'] with s hs using mem_image_of_mem _ hs
    · rw [image_comp]
      exact image_mono (hseg i)
    · have hc := (hG₀'.contDiff_stage 1).continuous.tendsto (v i p)
      rw [show G₀' 1 (v i p) = u i p from (hi₀ 1 _).1] at hc
      filter_upwards [hc.eventually (hnear i p hp' V hV)] with z hz hzΓ
      obtain ⟨s, hs, he⟩ := hz ((hmem₁ z).1 hzΓ)
      exact ⟨s, hs, by show G₀ 1 (u i s) = z; rw [he, (hi₀ 1 z).2]⟩
  choose η g hη hgs hga hgΓ hgnear using hgraph
  have hasep : ∀ i j, ∀ k : ℤ, a i + k * (2 * π) = a j → i = j ∧ k = 0 := by
    intro i j k hk
    have he : v j 0 = v i 0 + k * (2 * π : ℝ) :=
      Complex.ext (by simpa [a] using hk.symm) (by simp [(hv.arc _).im_zero])
    have hji := hv.disjoint j i 0 (by simp) 0 (by simp) k he
    subst hji
    exact ⟨rfl, ((hv.arc j).inj 0 (by simp) 0 (by simp) k he).2⟩
  obtain ⟨δ, hδ, hδπ, hsep⟩ := exists_separation hasep
  -- near the strip there are only the graphs
  set P : ℂ → Prop := fun z => ∃ i, ∃ k : ℤ, |z.im| < 1 + η i ∧
    z.re = g i z.im + k * (2 * π) with hP
  have hPper : ∀ z, ∀ k : ℤ, P z → P (z + k * (2 * π : ℝ)) := by
    rintro z k ⟨i, m, h1, h2⟩
    exact ⟨i, m + k, by simpa using h1, by simp [h2]; ring⟩
  set Good : Set ℂ := interior {z | z ∈ Γ₁ → P z} with hGood
  have hGoodstrip : ∀ z ∈ Γ₁, |z.im| ≤ 1 → z ∈ Good := by
    intro z hz hz1
    obtain ⟨i, s, hs, k, he⟩ := hstrip _ ((hmem₁ z).1 hz) (by
      rwa [hG₀'.abs_im_le_one_iff])
    have hzv : z = v i s + k * (2 * π : ℝ) := by
      show z = G₀ 1 (u i s) + _
      rw [← hG₀.periodic_int, ← he, (hi₀ 1 z).2]
    have hcont : Tendsto (fun w : ℂ => w - k * (2 * π : ℝ)) (𝓝 z) (𝓝 (v i s)) :=
      (continuous_id.sub continuous_const).tendsto' _ _ (by simp [hzv])
    rw [hGood, mem_interior_iff_mem_nhds]
    rcases eq_or_lt_of_le hz1 with h1 | h1
    · have hsp : s ∈ ({0, 1} : Set ℝ) := by
        by_contra hn
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
        have := (hv.arc i).abs_im_lt s
          ⟨lt_of_le_of_ne hs.1 (Ne.symm hn.1), lt_of_le_of_ne hs.2 hn.2⟩
        rw [hzv] at h1
        simp at h1
        linarith
      have hw : ∀ᶠ w in 𝓝 z, |w.im| < 1 + η i :=
        (continuous_abs.comp continuous_im).continuousAt.eventually_lt continuousAt_const
          (by show |z.im| < 1 + η i; linarith [hη i])
      filter_upwards [hcont.eventually (hgnear i s hsp), hw] with w hw hw1 hwΓ
      have hwk : w - k * (2 * π : ℝ) ∈ Γ₁ := by
        simpa [sub_eq_add_neg] using hper₁ w hwΓ (-k)
      exact ⟨i, k, hw1, by simpa [sub_eq_iff_eq_add] using hw hwk⟩
    · filter_upwards [(continuous_abs.comp continuous_im).continuousAt.eventually_lt
        continuousAt_const (show |z.im| < 1 from h1)] with w hw hwΓ
      obtain ⟨j, r, hr, m, he'⟩ := hstrip _ ((hmem₁ w).1 hwΓ) (by
        rw [hG₀'.abs_im_le_one_iff]; exact hw.le)
      have hwv : w = v j r + m * (2 * π : ℝ) := by
        show w = G₀ 1 (u j r) + _
        rw [← hG₀.periodic_int, ← he', (hi₀ 1 w).2]
      refine ⟨j, m, by linarith [hη j, show |w.im| < 1 from hw], ?_⟩
      rw [hga j _ (abs_le.1 hw.le), hwv]
      simp [a]
      exact hstr j r hr
  obtain ⟨η₀, hη₀, hη₀1, hη₀P⟩ : ∃ η₀ > 0, η₀ ≤ 1 / 2 ∧
      ∀ z ∈ Γ₁, |z.im| ≤ 1 + η₀ → P z := by
    set C : Set ℂ := ((Icc 0 (2 * π) ×ℂ Icc (-2) 2) ∩ Γ₁) \ Good with hC
    have hCc : IsCompact C :=
      ((isCompact_Icc.reProdIm isCompact_Icc).inter_right hclosed₁).diff isOpen_interior
    have hC1 : ∀ z ∈ C, 1 < |z.im| := fun z hz => not_le.1 fun h =>
      hz.2 (hGoodstrip z hz.1.2 h)
    obtain ⟨m, hm, hmC⟩ : ∃ m > 1, ∀ z ∈ C, m ≤ |z.im| := by
      rcases C.eq_empty_or_nonempty with he | hne
      · exact ⟨2, one_lt_two, by simp [he]⟩
      obtain ⟨z₀, hz₀, hmin⟩ :=
        hCc.exists_isMinOn hne (continuous_abs.comp continuous_im).continuousOn
      exact ⟨_, hC1 z₀ hz₀, fun z hz => hmin hz⟩
    refine ⟨min ((m - 1) / 2) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
      fun z hz hzim => ?_⟩
    have hle := min_le_left ((m - 1) / 2) (1 / 2)
    have hle' := min_le_right ((m - 1) / 2) (1 / 2)
    set k : ℤ := -⌊z.re / (2 * π)⌋
    have hre : (z + k * (2 * π : ℝ)).re ∈ Icc 0 (2 * π) := by
      have h1 := Int.floor_le (z.re / (2 * π))
      have h2 := Int.lt_floor_add_one (z.re / (2 * π))
      rw [le_div_iff₀ hp] at h1
      rw [div_lt_iff₀ hp] at h2
      simp [k]
      constructor <;> linarith
    by_contra hn
    have hnG : z + k * (2 * π : ℝ) ∉ Good := fun hg' => by
      have := hPper _ (-k) (interior_subset hg' (hper₁ z hz k))
      rw [show z + k * (2 * π : ℝ) + ((-k : ℤ) : ℂ) * (2 * π : ℝ) = z by push_cast; ring] at this
      exact hn this
    have him : (z + k * (2 * π : ℝ)).im = z.im := by simp
    have := hmC _ ⟨⟨mem_reProdIm.2 ⟨hre, by rw [him]; exact abs_le.1 (by linarith)⟩,
      hper₁ z hz k⟩, hnG⟩
    rw [him] at this
    linarith
  -- a height up to which every graph stays in its window
  obtain ⟨ε, hε, hεη, hεη₀, hεwin⟩ : ∃ ε > 0, (∀ i, ε < η i) ∧ ε ≤ η₀ ∧
      ∀ i, ∀ t ∈ Icc (-(1 + ε)) (1 + ε), g i t ∈ Ioo (a i - δ) (a i + δ) := by
    have key : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ε < η i ∧ ∀ t ∈ Icc (-(1 + ε)) (1 + ε), g i t ∈ Ioo (a i - δ) (a i + δ) := by
      intro i
      have hopen := (hgs i).continuousOn.isOpen_inter_preimage isOpen_Ioo
        (isOpen_Ioo (a := a i - δ) (b := a i + δ))
      have hsub : Icc (-1 : ℝ) 1 ⊆
          Ioo (-(1 + η i)) (1 + η i) ∩ g i ⁻¹' Ioo (a i - δ) (a i + δ) := fun t ht =>
        ⟨⟨by linarith [hη i, ht.1], by linarith [hη i, ht.2]⟩, by
          rw [mem_preimage, hga i t ht]; exact ⟨by linarith, by linarith⟩⟩
      obtain ⟨r, hr, hrsub⟩ := isCompact_Icc.exists_cthickening_subset_open hopen hsub
      filter_upwards [Ioo_mem_nhdsGT (lt_min hr (hη i))] with ε hε
      refine ⟨hε.2.trans_le (min_le_right _ _), fun t ht => (hrsub ?_).2⟩
      refine Metric.mem_cthickening_of_dist_le t (max (-1) (min 1 t)) _ _
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩ ?_
      have := hε.2.trans_le (min_le_left _ _)
      rw [Real.dist_eq, abs_le]
      rcases max_cases (-1 : ℝ) (min 1 t) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
        rcases min_cases (1 : ℝ) t with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
        constructor <;> linarith [ht.1, ht.2]
    obtain ⟨ε, hε, hε'⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsGT hη₀) (eventually_all.2 key)).exists
    exact ⟨ε, hε.1, fun i => (hε' i).1, hε.2.le, fun i => (hε' i).2⟩
  -- the graphs are shifted one after the other
  obtain ⟨F, hF, hFim, hFg, -⟩ : ∃ F, IsStripMotion F ∧ (∀ z, (F 1 z).im = z.im) ∧
      (∀ i ∈ (Finset.univ : Finset ι), ∀ t ∈ Icc (-(1 + ε)) (1 + ε),
        F 1 (g i t + t * I) = a i + t * I) ∧
      ∀ i ∉ (Finset.univ : Finset ι), ∀ t ∈ Icc (-(1 + ε)) (1 + ε),
        F 1 (g i t + t * I) = g i t + t * I := by
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => exact ⟨_, .refl, fun _ => rfl, by simp, fun _ _ _ _ => rfl⟩
    | @insert j T hj ih =>
      obtain ⟨F, hF, hFim, hFT, hFc⟩ := ih
      obtain ⟨E, hE, hEim, hEfix, -, hEg⟩ := exists_stripMotion_graph (g := g j)
        (W := Ioo (-(1 + η j)) (1 + η j)) (K := Icc (-(1 + ε)) (1 + ε)) isOpen_Ioo isCompact_Icc
        (Icc_subset_Ioo (by linarith [hεη j]) (by linarith [hεη j])) (hgs j)
        (a := a j - δ) (b := a j + δ) (c := a j) (by linarith) ⟨by linarith, by linarith⟩ (hεwin j)
      have hout : ∀ i ≠ j, ∀ x ∈ Ioo (a i - δ) (a i + δ), ∀ k : ℤ,
          x + k * (2 * π) ∉ Ioo (a j - δ) (a j + δ) := fun i hi x hx k hk => by
        have h := hsep i j k (.inl hi)
        rcases le_abs.1 h with h | h <;> linarith [hx.1, hx.2, hk.1, hk.2]
      refine ⟨_, hE.comp hF, fun z => by rw [hEim, hFim], fun i hi t ht => ?_, fun i hi t ht => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · simp only [hFc i hj t ht]
          exact hEg t ht
        simp only [hFT i hi t ht]
        refine hEfix 1 _ fun k => ?_
        simpa using hout i (fun h => hj (h ▸ hi)) (a i) ⟨by linarith, by linarith⟩ k
      · simp only [Finset.mem_insert, not_or] at hi
        simp only [hFc i hi.2 t ht]
        refine hEfix 1 _ fun k => ?_
        simpa using hout i hi.1 (g i t) (hεwin i t ht) k
  obtain ⟨S, hS, hSs⟩ := IsStripMotion.exists_stretch hε (by linarith)
  refine ⟨_, hS.comp (hF.comp hG₀), fun z z' hz hz' hre ⟨w, hw, he⟩ => ?_⟩
  set y := G₀ 1 w
  have hy : y ∈ Γ₁ := mem_image_of_mem _ hw
  set x := F 1 y with hxdef
  have hxz : S 1 x = z := he
  obtain ⟨h1, h2⟩ := hSs x.re x.im (by rw [re_add_im, hxz]; exact hz)
  rw [re_add_im, hxz] at h2
  obtain ⟨x', rfl⟩ := (hS.bijective 1).2 z'
  obtain ⟨h1', h2'⟩ := hSs x'.re x'.im (by rw [re_add_im]; exact hz')
  rw [re_add_im] at h2'
  have hxy : x.im = y.im := hFim y
  obtain ⟨i, k, hik, hyre⟩ := hη₀P y hy (by rw [← hxy]; linarith)
  have hy' : y = (g i y.im : ℂ) + y.im * I + k * (2 * π : ℝ) :=
    Complex.ext (by simpa using hyre) (by simp)
  have hxre : x.re = a i + k * (2 * π) := by
    rw [hxdef, hy', hF.periodic_int, hFg i (Finset.mem_univ _) _ (abs_le.1 (by rwa [← hxy]))]
    simp
  have ht' : x'.im ∈ Icc (-(1 + ε)) (1 + ε) := abs_le.1 h1'
  obtain ⟨w', hw', he'⟩ := hper₁ _ (hgΓ i x'.im ⟨by linarith [hεη i, ht'.1],
    by linarith [hεη i, ht'.2]⟩) k
  refine ⟨w', hw', ?_⟩
  show S 1 (F 1 (G₀ 1 w')) = S 1 x'
  rw [he', hF.periodic_int, hFg i (Finset.mem_univ _) _ ht']
  congr 1
  refine Complex.ext ?_ (by simp)
  simp
  linarith

end Sutured
