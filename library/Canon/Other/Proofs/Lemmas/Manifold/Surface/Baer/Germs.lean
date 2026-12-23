import Canon.Other.Proofs.Lemmas.Analysis.GraphFlip
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Shifts

/-!
# Germs of a curve at a pinned vertex

A closed curve passing a vertex across the fibre of a circle band is near it a graph over the
turn. By an isotopy supported near the vertex, fixing all other circles, the graph is replaced by
any one close to it; in particular it gets a given germ, or one more crossing of the circle on a
chosen side.

## Main results

* `Canon.Necklace.IsCircleBand.exists_regraph`: replacing the graph;
* `Canon.Necklace.IsCircleBand.exists_germ_pin`: a given germ at the vertex;
* `Canon.Necklace.IsCircleBand.exists_flip`: one more crossing next to the vertex.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {n : ℕ} {N : Necklace F n} {e : ℝ × ℝ → F} {i : ZMod n}

/-- The sine of the turn does not vanish inside the first half turns. -/
theorem sin_ne_zero_of_abs_lt {x : ℝ} (hx : |x| < 1 / 4) (h0 : x ≠ 0) :
    Real.sin (2 * π * x) ≠ 0 := by
  intro h
  obtain ⟨m, hm | hm⟩ := sin_two_pi_mul_eq_zero_iff.1 h
  · rcases eq_or_ne m 0 with rfl | hm0
    · exact h0 (by simpa using hm)
    · have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      rw [hm] at hx
      linarith
  · rcases le_or_gt 0 m with hm0 | hm0
    · have : (0 : ℝ) ≤ m := by exact_mod_cast hm0
      linarith [(abs_lt.1 hx).2]
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      linarith [(abs_lt.1 hx).1]

namespace IsCircleBand

variable (he : N.IsCircleBand e i)
include he

/-- A point of the band on another circle is at a whole or half turn. -/
theorem sin_eq_zero_of_mem_core {x y : ℝ} {j : ZMod n} (h : e (x, y) ∈ N.core j) (hj : j ≠ i) :
    Real.sin (2 * π * x) = 0 := by
  obtain ⟨ε, η, m, hε, -, hee⟩ := id he
  rw [hee, N.mem_band_iff] at h
  refine (sin_flip_eq_zero_iff hε m).1 (sin_two_pi_mul_eq_zero_iff.2 ?_)
  rcases h with ⟨-, h⟩ | ⟨⟨k, hk⟩, -⟩ | ⟨⟨k, hk⟩, -⟩
  exacts [absurd h hj, ⟨k, .inl hk⟩, ⟨k, .inr hk⟩]

omit [T2Space F] in
/-- A curve passing the origin of the band with non-zero horizontal speed is near it a graph over
the turn. -/
theorem exists_graph_coord {β : SimpleClosedCurve (𝓡 2) F} {t : ℝ} {c : ℝ → ℝ × ℝ}
    (hc : ContinuousAt c t) (hev : ∀ᶠ s in 𝓝 t, β s = e (c s)) (hc0 : c t = 0)
    (hd : deriv (fun s => (c s).1) t ≠ 0) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ p 0 = 0 ∧ ∃ a : ℝ → ℝ, a t = 0 ∧ ∃ δ > 0,
      ContDiffOn ℝ ∞ a (Ioo (t - δ) (t + δ)) ∧
      StrictMonoOn (fun s => deriv a t * a s) (Ioo (t - δ) (t + δ)) ∧
      (∀ s ∈ Ioo (t - δ) (t + δ), deriv a s ≠ 0 ∧ |a s| < 1 / 4 ∧ β s = e (a s, p (a s))) := by
  obtain ⟨W, hW, htW, hcW, heW⟩ :=
    he.isAnnularBand.exists_contDiffOn_coord β.contMDiff_toFun hc hev
  set a : ℝ → ℝ := fun s => (c s).1 with ha
  have haW : ContDiffOn ℝ ∞ a W := hcW.fst
  have hat : a t = 0 := by simp [ha, hc0]
  obtain ⟨q, V, hV, htV, hq, hqt, hql, -⟩ := exists_contDiffOn_inverse_germ hW haW htW hd
  obtain ⟨p, hp, hpq⟩ := exists_contDiff_germ
    (f := fun x => (c (q x)).2) (hq.continuousOn.isOpen_inter_preimage hV hW)
    (hcW.snd.comp (hq.mono inter_subset_left) fun x hx => hx.2)
    (c := a t) ⟨htV, show q (a t) ∈ W by rw [hqt]; exact htW⟩
  have hp0 : p 0 = 0 := by
    rw [← hat, hpq.self_of_nhds]
    show (c (q (a t))).2 = a t
    rw [hqt, hc0, hat]
    rfl
  have hall : ∀ᶠ s in 𝓝 t, s ∈ W ∧ 0 < deriv a t * deriv a s ∧ |a s| < 1 / 4 ∧
      p (a s) = (c s).2 := by
    have hat' : ContinuousAt a t := (haW.continuousOn.continuousAt (hW.mem_nhds htW))
    refine (hW.eventually_mem htW).and (((continuousAt_const.mul
      ((haW.continuousOn_deriv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds htW))).eventually
        (lt_mem_nhds (mul_self_pos.2 hd))).and ((hat'.abs.eventually
          (gt_mem_nhds (show |a t| < 1 / 4 by rw [hat]; norm_num))).and ?_))
    filter_upwards [hql, hat'.eventually hpq] with s h1 h2
    rw [h2, h1]
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 hall
  have hI : ∀ s ∈ Ioo (t - δ) (t + δ), s ∈ W ∧ 0 < deriv a t * deriv a s ∧ |a s| < 1 / 4 ∧
      p (a s) = (c s).2 := fun s hs => hsub (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  refine ⟨p, hp, hp0, a, hat, δ, hδ, haW.mono fun s hs => (hI s hs).1, ?_, fun s hs =>
    ⟨right_ne_zero_of_mul (hI s hs).2.1.ne', (hI s hs).2.2.1, ?_⟩⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (continuousOn_const.mul (haW.continuousOn.mono fun s hs => (hI s hs).1)) fun s hs => ?_
    rw [interior_Ioo] at hs
    rw [deriv_const_mul _ ((haW.contDiffAt (hW.mem_nhds (hI s hs).1)).differentiableAt (by simp))]
    exact (hI s hs).2.1
  · rw [heW s (hI s hs).1, (hI s hs).2.2.2]

/-- Near a vertex where a curve crosses the fibre, its graph over the turn is changed by any small
function supported close to the vertex, by an isotopy inside a given neighbourhood which fixes
the other circles and the rest of the curve. -/
theorem exists_regraph {β : SimpleClosedCurve (𝓡 2) F} {t : ℝ} {c : ℝ → ℝ × ℝ}
    (hc : ContinuousAt c t) (hev : ∀ᶠ s in 𝓝 t, β s = e (c s)) (hc0 : c t = 0)
    (hd : deriv (fun s => (c s).1) t ≠ 0) {U : Set F} (hU : IsOpen U) (hUt : β t ∈ U) {d : ℝ}
    (hd0 : 0 < d) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ p 0 = 0 ∧ ∃ a : ℝ → ℝ, a t = 0 ∧ ∃ δ, 0 < δ ∧ δ ≤ d ∧
      δ ≤ 1 / 4 ∧ ContDiffOn ℝ ∞ a (Ioo (t - δ) (t + δ)) ∧
      StrictMonoOn (fun s => deriv a t * a s) (Ioo (t - δ) (t + δ)) ∧
      (∀ s ∈ Ioo (t - δ) (t + δ), deriv a s ≠ 0 ∧ |a s| < 1 / 4 ∧ β s = e (a s, p (a s))) ∧
      ∃ ρ, 0 < ρ ∧ ρ < 1 / 4 ∧
        (∀ x, |x| ≤ ρ → ∃ s ∈ Icc (t - δ / 2) (t + δ / 2), a s = x) ∧
        ∃ η > 0, ∀ D : ℝ → ℝ, ContDiff ℝ ∞ D → D 0 = 0 → (∀ x, ρ ≤ |x| → D x = 0) →
          (∀ x, |D x| ≤ η) →
          ∃ g : F → F, (∀ z ∉ U, g z = z) ∧
            (∀ P : Set F, P ⊆ Uᶜ ∪ ⋃ k ∈ ({i}ᶜ : Set (ZMod n)), N.core k →
              IsSmoothlyIsotopicToId (𝓡 2) P g) ∧
            (∀ s ∈ Ioo (t - δ) (t + δ), g (β s) = e (a s, p (a s) + D (a s))) ∧
            ∀ s ∈ Icc (t + δ / 2) (t + 1 - δ / 2), g (β s) = β s := by
  obtain ⟨p, hp, hp0, a, hat, δ₀, hδ₀, haI, hmono, hprop⟩ := he.exists_graph_coord hc hev hc0 hd
  set δ := min δ₀ (min d (1 / 4)) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hd0 (by norm_num))
  have hδle : δ ≤ δ₀ ∧ δ ≤ d ∧ δ ≤ 1 / 4 := ⟨min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hII : Ioo (t - δ) (t + δ) ⊆ Ioo (t - δ₀) (t + δ₀) :=
    Ioo_subset_Ioo (by linarith [hδle.1]) (by linarith [hδle.1])
  have hIc : ∀ {s}, s ∈ Icc (t - δ / 2) (t + δ / 2) → s ∈ Ioo (t - δ) (t + δ) := fun hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- the neighbourhood off the rest of the curve
  set U' := U ∩ (β.toFun '' Icc (t + δ / 2) (t + 1 - δ / 2))ᶜ with hU'
  have hU'o : IsOpen U' := hU.inter
    (isCompact_Icc.image β.contMDiff_toFun.continuous).isClosed.isOpen_compl
  have hU't : β t ∈ U' := ⟨hUt, by
    rintro ⟨s, hs, hst⟩
    obtain ⟨m, hm⟩ := β.injective_mod s t hst
    have h1 : ((m : ℤ) : ℝ) < 0 := by linarith [hs.1]
    have h2 : (-1 : ℝ) < (m : ℤ) := by linarith [hs.2]
    have h1' : m < 0 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega⟩
  have hb := he.isAnnularBand
  have htI : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have het : e (0, 0) = β t := by rw [(hprop t (hII htI)).2.2, hat, hp0]
  obtain ⟨r, hr, hr2, hrU⟩ : ∃ r > 0, r ≤ 1 / 4 ∧
      e '' Ioo (0 - r) (0 + r) ×ˢ Ioo (0 - r) (0 + r) ⊆ U' := by
    have hmem : e ⁻¹' U' ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
      hb.contMDiff.continuous.continuousAt.preimage_mem_nhds (hU'o.mem_nhds (het ▸ hU't))
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hmem
    refine ⟨min r (1 / 4), lt_min hr (by norm_num), min_le_right _ _, ?_⟩
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    refine hsub ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    have := min_le_left r (1 / 4)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hx.1, hx.2, hy.1, hy.2]
  -- the radius of the change
  obtain ⟨ρ, hρ, hρr, hρsurj, hρp⟩ : ∃ ρ > 0, ρ < r ∧
      (∀ x, |x| ≤ ρ → ∃ s ∈ Icc (t - δ / 2) (t + δ / 2), a s = x) ∧
      ∀ x, |x| ≤ ρ → |p x| ≤ r / 2 := by
    have hcont : ContinuousOn a (Icc (t - δ / 2) (t + δ / 2)) :=
      haI.continuousOn.mono fun s hs => hII (hIc hs)
    have ht1 : t - δ / 2 ∈ Icc (t - δ / 2) (t + δ / 2) := ⟨le_rfl, by linarith⟩
    have ht2 : t + δ / 2 ∈ Icc (t - δ / 2) (t + δ / 2) := ⟨by linarith, le_rfl⟩
    have htt : t ∈ Icc (t - δ / 2) (t + δ / 2) := ⟨by linarith, by linarith⟩
    have l1 := hmono (hII (hIc ht1)) (hII (hIc htt)) (show t - δ / 2 < t by linarith)
    have l2 := hmono (hII (hIc htt)) (hII (hIc ht2)) (show t < t + δ / 2 by linarith)
    simp only [hat, mul_zero] at l1 l2
    have hn1 : 0 < |a (t - δ / 2)| := abs_pos.2 fun h => by simp [h] at l1
    have hn2 : 0 < |a (t + δ / 2)| := abs_pos.2 fun h => by simp [h] at l2
    obtain ⟨ρ₀, hρ₀, hρ₀p⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((hp.continuous.abs.tendsto' 0 0 (by simp [hp0])).eventually (Iic_mem_nhds (half_pos hr)))
    refine ⟨min (min (r / 2) ρ₀) (min |a (t - δ / 2)| |a (t + δ / 2)|),
      lt_min (lt_min (half_pos hr) hρ₀) (lt_min hn1 hn2),
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr), fun x hx => ?_,
      fun x hx => hρ₀p (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        exact hx.trans ((min_le_left _ _).trans (min_le_right _ _)))⟩
    obtain ⟨hx1, hx2⟩ := le_min_iff.1 (hx.trans (min_le_right _ _))
    obtain ⟨hx1', hx1''⟩ := abs_le.1 hx1
    obtain ⟨hx2', hx2''⟩ := abs_le.1 hx2
    have hmem : x ∈ uIcc (a (t - δ / 2)) (a (t + δ / 2)) := by
      rcases (mul_ne_zero_iff.1 l2.ne').1.lt_or_gt with h | h
      · have e1 : 0 < a (t - δ / 2) := by nlinarith
        have e2 : a (t + δ / 2) < 0 := by nlinarith
        rw [abs_of_pos e1] at hx1''
        rw [abs_of_neg e2] at hx2'
        exact Icc_subset_uIcc' ⟨by linarith, hx1''⟩
      · have e1 : a (t - δ / 2) < 0 := by nlinarith
        have e2 : 0 < a (t + δ / 2) := by nlinarith
        rw [abs_of_neg e1] at hx1'
        rw [abs_of_pos e2] at hx2''
        exact Icc_subset_uIcc ⟨by linarith, hx2''⟩
    obtain ⟨s, hs, hsx⟩ := intermediate_value_uIcc
      (hcont.mono (by rw [uIcc_of_le (by linarith)])) hmem
    exact ⟨s, by rwa [uIcc_of_le (by linarith)] at hs, hsx⟩
  obtain ⟨η, hη, hshift⟩ := hb.exists_shift_of_support 0 0 hr (by linarith)
  refine ⟨p, hp, hp0, a, hat, δ, hδ, hδle.2.1, hδle.2.2, haI.mono hII, hmono.mono hII,
    fun s hs => hprop s (hII hs), ρ, hρ, by linarith, hρsurj, η, hη,
    fun D hD hD0 hDsupp hDη => ?_⟩
  obtain ⟨g, hgne, hg0, hgout, hgP⟩ := hshift D ρ hD (by linarith) hρr.le hDsupp hDη
  have hfix : ∀ z ∉ U', g z = z := fun z hz => hgout z fun h => hz (hrU h)
  refine ⟨g, fun z hz => hfix z fun h => hz h.1, fun P hP => hgP P fun x y hx hy hDx hP' => ?_,
    fun s hs => ?_, fun s hs => hfix _ fun h => h.2 ⟨s, hs, rfl⟩⟩
  · simp only [sub_zero] at hx hy hDx
    have hU1 : e (x, y) ∈ U := (hrU ⟨(x, y), ⟨⟨by linarith [(abs_lt.1 hx).1],
      by linarith [(abs_lt.1 hx).2]⟩, ⟨by linarith [(abs_lt.1 hy).1],
      by linarith [(abs_lt.1 hy).2]⟩⟩, rfl⟩).1
    rcases hP hP' with h | h
    · exact h hU1
    · obtain ⟨k, hk, hkm⟩ := mem_iUnion₂.1 h
      exact sin_ne_zero_of_abs_lt (hx.trans_le hr2) (fun h0 => hDx (h0 ▸ hD0))
        (he.sin_eq_zero_of_mem_core hkm hk)
  · obtain ⟨-, ha4, hβs⟩ := hprop s (hII hs)
    rw [hβs]
    by_cases hDs : D (a s) = 0
    · rw [hg0 _ _ (by simpa using by linarith) (by simpa using hDs), hDs, add_zero]
    · have hlt : |a s| ≤ ρ := (not_le.1 fun h => hDs (hDsupp _ h)).le
      rw [hgne _ _ (by simpa using by linarith) (by simpa using hρp _ hlt), sub_zero]

/-- At a vertex where a curve crosses the fibre, the curve gets any smooth germ over the turn
through the vertex, by an isotopy inside a given neighbourhood which fixes the other circles. -/
theorem exists_germ_pin {β : SimpleClosedCurve (𝓡 2) F} {t : ℝ} {c : ℝ → ℝ × ℝ}
    (hc : ContinuousAt c t) (hev : ∀ᶠ s in 𝓝 t, β s = e (c s)) (hc0 : c t = 0)
    (hd : deriv (fun s => (c s).1) t ≠ 0) {U : Set F} (hU : IsOpen U) (hUt : β t ∈ U)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (h0 : h 0 = 0) :
    ∃ g : F → F, (∀ z ∉ U, g z = z) ∧
      (∀ P : Set F, P ⊆ Uᶜ ∪ ⋃ k ∈ ({i}ᶜ : Set (ZMod n)), N.core k →
        IsSmoothlyIsotopicToId (𝓡 2) P g) ∧
      ∃ a : ℝ → ℝ, ContDiffAt ℝ ∞ a t ∧ a t = 0 ∧ deriv a t ≠ 0 ∧
        ∀ᶠ s in 𝓝 t, g (β s) = e (a s, h (a s)) := by
  obtain ⟨p, hp, hp0, a, hat, δ, hδ, -, -, haI, -, hprop, ρ, hρ, -, -, η, hη, hre⟩ :=
    he.exists_regraph hc hev hc0 hd hU hUt one_pos
  obtain ⟨ρ', hρ', hρ'le, hsmall⟩ : ∃ ρ' > 0, ρ' ≤ ρ ∧ ∀ x, |x| ≤ ρ' → |h x - p x| ≤ η := by
    obtain ⟨ρ', hρ', hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (((hh.continuous.sub hp.continuous).abs.tendsto' 0 0 (by simp [h0, hp0])).eventually
        (Iic_mem_nhds hη))
    refine ⟨min ρ' ρ, lt_min hρ' hρ, min_le_right _ _, fun x hx => hsub ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hx.trans (min_le_left _ _)
  let χ : ContDiffBump (0 : ℝ) := ⟨ρ' / 2, ρ', half_pos hρ', half_lt_self hρ'⟩
  obtain ⟨g, hgU, hgP, hgs, -⟩ := hre (fun x => χ x * (h x - p x))
    (χ.contDiff.mul (hh.sub hp)) (by simp [h0, hp0])
    (fun x hx => by
      simp [χ.zero_of_le_dist (x := x) (by rw [Real.dist_eq, sub_zero]; exact hρ'le.trans hx)])
    (fun x => by
      rcases le_or_gt |x| ρ' with hx | hx
      · rw [abs_mul, abs_of_nonneg (χ.nonneg (x := x))]
        exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans (hsmall x hx)
      · simp [χ.zero_of_le_dist (x := x) (by rw [Real.dist_eq, sub_zero]; exact hx.le), hη.le])
  have htI : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hac : ContDiffAt ℝ ∞ a t := haI.contDiffAt (isOpen_Ioo.mem_nhds htI)
  refine ⟨g, hgU, hgP, a, hac, hat, (hprop t htI).1, ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds htI,
    hac.continuousAt.tendsto.eventually (p := fun x => χ x = 1)
      (by rw [hat]; exact χ.eventuallyEq_one)] with s hs hχ
  rw [hgs s hs, hχ, one_mul, add_sub_cancel]

/-- Next to a pinned vertex a curve in position gets one more crossing, of the circle of the band,
on a chosen side, and is otherwise unchanged. -/
theorem exists_flip {P : Set F} {β : SimpleClosedCurve (𝓡 2) F} (hβ : N.IsPosition P β)
    (hPi : P ⊆ ⋃ k ∈ ({i}ᶜ : Set (ZMod n)), N.core k) {t : ℝ} (ht : β t ∈ P) {c : ℝ → ℝ × ℝ}
    (hc : ContinuousAt c t) (hev : ∀ᶠ s in 𝓝 t, β s = e (c s)) (hc0 : c t = 0)
    (hd : deriv (fun s => (c s).1) t ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ d₀ > 0, ∀ d, 0 < d → d ≤ d₀ → ∃ γ : SimpleClosedCurve (𝓡 2) F, Reaches P β γ ∧
      N.IsPosition P γ ∧ (∀ s ∈ Icc (t + d) (t + 1 - d), γ s = β s) ∧
      ∃ t', 0 < σ * (t' - t) ∧ |t' - t| < d ∧ N.IsCrossing γ t' i ∧
        ∀ s, 0 < |s - t| → |s - t| < d → γ s ∈ N.graph → s = t' := by
  obtain ⟨d₁, hd₁, hpin⟩ : ∃ d₁ > 0, ∀ s, 0 < |s - t| → |s - t| < d₁ → β s ∉ N.graph := by
    obtain ⟨d₁, hd₁, hsub⟩ :=
      Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hβ.pin t ht))
    exact ⟨d₁, hd₁, fun s hs0 hs => hsub (by rwa [Real.dist_eq])
      (fun h => by rw [(h : s = t), sub_self, abs_zero] at hs0; exact lt_irrefl _ hs0)⟩
  refine ⟨min d₁ (1 / 4), lt_min hd₁ (by norm_num), fun d hd0 hdle => ?_⟩
  obtain ⟨p, hp, hp0, a, hat, δ, hδ, hδd, -, haI, hmono, hprop, ρ, hρ, hρ4, hρsurj, η, hη, hre⟩ :=
    he.exists_regraph hc hev hc0 hd isOpen_univ (mem_univ _) hd0
  have hd1' : d ≤ d₁ := hdle.trans (min_le_left _ _)
  have hd4 : d ≤ 1 / 4 := hdle.trans (min_le_right _ _)
  have htI : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hA : deriv a t ≠ 0 := (hprop t htI).1
  -- off the vertex the graph avoids the circle
  have hpne : ∀ x, 0 < |x| → |x| ≤ ρ → p x ≠ 0 := fun x hx0 hxρ h0 => by
    obtain ⟨s, hs, rfl⟩ := hρsurj x hxρ
    have hsI : s ∈ Ioo (t - δ) (t + δ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine hpin s (abs_pos.2 (sub_ne_zero.2 fun e => ?_))
      (lt_of_lt_of_le (abs_lt.2 ⟨by linarith [hsI.1], by linarith [hsI.2]⟩) (hδd.trans hd1')) ?_
    · rw [e, hat] at hx0
      simp at hx0
    · rw [(hprop s hsI).2.2, he.mem_graph_iff]
      exact .inl h0
  obtain ⟨τ, hτ, hτa⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ 0 < τ * deriv a t :=
    hA.lt_or_gt.elim (fun h => ⟨-1, .inr rfl, by linarith⟩) fun h => ⟨1, .inl rfl, by linarith⟩
  obtain ⟨H, hH, hH0, hHp, hHη, x₁, hx₁σ, hx₁ρ, hHx₁, hHd, hHne⟩ := exists_flip_graph hp hp0
    (s := σ * τ) (by rcases hσ with h | h <;> rcases hτ with h' | h' <;> simp [h, h']) hρ hη hpne
  obtain ⟨g, -, hgP, hgs, hgfix⟩ := hre (fun x => H x - p x) (hH.sub hp) (by simp [hH0, hp0])
    (fun x hx => by simp [hHp x hx]) hHη
  obtain ⟨γ, hγ, hγg⟩ := exists_reaches (P := P) β (hgP P (hPi.trans subset_union_right))
  have hγI : ∀ s ∈ Ioo (t - δ) (t + δ), γ s = e (a s, H (a s)) := fun s hs => by
    rw [hγg, hgs s hs, add_sub_cancel]
  have hγfix : ∀ s ∈ Icc (t + δ / 2) (t + 1 - δ / 2), γ s = β s := fun s hs => by
    rw [hγg, hgfix s hs]
  have hγfix' : ∀ s ∈ Icc (t + δ / 2 - 1) (t - δ / 2), γ s = β s := fun s hs => by
    rw [← γ.periodic s, ← β.periodic s]
    exact hγfix _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨t', ht'I, ht'a⟩ := hρsurj x₁ hx₁ρ.le
  have ht'Ioo : t' ∈ Ioo (t - δ) (t + δ) := ⟨by linarith [ht'I.1], by linarith [ht'I.2]⟩
  have hinj : InjOn a (Ioo (t - δ) (t + δ)) := fun s hs s' hs' h =>
    hmono.injOn hs hs' (by simp [h])
  have hcross : N.IsCrossing γ t' i := by
    have hac := haI.contDiffAt (isOpen_Ioo.mem_nhds ht'Ioo)
    refine he.isCrossing_axis (γ := fun s => (a s, H (a s)))
      (hac.prodMk (hH.contDiffAt.comp t' hac))
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht'Ioo) hγI) (by simp [ht'a, hHx₁]) ?_ ?_
    · have h1 := ((hH.differentiable (by simp) (a t')).hasDerivAt.comp t'
        (hac.differentiableAt (by simp)).hasDerivAt).deriv
      rw [show (fun s => (a s, H (a s)).2) = H ∘ a from rfl, h1, ht'a]
      exact mul_ne_zero hHd (hprop t' ht'Ioo).1
    · show Real.sin (2 * π * a t') ≠ 0
      rw [ht'a]
      exact sin_ne_zero_of_abs_lt (hx₁ρ.trans hρ4) fun h => by rw [h] at hx₁σ; simp at hx₁σ
  have hwin : ∀ s ∈ Ioo (t - δ) (t + δ), s ≠ t → γ s ∈ N.graph → s = t' := fun s hs hst hg => by
    have ha0 : a s ≠ 0 := fun h => hst (hinj hs htI (h.trans hat.symm))
    rw [hγI s hs, he.mem_graph_iff, or_iff_left (sin_ne_zero_of_abs_lt (hprop s hs).2.1 ha0)] at hg
    by_contra hne
    rcases le_or_gt |a s| ρ with h | h
    · exact hHne _ (abs_pos.2 ha0) h (fun e => hne (hinj hs ht'Ioo (e.trans ht'a.symm))) hg
    · rw [hHp _ h.le] at hg
      refine hpin s (abs_pos.2 (sub_ne_zero.2 hst))
        (lt_of_lt_of_le (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) (hδd.trans hd1')) ?_
      rw [(hprop s hs).2.2, he.mem_graph_iff]
      exact .inl hg
  refine ⟨γ, hγ, ⟨fun s hs hsP => ?_, fun s hs => ?_⟩,
    fun s hs => hγfix s ⟨by linarith [hs.1], by linarith [hs.2]⟩, t', ?_, ?_, hcross,
    fun s hs0 hs hsg => ?_⟩
  · -- crossings
    obtain ⟨u, hu, m, rfl⟩ : ∃ u ∈ Ico (t - δ / 2) (t - δ / 2 + 1), ∃ m : ℤ, s = u + m :=
      ⟨toIcoMod one_pos (t - δ / 2) s, toIcoMod_mem_Ico _ _ _, toIcoDiv one_pos (t - δ / 2) s,
        by simpa using (toIcoMod_add_toIcoDiv_zsmul one_pos (t - δ / 2) s).symm⟩
    have hper : ∀ f : SimpleClosedCurve (𝓡 2) F, ∀ x : ℝ, f (x + m) = f x := fun f x => by
      simpa using f.periodic.int_mul m x
    rw [hper] at hs hsP
    suffices ∃ j, N.IsCrossing γ u j from this.imp fun j hj => hj.add_int γ.periodic m
    rcases lt_or_ge u (t + δ) with hu' | hu'
    · have huI : u ∈ Ioo (t - δ) (t + δ) := ⟨by linarith [hu.1], hu'⟩
      rcases eq_or_ne u t with rfl | hut
      · refine absurd ?_ hsP
        have hβt : β u = e (0, 0) := by rw [(hprop u huI).2.2, hat, hp0]
        rwa [hγI u huI, hat, hH0, ← hβt]
      · exact ⟨i, hwin u huI hut hs ▸ hcross⟩
    · have heq : ∀ᶠ x in 𝓝 u, γ x = β x :=
        eventually_of_mem (Ioo_mem_nhds (by linarith : t + δ / 2 < u) hu.2) fun x hx =>
          hγfix x ⟨hx.1.le, by linarith [hx.2]⟩
      rw [heq.self_of_nhds] at hs hsP
      obtain ⟨j, hj⟩ := hβ.crossing u hs hsP
      obtain ⟨φ, h1, h2, h3⟩ := hj
      exact ⟨j, φ, h1, Filter.EventuallyEq.trans heq h2, h3⟩
  · -- pins
    obtain ⟨u, hu, m, rfl⟩ : ∃ u ∈ Ico (t - δ / 2) (t - δ / 2 + 1), ∃ m : ℤ, s = u + m :=
      ⟨toIcoMod one_pos (t - δ / 2) s, toIcoMod_mem_Ico _ _ _, toIcoDiv one_pos (t - δ / 2) s,
        by simpa using (toIcoMod_add_toIcoDiv_zsmul one_pos (t - δ / 2) s).symm⟩
    have hper : ∀ f : SimpleClosedCurve (𝓡 2) F, ∀ x : ℝ, f (x + m) = f x := fun f x => by
      simpa using f.periodic.int_mul m x
    rw [hper] at hs
    suffices ∀ᶠ v in 𝓝[≠] u, γ v ∉ N.graph by
      rw [eventually_nhdsWithin_iff] at this ⊢
      filter_upwards [((continuous_sub_right (m : ℝ)).tendsto' (u + m) u (by simp)).eventually this]
        with v hv hne
      rw [show v = v - m + m by ring, hper]
      exact hv fun h => hne (by simp only [mem_singleton_iff] at h ⊢; linarith)
    rcases lt_or_ge u (t + δ) with hu' | hu'
    · have huI : u ∈ Ioo (t - δ) (t + δ) := ⟨by linarith [hu.1], hu'⟩
      have hut : u = t := by
        by_contra hut
        obtain ⟨k, hk, hkm⟩ := mem_iUnion₂.1 (hPi hs)
        rw [hγI u huI] at hkm
        exact sin_ne_zero_of_abs_lt (hprop u huI).2.1
          (fun h => hut (hinj huI htI (h.trans hat.symm))) (he.sin_eq_zero_of_mem_core hkm hk)
      subst hut
      have hne' : t' ≠ u := fun h => by
        rw [h, hat] at ht'a
        rw [← ht'a] at hx₁σ
        simp at hx₁σ
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds htI),
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne'.symm), self_mem_nhdsWithin] with v hv hvne hvu
      exact fun hg => hvne (hwin v hv hvu hg)
    · have heq : ∀ᶠ x in 𝓝 u, γ x = β x :=
        eventually_of_mem (Ioo_mem_nhds (by linarith : t + δ / 2 < u) hu.2) fun x hx =>
          hγfix x ⟨hx.1.le, by linarith [hx.2]⟩
      rw [heq.self_of_nhds] at hs
      filter_upwards [hβ.pin u hs, heq.filter_mono nhdsWithin_le_nhds] with v h1 h2
      rwa [h2]
  · -- the side
    have h1 : 0 < (τ * deriv a t) * (σ * τ * x₁) := mul_pos hτa hx₁σ
    have hτ2 : τ * τ = 1 := by rcases hτ with h | h <;> simp [h]
    have h2 : 0 < σ * (deriv a t * x₁) := by
      calc (0 : ℝ) < (τ * deriv a t) * (σ * τ * x₁) := h1
        _ = σ * (deriv a t * x₁) * (τ * τ) := by ring
        _ = σ * (deriv a t * x₁) := by rw [hτ2, mul_one]
    rcases lt_trichotomy t' t with h | h | h
    · have := hmono ht'Ioo htI h
      simp only [ht'a, hat, mul_zero] at this
      rcases hσ with hs | hs <;> rw [hs] at h2 ⊢ <;> nlinarith
    · rw [h, hat] at ht'a
      rw [← ht'a] at h2
      simp at h2
    · have := hmono htI ht'Ioo h
      simp only [ht'a, hat, mul_zero] at this
      rcases hσ with hs | hs <;> rw [hs] at h2 ⊢ <;> nlinarith
  · rw [abs_lt]
    constructor <;> linarith [ht'I.1, ht'I.2]
  · rcases lt_or_ge |s - t| δ with h | h
    · obtain ⟨h1, h2⟩ := abs_lt.1 h
      exact hwin s ⟨by linarith, by linarith⟩ (fun e => by simp [e] at hs0) hsg
    · refine absurd ?_ (hpin s hs0 (hs.trans_le hd1'))
      rcases le_abs.1 h with h' | h'
      · rwa [← hγfix s ⟨by linarith, by linarith [(abs_lt.1 hs).2]⟩]
      · rwa [← hγfix' s ⟨by linarith [(abs_lt.1 hs).1], by linarith⟩]

end IsCircleBand

end Canon.Necklace

end
