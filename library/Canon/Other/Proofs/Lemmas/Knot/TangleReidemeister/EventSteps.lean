import Canon.Other.Proofs.Lemmas.Analysis.CuspUnfolding
import Canon.Other.Proofs.Lemmas.Analysis.TangencyUnfolding
import Canon.Other.Proofs.Lemmas.Analysis.TransversalMeeting
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.EventStrands
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LHopital

/-!
# The moves at the events of a moving tangle

Near the time of a cusp, a tangency or a triple point the members at other times are generic,
and those before it are joined to those after it by one move.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff
open Canon.Link (planeCross)

namespace Canon

/-- A function comparable at `0` to an odd power of the variable has the sign of the variable. -/
lemma eventually_mul_pos_of_tendsto_div {g : ℝ → ℝ} {L : ℝ} {j : ℕ} (hL : 0 < L)
    (h : Tendsto (fun r => g r / r ^ (2 * j + 1)) (𝓝[≠] 0) (𝓝 L)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → 0 < r * g r := by
  filter_upwards [eventually_nhdsWithin_iff.1 (h.eventually (lt_mem_nhds hL))] with r hr hne
  have hpos : 0 < (r ^ (j + 1)) ^ 2 := pow_two_pos_of_ne_zero (pow_ne_zero _ hne)
  have e : r * g r = (r ^ (j + 1)) ^ 2 * (g r / r ^ (2 * j + 1)) := by
    have : r ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ hne
    field_simp
    ring
  rw [e]
  exact mul_pos hpos (hr hne)

namespace Tangle.Motion

variable {n m : ℕ} {T : Tangle n m} {H : T.Motion} {τ₀ : ℝ}

lemma hasDerivAt_plane (c : T.Component) (τ t : ℝ) :
    HasDerivAt (fun s => H.plane c (τ, s)) (partialParam (H.plane c) (τ, t)) t :=
  hasDerivAt_param ((H.contDiff_plane c).differentiable (by simp) _)

/-- A branch leaves an immersed point with increasing distance. -/
lemma eventually_away_of_ne {c : T.Component} {t : ℝ}
    (hv : partialParam (H.plane c) (τ₀, t) ≠ 0) :
    ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → 0 < r * radialRate (H.plane c (τ₀, t))
      (H.plane c (τ₀, t + r)) (partialParam (H.plane c) (τ₀, t + r)) := by
  set z := H.plane c (τ₀, t)
  set v := partialParam (H.plane c) (τ₀, t)
  have hS : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    rcases not_and_or.1 (fun e : v.1 = 0 ∧ v.2 = 0 => hv (Prod.ext e.1 e.2)) with e | e
    exacts [add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero e) (sq_nonneg _),
      add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero e)]
  refine eventually_mul_pos_of_tendsto_div (g := fun r => radialRate z (H.plane c (τ₀, t + r))
    (partialParam (H.plane c) (τ₀, t + r))) (j := 0) hS ?_
  have hd : Tendsto (fun r : ℝ => r⁻¹ • (H.plane c (τ₀, t + r) - z)) (𝓝[≠] 0) (𝓝 v) :=
    (H.hasDerivAt_plane c τ₀ t).tendsto_slope_zero
  have hp : Tendsto (fun r : ℝ => partialParam (H.plane c) (τ₀, t + r)) (𝓝[≠] 0) (𝓝 v) :=
    (((contDiff_partialParam (H.contDiff_plane c)).continuous.comp
      (continuous_const.prodMk (continuous_const.add continuous_id))).tendsto'
        0 v (by simp [v])).mono_left nhdsWithin_le_nhds
  have hlim := (hd.fst_nhds.mul hp.fst_nhds).add (hd.snd_nhds.mul hp.snd_nhds)
  rw [← pow_two, ← pow_two] at hlim
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun r hr => ?_)
  have hr' : r ≠ 0 := hr
  simp only [radialRate, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul,
    mul_zero, zero_add, pow_one]
  field_simp

/-- A branch leaves a cusp with increasing distance. -/
lemma eventually_away_of_cusp {c : T.Component} {t : ℝ}
    (h₁ : partialParam (H.plane c) (τ₀, t) = 0)
    (h₂ : partialParam (partialParam (H.plane c)) (τ₀, t) ≠ 0) :
    ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → 0 < r * radialRate (H.plane c (τ₀, t))
      (H.plane c (τ₀, t + r)) (partialParam (H.plane c) (τ₀, t + r)) := by
  set z := H.plane c (τ₀, t)
  set A := partialParam (partialParam (H.plane c)) (τ₀, t)
  set v := fun r : ℝ => partialParam (H.plane c) (τ₀, t + r)
  have hS : 0 < (A.1 ^ 2 + A.2 ^ 2) / 2 := by
    refine half_pos ?_
    rcases not_and_or.1 (fun e : A.1 = 0 ∧ A.2 = 0 => h₂ (Prod.ext e.1 e.2)) with e | e
    exacts [add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero e) (sq_nonneg _),
      add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero e)]
  refine eventually_mul_pos_of_tendsto_div (g := fun r => radialRate z (H.plane c (τ₀, t + r))
    (partialParam (H.plane c) (τ₀, t + r))) (j := 1) hS ?_
  have hd : Tendsto (fun r : ℝ => r⁻¹ • v r) (𝓝[≠] 0) (𝓝 A) := by
    refine (hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_param (τ := τ₀) (t := t)
      ((contDiff_partialParam (H.contDiff_plane c)).differentiable (by simp) _))).congr' ?_
    exact Eventually.of_forall fun r => by simp [v, h₁]
  -- by L'Hôpital the displacement is half of `A r ^ 2`
  have hq : ∀ L : ℝ × ℝ →L[ℝ] ℝ,
      Tendsto (fun r : ℝ => L (H.plane c (τ₀, t + r) - z) / r ^ 2) (𝓝[≠] 0) (𝓝 (L A / 2)) := by
    intro L
    have hf : ∀ r, HasDerivAt (fun u => L (H.plane c (τ₀, t + u) - z)) (L (v r)) r := fun r =>
      L.hasFDerivAt.comp_hasDerivAt r
        (((H.hasDerivAt_plane c τ₀ (t + r)).comp_const_add t r).sub_const z)
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun r => L (v r)) (g' := fun r => 2 * r)
      (Eventually.of_forall hf) (Eventually.of_forall fun r => ?_)
      (eventually_mem_nhdsWithin.mono fun r hr => mul_ne_zero two_ne_zero hr) ?_ ?_ ?_
    · simpa using hasDerivAt_pow 2 r
    · exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa [z] using (hf 0).continuousAt.tendsto)
    · exact ((continuous_pow 2).tendsto' (0 : ℝ) 0 (by simp)).mono_left nhdsWithin_le_nhds
    · refine (((L.continuous.tendsto A).comp hd).div_const 2).congr'
        (eventually_mem_nhdsWithin.mono fun r hr => ?_)
      have hr' : r ≠ 0 := hr
      simp only [comp_apply, map_smul, smul_eq_mul]
      field_simp
  have hlim := ((hq (.fst ℝ ℝ ℝ)).mul hd.fst_nhds).add ((hq (.snd ℝ ℝ ℝ)).mul hd.snd_nhds)
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hlim
  rw [show A.1 / 2 * A.1 + A.2 / 2 * A.2 = (A.1 ^ 2 + A.2 ^ 2) / 2 by ring] at hlim
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun r hr => ?_)
  have hr' : r ≠ 0 := hr
  simp only [radialRate, v, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  field_simp
  ring

/-- Near an immersed parameter the branch does not meet itself at nearby times. -/
lemma eventually_eq_of_plane_eq {c : T.Component} {t : ℝ}
    (hv : partialParam (H.plane c) (τ₀, t) ≠ 0) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (τ₀, t, t),
      H.plane c (p.1, p.2.1) = H.plane c (p.1, p.2.2) → p.2.1 = p.2.2 := by
  have hlim : Tendsto (fun p : ℝ × ℝ => deriv (fun u => H.plane c (p.1, u)) p.2)
      (𝓝 τ₀ ×ˢ 𝓝[univ] t) (𝓝 (partialParam (H.plane c) (τ₀, t))) := by
    simp only [(H.hasDerivAt_plane c _ _).deriv, nhdsWithin_univ, ← nhds_prod_eq]
    exact (contDiff_partialParam (H.contDiff_plane c)).continuous.tendsto (τ₀, t)
  have h := eventually_injective_near (f := fun τ u => H.plane c (τ, u)) ordConnected_univ
    (Eventually.of_forall fun τ u => (H.hasDerivAt_plane c τ u).differentiableAt) hlim hv
  simpa only [nhdsWithin_univ, ← nhds_prod_eq] using h

namespace IsWindowAt

variable {k : ℕ} {a : Fin k → T.Component × ℝ} {w : ℝ}

/-- Whatever holds of meetings close to the centres holds of all meetings in the windows. -/
theorem eventually_meeting (h : H.IsWindowAt τ₀ a w) {P : Fin k → Fin k → ℝ → ℝ → ℝ → Prop}
    (hP : ∀ l l', ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (τ₀, (a l).2, (a l').2),
      H.plane (a l).1 (p.1, p.2.1) = H.plane (a l').1 (p.1, p.2.2) →
        (l = l' ∧ p.2.1 = p.2.2) ∨ P l l' p.1 p.2.1 p.2.2) :
    ∀ᶠ τ in 𝓝 τ₀, ∀ l l' x y, |x - (a l).2| ≤ w → |y - (a l').2| ≤ w →
      H.plane (a l).1 (τ, x) = H.plane (a l').1 (τ, y) → (l = l' ∧ x = y) ∨ P l l' τ x y := by
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ τ in 𝓝 τ₀, ∀ l l' x y, |x - (a l).2| < η →
      |y - (a l').2| < η → H.plane (a l).1 (τ, x) = H.plane (a l').1 (τ, y) →
      (l = l' ∧ x = y) ∨ P l l' τ x y := by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ l l', ∀ᶠ τ in 𝓝 τ₀, ∀ x y, |x - (a l).2| < η →
        |y - (a l').2| < η → H.plane (a l).1 (τ, x) = H.plane (a l').1 (τ, y) →
        (l = l' ∧ x = y) ∨ P l l' τ x y := by
      refine eventually_all.2 fun l => eventually_all.2 fun l' => ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hP l l')
      filter_upwards [Ioo_mem_nhdsGT hδ] with η hη
      filter_upwards [Metric.ball_mem_nhds τ₀ hδ] with τ hτ x y hx hy
      refine hball (y := (τ, x, y)) ?_
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_lt hτ (max_lt (hx.trans hη.2) (hy.trans hη.2))
    exact this.mono fun η h => eventually_all.2 fun l => eventually_all.2 fun l' => h l l'
  obtain ⟨η, hη, hη₀⟩ :=
    (hev.and (eventually_mem_nhdsWithin : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioi 0)).exists
  filter_upwards [hη, h.eventually_near h.pos (by linarith [h.lt]) (η := η) hη₀] with
    τ hτ hn l l' x y hx hy he
  rcases hn 1 ⟨zero_le_one, le_rfl⟩ l l' x y hx hy (by simpa [plane] using he) with h' | ⟨hx', hy'⟩
  exacts [Or.inl h', hτ l l' x y hx' hy' he]

/-- The branches in the windows are immersed at the times at which they are so near the
centres. -/
theorem eventually_immersed (h : H.IsWindowAt τ₀ a w) {Q : ℝ → Prop}
    (hQ : ∀ l, ∀ᶠ p : ℝ × ℝ in 𝓝 (τ₀, (a l).2),
      Q p.1 → partialParam (H.plane (a l).1) p ≠ 0) :
    ∀ᶠ τ in 𝓝 τ₀, Q τ → ∀ l x, |x - (a l).2| ≤ w →
      partialParam (H.plane (a l).1) (τ, x) ≠ 0 := by
  have : ∀ᶠ τ in 𝓝 τ₀, ∀ l, ∀ x ∈ Icc ((a l).2 - w) ((a l).2 + w),
      Q τ → partialParam (H.plane (a l).1) (τ, x) ≠ 0 := by
    refine eventually_all.2 fun l => isCompact_Icc.eventually_forall_of_forall_eventually
      fun x hx => ?_
    by_cases hc : x = (a l).2
    · subst hc
      exact hQ l
    · refine ((contDiff_partialParam (H.contDiff_plane _)).continuous.continuousAt.eventually_ne
        (h.partialParam_ne l (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) hc)).mono
          fun p hp _ => hp
  filter_upwards [this] with τ hτ hQτ l x hx
  rw [abs_le] at hx
  exact hτ l x ⟨by linarith [hx.1], by linarith [hx.2]⟩ hQτ

end IsWindowAt

/-- The generic members near the time of a cusp are equivalent. -/
theorem IsCuspAt.exists_nhds {x : T.Component × ℝ} (hc : H.IsCuspAt τ₀ x) :
    ∃ U ∈ 𝓝 τ₀, (∀ u ∈ U, ∀ hu : u ∈ Icc (0 : ℝ) 1, u ≠ τ₀ → (H.member hu).IsGeneric) ∧
      ∀ u ∈ U, ∀ v ∈ U, ∀ (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1),
        (H.member hu).IsGeneric → (H.member hv).IsGeneric →
          (H.member hu).ReidemeisterEquiv (H.member hv) := by
  obtain ⟨c, t₀⟩ := x
  have hzero : ∀ l : Fin 1, l = 0 := fun l => Subsingleton.elim l 0
  have hunf := exists_cusp_unfolding (H.contDiff_plane c) rfl hc.eq_zero hc.third_ne hc.speed_ne
  have hA : partialParam (partialParam (H.plane c)) (τ₀, t₀) ≠ 0 := fun e => hc.third_ne (by
    simp [Link.planeCross, e])
  obtain ⟨w, -, hw⟩ := hc.event.exists_isWindowAt (fun l l' => by
    obtain ⟨l₁, r₁, κ, -, hl, hr, -, -, hev⟩ := hunf 1 one_pos
    rw [hzero l, hzero l']
    filter_upwards [prod_mem_nhds (Ioo_mem_nhds hl hr) (Ioo_mem_nhds hl hr)] with p hp he
    exact Or.inl ⟨rfl, hev.self_of_nhds.1 (by simp) (Ioo_subset_Icc_self hp.1)
      (Ioo_subset_Icc_self hp.2) he⟩) (fun l => by
    rw [hzero l]
    exact eventually_away_of_cusp hc.eq_zero hA) one_pos
  obtain ⟨l₁, r₁, κ, hlw, hl, hr, hrw, hκ, hev⟩ := hunf w hw.pos
  have hwin : ∀ s ∈ Icc l₁ r₁, |s - t₀| ≤ w := fun s hs =>
    abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- the meetings in the window
  have hmeet := hw.eventually_meeting (P := fun _ _ _ x y => x ∈ Icc l₁ r₁ ∧ y ∈ Icc l₁ r₁)
    fun l l' => by
      rw [hzero l, hzero l']
      filter_upwards [prod_mem_nhds (univ_mem (f := 𝓝 τ₀))
        (prod_mem_nhds (Ioo_mem_nhds hl hr) (Ioo_mem_nhds hl hr))] with p hp _
      exact Or.inr ⟨Ioo_subset_Icc_self hp.2.1, Ioo_subset_Icc_self hp.2.2⟩
  have himm := hw.eventually_immersed (Q := fun τ => τ ≠ τ₀) fun l => by
    rw [hzero l]
    filter_upwards [prod_mem_nhds hev (Ioo_mem_nhds hl hr)] with p hp hne
    exact hp.1.2.1 hne _ (Ioo_subset_Icc_self hp.2)
  -- the crossings in the window on either side
  have hcr : ∀ᶠ τ in 𝓝 τ₀,
      (0 < κ * (τ - τ₀) → H.windowCrossings τ ![(c, t₀)] w 0 0 = ∅) ∧
      (κ * (τ - τ₀) < 0 → ∃ p, H.windowCrossings τ ![(c, t₀)] w 0 0 = {p} ∧
        planeCross (partialParam (H.plane c) (τ, p.1)) (partialParam (H.plane c) (τ, p.2)) ≠ 0) := by
    filter_upwards [hev, hmeet] with τ hu hm
    refine ⟨fun hside => eq_empty_iff_forall_notMem.2 ?_, fun hside => ?_⟩
    · rintro ⟨x, y⟩ ⟨hx, hy, he, hlt⟩
      obtain ⟨hx', hy'⟩ := (hm 0 0 x y hx hy he).resolve_left fun e => (hlt rfl).ne e.2
      exact (hlt rfl).ne (hu.1 hside.le hx' hy' he)
    · obtain ⟨u, v, hlu, huv, hvr, he, hne, huniq⟩ := hu.2.2 hside
      refine ⟨(u, v), Set.ext fun ⟨x, y⟩ => ⟨fun ⟨hx, hy, hxy, hlt⟩ => ?_, ?_⟩, hne⟩
      · obtain ⟨hx', hy'⟩ := (hm 0 0 x y hx hy hxy).resolve_left fun e => (hlt rfl).ne e.2
        obtain ⟨rfl, rfl⟩ := huniq x hx' y hy' (hlt rfl) hxy
        rfl
      · rintro ⟨rfl, rfl⟩
        exact ⟨hwin u ⟨hlu, huv.le.trans hvr⟩, hwin v ⟨hlu.trans huv.le, hvr⟩, he, fun _ => huv⟩
  obtain ⟨σ, hstr⟩ := hw.exists_strands
  refine exists_nhds_of_step hc.event.time_mem (fun hg => ?_) ?_ ?_
  · refine ((H.isGeneric_member_iff _).1 hg).immersed c t₀ (hc.event.mem 0)
      (Set.notMem_empty _) ?_
    exact (H.partialParam_plane c τ₀ t₀).symm.trans hc.eq_zero
  · filter_upwards [hw.eventually_isGeneric, himm, hcr] with τ hgen him hcr hne hτ
    have hcross : ∀ l l' x y, |x - (![(c, t₀)] l).2| ≤ w → |y - (![(c, t₀)] l').2| ≤ w →
        H.plane (![(c, t₀)] l).1 (τ, x) = H.plane (![(c, t₀)] l').1 (τ, y) → x ≠ y →
        κ * (τ - τ₀) < 0 ∧ ∃ p, H.windowCrossings τ ![(c, t₀)] w 0 0 = {p} ∧
          planeCross (partialParam (H.plane c) (τ, p.1)) (partialParam (H.plane c) (τ, p.2)) ≠ 0 ∧
          (p = (x, y) ∨ p = (y, x)) := by
      intro l l' x y hx hy he hxy
      rw [hzero l] at hx he
      rw [hzero l'] at hy he
      have hmem : ∃ q, q ∈ H.windowCrossings τ ![(c, t₀)] w 0 0 ∧ (q = (x, y) ∨ q = (y, x)) := by
        rcases hxy.lt_or_gt with h | h
        exacts [⟨_, ⟨hx, hy, he, fun _ => h⟩, Or.inl rfl⟩,
          ⟨_, ⟨hy, hx, he.symm, fun _ => h⟩, Or.inr rfl⟩]
      obtain ⟨q, hq, hq'⟩ := hmem
      rcases (mul_ne_zero hκ (sub_ne_zero.2 hne)).lt_or_gt with h | h
      · obtain ⟨p, hp, hpc⟩ := hcr.2 h
        rw [hp, mem_singleton_iff] at hq
        exact ⟨h, p, hp, hpc, hq ▸ hq'⟩
      · rw [hcr.1 h] at hq
        exact absurd hq (notMem_empty q)
    refine hgen hτ (him hne) (fun l l' x y hx hy he hd => ?_) fun p q r hp hq hr e₁ e₂ => ?_
    · have hxy : x ≠ y := fun e => hd ⟨(hzero l).trans (hzero l').symm, e⟩
      obtain ⟨-, p, -, hpc, hp⟩ := hcross l l' x y hx hy he hxy
      rw [hzero l, hzero l']
      rcases hp with rfl | rfl
      · exact hpc
      · intro h0
        refine hpc ?_
        simp only [Link.planeCross, Matrix.cons_val_zero] at h0 ⊢
        linarith
    · by_contra! hd
      have hne' : ∀ {p q : Fin 1 × ℝ}, p ≠ q → p.2 ≠ q.2 := fun h e =>
        h (Prod.ext ((hzero _).trans (hzero _).symm) e)
      obtain ⟨-, s, hs, -, h₁⟩ := hcross _ _ _ _ hp hq e₁ (hne' hd.1)
      obtain ⟨-, s', hs', -, h₂⟩ := hcross _ _ _ _ hp hr e₂ (hne' hd.2.1)
      obtain rfl : s = s' := Set.singleton_eq_singleton_iff.1 (hs.symm.trans hs')
      rcases h₁ with rfl | rfl <;> rcases h₂ with e | e <;>
        obtain ⟨ea, eb⟩ := Prod.ext_iff.1 e <;> simp only at ea eb
      all_goals first
      | exact hne' hd.1 ea.symm
      | exact hne' hd.2.2 ea
      | exact hne' hd.2.2 eb
      | exact hne' hd.2.1 ea
  · rw [nhds_prod_eq] at hstr ⊢
    filter_upwards [hstr, hcr.prod_mk hcr] with q hq hcq h₁ h₂ hu hv gu gv
    obtain ⟨γ, γ', hγ, hγ', g, g', e, e', hag, hag', -, hC, hC'⟩ := hq hu hv gu gv
    refine .trans _ _ _ (.symm _ _ e) (.trans _ _ _ (.rel _ _ ⟨g, g', Or.inr ?_⟩) e')
    rcases hκ.lt_or_gt with hk | hk
    · obtain ⟨p, hp, -⟩ := hcq.2.2 (mul_neg_of_neg_of_pos hk (sub_pos.2 h₂))
      exact Or.inl ⟨g, g', σ, σ, hag, (hC 0 0).1.trans (hcq.1.1 (mul_pos_of_neg_of_neg hk
        (sub_neg.2 h₁))), p, (hC' 0 0).1.trans hp⟩
    · obtain ⟨p, hp, -⟩ := hcq.1.2 (mul_neg_of_pos_of_neg hk (sub_neg.2 h₁))
      exact Or.inr (Or.inl ⟨g', g, σ, σ, hag', (hC' 0 0).1.trans (hcq.2.1 (mul_pos hk (sub_pos.2 h₂))),
        p, (hC 0 0).1.trans hp⟩)

/-- The generic members near the time of a tangency are equivalent. -/
theorem IsTangencyAt.exists_nhds {a b : T.Component × ℝ} (hc : H.IsTangencyAt τ₀ a b) :
    ∃ U ∈ 𝓝 τ₀, (∀ u ∈ U, ∀ hu : u ∈ Icc (0 : ℝ) 1, u ≠ τ₀ → (H.member hu).IsGeneric) ∧
      ∀ u ∈ U, ∀ v ∈ U, ∀ (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1),
        (H.member hu).IsGeneric → (H.member hv).IsGeneric →
          (H.member hu).ReidemeisterEquiv (H.member hv) := by
  obtain ⟨c₀, hpar, hcurv⟩ := hc.curvature_ne
  have hunf := exists_tangency_unfolding (H.contDiff_plane a.1) (H.contDiff_plane b.1)
    (hc.event.meets 0 1) rfl hc.right_ne hpar (by simpa [Link.planeCross] using hcurv)
    (by simpa [Link.planeCross] using hc.speed_ne)
  have himm₀ : ∀ l : Fin 2, partialParam (H.plane (![a, b] l).1) (τ₀, (![a, b] l).2) ≠ 0 := by
    simp [Fin.forall_fin_two, hc.left_ne, hc.right_ne]
  have hcases : ∀ l l' : Fin 2, l ≠ l' → (l = 0 ∧ l' = 1) ∨ (l = 1 ∧ l' = 0) := by decide
  obtain ⟨w, -, hw⟩ := hc.event.exists_isWindowAt (fun l l' => by
    rcases eq_or_ne l l' with rfl | hne
    · have hmap : Tendsto (fun p : ℝ × ℝ => (τ₀, p.1, p.2))
          (𝓝 ((![a, b] l).2, (![a, b] l).2)) (𝓝 (τ₀, (![a, b] l).2, (![a, b] l).2)) :=
        Continuous.tendsto' (by fun_prop) _ _ rfl
      exact (hmap.eventually (eventually_eq_of_plane_eq (himm₀ l))).mono
        fun p hp he => Or.inl ⟨rfl, hp he⟩
    obtain ⟨δ, ρ, κ, hδ, -, hρ, -, -, hev⟩ := hunf 1 one_pos
    have huniq := hev.self_of_nhds.2.1 rfl
    have hs := Icc_mem_nhds (show a.2 - δ < a.2 by linarith) (show a.2 < a.2 + δ by linarith)
    have ht := Icc_mem_nhds (show b.2 - ρ < b.2 by linarith) (show b.2 < b.2 + ρ by linarith)
    rcases hcases l l' hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · filter_upwards [prod_mem_nhds hs ht] with p hp he
      exact Or.inr (huniq _ hp.1 _ hp.2 he)
    · filter_upwards [prod_mem_nhds ht hs] with p hp he
      exact Or.inr (huniq _ hp.2 _ hp.1 he.symm).symm) (fun l =>
    eventually_away_of_ne (himm₀ l)) one_pos
  obtain ⟨δ, ρ, κ, hδ, hδw, hρ, hρw, hκ, hev⟩ := hunf w hw.pos
  -- the order of heights
  have hy₀ : H.curve a.1 (τ₀, a.2) 1 ≠ H.curve b.1 (τ₀, b.2) 1 := fun h => by
    obtain ⟨h₀, h₂⟩ := Prod.ext_iff.1 (hc.event.meets 0 1)
    refine absurd (hc.event.injective 0 1 ?_) (by decide)
    ext i
    fin_cases i
    exacts [h₀, h, h₂]
  set d := H.curve b.1 (τ₀, b.2) 1 - H.curve a.1 (τ₀, a.2) 1 with hddef
  have hd : d ≠ 0 := sub_ne_zero.2 (Ne.symm hy₀)
  -- the meetings in the windows
  have hmeet := hw.eventually_meeting (P := fun l l' τ x y =>
      (l = 0 ∧ l' = 1 ∧ x ∈ Icc (a.2 - δ) (a.2 + δ) ∧ y ∈ Icc (b.2 - ρ) (b.2 + ρ) ∧
        0 < d * (H.curve b.1 (τ, y) 1 - H.curve a.1 (τ, x) 1)) ∨
      (l = 1 ∧ l' = 0 ∧ y ∈ Icc (a.2 - δ) (a.2 + δ) ∧ x ∈ Icc (b.2 - ρ) (b.2 + ρ) ∧
        0 < d * (H.curve b.1 (τ, x) 1 - H.curve a.1 (τ, y) 1))) fun l l' => by
    rcases eq_or_ne l l' with rfl | hne
    · exact (eventually_eq_of_plane_eq (himm₀ l)).mono fun p hp he => Or.inl ⟨rfl, hp he⟩
    have hs := Icc_mem_nhds (show a.2 - δ < a.2 by linarith) (show a.2 < a.2 + δ by linarith)
    have ht := Icc_mem_nhds (show b.2 - ρ < b.2 by linarith) (show b.2 < b.2 + ρ by linarith)
    have hy : Continuous fun p : ℝ × ℝ × ℝ =>
        d * (H.curve b.1 (p.1, p.2.2) 1 - H.curve a.1 (p.1, p.2.1) 1) :=
      continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
        ((H.contDiff b.1).continuous.comp (by fun_prop))).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
          ((H.contDiff a.1).continuous.comp (by fun_prop))))
    have hy' : Continuous fun p : ℝ × ℝ × ℝ =>
        d * (H.curve b.1 (p.1, p.2.1) 1 - H.curve a.1 (p.1, p.2.2) 1) :=
      hy.comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.2, p.2.1)) (by fun_prop)
    rcases hcases l l' hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · filter_upwards [prod_mem_nhds (univ_mem (f := 𝓝 τ₀)) (prod_mem_nhds hs ht),
        (hy.continuousAt (x := (τ₀, a.2, b.2))).eventually
          (lt_mem_nhds (show 0 < d * d from mul_self_pos.2 hd))] with p hp hpy _
      exact Or.inr (Or.inl ⟨rfl, rfl, hp.2.1, hp.2.2, hpy⟩)
    · filter_upwards [prod_mem_nhds (univ_mem (f := 𝓝 τ₀)) (prod_mem_nhds ht hs),
        (hy'.continuousAt (x := (τ₀, b.2, a.2))).eventually
          (lt_mem_nhds (show 0 < d * d from mul_self_pos.2 hd))] with p hp hpy _
      exact Or.inr (Or.inr ⟨rfl, rfl, hp.2.2, hp.2.1, hpy⟩)
  have himm := hw.eventually_immersed (Q := fun _ => True) fun l =>
    ((contDiff_partialParam (H.contDiff_plane _)).continuous.continuousAt.eventually_ne
      (himm₀ l)).mono fun p hp _ => hp
  obtain ⟨σ, hstr⟩ := hw.exists_strands
  refine exists_nhds_of_step hc.event.time_mem (fun hg => ?_) ?_ ?_
  · refine ((H.isGeneric_member_iff _).1 hg).transverse a b (hc.event.mem 0) (hc.event.mem 1)
      (fun h => h.1.elim) (hc.event.meets 0 1) (fun e => absurd (hc.event.injective 0 1 e)
        (by decide)) ?_
    rw [← H.partialParam_plane, ← H.partialParam_plane, hpar]
    simp [Link.planeCross]
    ring
  · filter_upwards [hw.eventually_isGeneric, himm, hmeet, hev] with τ hgen him hm hu hne hτ
    have hpair : ∀ s ∈ Icc (a.2 - δ) (a.2 + δ), ∀ t ∈ Icc (b.2 - ρ) (b.2 + ρ),
        H.plane a.1 (τ, s) = H.plane b.1 (τ, t) →
        planeCross (partialParam (H.plane a.1) (τ, s)) (partialParam (H.plane b.1) (τ, t)) ≠ 0 := by
      intro s hs t ht he
      rcases (mul_ne_zero hκ (sub_ne_zero.2 hne)).lt_or_gt with h | h
      · obtain ⟨p, q, p', q', -, -, -, -, -, -, -, hprod, huniq⟩ := hu.2.2 h
        rcases huniq s hs t ht he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [left_ne_zero_of_mul hprod.ne, right_ne_zero_of_mul hprod.ne]
      · exact absurd he (hu.1 h s hs t ht)
    refine hgen hτ (him trivial) (fun l l' x y hx hy he hd' => ?_) fun p q r hp hq hr e₁ e₂ => ?_
    · rcases (hm l l' x y hx hy he).resolve_left hd' with
        ⟨rfl, rfl, hs, ht, -⟩ | ⟨rfl, rfl, hs, ht, -⟩
      · exact hpair x hs y ht he
      · intro h0
        refine hpair y hs x ht he.symm ?_
        simp [Link.planeCross] at h0 ⊢
        linarith
    · by_contra! hd'
      have hl : ∀ {p q : Fin 2 × ℝ}, |p.2 - (![a, b] p.1).2| ≤ w → |q.2 - (![a, b] q.1).2| ≤ w →
          H.plane (![a, b] p.1).1 (τ, p.2) = H.plane (![a, b] q.1).1 (τ, q.2) → p ≠ q →
          p.1 ≠ q.1 := fun hp hq he hne => by
        rcases hm _ _ _ _ hp hq he with ⟨e₁, e₂⟩ | ⟨e₁, e₂, -⟩ | ⟨e₁, e₂, -⟩
        · exact absurd (Prod.ext e₁ e₂) hne
        all_goals rw [e₁, e₂]; decide
      have a₁ := hl hp hq e₁ hd'.1
      have a₂ := hl hp hr e₂ hd'.2.1
      have a₃ := hl hq hr (e₁.symm.trans e₂) hd'.2.2
      revert a₁ a₂ a₃
      generalize p.1 = i, q.1 = j, r.1 = l
      decide +revert
  · have hcr : ∀ᶠ τ in 𝓝 τ₀,
        (0 < κ * (τ - τ₀) → ∀ i j, H.windowCrossings τ ![a, b] w i j = ∅) ∧
        (κ * (τ - τ₀) < 0 → (∀ i, H.windowCrossings τ ![a, b] w i i = ∅) ∧
          (H.windowCrossings τ ![a, b] w 0 1).ncard = 2 ∧
          ((∀ p ∈ H.windowCrossings τ ![a, b] w 0 1,
            H.curve (![a, b] 0).1 (τ, p.1) 1 < H.curve (![a, b] 1).1 (τ, p.2) 1) ∨
           ∀ p ∈ H.windowCrossings τ ![a, b] w 1 0,
            H.curve (![a, b] 1).1 (τ, p.1) 1 < H.curve (![a, b] 0).1 (τ, p.2) 1)) := by
      filter_upwards [hmeet, hev] with τ hm hu
      have hself : ∀ i, H.windowCrossings τ ![a, b] w i i = ∅ := fun i =>
        eq_empty_iff_forall_notMem.2 fun p ⟨hx, hy, he, hlt⟩ => by
          rcases hm i i _ _ hx hy he with ⟨-, e⟩ | ⟨e₁, e₂, -⟩ | ⟨e₁, e₂, -⟩
          · exact (hlt rfl).ne e
          all_goals exact absurd (e₁.symm.trans e₂) (by decide)
      refine ⟨fun hside i j => ?_, fun hside => ⟨hself, ?_, ?_⟩⟩
      · rcases eq_or_ne i j with rfl | hij
        · exact hself i
        refine eq_empty_iff_forall_notMem.2 fun p ⟨hx, hy, he, _⟩ => ?_
        rcases (hm i j _ _ hx hy he).resolve_left fun e => hij e.1 with
          ⟨rfl, rfl, hs, ht, -⟩ | ⟨rfl, rfl, hs, ht, -⟩
        · exact hu.1 hside _ hs _ ht he
        · exact hu.1 hside _ hs _ ht he.symm
      · obtain ⟨p, q, p', q', hp, hq, hp', hq', hpq, ep, eq', -, huniq⟩ := hu.2.2 hside
        have hmem : ∀ {s t}, s ∈ Icc (a.2 - δ) (a.2 + δ) → t ∈ Icc (b.2 - ρ) (b.2 + ρ) →
            H.plane a.1 (τ, s) = H.plane b.1 (τ, t) →
            (s, t) ∈ H.windowCrossings τ ![a, b] w 0 1 := fun hs ht he =>
          ⟨abs_le.2 ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩,
            abs_le.2 ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩, by simpa using he,
            fun h => absurd h (by decide)⟩
        have heq : H.windowCrossings τ ![a, b] w 0 1 = {(p, p'), (q, q')} := by
          ext ⟨x, y⟩
          constructor
          · rintro ⟨hx, hy, he, -⟩
            rcases (hm 0 1 x y hx hy he).resolve_left fun e => absurd e.1 (by decide) with
              ⟨-, -, hs, ht, -⟩ | ⟨e, -⟩
            · rcases huniq x hs y ht he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [Or.inl rfl, Or.inr rfl]
            · exact absurd e (by decide)
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            exacts [hmem hp hp' ep, hmem hq hq' eq']
        rw [heq, ncard_pair (fun e => hpq.ne (congrArg Prod.fst e))]
      · rcases hd.lt_or_gt with hd₀ | hd₀
        · refine Or.inr fun p ⟨hx, hy, he, _⟩ => ?_
          rcases (hm 1 0 _ _ hx hy he).resolve_left fun e => absurd e.1 (by decide) with
            ⟨e, -⟩ | ⟨-, -, -, -, hpos⟩
          · exact absurd e (by decide)
          · have := neg_of_mul_pos_right hpos hd₀.le
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            linarith
        · refine Or.inl fun p ⟨hx, hy, he, _⟩ => ?_
          rcases (hm 0 1 _ _ hx hy he).resolve_left fun e => absurd e.1 (by decide) with
            ⟨-, -, -, -, hpos⟩ | ⟨e, -⟩
          · have := pos_of_mul_pos_right hpos hd₀.le
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            linarith
          · exact absurd e (by decide)
    rw [nhds_prod_eq] at hstr ⊢
    filter_upwards [hstr, hcr.prod_mk hcr] with q hq hcq h₁ h₂ hu hv gu gv
    obtain ⟨γ, γ', hγ, hγ', g, g', e, e', hag, hag', -, hC, hC'⟩ := hq hu hv gu gv
    refine .trans _ _ _ (.symm _ _ e) (.trans _ _ _ (.rel _ _ ⟨g, g',
      Or.inr (Or.inr (Or.inr ?_))⟩) e')
    rcases hκ.lt_or_gt with hk | hk
    · have hn := hcq.1.1 (mul_pos_of_neg_of_neg hk (sub_neg.2 h₁))
      obtain ⟨hs, hcard, hov⟩ := hcq.2.2 (mul_neg_of_neg_of_pos hk (sub_pos.2 h₂))
      exact Or.inl ⟨g, g', σ, σ, hag, fun i j => (hC i j).1.trans (hn i j),
        fun i => (hC' i i).1.trans (hs i), by rw [(hC' 0 1).1]; exact hcard,
        hov.imp (hC' 0 1).2 (hC' 1 0).2⟩
    · have hn := hcq.2.1 (mul_pos hk (sub_pos.2 h₂))
      obtain ⟨hs, hcard, hov⟩ := hcq.1.2 (mul_neg_of_pos_of_neg hk (sub_neg.2 h₁))
      exact Or.inr (Or.inl ⟨g', g, σ, σ, hag', fun i j => (hC' i j).1.trans (hn i j),
        fun i => (hC i i).1.trans (hs i), by rw [(hC 0 1).1]; exact hcard,
        hov.imp (hC 0 1).2 (hC 1 0).2⟩)

/-- The generic members near the time of a triple point are equivalent. -/
theorem IsTripleAt.exists_nhds {a : Fin 3 → T.Component × ℝ} (hc : H.IsTripleAt τ₀ a) :
    ∃ U ∈ 𝓝 τ₀, (∀ u ∈ U, ∀ hu : u ∈ Icc (0 : ℝ) 1, u ≠ τ₀ → (H.member hu).IsGeneric) ∧
      ∀ u ∈ U, ∀ v ∈ U, ∀ (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1),
        (H.member hu).IsGeneric → (H.member hv).IsGeneric →
          (H.member hu).ReidemeisterEquiv (H.member hv) := by
  have himm₀ : ∀ l, partialParam (H.plane (a l).1) (τ₀, (a l).2) ≠ 0 := fun l e => by
    obtain ⟨l', hl'⟩ : ∃ l', l ≠ l' := exists_ne l |>.imp fun _ h => h.symm
    exact hc.cross_ne l l' hl' (by simp [Link.planeCross, e])
  have hcont : ∀ l l', l ≠ l' → ∃ S S' : ℝ → ℝ, S τ₀ = (a l).2 ∧ S' τ₀ = (a l').2 ∧
      DifferentiableAt ℝ S τ₀ ∧ DifferentiableAt ℝ S' τ₀ ∧
      (∀ᶠ τ in 𝓝 τ₀, H.plane (a l).1 (τ, S τ) = H.plane (a l').1 (τ, S' τ)) ∧
      ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, (a l).2, (a l').2),
        H.plane (a l).1 (z.1, z.2.1) = H.plane (a l').1 (z.1, z.2.2) →
          z.2.1 = S z.1 ∧ z.2.2 = S' z.1 := fun l l' h =>
    exists_meeting_continuation (H.contDiff_plane _) (H.contDiff_plane _) (hc.event.meets l l')
      (hc.cross_ne l l' h)
  choose! S S' hS hS' hSd hSd' hSm hSu using hcont
  obtain ⟨w, -, hw⟩ := hc.event.exists_isWindowAt (fun l l' => by
    have hmap : Tendsto (fun p : ℝ × ℝ => (τ₀, p.1, p.2)) (𝓝 ((a l).2, (a l').2))
        (𝓝 (τ₀, (a l).2, (a l').2)) := Continuous.tendsto' (by fun_prop) _ _ rfl
    rcases eq_or_ne l l' with rfl | hne
    · exact (hmap.eventually (eventually_eq_of_plane_eq (himm₀ l))).mono
        fun p hp he => Or.inl ⟨rfl, hp he⟩
    · filter_upwards [hmap.eventually (hSu l l' hne)] with p hp he
      obtain ⟨e₁, e₂⟩ := hp he
      exact Or.inr ⟨e₁.trans (hS l l' hne), e₂.trans (hS' l l' hne)⟩)
    (fun l => eventually_away_of_ne (himm₀ l)) one_pos
  have hmeet := hw.eventually_meeting (P := fun l l' τ x y => l ≠ l' ∧ x = S l l' τ ∧
      y = S' l l' τ ∧
      planeCross (partialParam (H.plane (a l).1) (τ, x))
        (partialParam (H.plane (a l').1) (τ, y)) ≠ 0 ∧
      (l < l' → H.curve (a l).1 (τ, x) 1 < H.curve (a l').1 (τ, y) 1)) fun l l' => by
    rcases eq_or_ne l l' with rfl | hne
    · exact (eventually_eq_of_plane_eq (himm₀ l)).mono fun p hp he => Or.inl ⟨rfl, hp he⟩
    have hπ : ∀ c, Continuous fun q : ℝ × ℝ => partialParam (H.plane c) q := fun c =>
      (contDiff_partialParam (H.contDiff_plane c)).continuous
    have hc₁ : Continuous fun p : ℝ × ℝ × ℝ =>
        planeCross (partialParam (H.plane (a l).1) (p.1, p.2.1))
          (partialParam (H.plane (a l').1) (p.1, p.2.2)) := by
      have e₁ := (hπ (a l).1).comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) (by fun_prop)
      have e₂ := (hπ (a l').1).comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.2)) (by fun_prop)
      simp only [Link.planeCross]
      exact (e₁.fst.mul e₂.snd).sub (e₁.snd.mul e₂.fst)
    have hy : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (τ₀, (a l).2, (a l').2),
        l < l' → H.curve (a l).1 (p.1, p.2.1) 1 < H.curve (a l').1 (p.1, p.2.2) 1 := by
      by_cases hll : l < l'
      · have e₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
          ((H.contDiff (a l).1).continuous.comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))
            (by fun_prop))
        have e₂ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
          ((H.contDiff (a l').1).continuous.comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.2))
            (by fun_prop))
        exact ((e₁.continuousAt (x := (τ₀, (a l).2, (a l').2))).eventually_lt e₂.continuousAt
          (hc.over l l' hll)).mono fun p hp _ => hp
      · exact Eventually.of_forall fun p h => absurd h hll
    filter_upwards [hSu l l' hne, (hc₁.continuousAt (x := (τ₀, (a l).2, (a l').2))).eventually_ne
      (hc.cross_ne l l' hne), hy] with p hp hpc hpy he
    exact Or.inr ⟨hne, (hp he).1, (hp he).2, hpc, hpy⟩
  have himm := hw.eventually_immersed (Q := fun _ => True) fun l =>
    ((contDiff_partialParam (H.contDiff_plane _)).continuous.continuousAt.eventually_ne
      (himm₀ l)).mono fun p hp _ => hp
  -- the two crossings on a strand change places
  have hder : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → deriv (S i j) τ₀ ≠ deriv (S i l) τ₀ := by
    intro i j l hij hil hjl hα
    have hvel : ∀ j, i ≠ j →
        partialTime (H.plane (a i).1) (τ₀, (a i).2) +
            deriv (S i j) τ₀ • partialParam (H.plane (a i).1) (τ₀, (a i).2) =
          partialTime (H.plane (a j).1) (τ₀, (a j).2) +
            deriv (S' i j) τ₀ • partialParam (H.plane (a j).1) (τ₀, (a j).2) := fun j hj => by
      have h₁ := hasDerivAt_along (hSd i j hj).hasDerivAt
        ((H.contDiff_plane (a i).1).differentiable (by simp) (τ₀, S i j τ₀))
      have h₂ := hasDerivAt_along (hSd' i j hj).hasDerivAt
        ((H.contDiff_plane (a j).1).differentiable (by simp) (τ₀, S' i j τ₀))
      rw [hS i j hj] at h₁
      rw [hS' i j hj] at h₂
      exact h₁.unique (h₂.congr_of_eventuallyEq (hSm i j hj))
    have hall : ∀ x, ∃ r : ℝ, partialTime (H.plane (a x).1) (τ₀, (a x).2) +
        r • partialParam (H.plane (a x).1) (τ₀, (a x).2) =
          partialTime (H.plane (a i).1) (τ₀, (a i).2) +
            deriv (S i j) τ₀ • partialParam (H.plane (a i).1) (τ₀, (a i).2) := fun x => by
      have hx : x = i ∨ x = j ∨ x = l :=
        (by decide : ∀ x i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → x = i ∨ x = j ∨ x = l)
          x i j l hij hil hjl
      rcases hx with rfl | rfl | rfl
      exacts [⟨_, rfl⟩, ⟨_, (hvel _ hij).symm⟩, ⟨_, by rw [hα]; exact (hvel _ hil).symm⟩]
    choose r hr using hall
    exact hc.speed_ne ⟨r, fun x => (hr x).trans (hr 0).symm⟩
  have hflip : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ∀ᶠ τ in 𝓝 τ₀, τ ≠ τ₀ →
      0 < (deriv (S i j) τ₀ - deriv (S i l) τ₀) * (τ - τ₀) * (S i j τ - S i l τ) := by
    intro i j l hij hil hjl
    have hd := (hSd i j hij).hasDerivAt.sub (hSd i l hil).hasDerivAt
    have hk := sub_ne_zero.2 (hder i j l hij hil hjl)
    have hs := ((hasDerivAt_iff_tendsto_slope.1 hd).const_mul
      (deriv (S i j) τ₀ - deriv (S i l) τ₀)).eventually (lt_mem_nhds (mul_self_pos.2 hk))
    filter_upwards [eventually_nhdsWithin_iff.1 hs] with τ hτ hne
    have hne' : τ - τ₀ ≠ 0 := sub_ne_zero.2 hne
    have := mul_pos (hτ hne) (mul_self_pos.2 hne')
    rw [slope_def_field] at this
    simp only [Pi.sub_apply, hS i j hij, hS i l hil, sub_self, sub_zero] at this
    field_simp at this
    linarith
  obtain ⟨σ, hstr⟩ := hw.exists_strands
  have hflips : ∀ᶠ τ in 𝓝 τ₀, ∀ i j l, i ≠ j → i ≠ l → j ≠ l → τ ≠ τ₀ →
      0 < (deriv (S i j) τ₀ - deriv (S i l) τ₀) * (τ - τ₀) * (S i j τ - S i l τ) :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun l => by
      by_cases h : i ≠ j ∧ i ≠ l ∧ j ≠ l
      · exact (hflip i j l h.1 h.2.1 h.2.2).mono fun τ hτ _ _ _ => hτ
      · exact Eventually.of_forall fun τ h₁ h₂ h₃ => absurd ⟨h₁, h₂, h₃⟩ h
  refine exists_nhds_of_step hc.event.time_mem (fun hg => ?_) ?_ ?_
  · rcases ((H.isGeneric_member_iff _).1 hg).double (a 0) (a 1) (a 2) (hc.event.mem 0)
      (hc.event.mem 1) (hc.event.mem 2) (fun h => h.1.elim) (hc.event.meets 0 1)
      (hc.event.meets 0 2) with e | e | e
    all_goals exact absurd (hc.event.injective _ _ e) (by decide)
  · filter_upwards [hw.eventually_isGeneric, himm, hmeet, hflips] with τ hgen him hm hfl hne hτ
    refine hgen hτ (him trivial) (fun l l' x y hx hy he hd =>
      ((hm l l' x y hx hy he).resolve_left hd).2.2.2.1) fun p q r hp hq hr e₁ e₂ => ?_
    by_contra! hd
    obtain ⟨a₁, b₁, -⟩ := (hm _ _ _ _ hp hq e₁).resolve_left fun e => hd.1 (Prod.ext e.1 e.2)
    obtain ⟨a₂, b₂, -⟩ := (hm _ _ _ _ hp hr e₂).resolve_left fun e => hd.2.1 (Prod.ext e.1 e.2)
    obtain ⟨a₃, -⟩ := (hm _ _ _ _ hq hr (e₁.symm.trans e₂)).resolve_left
      fun e => hd.2.2 (Prod.ext e.1 e.2)
    have := hfl p.1 q.1 r.1 a₁ a₂ a₃ hne
    rw [← b₁, ← b₂, sub_self, mul_zero] at this
    exact lt_irrefl _ this
  · have hcr : ∀ᶠ τ in 𝓝 τ₀, (∀ i, H.windowCrossings τ a w i i = ∅) ∧
        (∀ i j, i ≠ j → H.windowCrossings τ a w i j = {(S i j τ, S' i j τ)}) ∧
        ∀ i j, i < j → ∀ p ∈ H.windowCrossings τ a w i j,
          H.curve (a i).1 (τ, p.1) 1 < H.curve (a j).1 (τ, p.2) 1 := by
      have hin : ∀ᶠ τ in 𝓝 τ₀, ∀ i j, i ≠ j → |S i j τ - (a i).2| ≤ w ∧
          |S' i j τ - (a j).2| ≤ w ∧
          H.plane (a i).1 (τ, S i j τ) = H.plane (a j).1 (τ, S' i j τ) :=
        eventually_all.2 fun i => eventually_all.2 fun j => by
          by_cases h : i = j
          · exact Eventually.of_forall fun τ h' => absurd h h'
          have c₁ := ((((hSd i j h).continuousAt.tendsto).sub_const (a i).2).abs).eventually
            (eventually_le_nhds (b := w) (by simp [hS i j h, hw.pos]))
          have c₂ := ((((hSd' i j h).continuousAt.tendsto).sub_const (a j).2).abs).eventually
            (eventually_le_nhds (b := w) (by simp [hS' i j h, hw.pos]))
          filter_upwards [c₁, c₂, hSm i j h] with τ e₁ e₂ e₃ _
          exact ⟨e₁, e₂, e₃⟩
      filter_upwards [hmeet, hin] with τ hm hi
      refine ⟨fun i => eq_empty_iff_forall_notMem.2 fun p ⟨hx, hy, he, hlt⟩ => ?_,
        fun i j hij => Set.ext fun ⟨x, y⟩ => ⟨fun ⟨hx, hy, he, _⟩ => ?_, ?_⟩,
        fun i j hij p ⟨hx, hy, he, _⟩ =>
          ((hm i j _ _ hx hy he).resolve_left fun e => hij.ne e.1).2.2.2.2 hij⟩
      · rcases hm i i _ _ hx hy he with ⟨-, e⟩ | ⟨e, -⟩
        exacts [(hlt rfl).ne e, e rfl]
      · obtain ⟨-, rfl, rfl, -⟩ := (hm i j x y hx hy he).resolve_left fun e => hij e.1
        rfl
      · rintro ⟨rfl, rfl⟩
        exact ⟨(hi i j hij).1, (hi i j hij).2.1, (hi i j hij).2.2, fun e => absurd e hij⟩
    rw [nhds_prod_eq] at hstr ⊢
    filter_upwards [hstr, hcr.prod_mk hcr, hflips.prod_mk hflips] with
      q hq hcq hfl h₁ h₂ hu hv gu gv
    obtain ⟨γ, γ', hγ, hγ', g, g', e, e', hag, -, hst, hC, hC'⟩ := hq hu hv gu gv
    refine .trans _ _ _ (.symm _ _ e) (.trans _ _ _ (.rel _ _ ⟨g, g',
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩) e')
    refine ⟨g, g', σ, σ, hag, fun i => (hC i i).1.trans (hcq.1.1 i),
      fun i => (hC' i i).1.trans (hcq.2.1 i), fun i j hij => ⟨?_, ?_,
        (hC i j).2 (hcq.1.2.2 i j hij), (hC' i j).2 (hcq.2.2.2 i j hij)⟩,
      fun i => ⟨by simpa only [curve_withCurves] using hst i, fun j l hij hil hjl => ?_⟩⟩
    · rw [(hC i j).1, hcq.1.2.1 i j hij.ne, ncard_singleton]
    · rw [(hC' i j).1, hcq.2.2.1 i j hij.ne, ncard_singleton]
    rw [(hC i j).1, (hC i l).1, (hC' i j).1, (hC' i l).1, hcq.1.2.1 i j hij, hcq.1.2.1 i l hil,
      hcq.2.2.1 i j hij, hcq.2.2.1 i l hil]
    rintro p rfl p₂ rfl p₃ rfl p₄ rfl
    have f₁ := hfl.1 i j l hij hil hjl h₁.ne
    have f₂ := hfl.2 i j l hij hil hjl h₂.ne'
    have h₁' := sub_neg.2 h₁
    have h₂' := sub_pos.2 h₂
    rcases lt_trichotomy (deriv (S i j) τ₀ - deriv (S i l) τ₀) 0 with hk | hk | hk
    · have g₁ := pos_of_mul_pos_right f₁ (mul_pos_of_neg_of_neg hk h₁').le
      have g₂ := neg_of_mul_pos_right f₂ (mul_neg_of_neg_of_pos hk h₂').le
      constructor <;> intro hlt <;> linarith
    · simp [hk] at f₁
    · have g₁ := neg_of_mul_pos_right f₁ (mul_neg_of_pos_of_neg hk h₁').le
      have g₂ := pos_of_mul_pos_right f₂ (mul_pos hk h₂').le
      constructor <;> intro hlt <;> linarith

end Tangle.Motion

end Canon
