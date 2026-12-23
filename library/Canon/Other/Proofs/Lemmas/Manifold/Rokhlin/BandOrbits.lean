import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddleChart

/-!
# The orbits of a band of saddles

In a compact band whose critical points are saddles of index two, each descending orbit of which
meets a level below all of them, no orbit joins two saddles: an orbit crosses the band, or stops
at one saddle. The extended saddle charts of small width reach their heights, their parts off the
cocores descend into given neighbourhoods of the attaching circles, and they contain every orbit
into or out of their centres.

## Main definitions

* `Canon.IsSaddleBand`: the band, with linear coordinates at each saddle;
* `Canon.IsSaddleWidth`: a width and a balance for which all this holds.

## Main results

* `Canon.IsSaddleBand.exists_isWidth`;
* `Canon.IsSaddleWidth.mem_chart_of_tendsto_atTop`, `Canon.IsSaddleWidth.disjoint_chart`.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  {F : X → ℝ} {V : X → EuclideanSpace ℝ (Fin 4)}

namespace SaddleData

variable {φ : ℝ → X → X} [IsManifold (𝓡 4) ∞ X] [T2Space X] (S : SaddleData F V)
  (h : IsGradientLike F V) (hφ : IsFlowOf φ V)

omit [IsManifold (𝓡 4) ∞ X] [T2Space X] in
/-- Coordinates whose growing part vanishes lie in the first plane. -/
theorem snd_eq_zero_of_coords {q : ℂ × ℂ} (hq : ∀ l, morseSign 2 l = 1 → S.equiv q l = 0) :
    q.2 = 0 := by
  have hlin : linFlow 2 1 (S.equiv q) = exp (-1) • S.equiv q := by
    ext l
    rw [linFlow_apply, PiLp.smul_apply, smul_eq_mul]
    rcases morseSign_eq_or 2 l with e | e
    · simp [e]
    · simp [hq l e]
  rw [S.linFlow_equiv, ← map_smul] at hlin
  have h2 : exp 1 • q.2 = exp (-1) • q.2 := congrArg Prod.snd (S.equiv.injective hlin)
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero, exp_eq_exp] at h2
  exact h2.resolve_left (by norm_num)

omit [IsManifold (𝓡 4) ∞ X] [T2Space X] in
/-- Coordinates whose shrinking part vanishes lie in the second plane. -/
theorem fst_eq_zero_of_coords {q : ℂ × ℂ} (hq : ∀ l, morseSign 2 l = -1 → S.equiv q l = 0) :
    q.1 = 0 := by
  have hlin : linFlow 2 1 (S.equiv q) = exp 1 • S.equiv q := by
    ext l
    rw [linFlow_apply, PiLp.smul_apply, smul_eq_mul]
    rcases morseSign_eq_or 2 l with e | e
    · simp [hq l e]
    · simp [e]
  rw [S.linFlow_equiv, ← map_smul] at hlin
  have h2 : exp (-1) • q.1 = exp 1 • q.1 := congrArg Prod.fst (S.equiv.injective hlin)
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero, exp_eq_exp] at h2
  exact h2.resolve_left (by norm_num)

include h hφ in
/-- The orbit of a point of the cocore comes from the centre. -/
theorem tendsto_embed_atBot {v : ℂ} (hv : ‖v‖ ≤ S.radius) :
    Tendsto (fun t => φ t (S.embed (0, v))) atBot (𝓝 S.point) := by
  have hn : ‖((0, v) : ℂ × ℂ)‖ ≤ S.radius := by simpa [Prod.norm_def] using hv
  refine (S.isLinearChart.tendsto_atBot_iff hφ h.1 S.radius_pos S.coordBox_subset).2 ⟨0, ?_⟩
  rw [hφ.map_zero]
  refine ⟨S.coords.map_target (S.equiv_mem_target hn), ?_, fun l hl => ?_⟩
  · rw [S.coords_embed hn]; exact S.equiv_mem_coordBox _ hn
  rw [S.coords_embed hn]
  have hfl := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y l) (S.linFlow_equiv 1 (0, v))
  simp only [linFlow_apply, hl, neg_mul, one_mul] at hfl
  have hs : saddleFlow 1 (0, v) = exp 1 • ((0, v) : ℂ × ℂ) := by simp [saddleFlow]
  rw [hs, map_smul, PiLp.smul_apply, smul_eq_mul] at hfl
  exact (mul_eq_mul_right_iff.1 hfl).resolve_left fun e => by
    have := exp_injective e
    linarith

include h hφ in
/-- An orbit that tends to the centre is eventually in any small box, and there in the core. -/
theorem exists_embed_fst {x : X} (hlim : Tendsto (fun t => φ t x) atTop (𝓝 S.point)) {r : ℝ}
    (hr : 0 < r) :
    ∃ t u, ‖u‖ ≤ r ∧ ‖u‖ ≤ S.radius ∧ φ t x = S.embed (u, 0) := by
  set s := min r S.radius
  have hs : 0 < s := lt_min hr S.radius_pos
  have hbox : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)), ‖S.equiv.symm y‖ < s :=
    (S.equiv.symm.continuous.norm.tendsto' _ 0 (by simp)).eventually (Iio_mem_nhds hs)
  obtain ⟨ε, hε, hsub⟩ := exists_coordBox_subset (hbox.and
    (S.coords.open_target.mem_nhds (S.isLinearChart.map_center ▸
      S.coords.map_source S.isLinearChart.mem_source)))
  obtain ⟨t, hsrc, hmem, hzero⟩ := (S.isLinearChart.tendsto_atTop_iff hφ h.1 hε
    (fun y hy => (hsub hy).2)).1 hlim
  set q := S.equiv.symm (S.coords (φ t x))
  have hq : S.equiv q = S.coords (φ t x) := S.equiv.apply_symm_apply _
  have h2 : q.2 = 0 := S.snd_eq_zero_of_coords fun l hl => by rw [hq]; exact hzero l hl
  have hn : ‖q.1‖ < s := (norm_fst_le q).trans_lt (hsub hmem).1
  refine ⟨t, q.1, hn.le.trans (min_le_left _ _), hn.le.trans (min_le_right _ _), ?_⟩
  rw [show (q.1, (0 : ℂ)) = q from Prod.ext rfl h2.symm, embed, hq, S.coords.left_inv hsrc]

include h hφ in
/-- An orbit that comes from the centre was in any small box, and there in the cocore. -/
theorem exists_embed_snd {x : X} (hlim : Tendsto (fun t => φ t x) atBot (𝓝 S.point)) {r : ℝ}
    (hr : 0 < r) :
    ∃ t v, ‖v‖ ≤ r ∧ ‖v‖ ≤ S.radius ∧ φ t x = S.embed (0, v) := by
  set s := min r S.radius
  have hs : 0 < s := lt_min hr S.radius_pos
  have hbox : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)), ‖S.equiv.symm y‖ < s :=
    (S.equiv.symm.continuous.norm.tendsto' _ 0 (by simp)).eventually (Iio_mem_nhds hs)
  obtain ⟨ε, hε, hsub⟩ := exists_coordBox_subset (hbox.and
    (S.coords.open_target.mem_nhds (S.isLinearChart.map_center ▸
      S.coords.map_source S.isLinearChart.mem_source)))
  obtain ⟨t, hsrc, hmem, hzero⟩ := (S.isLinearChart.tendsto_atBot_iff hφ h.1 hε
    (fun y hy => (hsub hy).2)).1 hlim
  set q := S.equiv.symm (S.coords (φ t x))
  have hq : S.equiv q = S.coords (φ t x) := S.equiv.apply_symm_apply _
  have h1 : q.1 = 0 := S.fst_eq_zero_of_coords fun l hl => by rw [hq]; exact hzero l hl
  have hn : ‖q.2‖ < s := (norm_snd_le q).trans_lt (hsub hmem).1
  refine ⟨t, q.2, hn.le.trans (min_le_left _ _), hn.le.trans (min_le_right _ _), ?_⟩
  rw [show ((0 : ℂ), q.2) = q from Prod.ext h1.symm rfl, embed, hq, S.coords.left_inv hsrc]

end SaddleData

variable [IsManifold (𝓡 4) ∞ X] [T2Space X]

/-- A compact band of heights whose critical points, at different heights, are the centres of
linear saddle coordinates, each descending orbit of which meets the level `a` below all of them. -/
structure IsSaddleBand {κ : Type*} (F : X → ℝ) (V : X → EuclideanSpace ℝ (Fin 4))
    (φ : ℝ → X → X) (S : κ → SaddleData F V) (lo a b hi : ℝ) : Prop where
  gradientLike : IsGradientLike F V
  isFlow : IsFlowOf φ V
  contMDiff : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F
  lo_lt : lo < a
  lt_hi : b < hi
  isCompact_band : IsCompact (F ⁻¹' Icc lo hi)
  injOn_criticalPoints : InjOn F {p | IsCriticalPoint (𝓡 4) F p}
  injective_point : Injective fun i => (S i).point
  value_mem : ∀ i, F (S i).point ∈ Ioo a b
  exists_eq_point : ∀ p, IsCriticalPoint (𝓡 4) F p → F p ∈ Icc lo hi → ∃ i, (S i).point = p
  descending : ∀ i x, x ≠ (S i).point → Tendsto (fun t => φ t x) atTop (𝓝 (S i).point) →
    x ∈ levelReach F φ a

/-- The balance `e` and the width `δ` are small: the charts extend, and their parts off the
cocores descend into the given sets. -/
structure IsSaddleWidth {κ : Type*} (F : X → ℝ) {V : X → EuclideanSpace ℝ (Fin 4)}
    (φ : ℝ → X → X) (S : κ → SaddleData F V) (lo a hi : ℝ) (O : κ → Set X) (e δ : ℝ) : Prop where
  width_pos : 0 < δ
  extent : ∀ i, (S i).IsExtent φ e δ lo hi
  foot : ∀ i, ∀ q ∈ saddleDomain δ lo hi (F (S i).point), q.1 ≠ 0 →
    ((S i).chart φ e q, a) ∈ hitDomain 4 F φ ∧ hitPoint F φ ((S i).chart φ e q, a) ∈ O i

namespace IsSaddleBand

variable {κ : Type*} {φ : ℝ → X → X} {S : κ → SaddleData F V} {lo a b hi : ℝ}
  (B : IsSaddleBand F V φ S lo a b hi) {x : X} {i : κ}

include B

omit [IsManifold (𝓡 4) ∞ X] [T2Space X] B in
/-- A point that is not critical is not a centre. -/
theorem ne_point_of_not_isCriticalPoint (hx : ¬ IsCriticalPoint (𝓡 4) F x) : x ≠ (S i).point :=
  fun e => hx (e ▸ (S i).isCriticalPoint)

/-- An orbit into a saddle stays below it. -/
theorem lt_of_tendsto_atTop (hx : ¬ IsCriticalPoint (𝓡 4) F x)
    (hlim : Tendsto (fun t => φ t x) atTop (𝓝 (S i).point)) (t : ℝ) :
    F (φ t x) < F (S i).point :=
  (B.gradientLike.strictMono_height B.isFlow B.contMDiff hx (lt_add_one t)).trans_le
    ((B.gradientLike.monotone_height B.isFlow B.contMDiff x).ge_of_tendsto
      ((B.contMDiff.continuous.tendsto _).comp hlim) _)

/-- An orbit out of a saddle stays above it. -/
theorem lt_of_tendsto_atBot (hx : ¬ IsCriticalPoint (𝓡 4) F x)
    (hlim : Tendsto (fun t => φ t x) atBot (𝓝 (S i).point)) (t : ℝ) :
    F (S i).point < F (φ t x) :=
  lt_of_le_of_lt ((B.gradientLike.monotone_height B.isFlow B.contMDiff x).le_of_tendsto
      ((B.contMDiff.continuous.tendsto _).comp hlim) _)
    (B.gradientLike.strictMono_height B.isFlow B.contMDiff hx (sub_one_lt t))

/-- An orbit out of a saddle does not meet the lower level. -/
theorem notMem_levelReach_of_tendsto_atBot (hx : ¬ IsCriticalPoint (𝓡 4) F x)
    (hlim : Tendsto (fun t => φ t x) atBot (𝓝 (S i).point)) : x ∉ levelReach F φ a :=
  fun ⟨t, ht⟩ => by
    linarith [B.lt_of_tendsto_atBot hx hlim t, (B.value_mem i).1]

/-- No orbit joins two saddles. -/
theorem not_tendsto_atTop_of_tendsto_atBot (hx : ¬ IsCriticalPoint (𝓡 4) F x)
    (hlim : Tendsto (fun t => φ t x) atBot (𝓝 (S i).point)) (j : κ) :
    ¬ Tendsto (fun t => φ t x) atTop (𝓝 (S j).point) := fun h =>
  B.notMem_levelReach_of_tendsto_atBot hx hlim
    (B.descending j x (ne_point_of_not_isCriticalPoint hx) h)

omit [T2Space X] in
/-- Heights between two heights met by an orbit are met. -/
theorem mem_levelReach_of_between {c d e : ℝ} (hc : x ∈ levelReach F φ c)
    (hd : x ∈ levelReach F φ d) (he : e ∈ Icc c d) : x ∈ levelReach F φ e := by
  obtain ⟨s, hs⟩ := hc
  obtain ⟨t, ht⟩ := hd
  have hcont : Continuous fun t => F (φ t x) :=
    B.contMDiff.continuous.comp (B.isFlow.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨u, -, hu⟩ := intermediate_value_uIcc hcont.continuousOn
    (show e ∈ uIcc (F (φ s x)) (F (φ t x)) by rw [hs, ht]; exact Icc_subset_uIcc he)
  exact ⟨u, hu⟩

/-- A point of the band whose orbit does not flow into a saddle meets the heights above it. -/
theorem mem_levelReach_of_ge (hx : F x ∈ Icc lo hi)
    (hno : ∀ j, ¬ Tendsto (fun t => φ t x) atTop (𝓝 (S j).point)) {t : ℝ}
    (ht : t ∈ Icc (F x) hi) : x ∈ levelReach F φ t := by
  rcases B.gradientLike.mem_levelReach_or_tendsto_atTop B.isFlow B.contMDiff (c := hi)
    B.injOn_criticalPoints hx.2 (B.isCompact_band.of_isClosed_subset
      (isClosed_Icc.preimage B.contMDiff.continuous)
      (preimage_mono (Icc_subset_Icc_left hx.1))) with h | ⟨p, hp, hpI, hlim⟩
  · exact B.mem_levelReach_of_between ⟨0, by rw [B.isFlow.map_zero]⟩ h ht
  · obtain ⟨j, rfl⟩ := B.exists_eq_point p hp ⟨hx.1.trans hpI.1, hpI.2⟩
    exact absurd hlim (hno j)

/-- A point of the band whose orbit does not come out of a saddle meets the heights below it. -/
theorem mem_levelReach_of_le (hx : F x ∈ Icc lo hi)
    (hno : ∀ j, ¬ Tendsto (fun t => φ t x) atBot (𝓝 (S j).point)) {t : ℝ}
    (ht : t ∈ Icc lo (F x)) : x ∈ levelReach F φ t := by
  rcases B.gradientLike.mem_levelReach_or_tendsto_atBot B.isFlow B.contMDiff (c := lo)
    B.injOn_criticalPoints hx.1 (B.isCompact_band.of_isClosed_subset
      (isClosed_Icc.preimage B.contMDiff.continuous)
      (preimage_mono (Icc_subset_Icc_right hx.2))) with h | ⟨p, hp, hpI, hlim⟩
  · exact B.mem_levelReach_of_between h ⟨0, by rw [B.isFlow.map_zero]⟩ ht
  · obtain ⟨j, rfl⟩ := B.exists_eq_point p hp ⟨hpI.1, hpI.2.trans hx.2⟩
    exact absurd hlim (hno j)

/-- An orbit into a saddle meets every lower height of the band. -/
theorem mem_levelReach_of_tendsto_atTop (hx : ¬ IsCriticalPoint (𝓡 4) F x)
    (hlim : Tendsto (fun t => φ t x) atTop (𝓝 (S i).point)) {t : ℝ}
    (ht : t ∈ Ico lo (F (S i).point)) : x ∈ levelReach F φ t := by
  obtain ⟨s, hs⟩ := B.descending i x (ne_point_of_not_isCriticalPoint hx) hlim
  have hy : F (φ s x) ∈ Icc lo hi := ⟨hs.symm ▸ B.lo_lt.le, by
    linarith [(B.value_mem i).1, (B.value_mem i).2, B.lt_hi]⟩
  have hyc := B.gradientLike.not_isCriticalPoint_flow B.isFlow hx s
  rw [← B.isFlow.flow_mem_levelReach_iff s]
  rcases le_total t (F (φ s x)) with hle | hle
  · refine B.mem_levelReach_of_le hy (fun j hj => ?_) ⟨ht.1, hle⟩
    exact B.notMem_levelReach_of_tendsto_atBot hyc hj ⟨0, by rw [B.isFlow.map_zero, hs]⟩
  · obtain ⟨u, hu⟩ := (((B.contMDiff.continuous.tendsto _).comp hlim).eventually
      (Ioi_mem_nhds ht.2)).exists
    rw [B.isFlow.flow_mem_levelReach_iff]
    exact B.mem_levelReach_of_between ⟨s, rfl⟩ ⟨u, rfl⟩ ⟨hle, (mem_Ioi.1 hu).le⟩

/-- On a short enough radius the circle about a saddle descends into the given set. -/
theorem exists_ring {O : κ → Set X} (hO : ∀ i, IsOpen (O i))
    (hfoot : ∀ i x, Tendsto (fun t => φ t x) atTop (𝓝 (S i).point) → F x = a → x ∈ O i)
    (i : κ) : ∃ r, 0 < r ∧ r ≤ (S i).radius / 3 ∧
      ∀ q : ℂ × ℂ, ‖q‖ ≤ r → q.1 ≠ 0 →
        ((S i).embed q, a) ∈ hitDomain 4 F φ ∧ hitPoint F φ ((S i).embed q, a) ∈ O i := by
  have h := B.gradientLike
  set ρ := (S i).radius / 3 with hρdef
  have hρ : 0 < ρ := by have := (S i).radius_pos; positivity
  have hG := h.isOpen_hitDomain B.isFlow B.contMDiff
  have hU : IsOpen {y : X | (y, a) ∈ hitDomain 4 F φ ∧ hitPoint F φ (y, a) ∈ O i} := by
    have hc : ContinuousOn (fun y => hitPoint F φ (y, a)) {y | (y, a) ∈ hitDomain 4 F φ} :=
      (h.contMDiffOn_hitPoint B.isFlow B.contMDiff).continuousOn.comp
        (Continuous.prodMk_left a).continuousOn fun y hy => hy
    exact hc.isOpen_inter_preimage (hG.preimage (Continuous.prodMk_left a)) (hO i)
  set U := {y : X | (y, a) ∈ hitDomain 4 F φ ∧ hitPoint F φ (y, a) ∈ O i}
  have hring : ∀ z : Circle, (S i).embed (ρ • (z : ℂ), 0) ∈ U := by
    intro z
    have hn : ‖((ρ • (z : ℂ), 0) : ℂ × ℂ)‖ = ρ := by
      simp [Prod.norm_def, abs_of_pos hρ, hρ.le, Circle.norm_coe]
    have hn' : ‖((ρ • (z : ℂ), 0) : ℂ × ℂ)‖ ≤ (S i).radius := by
      rw [hn, hρdef]; linarith [(S i).radius_pos]
    have hnc := (S i).not_isCriticalPoint_embed h hn'
      (fun e => hρ.ne' (by rw [← hn, e, norm_zero]))
    have hlim := (S i).tendsto_embed h B.isFlow (u := ρ • (z : ℂ))
      ((le_of_eq (by simp [abs_of_pos hρ, Circle.norm_coe])).trans (show ρ ≤ (S i).radius by
        rw [hρdef]; linarith [(S i).radius_pos]))
    have hreach := B.descending i _ (ne_point_of_not_isCriticalPoint hnc) hlim
    refine ⟨⟨hnc, hreach⟩, hfoot i _ ?_ (apply_hitPoint (n := 4) ⟨hnc, hreach⟩)⟩
    have he : (fun t => φ t (hitPoint F φ ((S i).embed (ρ • (z : ℂ), 0), a))) =
        fun t => φ (t + levelTime F φ a ((S i).embed (ρ • (z : ℂ), 0)))
          ((S i).embed (ρ • (z : ℂ), 0)) := funext fun t => (B.isFlow.map_add _ _ _).symm
    rw [he]
    exact hlim.comp (tendsto_atTop_add_const_right atTop _ tendsto_id)
  obtain ⟨η, hη, htube⟩ : ∃ η, 0 < η ∧ ∀ (z : Circle) (w : ℂ), ‖w‖ < η → ‖w‖ ≤ (S i).radius →
      (S i).embed (ρ • (z : ℂ), w) ∈ U := by
    set W := {q : ℂ × ℂ | (S i).equiv q ∈ (S i).coords.target ∧ (S i).embed q ∈ U}
    have hW : IsOpen W := (S i).contMDiffOn_embed.continuousOn.isOpen_inter_preimage
      ((S i).coords.open_target.preimage (S i).equiv.continuous) hU
    obtain ⟨u, v, -, hv, hu0, hv0, hsub⟩ := generalized_tube_lemma
      (isCompact_range (f := fun z : Circle => ρ • (z : ℂ)) (by fun_prop))
        (isCompact_singleton (x := (0 : ℂ)))
      hW (by
        rintro ⟨p, w⟩ ⟨⟨z, rfl⟩, hw⟩
        rw [mem_singleton_iff] at hw
        subst hw
        refine ⟨(S i).equiv_mem_target ?_, hring z⟩
        rw [Prod.norm_def, norm_smul, Circle.norm_coe, norm_zero, mul_one, Real.norm_eq_abs,
          abs_of_pos hρ, max_eq_left hρ.le, hρdef]
        linarith [(S i).radius_pos])
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
    exact ⟨η, hη, fun z w hw _ => (hsub ⟨hu0 ⟨z, rfl⟩, hball (mem_ball_zero_iff.2 hw)⟩).2⟩
  refine ⟨min ρ (η / 2), lt_min hρ (half_pos hη), min_le_left _ _, fun q hq h0 => ?_⟩
  have hqρ : ‖q‖ ≤ ρ := hq.trans (min_le_left _ _)
  have hu : 0 < ‖q.1‖ := norm_pos_iff.2 h0
  have huρ : ‖q.1‖ ≤ ρ := (norm_fst_le q).trans hqρ
  -- slide the point down to the circle
  set t := log (‖q.1‖ / ρ)
  have hexp : exp t = ‖q.1‖ / ρ := exp_log (by positivity)
  have hle : ‖q.1‖ / ρ ≤ 1 := (div_le_one hρ).2 huρ
  set z := Circle.exp q.1.arg
  have hfl : saddleFlow t q = (ρ • (z : ℂ), (‖q.1‖ / ρ) • q.2) := by
    rw [saddleFlow, exp_neg, hexp, inv_div]
    refine Prod.ext ?_ rfl
    show (ρ / ‖q.1‖) • q.1 = ρ • (z : ℂ)
    conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I q.1]
    rw [← Circle.coe_exp, ← Complex.real_smul, smul_smul, div_mul_cancel₀ _ hu.ne']
  have hw : ‖(‖q.1‖ / ρ) • q.2‖ ≤ ‖q.2‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) hle
  have hwη : ‖(‖q.1‖ / ρ) • q.2‖ < η := by
    linarith [(norm_snd_le q).trans (hq.trans (min_le_right _ _))]
  have hρS : ρ ≤ (S i).radius := by rw [hρdef]; linarith [(S i).radius_pos]
  have hwS : ‖(‖q.1‖ / ρ) • q.2‖ ≤ (S i).radius :=
    hw.trans ((norm_snd_le q).trans (hqρ.trans hρS))
  have hmemU := htube z _ hwη hwS
  have hfn : ‖saddleFlow t q‖ ≤ (S i).radius := by
    rw [hfl, Prod.norm_def]
    exact max_le (by simp [abs_of_pos hρ, hρS, Circle.norm_coe]) hwS
  rw [← hfl, ← (S i).flow_embed h B.isFlow (hqρ.trans hρS) hfn] at hmemU
  obtain ⟨hd, hmem⟩ := hmemU
  have hd' := (h.flow_mem_hitDomain_iff B.isFlow t).1 hd
  exact ⟨hd', by rwa [h.hitPoint_flow B.isFlow B.contMDiff hd'] at hmem⟩

/-- For small width and balance the extended charts have all the properties wanted. -/
theorem exists_isWidth [Finite κ] {O : κ → Set X} (hO : ∀ i, IsOpen (O i))
    (hdisj : Pairwise fun i j => Disjoint (O i) (O j))
    (hfoot : ∀ i x, Tendsto (fun t => φ t x) atTop (𝓝 (S i).point) → F x = a → x ∈ O i) :
    ∃ e δ, IsSaddleWidth F φ S lo a hi O e δ := by
  choose r hr hrS hring using B.exists_ring hO hfoot
  obtain ⟨m, hm, hmle⟩ : ∃ m, 0 < m ∧ ∀ i, m ≤ r i ^ 2 ∧ m < F (S i).point - a ∧
      m < b - F (S i).point := by
    cases nonempty_fintype κ
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
    · let g : κ → ℝ := fun i =>
        min (r i ^ 2) (min (F (S i).point - a) (b - F (S i).point) / 2)
      obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
      refine ⟨g i₀, ?_, fun i => ?_⟩
      · have := B.value_mem i₀
        exact lt_min (pow_pos (hr i₀) 2)
          (half_pos (lt_min (sub_pos.2 this.1) (sub_pos.2 this.2)))
      · have h1 := hmin i (Finset.mem_univ i)
        have h2 := B.value_mem i
        have h3 : g i ≤ r i ^ 2 := min_le_left _ _
        have h4 : g i ≤ min (F (S i).point - a) (b - F (S i).point) / 2 := min_le_right _ _
        have h5 := min_le_left (F (S i).point - a) (b - F (S i).point)
        have h6 := min_le_right (F (S i).point - a) (b - F (S i).point)
        exact ⟨by linarith, by linarith [h2.1], by linarith [h2.2]⟩
  set R := √(|hi - lo| + 1)
  set δ := min 1 (m / 4)
  set e := m / (4 * (R + 1))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have he : 0 < e := by positivity
  have hbal : ∀ i, ∀ q ∈ saddleDomain δ lo hi (F (S i).point),
      ‖saddleFlow (saddleTime e q) q‖ ^ 2 < m := by
    intro i q hq
    have hv := B.value_mem i
    have hc : F (S i).point ∈ Ioo lo hi := ⟨B.lo_lt.trans hv.1, hv.2.trans B.lt_hi⟩
    obtain ⟨h1, h2⟩ := norm_sq_lt_of_mem_saddleDomain hc hq
    obtain ⟨g1, g2⟩ := norm_sq_saddleFlow_saddleTime_le he q
    have hR : ∀ x : ℝ, x ^ 2 < hi - lo + δ → x ≤ R := fun x hx =>
      Real.le_sqrt_of_sq_le (by linarith [le_abs_self (hi - lo), min_le_left (1 : ℝ) (m / 4)])
    have hp : ‖q.1‖ * ‖q.2‖ < δ := hq.1
    have heR : ∀ x : ℝ, x ≤ R → x * e ≤ m / 4 := fun x hx => by
      refine (mul_le_mul_of_nonneg_right
        (hx.trans (le_add_of_nonneg_right zero_le_one)) he.le).trans
        (le_of_eq ?_)
      have : R + 1 ≠ 0 := by positivity
      simp only [e]
      field_simp
    have hb : ∀ x : ℝ, x ^ 2 ≤ δ + m / 4 → x ^ 2 < m := fun x hx =>
      hx.trans_lt (by linarith [min_le_right (1 : ℝ) (m / 4)])
    rw [Prod.norm_def]
    rcases max_choice ‖(saddleFlow (saddleTime e q) q).1‖ ‖(saddleFlow (saddleTime e q) q).2‖
      with hm' | hm' <;> rw [hm'] <;> refine hb _ ?_
    · linarith [heR _ (hR _ h1)]
    · linarith [heR _ (hR _ h2)]
  have hlt : ∀ i, ∀ q ∈ saddleDomain δ lo hi (F (S i).point),
      ‖saddleFlow (saddleTime e q) q‖ < r i := fun i q hq =>
    lt_of_pow_lt_pow_left₀ 2 (hr i).le ((hbal i q hq).trans_le (hmle i).1)
  -- the heights reached by the orbits of the balanced points
  have hreach : ∀ i, ∀ q ∈ saddleDomain δ lo hi (F (S i).point), q ≠ 0 →
      (S i).embed (saddleFlow (saddleTime e q) q) ∈ levelReach F φ ((S i).height q) := by
    intro i q hq h0
    have h := B.gradientLike
    have hball := hlt i q hq
    set g := saddleFlow (saddleTime e q) q with hg
    have hgS : ‖g‖ ≤ (S i).radius := by linarith [hrS i, (S i).radius_pos]
    have hnc := (S i).not_isCriticalPoint_embed h hgS (mt saddleFlow_eq_zero_iff.1 h0)
    have hval : F ((S i).embed g) ∈ Icc lo hi := by
      rw [(S i).apply_embed hgS, SaddleData.height]
      have := (hmle i).2
      have h1 : ‖g.1‖ ^ 2 ≤ ‖g‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le g) 2
      have h2 : ‖g.2‖ ^ 2 ≤ ‖g‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le g) 2
      have hv := B.value_mem i
      constructor <;> nlinarith [hbal i q hq, B.lo_lt, B.lt_hi, sq_nonneg ‖g.1‖, sq_nonneg ‖g.2‖]
    have hheight : (S i).height q ∈ Ioo lo hi := hq.2
    by_cases hu : q.1 = 0
    · -- out of the saddle
      have hgz : g.1 = 0 := by simp [hg, saddleFlow, hu]
      have hlim := (S i).tendsto_embed_atBot h B.isFlow (v := g.2)
        ((norm_snd_le g).trans hgS)
      rw [show ((0 : ℂ), g.2) = g from Prod.ext hgz.symm rfl] at hlim
      have hno := B.not_tendsto_atTop_of_tendsto_atBot hnc hlim
      have hgt : F (S i).point < (S i).height q := by
        have : 0 < ‖q.2‖ := norm_pos_iff.2 fun h2 => h0 (Prod.ext hu h2)
        simp only [SaddleData.height, hu, norm_zero]
        nlinarith
      rcases le_total (F ((S i).embed g)) ((S i).height q) with hle | hle
      · exact B.mem_levelReach_of_ge hval hno ⟨hle, hheight.2.le⟩
      · obtain ⟨t, ht⟩ := (((B.contMDiff.continuous.tendsto _).comp hlim).eventually
          (Iio_mem_nhds hgt)).exists
        exact B.mem_levelReach_of_between ⟨t, rfl⟩ ⟨0, by rw [B.isFlow.map_zero]⟩
          ⟨(mem_Iio.1 ht).le, hle⟩
    have hgu : g.1 ≠ 0 := by simp [hg, saddleFlow, hu]
    obtain ⟨hd, hO'⟩ := hring i g hball.le hgu
    have hnoB : ∀ j, ¬ Tendsto (fun t => φ t ((S i).embed g)) atBot (𝓝 (S j).point) := fun j hj =>
      B.notMem_levelReach_of_tendsto_atBot hnc hj hd.2
    rcases le_total ((S i).height q) (F ((S i).embed g)) with hle | hle
    · exact B.mem_levelReach_of_le hval hnoB ⟨hheight.1.le, hle⟩
    by_cases hv : q.2 = 0
    · have hlim := (S i).tendsto_embed h B.isFlow (u := g.1) ((norm_fst_le g).trans hgS)
      rw [show (g.1, (0 : ℂ)) = g from Prod.ext rfl (by simp [hg, saddleFlow, hv])] at hlim
      refine B.mem_levelReach_of_tendsto_atTop hnc hlim ⟨hheight.1.le, ?_⟩
      have : 0 < ‖q.1‖ := norm_pos_iff.2 hu
      simp only [SaddleData.height, hv, norm_zero]
      nlinarith
    refine B.mem_levelReach_of_ge hval (fun j hj => ?_) ⟨hle, hheight.2.le⟩
    by_cases hij : j = i
    · subst hij
      exact hv (by simpa [hg, saddleFlow] using
        (S j).snd_eq_zero_of_tendsto h B.isFlow B.contMDiff (hball.le.trans (hrS j)) hj)
    · refine Set.disjoint_left.1 (hdisj hij) (hfoot j _ ?_ (apply_hitPoint hd)) hO'
      have he' : (fun t => φ t (hitPoint F φ ((S i).embed g, a))) =
          fun t => φ (t + levelTime F φ a ((S i).embed g)) ((S i).embed g) :=
        funext fun t => (B.isFlow.map_add _ _ _).symm
      rw [he']
      exact hj.comp (tendsto_atTop_add_const_right atTop _ tendsto_id)
  have hext : ∀ i, (S i).IsExtent φ e δ lo hi := fun i =>
    ⟨he, fun q hq => (hlt i q hq).trans_le (hrS i), hreach i⟩
  refine ⟨e, δ, hδ, hext, fun i q hq hu => ?_⟩
  have h := B.gradientLike
  have h0 : q ≠ 0 := fun e => hu (by rw [e]; rfl)
  have hgu : (saddleFlow (saddleTime e q) q).1 ≠ 0 := by simp [saddleFlow, hu]
  obtain ⟨hd, hO'⟩ := hring i _ (hlt i q hq).le hgu
  rw [SaddleData.chart, if_neg h0]
  refine ⟨(h.flow_mem_hitDomain_iff B.isFlow _).2 hd, ?_⟩
  rwa [h.hitPoint_hitPoint B.isFlow B.contMDiff hd]

end IsSaddleBand

namespace IsSaddleWidth

variable {κ : Type*} {φ : ℝ → X → X} {S : κ → SaddleData F V} {lo a b hi e δ : ℝ} {O : κ → Set X}
  (w : IsSaddleWidth F φ S lo a hi O e δ) (B : IsSaddleBand F V φ S lo a b hi)

include w B

/-- A point of a chart off the centre is not critical. -/
theorem not_isCriticalPoint_chart {i : κ} {q : ℂ × ℂ}
    (hq : q ∈ saddleDomain δ lo hi (F (S i).point)) (h0 : q ≠ 0) :
    ¬ IsCriticalPoint (𝓡 4) F ((S i).chart φ e q) := by
  rw [SaddleData.chart, if_neg h0]
  exact B.gradientLike.not_isCriticalPoint_flow B.isFlow
    ((S i).mem_hitDomain B.gradientLike (w.extent i) hq h0).1 _

/-- A point of the core flows into the centre. -/
theorem tendsto_chart_atTop {i : κ} {u : ℂ} (hu : u ≠ 0)
    (hq : ((u, 0) : ℂ × ℂ) ∈ saddleDomain δ lo hi (F (S i).point)) :
    Tendsto (fun t => φ t ((S i).chart φ e (u, 0))) atTop (𝓝 (S i).point) := by
  have h0 : ((u, 0) : ℂ × ℂ) ≠ 0 := fun h => hu (congrArg Prod.fst h)
  obtain ⟨t, ht⟩ : ∃ t, (S i).chart φ e (u, 0) =
      φ t ((S i).embed (saddleFlow (saddleTime e (u, 0)) (u, 0))) := ⟨_, if_neg h0⟩
  have hb := (w.extent i).balanced _ hq
  set g := saddleFlow (saddleTime e (u, 0)) (u, 0) with hg
  have hlim := (S i).tendsto_embed B.gradientLike B.isFlow (u := g.1)
    ((norm_fst_le g).trans (by linarith [(S i).radius_pos]))
  rw [show (g.1, (0 : ℂ)) = g from Prod.ext rfl (by simp [hg, saddleFlow])] at hlim
  rw [ht]
  simpa [← B.isFlow.map_add, comp_def] using hlim.comp
    (tendsto_atTop_add_const_right atTop t tendsto_id)

/-- A point of the cocore comes from the centre. -/
theorem tendsto_chart_atBot {i : κ} {v : ℂ} (hv : v ≠ 0)
    (hq : ((0, v) : ℂ × ℂ) ∈ saddleDomain δ lo hi (F (S i).point)) :
    Tendsto (fun t => φ t ((S i).chart φ e (0, v))) atBot (𝓝 (S i).point) := by
  have h0 : ((0, v) : ℂ × ℂ) ≠ 0 := fun h => hv (congrArg Prod.snd h)
  obtain ⟨t, ht⟩ : ∃ t, (S i).chart φ e (0, v) =
      φ t ((S i).embed (saddleFlow (saddleTime e (0, v)) (0, v))) := ⟨_, if_neg h0⟩
  have hb := (w.extent i).balanced _ hq
  set g := saddleFlow (saddleTime e (0, v)) (0, v) with hg
  have hlim := (S i).tendsto_embed_atBot B.gradientLike B.isFlow (v := g.2)
    ((norm_snd_le g).trans (by linarith [(S i).radius_pos]))
  rw [show ((0 : ℂ), g.2) = g from Prod.ext (by simp [hg, saddleFlow]) rfl] at hlim
  rw [ht]
  simpa [← B.isFlow.map_add, comp_def] using hlim.comp
    (tendsto_atBot_add_const_right atBot t tendsto_id)

/-- A point of the cocore does not descend to the lower level. -/
theorem notMem_levelReach_chart {i : κ} {q : ℂ × ℂ}
    (hq : q ∈ saddleDomain δ lo hi (F (S i).point)) (h0 : q ≠ 0) (h1 : q.1 = 0) :
    (S i).chart φ e q ∉ levelReach F φ a := by
  have e' : q = (0, q.2) := Prod.ext h1 rfl
  rw [e'] at hq h0 ⊢
  exact B.notMem_levelReach_of_tendsto_atBot (w.not_isCriticalPoint_chart B hq h0)
    (w.tendsto_chart_atBot B (fun h => h0 (Prod.ext rfl h)) hq)

/-- The charts of different saddles are disjoint. -/
theorem disjoint_chart (hO : Pairwise fun i j => Disjoint (O i) (O j)) {i j : κ} (hij : i ≠ j) :
    Disjoint ((S i).chart φ e '' saddleDomain δ lo hi (F (S i).point))
      ((S j).chart φ e '' saddleDomain δ lo hi (F (S j).point)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
  by_cases h0 : q = 0
  · have : (S i).chart φ e q = (S i).point := if_pos h0
    rw [this] at he
    by_cases h0' : q' = 0
    · exact hij (B.injective_point (he.symm.trans (if_pos h0')))
    · exact w.not_isCriticalPoint_chart B hq' h0' (he ▸ (S i).isCriticalPoint)
  have hnc := w.not_isCriticalPoint_chart B hq h0
  have h0' : q' ≠ 0 := fun h => hnc (by
    rw [← he, show (S j).chart φ e q' = (S j).point from if_pos h]
    exact (S j).isCriticalPoint)
  by_cases h1 : q.1 = 0 <;> by_cases h1' : q'.1 = 0
  · have e₁ : q = (0, q.2) := Prod.ext h1 rfl
    have e₂ : q' = (0, q'.2) := Prod.ext h1' rfl
    rw [e₁] at hq h0 he
    rw [e₂] at hq' h0' he
    have l₁ := w.tendsto_chart_atBot B (fun h => h0 (Prod.ext rfl h)) hq
    have l₂ := w.tendsto_chart_atBot B (fun h => h0' (Prod.ext rfl h)) hq'
    rw [he] at l₂
    exact hij (B.injective_point (tendsto_nhds_unique l₁ l₂))
  · exact w.notMem_levelReach_chart B hq h0 h1 (he ▸ (w.foot j q' hq' h1').1.2)
  · exact w.notMem_levelReach_chart B hq' h0' h1' (he.symm ▸ (w.foot i q hq h1).1.2)
  · exact Set.disjoint_left.1 (hO hij) (w.foot i q hq h1).2 (he ▸ (w.foot j q' hq' h1').2)

/-- Along a linear orbit the chart follows the orbit. -/
theorem hitPoint_chart {i : κ} {q q' : ℂ × ℂ} {s : ℝ}
    (hq : q ∈ saddleDomain δ lo hi (F (S i).point))
    (hq' : q' ∈ saddleDomain δ lo hi (F (S i).point)) (h0 : q ≠ 0) (hs : q' = saddleFlow s q) :
    ((S i).chart φ e q, (S i).height q') ∈ hitDomain 4 F φ ∧
      hitPoint F φ ((S i).chart φ e q, (S i).height q') = (S i).chart φ e q' := by
  have h := B.gradientLike
  have h0' : q' ≠ 0 := fun e => h0 (saddleFlow_eq_zero_iff.1 (hs.symm.trans e))
  have hb := (w.extent i).balanced _ hq
  have hb' := (w.extent i).balanced _ hq'
  have hr := (S i).radius_pos
  set g := saddleFlow (saddleTime e q) q with hg
  set g' := saddleFlow (saddleTime e q') q' with hg'
  have hgg : g' = saddleFlow (saddleTime e q' + s - saddleTime e q) g := by
    rw [hg', hg, ← saddleFlow_add, sub_add_cancel, saddleFlow_add, ← hs]
  have hflow : φ (saddleTime e q' + s - saddleTime e q) ((S i).embed g) = (S i).embed g' := by
    rw [(S i).flow_embed h B.isFlow (by linarith) (by rw [← hgg]; linarith), ← hgg]
  have hd' := (S i).mem_hitDomain h (w.extent i) hq' h0'
  rw [← hg'] at hd'
  rw [← hflow, h.flow_mem_hitDomain_iff B.isFlow] at hd'
  rw [SaddleData.chart, if_neg h0, SaddleData.chart, if_neg h0', ← hg, ← hg']
  refine ⟨(h.flow_mem_hitDomain_iff B.isFlow _).2 hd', ?_⟩
  rw [h.hitPoint_hitPoint B.isFlow B.contMDiff hd', ← hflow,
    h.hitPoint_flow B.isFlow B.contMDiff hd']

/-- The charts contain the orbits into their centres. -/
theorem mem_chart_of_tendsto_atTop {i : κ} {x : X} (hx : F x ∈ Ioo lo hi)
    (hlim : Tendsto (fun t => φ t x) atTop (𝓝 (S i).point)) :
    ∃ u : ℂ, ((u, 0) : ℂ × ℂ) ∈ saddleDomain δ lo hi (F (S i).point) ∧
      (S i).chart φ e (u, 0) = x := by
  have h := B.gradientLike
  have hdom : ∀ u : ℂ, F (S i).point - ‖u‖ ^ 2 ∈ Ioo lo hi →
      ((u, 0) : ℂ × ℂ) ∈ saddleDomain δ lo hi (F (S i).point) := fun u hu =>
    ⟨by simpa using w.width_pos, by simpa using hu⟩
  by_cases hc : IsCriticalPoint (𝓡 4) F x
  · have hxp : x = (S i).point :=
      tendsto_nhds_unique
        (tendsto_const_nhds.congr fun t => (h.flow_eq_self B.isFlow hc t).symm) hlim
    refine ⟨0, hdom 0 (by simpa [← hxp] using hx), ?_⟩
    rw [hxp, show ((0 : ℂ), (0 : ℂ)) = 0 from rfl, SaddleData.chart, if_pos rfl]
  have hv := B.value_mem i
  have hr := (S i).radius_pos
  obtain ⟨t, u', hu', -, ht⟩ := (S i).exists_embed_fst h B.isFlow hlim
    (r := min ((S i).radius / 3) (√(F (S i).point - lo) / 2))
    (lt_min (by positivity) (half_pos (sqrt_pos.2 (by linarith [B.lo_lt, hv.1]))))
  have hnc' := h.not_isCriticalPoint_flow B.isFlow hc t
  rw [ht] at hnc'
  have hu0 : u' ≠ 0 := fun e => hnc' (by
    rw [e, show ((0 : ℂ), (0 : ℂ)) = 0 from rfl, (S i).embed_zero]; exact (S i).isCriticalPoint)
  have hlt : F x < F (S i).point := by
    simpa [B.isFlow.map_zero] using B.lt_of_tendsto_atTop hc hlim 0
  set k := √(F (S i).point - F x) / ‖u'‖ with hk
  have hk0 : 0 < k := div_pos (sqrt_pos.2 (sub_pos.2 hlt)) (norm_pos_iff.2 hu0)
  have hnorm : ‖k • u'‖ ^ 2 = F (S i).point - F x := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk0, hk, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu0),
      sq_sqrt (sub_pos.2 hlt).le]
  have hq := hdom (k • u') (by rw [hnorm, sub_sub_cancel]; exact hx)
  have hsmall : ‖u'‖ ^ 2 < F (S i).point - lo := by
    have h1 := hu'.trans (min_le_right _ _)
    have h2 : 0 < F (S i).point - lo := by linarith [B.lo_lt, hv.1]
    nlinarith [sq_sqrt h2.le, sqrt_nonneg (F (S i).point - lo), norm_nonneg u']
  have hq₁ : ((u', 0) : ℂ × ℂ) ∈ saddleDomain δ lo hi (F (S i).point) :=
    hdom u' ⟨by linarith, by nlinarith [norm_nonneg u', hv.2, B.lt_hi]⟩
  refine ⟨k • u', hq, ?_⟩
  have hs : ((k • u', 0) : ℂ × ℂ) = saddleFlow (-log k) (u', 0) := by
    simp [saddleFlow, exp_log hk0]
  obtain ⟨-, hhit⟩ := w.hitPoint_chart B hq₁ hq (fun e => hu0 (congrArg Prod.fst e)) hs
  have hn : ‖((u', 0) : ℂ × ℂ)‖ ≤ (S i).radius := by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    linarith [hu'.trans (min_le_left _ _)]
  rw [← hhit, (S i).chart_eq_embed h B.isFlow B.contMDiff (w.extent i) hq₁ hn, ← ht,
    show (S i).height (k • u', 0) = F x by
      simp only [SaddleData.height, norm_zero, hnorm]; ring,
    h.hitPoint_flow B.isFlow B.contMDiff ⟨hc, 0, by rw [B.isFlow.map_zero]⟩,
    h.hitPoint_self B.isFlow B.contMDiff hc]

/-- The charts contain the orbits out of their centres. -/
theorem mem_chart_of_tendsto_atBot {i : κ} {x : X} (hx : F x ∈ Ioo lo hi)
    (hlim : Tendsto (fun t => φ t x) atBot (𝓝 (S i).point)) :
    ∃ v : ℂ, ((0, v) : ℂ × ℂ) ∈ saddleDomain δ lo hi (F (S i).point) ∧
      (S i).chart φ e (0, v) = x := by
  have h := B.gradientLike
  have hdom : ∀ v : ℂ, F (S i).point + ‖v‖ ^ 2 ∈ Ioo lo hi →
      ((0, v) : ℂ × ℂ) ∈ saddleDomain δ lo hi (F (S i).point) := fun v hv =>
    ⟨by simpa using w.width_pos, by simpa using hv⟩
  by_cases hc : IsCriticalPoint (𝓡 4) F x
  · have hxp : x = (S i).point :=
      tendsto_nhds_unique
        (tendsto_const_nhds.congr fun t => (h.flow_eq_self B.isFlow hc t).symm) hlim
    refine ⟨0, hdom 0 (by simpa [← hxp] using hx), ?_⟩
    rw [hxp, show ((0 : ℂ), (0 : ℂ)) = 0 from rfl, SaddleData.chart, if_pos rfl]
  have hv := B.value_mem i
  have hr := (S i).radius_pos
  obtain ⟨t, v', hv', -, ht⟩ := (S i).exists_embed_snd h B.isFlow hlim
    (r := min ((S i).radius / 3) (√(hi - F (S i).point) / 2))
    (lt_min (by positivity) (half_pos (sqrt_pos.2 (by linarith [B.lt_hi, hv.2]))))
  have hnc' := h.not_isCriticalPoint_flow B.isFlow hc t
  rw [ht] at hnc'
  have hv0 : v' ≠ 0 := fun e => hnc' (by
    rw [e, show ((0 : ℂ), (0 : ℂ)) = 0 from rfl, (S i).embed_zero]; exact (S i).isCriticalPoint)
  have hlt : F (S i).point < F x := by
    simpa [B.isFlow.map_zero] using B.lt_of_tendsto_atBot hc hlim 0
  set k := √(F x - F (S i).point) / ‖v'‖ with hk
  have hk0 : 0 < k := div_pos (sqrt_pos.2 (sub_pos.2 hlt)) (norm_pos_iff.2 hv0)
  have hnorm : ‖k • v'‖ ^ 2 = F x - F (S i).point := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk0, hk, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv0),
      sq_sqrt (sub_pos.2 hlt).le]
  have hq := hdom (k • v') (by rw [hnorm, add_sub_cancel]; exact hx)
  have hsmall : ‖v'‖ ^ 2 < hi - F (S i).point := by
    have h1 := hv'.trans (min_le_right _ _)
    have h2 : 0 < hi - F (S i).point := by linarith [B.lt_hi, hv.2]
    nlinarith [sq_sqrt h2.le, sqrt_nonneg (hi - F (S i).point), norm_nonneg v']
  have hq₁ : ((0, v') : ℂ × ℂ) ∈ saddleDomain δ lo hi (F (S i).point) :=
    hdom v' ⟨by nlinarith [norm_nonneg v', hv.1, B.lo_lt], by linarith⟩
  refine ⟨k • v', hq, ?_⟩
  have hs : ((0, k • v') : ℂ × ℂ) = saddleFlow (log k) (0, v') := by
    simp [saddleFlow, exp_log hk0]
  obtain ⟨-, hhit⟩ := w.hitPoint_chart B hq₁ hq (fun e => hv0 (congrArg Prod.snd e)) hs
  have hn : ‖((0, v') : ℂ × ℂ)‖ ≤ (S i).radius := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    linarith [hv'.trans (min_le_left _ _)]
  rw [← hhit, (S i).chart_eq_embed h B.isFlow B.contMDiff (w.extent i) hq₁ hn, ← ht,
    show (S i).height (0, k • v') = F x by
      simp only [SaddleData.height, norm_zero, hnorm]; ring,
    h.hitPoint_flow B.isFlow B.contMDiff ⟨hc, 0, by rw [B.isFlow.map_zero]⟩,
    h.hitPoint_self B.isFlow B.contMDiff hc]

end IsSaddleWidth

end Canon

end
