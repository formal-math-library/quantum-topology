/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsAxes
import Canon.Lemmas.Teichmuller.Penner.RegionEnd

/-!
# The puncture at a boundary lift

Along a boundary lift of a component over a piece the chart tends to one of the three punctures
`0`, `1` and infinity.  The three play alike, as `w ↦ 1 - w` and `w ↦ 1 / w` turn one chart into
another.  A boundary lift where the chart tends to `0` has one end map on its side, and its deck
element acts as a power of the turn of this end map.

## Main definitions and statements

* `Teichmuller.toZero`: the three changes of chart.
* `Teichmuller.IsPieceChart.exists_tendsto`: the puncture at a boundary lift.
* `Teichmuller.IsPieceChart.exists_endMap_of_tendsto`: the end map at such a lift.
* `Teichmuller.IsEndMap.exists_deck_eq_zpow`: its deck element.
-/

open UpperHalfPlane Topology Filter Set Surface.PointPush
open scoped MatrixGroups unitInterval

noncomputable section

namespace Teichmuller

/-- The changes of chart that take the puncture `0`, `1` or infinity to `0`. -/
def toZero : Fin 3 → ℂ → ℂ :=
  ![fun w => w, fun w => 1 - w, fun w => w⁻¹]

/-- The changes of chart keep the twice punctured plane. -/
theorem toZero_mem (k : Fin 3) {w : ℂ} (hw : w ∈ twicePuncturedPlane) :
    toZero k w ∈ twicePuncturedPlane := by
  rw [mem_twicePuncturedPlane] at hw ⊢
  fin_cases k <;> simp [toZero, sub_eq_zero, hw.1, hw.2, Ne.symm hw.2]

/-- Each change of chart is its own inverse. -/
theorem toZero_toZero (k : Fin 3) (w : ℂ) : toZero k (toZero k w) = w := by
  fin_cases k <;> simp [toZero]

/-- The changes of chart are continuous on the twice punctured plane. -/
theorem continuousOn_toZero (k : Fin 3) :
    ContinuousOn (toZero k) (twicePuncturedPlane : Set ℂ) := by
  fin_cases k
  · exact continuousOn_id
  · exact continuousOn_const.sub continuousOn_id
  · exact continuousOn_id.inv₀ fun w hw => (mem_twicePuncturedPlane.1 hw).1

/-- No point is near two of the punctures. -/
theorem eq_of_norm_toZero_lt {w : ℂ} (hw : w ≠ 0) {i j : Fin 3} (hi : ‖toZero i w‖ < 1 / 4)
    (hj : ‖toZero j w‖ < 1 / 4) : i = j := by
  have h1 : 1 ≤ ‖w‖ + ‖1 - w‖ := by simpa using norm_add_le w (1 - w)
  have h2 : ‖w‖ ≤ 1 + ‖1 - w‖ := by simpa using norm_sub_le (1 : ℂ) (1 - w)
  have h3 : ‖w‖ * ‖w⁻¹‖ = 1 := by rw [← norm_mul, mul_inv_cancel₀ hw, norm_one]
  fin_cases i <;> fin_cases j <;> simp [toZero] at hi hj ⊢ <;> nlinarith [norm_nonneg (w⁻¹),
    norm_nonneg w, norm_nonneg (1 - w), norm_inv w]

/-- The middle of the piece is compact: outside it a point is near one puncture. -/
theorem exists_isCompact_middle {r : ℝ} (hr : 0 < r) : ∃ K ⊆ (twicePuncturedPlane : Set ℂ),
    IsCompact K ∧ ∀ w ∈ twicePuncturedPlane, w ∉ K → ∃ k, ‖toZero k w‖ < r := by
  refine ⟨Metric.closedBall 0 r⁻¹ ∩ {w | r ≤ ‖w‖ ∧ r ≤ ‖1 - w‖},
    fun w hw => mem_twicePuncturedPlane.2 ⟨fun h => by have := hw.2.1; simp [h] at this; linarith,
      fun h => by have := hw.2.2; simp [h] at this; linarith⟩,
    (isCompact_closedBall 0 _).inter_right ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_const (continuous_norm.comp (continuous_const.sub continuous_id)))),
    fun w hw hwK => ?_⟩
  by_contra hcon
  push Not at hcon
  refine hwK ⟨?_, hcon 0, hcon 1⟩
  have h2 := hcon 2
  simp [toZero] at h2
  rw [mem_closedBall_zero_iff]
  exact (le_inv_comm₀ hr (norm_pos_iff.2 (mem_twicePuncturedPlane.1 hw).1)).1 h2

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {κ : Type*}
  {c : κ → C(Circle, S)} {R : Set ℍ} {q : ℍ → ℂ} {L : Set ℍ}

/-- A change of chart gives a chart. -/
theorem IsPieceChart.comp (hq : IsPieceChart Δ R q) (k : Fin 3) :
    IsPieceChart Δ R fun z => toZero k (q z) := by
  have hinj : ∀ {v w : ℂ}, toZero k v = toZero k w → v = w := fun {v w} h => by
    rw [← toZero_toZero k v, h, toZero_toZero]
  refine ⟨fun z hz => toZero_mem k (hq.mem z hz),
    (continuousOn_toZero k).comp hq.continuousOn hq.mem,
    fun z hz w hw => ⟨fun h => (hq.apply_eq_iff z hz w hw).1 (hinj h),
      fun h => congrArg _ ((hq.apply_eq_iff z hz w hw).2 h)⟩, ?_,
    fun A _ _ F F' hF hF' h => hq.eq_of_lift A F F' hF hF' fun a => hinj (h a),
    fun K hK hKc => ?_, hq.smul_mem⟩
  · intro A _ _ _ f hf a₀ z hz hza
    obtain ⟨F, hF0, hF⟩ := hq.exists_lift A
      ⟨fun a => toZero k (f a), (continuousOn_toZero k).comp_continuous f.continuous hf⟩
      (fun a => toZero_mem k (hf a)) a₀ z hz (hinj (hza.trans (toZero_toZero k _).symm))
    exact ⟨F, hF0, fun a => ⟨(hF a).1, by
      show toZero k (q (F a)) = f a
      rw [(hF a).2]
      exact toZero_toZero k _⟩⟩
  · have heq : R ∩ (fun z => toZero k (q z)) ⁻¹' K = R ∩ q ⁻¹' (toZero k '' K) := by
      ext z
      refine and_congr_right fun _ => ⟨fun h => ⟨_, h, toZero_toZero k _⟩, ?_⟩
      rintro ⟨w, hw, hwz⟩
      rwa [mem_preimage, ← hwz, toZero_toZero]
    rw [heq]
    refine hq.isClosed_preimage _ ?_ (hKc.image_of_continuousOn ((continuousOn_toZero k).mono hK))
    rintro _ ⟨w, hw, rfl⟩
    exact toZero_mem k (hK hw)

/-- A preconnected part of a component that avoids the middle of the piece is near one
puncture. -/
theorem IsPieceChart.exists_forall_norm_lt (hq : IsPieceChart Δ R q) (hR : IsOpen R) {A : Set ℍ}
    (hA : IsPreconnected A) (hAR : A ⊆ R) {r : ℝ} (hr4 : r ≤ 1 / 4)
    (hcover : ∀ z ∈ A, ∃ k, ‖toZero k (q z)‖ < r) :
    ∃ k, ∀ z ∈ A, ‖toZero k (q z)‖ < r := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, fun z hz => absurd hz (notMem_empty z)⟩
  obtain ⟨k, hk⟩ := hcover z₀ hz₀
  have hO : ∀ j, IsOpen (R ∩ (fun z => toZero j (q z)) ⁻¹' Metric.ball 0 r) := fun j =>
    (hq.comp j).continuousOn.isOpen_inter_preimage hR Metric.isOpen_ball
  have hsub : A ⊆ R ∩ (fun z => toZero k (q z)) ⁻¹' Metric.ball 0 r := by
    refine hA.subset_left_of_subset_union (hO k)
      (isOpen_biUnion fun j (_ : j ∈ {j | j ≠ k}) => hO j) ?_ ?_
      ⟨z₀, hz₀, hAR hz₀, mem_ball_zero_iff.2 hk⟩
    · refine disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz'
      exact hj (eq_of_norm_toZero_lt (mem_twicePuncturedPlane.1 (hq.mem z hz.1)).1
        ((mem_ball_zero_iff.1 hzj.2).trans_le hr4) ((mem_ball_zero_iff.1 hz.2).trans_le hr4))
    · intro z hz
      obtain ⟨j, hj⟩ := hcover z hz
      by_cases hjk : j = k
      · exact Or.inl ⟨hAR hz, mem_ball_zero_iff.2 (hjk ▸ hj)⟩
      · exact Or.inr (mem_iUnion₂.2 ⟨j, hjk, hAR hz, mem_ball_zero_iff.2 hj⟩)
  exact ⟨k, fun z hz => mem_ball_zero_iff.1 (hsub hz).2⟩

/-- **The puncture at a boundary piece.** Along a preconnected part of the boundary with
connected neighbourhoods in `R` the chart tends to one puncture. -/
theorem IsPieceChart.exists_tendsto (hq : IsPieceChart Δ R q) (hR : IsOpen R)
    (hL : IsPreconnected L) (hLR : L ⊆ frontier R)
    (hloc : ∀ u ∈ L, ∀ N ∈ 𝓝 u, ∃ B ⊆ N, B ∈ 𝓝 u ∧ IsPreconnected (B ∩ R)) :
    ∃ k, ∀ u ∈ L, Tendsto (fun z => toZero k (q z)) (𝓝[R] u) (𝓝 0) := by
  have hne : ∀ u ∈ L, (𝓝[R] u).NeBot := fun u hu =>
    mem_closure_iff_nhdsWithin_neBot.1 (hLR hu).1
  have hsmall : ∀ u ∈ L, ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
      ∃ k, ∀ᶠ z in 𝓝[R] u, ‖toZero k (q z)‖ < r := by
    intro u hu r hr hr4
    obtain ⟨K, hKP, hK, hout⟩ := exists_isCompact_middle hr
    have huR : u ∉ R := fun h => (hLR hu).2 (by rwa [hR.interior_eq])
    obtain ⟨B, hBsub, hB, hBp⟩ := hloc u hu _
      ((hq.isClosed_preimage K hKP hK).isOpen_compl.mem_nhds fun h => huR h.1)
    obtain ⟨k, hk⟩ := hq.exists_forall_norm_lt hR hBp inter_subset_right hr4 fun z hz =>
      hout _ (hq.mem z hz.2) fun h => hBsub hz.1 ⟨hz.2, h⟩
    refine ⟨k, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hB, self_mem_nhdsWithin] with z h h'
    exact hk z ⟨h, h'⟩
  -- the points where the chart is near one puncture
  set O : Fin 3 → Set ℍ := fun k => {u | ∀ᶠ z in 𝓝[R] u, ‖toZero k (q z)‖ < 1 / 4}
  have hOpen : ∀ k, IsOpen (O k) := fun k => by
    simp only [O, eventually_nhdsWithin_iff]
    exact isOpen_setOfPred_eventually_nhds
  have hdisj : ∀ u ∈ L, ∀ i j, u ∈ O i → u ∈ O j → i = j := by
    intro u hu i j hi hj
    have := hne u hu
    have hi' : ∀ᶠ z in 𝓝[R] u, ‖toZero i (q z)‖ < 1 / 4 := hi
    obtain ⟨z, ⟨h1, h2⟩, hz⟩ := ((hi'.and hj).and self_mem_nhdsWithin).exists
    exact eq_of_norm_toZero_lt (mem_twicePuncturedPlane.1 (hq.mem z hz)).1 h1 h2
  rcases L.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact ⟨0, fun u hu => absurd hu (notMem_empty u)⟩
  obtain ⟨k, hk⟩ := hsmall u₀ hu₀ (1 / 4) (by norm_num) le_rfl
  have hall : L ⊆ O k := by
    intro u hu
    by_contra hn
    obtain ⟨j, hj⟩ := hsmall u hu (1 / 4) (by norm_num) le_rfl
    obtain ⟨v, hv, hvk, hv'⟩ := hL (O k) (⋃ i ∈ {i | i ≠ k}, O i) (hOpen k)
      (isOpen_biUnion fun i _ => hOpen i) (fun v hv => by
        obtain ⟨i, hi⟩ := hsmall v hv (1 / 4) (by norm_num) le_rfl
        by_cases h : i = k
        · exact Or.inl (h ▸ hi)
        · exact Or.inr (mem_iUnion₂.2 ⟨i, h, hi⟩))
      ⟨u₀, hu₀, hk⟩ ⟨u, hu, mem_iUnion₂.2 ⟨j, fun h => hn (h ▸ hj), hj⟩⟩
    obtain ⟨i, hi, hvi⟩ := mem_iUnion₂.1 hv'
    exact hi (hdisj v hv i k hvi hvk)
  refine ⟨k, fun u hu => NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := hsmall u hu (min ε (1 / 4)) (lt_min hε (by norm_num)) (min_le_right _ _)
  obtain rfl : j = k :=
    hdisj u hu j k (hj.mono fun z hz => hz.trans_le (min_le_right _ _)) (hall hu)
  exact hj.mono fun z hz => hz.trans_le (min_le_left _ _)

/-- **The end map at a boundary piece.** Where the chart tends to `0` one end map fills the
part of `R` near the boundary. -/
theorem IsPieceChart.exists_endMap_of_tendsto (hq : IsPieceChart Δ R q) (hR : IsOpen R)
    (hL : IsPreconnected L) (hLne : L.Nonempty) (hLR : L ⊆ frontier R)
    (hloc : ∀ u ∈ L, ∀ N ∈ 𝓝 u, ∃ B ⊆ N, B ∈ 𝓝 u ∧ IsPreconnected (B ∩ R))
    (hlim : ∀ u ∈ L, Tendsto q (𝓝[R] u) (𝓝 0)) :
    ∃ (E : C(leftHalfPlane, ℍ)) (γ : SL(2, ℝ)), IsEndMap Δ R q E γ ∧
      ∀ u ∈ L, ∀ᶠ z in 𝓝[R] u, z ∈ range E := by
  have hne : ∀ u ∈ L, (𝓝[R] u).NeBot := fun u hu =>
    mem_closure_iff_nhdsWithin_neBot.1 (hLR hu).1
  have hball : ∀ u ∈ L, ∃ B ∈ 𝓝 u, IsPreconnected (B ∩ R) ∧ ∀ z ∈ B ∩ R, ‖q z‖ < 1 := by
    intro u hu
    have h := NormedAddGroup.tendsto_nhds_zero.1 (hlim u hu) 1 one_pos
    rw [eventually_nhdsWithin_iff] at h
    obtain ⟨B, hBN, hB, hBp⟩ := hloc u hu _ h
    exact ⟨B, hB, hBp, fun z hz => hBN hz.1 hz.2⟩
  obtain ⟨u₀, hu₀⟩ := hLne
  obtain ⟨B, hB, hBp, hBq⟩ := hball u₀ hu₀
  have := hne u₀ hu₀
  obtain ⟨y, hy⟩ : (B ∩ R).Nonempty := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds hB) self_mem_nhdsWithin : B ∩ R ∈ 𝓝[R] u₀)
  obtain ⟨E, γ, hE, hEy⟩ := hq.exists_endMap hy.2 (hBq y hy)
  refine ⟨E, γ, hE, ?_⟩
  set O : Set ℍ := {u | ∀ᶠ z in 𝓝[R] u, z ∈ range E}
  set O' : Set ℍ := {u | ∀ᶠ z in 𝓝[R] u, z ∉ range E}
  have hO : IsOpen O := by
    simp only [O, eventually_nhdsWithin_iff]
    exact isOpen_setOfPred_eventually_nhds
  have hO' : IsOpen O' := by
    simp only [O', eventually_nhdsWithin_iff]
    exact isOpen_setOfPred_eventually_nhds
  have hnear : ∀ {B : Set ℍ} {u : ℍ}, B ∈ 𝓝 u → IsPreconnected (B ∩ R) →
      (∀ z ∈ B ∩ R, ‖q z‖ < 1) → ((B ∩ R) ∩ range E).Nonempty → u ∈ O := by
    intro B u hB hp hlt hmeet
    filter_upwards [mem_nhdsWithin_of_mem_nhds hB, self_mem_nhdsWithin] with z h h'
    exact hE.subset_range hq hR hp inter_subset_right hlt hmeet ⟨h, h'⟩
  intro u hu
  show u ∈ O
  by_contra hn
  have hcov : L ⊆ O ∪ O' := fun v hv => by
    obtain ⟨B, hB, hp, hlt⟩ := hball v hv
    by_cases hmeet : ((B ∩ R) ∩ range E).Nonempty
    · exact Or.inl (hnear hB hp hlt hmeet)
    · refine Or.inr ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds hB, self_mem_nhdsWithin] with z h h' hz
      exact hmeet ⟨z, ⟨h, h'⟩, hz⟩
  obtain ⟨v, hv, hvO, hvO'⟩ := hL O O' hO hO' hcov
    ⟨u₀, hu₀, hnear hB hBp hBq ⟨y, hy, hEy⟩⟩ ⟨u, hu, (hcov hu).resolve_left hn⟩
  have := hne v hv
  have hvE : ∀ᶠ z in 𝓝[R] v, z ∈ range E := hvO
  obtain ⟨z, h1, h2⟩ := (hvE.and hvO').exists
  exact h2 h1

variable {E E' : C(leftHalfPlane, ℍ)} {γ γ' : SL(2, ℝ)}

/-- **One end for each puncture.** Two end maps differ by a deck element, which conjugates their
turns. -/
theorem IsEndMap.exists_smul_eq (hE : IsEndMap Δ R q E γ) (hE' : IsEndMap Δ R q E' γ')
    (hq : IsPieceChart Δ R q) (hp : IsUniformization Δ p) :
    ∃ g ∈ Δ, (∀ w, g • E w = E' w) ∧ ∀ z : ℍ, γ' • z = g • γ • g⁻¹ • z := by
  let w₀ : leftHalfPlane := ⟨-1, by simp⟩
  obtain ⟨g, hg, hg0⟩ := (hq.apply_eq_iff _ (hE.mem w₀) _ (hE'.mem w₀)).1
    ((hE.apply_eq w₀).trans (hE'.apply_eq w₀).symm)
  have hgE := hq.smul_eq_of_lift E E' hE.mem hE'.mem
    (fun w => (hE.apply_eq w).trans (hE'.apply_eq w).symm) hg hg0
  refine ⟨g, hg, hgE, fun z => ?_⟩
  have h := hp.smul_eq_smul (Δ.mul_mem hE'.mem_group hg) (Δ.mul_mem hg hE.mem_group) (z := E w₀)
    (by rw [mul_smul, mul_smul, hgE, ← hE'.turn_eq, ← hgE, hE.turn_eq]) (g⁻¹ • z)
  rw [mul_smul, mul_smul, smul_inv_smul] at h
  exact h

variable [Finite κ] [T2Space S]

/-- **The lifts are lines.** -/
theorem isLine_range_lift (hp : IsUniformization Δ p) (hc : IsPantsSystem c) {i : κ}
    {l : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s) : IsLine (range l) := by
  obtain ⟨N, hN, hNl⟩ := exists_deck_lift hp hl
  obtain ⟨-, g, t, -, -, k, hk⟩ := exists_axis_coordinate hp hc hl hN hNl
  exact isLine_range_of_cone hp hc (isConeCoordinate_smul Δ g) hl hk

variable (hp : IsUniformization Δ p) (hc : IsPantsSystem c) (hR : IsOpen R)
  (hconn : IsPreconnected R) (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
  (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i))
  {i : κ} {l : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s) (hlR : range l ⊆ frontier R)

include hp hc hR hconn hfree hfr hl hlR

/-- Near a point of a boundary lift `R` is connected. -/
theorem exists_nhds_isPreconnected_inter {u : ℍ} (hu : u ∈ range l) {N : Set ℍ} (hN : N ∈ 𝓝 u) :
    ∃ B ⊆ N, B ∈ 𝓝 u ∧ IsPreconnected (B ∩ R) := by
  obtain ⟨-, V, W, hV, hW, hVp, -, hd, hVW, -, hRV, -, -, hloc⟩ :=
    exists_side_of_mem_frontier hp hc (fun j m hm => isLine_range_lift hp hc hm) hR hconn hfree
      hfr hl ⟨u, hu, hlR hu⟩
  obtain ⟨V', W', hV', hW', hVp', hWp', hd', hVW', -, -, hball⟩ :=
    (isLine_range_lift hp hc hl).exists_sides
  obtain ⟨B₀, hB₀, hB₀R⟩ := hloc u hu
  obtain ⟨B, hBsub, hB, h1, h2⟩ := hball u hu _ (inter_mem hN hB₀)
  refine ⟨B, hBsub.trans inter_subset_left, hB, ?_⟩
  have hBR : B ∩ R = B ∩ V :=
    Subset.antisymm (inter_subset_inter_right _ hRV) fun z hz =>
      ⟨hz.1, hB₀R ⟨(hBsub hz.1).2, hz.2⟩⟩
  have hoff : ∀ {A A' : Set ℍ}, A ∪ A' = (range l)ᶜ → Disjoint A (range l) := fun {A A'} h =>
    subset_compl_iff_disjoint_right.1 (h ▸ subset_union_left)
  have hVsub := subset_or_subset_of_sides hV' hW' hd' hVW' hVp (hoff hVW)
  have hVne : V.Nonempty := by
    obtain ⟨z, hz⟩ := closure_nonempty_iff.1 (⟨u, (hlR hu).1⟩ : (closure R).Nonempty)
    exact ⟨z, hRV hz⟩
  have hsame : ∀ {A : Set ℍ}, IsPreconnected A → Disjoint A (range l) → V ⊆ A → V = A :=
    fun {A} hA hAl hVA => by
      rcases subset_or_subset_of_sides hV hW hd hVW hA hAl with h | h
      · exact hVA.antisymm h
      · obtain ⟨z, hz⟩ := hVne
        exact absurd (h (hVA hz)) (disjoint_left.1 hd hz)
  rw [hBR]
  rcases hVsub with h | h
  · rwa [hsame hVp' (hoff hVW') h]
  · rwa [hsame hWp' (hoff (union_comm V' W' ▸ hVW')) h]

/-- **The deck element of a boundary lift keeps the component.** -/
theorem smul_mem_of_boundary_lift {N : SL(2, ℝ)} (hN : N ∈ Δ)
    (hNl : ∀ (n : ℤ) (s : ℝ), l (s + n) = N ^ n • l s) {z : ℍ} (hz : z ∈ R) : N • z ∈ R := by
  obtain ⟨-, V, W, hV, hW, hVp, hWp, hd, hVW, -, hRV, -, -, hloc⟩ :=
    exists_side_of_mem_frontier hp hc (fun j m hm => isLine_range_lift hp hc hm) hR hconn hfree
      hfr hl ⟨l 0, mem_range_self 0, hlR (mem_range_self 0)⟩
  obtain ⟨-, g, t, -, hg, k, hk⟩ := exists_axis_coordinate hp hc hl hN hNl
  have hNmem : ∀ w, N • w ∈ range l ↔ w ∈ range l := fun w => by
    have h1 : ∀ s, N • l s = l (s + 1) := fun s => by
      rw [← Int.cast_one, hNl, zpow_one]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨s - 1, smul_left_cancel N (by rw [h1, sub_add_cancel, hs])⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s + 1, (h1 s).symm⟩
  -- a part of one side that the element keeps
  set k' := |k| + 1
  set P : Set ℍ := (fun w => g • w) '' {w : ℍ | k' * w.im < w.re}
  have hPl : Disjoint P (range l) := disjoint_left.2 fun u ⟨w, hw, hwu⟩ hu => by
    have h := hk u hu
    rw [← hwu, inv_smul_smul] at h
    have : k * w.im < k' * w.im := mul_lt_mul_of_pos_right
      (lt_of_le_of_lt (le_abs_self k) (lt_add_one _)) w.im_pos
    exact lt_irrefl _ (((le_abs_self _).trans h).trans_lt (this.trans hw))
  have hPp : IsPreconnected P := by
    refine IsPreconnected.image ?_ _ (continuous_const_smul g).continuousOn
    have h := isPreconnected_preimage_coe (K := {w : ℂ | 0 < w.im} ∩ {w | k' * w.im < w.re}) ?_
      fun w hw => hw.1
    · convert h using 1
      ext w
      simp [UpperHalfPlane.im_pos]
    · refine (convex_halfSpace_im_gt 0).inter ?_
      simpa [sub_pos] using convex_halfSpace_gt (𝕜 := ℝ)
        (Complex.reLm - k' • Complex.imLm).isLinear (0 : ℝ)
  have hPN : ∀ u ∈ P, N • u ∈ P := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨dil t • w, ?_, (hg w).symm⟩
    show k' * (dil t • w).im < (dil t • w).re
    rw [dil_smul_re, dil_smul_im, mul_left_comm]
    exact mul_lt_mul_of_pos_left hw (Real.exp_pos _)
  have hPne : P.Nonempty := by
    refine ⟨g • (⟨⟨k' + 1, 1⟩, one_pos⟩ : ℍ), mem_image_of_mem _ ?_⟩
    show k' * (1 : ℝ) < k' + 1
    linarith
  -- the sides are kept
  have himg : ∀ {A : Set ℍ}, IsPreconnected A → Disjoint A (range l) →
      (fun w => N • w) '' A ⊆ V ∨ (fun w => N • w) '' A ⊆ W := fun {A} hA hAl =>
    subset_or_subset_of_sides hV hW hd hVW (hA.image _ (continuous_const_smul N).continuousOn)
      (disjoint_left.2 fun u ⟨w, hw, e⟩ hu => disjoint_left.1 hAl hw
        ((hNmem w).1 (by subst e; exact hu)))
  have hVl : Disjoint V (range l) := subset_compl_iff_disjoint_right.1 (hVW ▸ subset_union_left)
  have hWl : Disjoint W (range l) := subset_compl_iff_disjoint_right.1 (hVW ▸ subset_union_right)
  have hNV : (fun w => N • w) '' V ⊆ V := by
    refine (himg hVp hVl).resolve_right fun h => ?_
    obtain ⟨a, ha⟩ := hPne
    rcases subset_or_subset_of_sides hV hW hd hVW hPp hPl with hPV | hPW
    · exact disjoint_left.1 hd (hPV (hPN a ha)) (h (mem_image_of_mem _ (hPV ha)))
    · have hNW : (fun w => N • w) '' W ⊆ W := (himg hWp hWl).resolve_left fun h' =>
        disjoint_left.1 hd (h' (mem_image_of_mem _ (hPW ha))) (hPW (hPN a ha))
      obtain ⟨z₀, hz₀⟩ : V.Nonempty := ⟨z, hRV hz⟩
      have hpre : N⁻¹ • z₀ ∈ V ∪ W := by
        rw [hVW, mem_compl_iff, ← hNmem, smul_inv_smul]
        exact disjoint_left.1 hVl hz₀
      refine disjoint_left.1 hd hz₀ ?_
      rw [← smul_inv_smul N z₀]
      exact hpre.elim (fun h'' => h (mem_image_of_mem _ h''))
        fun h'' => hNW (mem_image_of_mem _ h'')
  obtain ⟨B, hB, hBR⟩ := hloc (l 1) (mem_range_self 1)
  have h01 : N • l 0 = l 1 := by
    rw [← zpow_one N, ← hNl 1 0]
    simp
  have hev : ∀ᶠ w in 𝓝[R] l 0, N • w ∈ R := by
    have hcont : Tendsto (fun w => N • w) (𝓝[R] l 0) (𝓝 (l 1)) := by
      rw [← h01]
      exact ((continuous_const_smul N).tendsto _).mono_left nhdsWithin_le_nhds
    filter_upwards [hcont.eventually_mem hB, self_mem_nhdsWithin] with w h h'
    exact hBR ⟨h, hNV (mem_image_of_mem _ (hRV h'))⟩
  have : (𝓝[R] l 0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hlR (mem_range_self 0)).1
  obtain ⟨w, hw, hw'⟩ := (hev.and self_mem_nhdsWithin).exists
  exact mem_of_isPreconnected hR hfr (hconn.image _ (continuous_const_smul N).continuousOn)
    (by rintro _ ⟨v, hv, rfl⟩; rw [hp.apply_smul hN]; exact hfree v hv)
    ⟨N • w, hw, mem_image_of_mem _ hw'⟩ (mem_image_of_mem _ hz)

/-- **The deck element at an end.** It acts as a power of the turn of the end map. -/
theorem IsEndMap.exists_deck_eq_zpow (hE : IsEndMap Δ R q E γ) (hq : IsPieceChart Δ R q)
    (hev : ∀ u ∈ range l, ∀ᶠ z in 𝓝[R] u, z ∈ range E) {N : SL(2, ℝ)} (hN : N ∈ Δ)
    (hNl : ∀ (n : ℤ) (s : ℝ), l (s + n) = N ^ n • l s) :
    ∃ n : ℤ, ∀ z : ℍ, N • z = γ ^ n • z := by
  have hmem := fun z (hz : z ∈ R) =>
    smul_mem_of_boundary_lift hp hc hR hconn hfree hfr hl hlR hN hNl hz
  have h01 : N • l 0 = l 1 := by
    rw [← zpow_one N, ← hNl 1 0]
    simp
  have hcont : Tendsto (fun w => N • w) (𝓝[R] l 0) (𝓝[R] l 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hmem⟩
    rw [← h01]
    exact ((continuous_const_smul N).tendsto _).mono_left nhdsWithin_le_nhds
  have : (𝓝[R] l 0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hlR (mem_range_self 0)).1
  obtain ⟨z, ⟨⟨w, rfl⟩, w', hw'⟩, hz⟩ := (((hev _ (mem_range_self 0)).and
    (hcont.eventually (hev _ (mem_range_self 1)))).and self_mem_nhdsWithin).exists
  obtain ⟨n, hn⟩ := hE.exists_zpow (w := w) (w' := w')
    (by rw [hw', hq.apply_smul hN hz (hmem _ hz)])
  exact ⟨n, hp.smul_eq_smul hN (Δ.zpow_mem hE.mem_group n) (z := E w) (hw'.symm.trans hn)⟩

end Teichmuller
