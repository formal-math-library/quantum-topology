import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.HandleModel
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The handle that a cut removes

A handle cut removes from a side the part of the slab where the model is not positive. Off this
handle the two functions have the same signs. The open side less the disc of the cut and less a
closed set off the handle is homeomorphic to the open cut side less that set, by pushing the two
halves of the handle up the axis into the cut side.

## Main definitions

* `Canon.Chartwise.handleRegion`

## Main results

* `Canon.Chartwise.IsHandleCut.sign_iff_of_notMem`
* `Canon.Chartwise.IsHandleCut.nonempty_homeomorph_pos_diff`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

/-- The handle in coordinates. -/
def handleRegion (τ : ℝ) : Set (ℂ × ℝ) :=
  {p | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ τ ∧ handleModel τ p ≤ 0}

variable {τ : ℝ}

/-- The handle is compact. -/
theorem isCompact_handleRegion (τ : ℝ) : IsCompact (handleRegion τ) :=
  ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).of_isClosed_subset
    ((isClosed_le continuous_fst.norm continuous_const).inter
      ((isClosed_le continuous_snd.abs continuous_const).inter
        (isClosed_le (contDiff_handleModel τ).continuous continuous_const)))
    fun _ hp => ⟨mem_closedBall_zero_iff.2 hp.1, abs_le.1 hp.2.1⟩

/-- The model is even along the axis. -/
theorem handleModel_neg_snd (τ : ℝ) (w : ℂ) (t : ℝ) :
    handleModel τ (w, -t) = handleModel τ (w, t) := by
  simp [handleModel, neg_div]

/-- The disc of the cut lies in the handle. -/
theorem mem_handleRegion_zero (hτ : 0 < τ) {w : ℂ} (hw : ‖w‖ ≤ 1) : (w, 0) ∈ handleRegion τ :=
  ⟨hw, by simpa using hτ.le, (handleModel_neg w).le⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}

namespace IsHandleCut

variable (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e)

include hc in
/-- The handle lies in the chart. -/
theorem handleRegion_subset : handleRegion τ ⊆ e.source := fun _ hp => hc.slab_subset
  ⟨mem_closedBall_zero_iff.2 (hp.1.trans (le_add_of_nonneg_right hc.pos.le)), abs_le.1 hp.2.1⟩

include hc in
/-- The handle is closed in the manifold. -/
theorem isClosed_image_handleRegion [T2Space N] : IsClosed (e '' handleRegion τ) :=
  ((isCompact_handleRegion τ).image_of_continuousOn
    (e.continuousOn.mono hc.handleRegion_subset)).isClosed

include hc he in
/-- Off the handle the two functions have the same signs. -/
theorem sign_iff_of_notMem {x : N} (hx : x ∉ e '' handleRegion τ) :
    (0 < h₁ x ↔ 0 < h x) ∧ (h₁ x = 0 ↔ h x = 0) := by
  by_cases hs : x ∈ e '' slab τ
  · obtain ⟨p, hps, rfl⟩ := hs
    have hp2 := hps.2
    have hp : p ∈ e.source := hc.slab_subset hps
    rw [hc.pos_iff_chart p hp, hc.eq_zero_iff_chart p hp, he.pos_iff p hp, he.eq_zero_iff p hp]
    have hle := handleModel_le τ p
    rcases le_or_gt ‖p.1‖ 1 with h1 | h1
    · have hm : 0 < handleModel τ p := not_le.1 fun hm =>
        hx (mem_image_of_mem e ⟨h1, abs_le.2 hp2, hm⟩)
      have hlt : ‖p.1‖ < 1 := by nlinarith [norm_nonneg p.1]
      exact ⟨iff_of_true hm hlt, iff_of_false hm.ne' hlt.ne⟩
    · have hm : handleModel τ p < 0 := hle.trans_lt (by nlinarith)
      exact ⟨iff_of_false hm.not_gt h1.not_gt, iff_of_false hm.ne h1.ne'⟩
  · exact ⟨hc.pos_iff x hs, hc.eq_zero_iff x hs⟩

include hc he in
/-- In the handle the old function is not negative and the new one is not positive. -/
theorem nonneg_and_nonpos_of_mem {x : N} (hx : x ∈ e '' handleRegion τ) : 0 ≤ h x ∧ h₁ x ≤ 0 := by
  obtain ⟨p, hp, rfl⟩ := hx
  have hps := hc.handleRegion_subset hp
  refine ⟨?_, not_lt.1 fun hlt => hp.2.2.not_gt ((hc.pos_iff_chart p hps).1 hlt)⟩
  rcases hp.1.lt_or_eq with h1 | h1
  · exact ((he.pos_iff p hps).2 h1).le
  · exact ((he.eq_zero_iff p hps).2 h1).ge

end IsHandleCut

/-- The height to which the handle is pushed over a point of the disc. -/
private def pushLevel (η : ℝ) (w : ℂ) : ℝ := min η (1 - ‖w‖ ^ 2)

/-- The push of the values of the model over a point of the disc. -/
private def pushValue (τ η : ℝ) (p : ℂ × ℝ) : ℝ :=
  max p.2 (pushLevel η p.1 * (p.2 - handleModel τ (p.1, 0)) /
    (pushLevel η p.1 - handleModel τ (p.1, 0)))

/-- The inverse of the push of the values. -/
private def pullValue (τ η : ℝ) (p : ℂ × ℝ) : ℝ :=
  min p.2 (handleModel τ (p.1, 0) +
    p.2 * (pushLevel η p.1 - handleModel τ (p.1, 0)) / pushLevel η p.1)

private theorem pushLevel_pos {η : ℝ} (hη : 0 < η) {w : ℂ} (hw : ‖w‖ < 1) : 0 < pushLevel η w :=
  lt_min hη (by nlinarith [norm_nonneg w])

private theorem pushValue_facts {η : ℝ} (hη : 0 < η) {w : ℂ} (hw : ‖w‖ < 1) {v : ℝ}
    (hv : handleModel τ (w, 0) < v) :
    0 < pushValue τ η (w, v) ∧ pullValue τ η (w, pushValue τ η (w, v)) = v ∧
      (pushLevel η w ≤ v → pushValue τ η (w, v) = v) ∧
      (v < pushLevel η w → pushValue τ η (w, v) < pushLevel η w) := by
  have hm : handleModel τ (w, 0) < 0 := handleModel_neg w
  have hc := pushLevel_pos hη hw
  set c := pushLevel η w
  set a := handleModel τ (w, 0)
  have hca : 0 < c - a := by linarith
  have hq : c * (v - a) / (c - a) - v = -a * (c - v) / (c - a) := by
    field_simp
    ring
  have hpv : pushValue τ η (w, v) = max v (c * (v - a) / (c - a)) := rfl
  have hlow : v ≤ c → pushValue τ η (w, v) = c * (v - a) / (c - a) := fun hvc => by
    rw [hpv, max_eq_right]
    have : 0 ≤ -a * (c - v) / (c - a) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hca.le
    linarith
  have hhigh : c ≤ v → pushValue τ η (w, v) = v := fun hvc => by
    rw [hpv, max_eq_left]
    have : -a * (c - v) / (c - a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
        hca.le
    linarith
  refine ⟨(div_pos (mul_pos hc (by linarith)) hca).trans_le (le_max_right _ _), ?_, hhigh,
    fun hvc => ?_⟩
  · show min (pushValue τ η (w, v)) (a + pushValue τ η (w, v) * (c - a) / c) = v
    rcases le_total v c with hvc | hvc
    · rw [hlow hvc]
      have : a + c * (v - a) / (c - a) * (c - a) / c = v := by
        rw [div_mul_cancel₀ _ hca.ne', mul_div_cancel_left₀ _ hc.ne']
        ring
      rw [this, min_eq_right]
      have : 0 ≤ -a * (c - v) / (c - a) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) hca.le
      linarith
    · rw [hhigh hvc, min_eq_left]
      have : a + v * (c - a) / c - v = a * (c - v) / c := by
        field_simp
        ring
      have : 0 ≤ a * (c - v) / c :=
        div_nonneg (mul_nonneg_of_nonpos_of_nonpos hm.le (by linarith)) hc.le
      linarith
  · rw [hlow hvc.le, div_lt_iff₀ hca]
    exact mul_lt_mul_of_pos_left (by linarith) hc

private theorem pullValue_facts {η : ℝ} (hη : 0 < η) {w : ℂ} (hw : ‖w‖ < 1) {v : ℝ}
    (hv : 0 < v) :
    handleModel τ (w, 0) < pullValue τ η (w, v) ∧ pullValue τ η (w, v) ≤ v ∧
      pushValue τ η (w, pullValue τ η (w, v)) = v ∧
      (pushLevel η w ≤ v → pullValue τ η (w, v) = v) ∧
      (v < pushLevel η w → pullValue τ η (w, v) < pushLevel η w) := by
  have hm : handleModel τ (w, 0) < 0 := handleModel_neg w
  have hc := pushLevel_pos hη hw
  set c := pushLevel η w
  set a := handleModel τ (w, 0)
  have hca : 0 < c - a := by linarith
  have hd : a + v * (c - a) / c - v = a * (c - v) / c := by
    field_simp
    ring
  have hpv : pullValue τ η (w, v) = min v (a + v * (c - a) / c) := rfl
  have hlow : v ≤ c → pullValue τ η (w, v) = a + v * (c - a) / c := fun hvc => by
    rw [hpv, min_eq_right]
    have : a * (c - v) / c ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hm.le (by linarith)) hc.le
    linarith
  have hhigh : c ≤ v → pullValue τ η (w, v) = v := fun hvc => by
    rw [hpv, min_eq_left]
    have : 0 ≤ a * (c - v) / c :=
      div_nonneg (mul_nonneg_of_nonpos_of_nonpos hm.le (by linarith)) hc.le
    linarith
  have ha : a < a + v * (c - a) / c := lt_add_of_pos_right a (div_pos (mul_pos hv hca) hc)
  refine ⟨lt_min (hm.trans hv) ha, min_le_left _ _, ?_, hhigh,
    fun hvc => (min_le_left _ _).trans_lt hvc⟩
  show max (pullValue τ η (w, v)) (c * (pullValue τ η (w, v) - a) / (c - a)) = v
  rcases le_total v c with hvc | hvc
  · rw [hlow hvc, add_sub_cancel_left, mul_div_cancel₀ _ hc.ne', mul_div_cancel_right₀ _ hca.ne',
      max_eq_right]
    have : a * (c - v) / c ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hm.le (by linarith)) hc.le
    linarith
  · rw [hhigh hvc, max_eq_left]
    rw [div_le_iff₀ hca]
    nlinarith

/-- The part of the slab over the closed disc. -/
private def column (τ : ℝ) : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ Icc (-τ) τ

private theorem injOn_levelCoordinates (hτ : 0 < τ) :
    InjOn (fun p : ℂ × ℝ => (p.1, handleModel τ p)) (closedBall 0 1 ×ˢ Icc 0 τ) := by
  rintro p ⟨-, hp⟩ q ⟨-, hq⟩ hpq
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
  refine Prod.ext h1 ((strictMonoOn_handleModel hτ p.1).injOn hp hq ?_)
  show handleModel τ (p.1, p.2) = handleModel τ (p.1, q.2)
  exact h2.trans (by rw [h1])

/-- The map of the column that changes the values of the model by `φ`, keeping the halves. -/
private def columnMap (τ : ℝ) (φ : ℂ × ℝ → ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  let q := invFunOn (fun p : ℂ × ℝ => (p.1, handleModel τ p)) (closedBall 0 1 ×ˢ Icc 0 τ)
    (p.1, φ (p.1, handleModel τ p))
  (q.1, if 0 < p.2 then q.2 else -q.2)

private theorem columnMap_spec (hτ : 0 < τ) {φ : ℂ × ℝ → ℝ} {p : ℂ × ℝ} (hp : p ∈ column τ)
    (hlo : handleModel τ (p.1, 0) < φ (p.1, handleModel τ p))
    (hhi : φ (p.1, handleModel τ p) ≤ 1 - ‖p.1‖ ^ 2) :
    columnMap τ φ p ∈ column τ ∧ (columnMap τ φ p).1 = p.1 ∧
      handleModel τ (columnMap τ φ p) = φ (p.1, handleModel τ p) ∧
      (0 < (columnMap τ φ p).2 ↔ 0 < p.2) ∧ (columnMap τ φ p).2 ≠ 0 := by
  set w := p.1
  set v := φ (w, handleModel τ p)
  have hτm : handleModel τ (w, τ) = 1 - ‖w‖ ^ 2 :=
    handleModel_of_le (p := (w, τ)) hτ (le_abs_self τ)
  obtain ⟨u, hu, huv⟩ := intermediate_value_Icc hτ.le (f := fun t => handleModel τ (w, t))
    ((contDiff_handleModel τ).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (show v ∈ Icc _ _ from ⟨hlo.le, hhi.trans_eq hτm.symm⟩)
  have hu0 : 0 < u := hu.1.lt_of_ne fun h0 => hlo.ne (by rw [h0]; exact huv)
  have hq : invFunOn (fun p : ℂ × ℝ => (p.1, handleModel τ p)) (closedBall 0 1 ×ˢ Icc 0 τ)
      (w, v) = (w, u) := by
    rw [← huv]
    exact (injOn_levelCoordinates hτ).leftInvOn_invFunOn (show (w, u) ∈ _ from ⟨hp.1, hu⟩)
  have hcm : columnMap τ φ p = (w, if 0 < p.2 then u else -u) := by
    rw [columnMap]
    show (_, _) = _
    rw [hq]
  rw [hcm]
  refine ⟨⟨hp.1, ?_⟩, rfl, ?_, ?_, ?_⟩
  · split_ifs
    exacts [⟨(neg_nonpos.2 hτ.le).trans hu.1, hu.2⟩, ⟨neg_le_neg hu.2, by linarith [hu.1]⟩]
  · split_ifs
    exacts [huv, (handleModel_neg_snd τ w u).trans huv]
  · split_ifs with h0
    exacts [iff_of_true hu0 h0, iff_of_false (by simpa using hu0.le) h0]
  · split_ifs
    exacts [hu0.ne', (neg_ne_zero.2 hu0.ne')]

private theorem columnMap_eq_self (hτ : 0 < τ) {φ : ℂ × ℝ → ℝ} {p : ℂ × ℝ} (hp : p ∈ column τ)
    (hφ : φ (p.1, handleModel τ p) = handleModel τ p) : columnMap τ φ p = p := by
  have key : ∀ u, u ∈ Icc 0 τ → handleModel τ (p.1, u) = handleModel τ p →
      invFunOn (fun p : ℂ × ℝ => (p.1, handleModel τ p)) (closedBall 0 1 ×ˢ Icc 0 τ)
        (p.1, φ (p.1, handleModel τ p)) = (p.1, u) := fun u hu he => by
    rw [hφ, ← he]
    exact (injOn_levelCoordinates hτ).leftInvOn_invFunOn (show (p.1, u) ∈ _ from ⟨hp.1, hu⟩)
  rcases lt_or_ge 0 p.2 with h0 | h0
  · rw [columnMap]
    simp only [key p.2 ⟨h0.le, hp.2.2⟩ rfl, if_pos h0]
  · rw [columnMap]
    simp only [key (-p.2) ⟨neg_nonneg.2 h0, neg_le.1 hp.2.1⟩ (handleModel_neg_snd τ p.1 p.2),
      if_neg h0.not_gt, neg_neg]

private theorem continuousOn_columnMap (hτ : 0 < τ) {φ : ℂ × ℝ → ℝ} {S : Set (ℂ × ℝ)}
    (hS : S ⊆ column τ ∩ {p | p.2 ≠ 0})
    (hφ : ContinuousOn (fun p : ℂ × ℝ => φ (p.1, handleModel τ p)) S)
    (hlo : ∀ p ∈ S, handleModel τ (p.1, 0) < φ (p.1, handleModel τ p))
    (hhi : ∀ p ∈ S, φ (p.1, handleModel τ p) ≤ 1 - ‖p.1‖ ^ 2) :
    ContinuousOn (columnMap τ φ) S := by
  set G := fun p : ℂ × ℝ => (p.1, handleModel τ p)
  set K : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ Icc 0 τ
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hG : Continuous G := continuous_fst.prodMk (contDiff_handleModel τ).continuous
  have hmem : ∀ p ∈ S, (p.1, φ (p.1, handleModel τ p)) ∈ G '' K := fun p hp => by
    obtain ⟨h1, h2, h3, -, -⟩ := columnMap_spec hτ (hS hp).1 (hlo p hp) (hhi p hp)
    set r := columnMap τ φ p
    refine ⟨(r.1, |r.2|), ⟨h1.1, abs_nonneg _, abs_le.2 h1.2⟩, Prod.ext h2 ?_⟩
    refine Eq.trans ?_ h3
    rcases abs_choice r.2 with h | h <;> simp only [G, h]
    exact handleModel_neg_snd τ r.1 r.2
  have hinv : ContinuousOn (invFunOn G K) (G '' K) :=
    continuousOn_iff_isClosed.2 fun C hC => ⟨G '' (K ∩ C),
      ((hK.inter_right hC).image hG).isClosed, by
        ext y
        constructor
        · rintro ⟨hy, r, hr, rfl⟩
          rw [mem_preimage, (injOn_levelCoordinates hτ).leftInvOn_invFunOn hr] at hy
          exact ⟨mem_image_of_mem G ⟨hr, hy⟩, mem_image_of_mem G hr⟩
        · rintro ⟨⟨r, hr, rfl⟩, hy⟩
          refine ⟨?_, hy⟩
          rw [mem_preimage, (injOn_levelCoordinates hτ).leftInvOn_invFunOn hr.1]
          exact hr.2⟩
  have hq : ContinuousOn (fun p => invFunOn G K (p.1, φ (p.1, handleModel τ p))) S :=
    hinv.comp (continuous_fst.continuousOn.prodMk hφ) hmem
  refine (continuous_fst.comp_continuousOn hq).prodMk ?_
  refine ContinuousOn.if (fun p hp => ?_) ?_ ?_
  · refine absurd ?_ (hS hp.1).2
    exact (frontier_lt_subset_eq continuous_const continuous_snd hp.2).symm
  · exact (continuous_snd.comp_continuousOn hq).mono inter_subset_left
  · exact (continuous_snd.comp_continuousOn hq).neg.mono inter_subset_left

private theorem zero_lt_handleModel (hτ : 0 < τ) {p : ℂ × ℝ} (hp : p ∈ column τ) (h0 : p.2 ≠ 0) :
    handleModel τ (p.1, 0) < handleModel τ p := by
  have hmono := strictMonoOn_handleModel hτ p.1 (left_mem_Icc.2 hτ.le)
  rcases h0.lt_or_gt with h | h
  · have := hmono ⟨(neg_pos.2 h).le, neg_le.1 hp.2.1⟩ (neg_pos.2 h)
    simp only [handleModel_neg_snd] at this
    exact this
  · exact hmono ⟨h.le, hp.2.2⟩ h

private theorem eq_of_handleModel_eq (hτ : 0 < τ) {p q : ℂ × ℝ} (hp : p ∈ column τ)
    (hq : q ∈ column τ) (h1 : q.1 = p.1) (h2 : handleModel τ q = handleModel τ p)
    (hs : 0 < q.2 ↔ 0 < p.2) : q = p := by
  have key : |q.2| = |p.2| := by
    refine (strictMonoOn_handleModel hτ p.1).injOn ⟨abs_nonneg _, abs_le.2 hq.2⟩
      ⟨abs_nonneg _, abs_le.2 hp.2⟩ ?_
    have habs : ∀ r : ℂ × ℝ, handleModel τ (r.1, |r.2|) = handleModel τ r := fun r => by
      rcases abs_choice r.2 with h | h <;> rw [h]
      exact handleModel_neg_snd τ r.1 r.2
    show handleModel τ (p.1, |q.2|) = handleModel τ (p.1, |p.2|)
    rw [← h1, habs q, h2, h1, habs p]
  refine Prod.ext h1 ?_
  by_cases h : 0 < p.2
  · rwa [abs_of_pos h, abs_of_pos (hs.2 h)] at key
  · rw [abs_of_nonpos (not_lt.1 h), abs_of_nonpos (not_lt.1 (mt hs.1 h))] at key
    exact neg_injective key

variable [T2Space N]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A map of a part of the manifold that moves only the column, and there continuously without
moving its two ends, is continuous. -/
private theorem continuousOn_columnPiecewise (hsub : column τ ⊆ e.source) {f : ℂ × ℝ → ℂ × ℝ}
    {U : Set N} (hU : ∀ p ∈ column τ, e p ∈ U → ‖p.1‖ < 1)
    (hmem : ∀ p ∈ column τ, e p ∈ U → f p ∈ column τ)
    (hfix : ∀ p ∈ column τ, e p ∈ U → |p.2| = τ → f p = p)
    (hf : ContinuousOn f (column τ ∩ e ⁻¹' U)) {F : N → N}
    (hFin : ∀ p ∈ column τ, F (e p) = e (f p)) (hFout : ∀ x ∉ e '' column τ, F x = x) :
    ContinuousOn F U := by
  set A := e '' column τ
  have hA : IsClosed A := (((isCompact_closedBall (0 : ℂ) 1).prod
    isCompact_Icc).image_of_continuousOn (e.continuousOn.mono hsub)).isClosed
  set A' := (e '' (ball 0 1 ×ˢ Ioo (-τ) τ))ᶜ
  have hA' : IsClosed A' := (e.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo)
    ((Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self).trans hsub)).isClosed_compl
  have hUA : U = U ∩ A ∪ U ∩ A' := by
    rw [← inter_union_distrib_left, inter_eq_left.2 fun x _ => ?_]
    by_cases hx : x ∈ A
    · exact .inl hx
    · exact .inr fun hmem' => hx
        (image_mono (Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self) hmem')
  intro x hx
  rw [hUA]
  refine ContinuousWithinAt.union ?_ ?_
  · by_cases hxA : x ∈ A
    · refine (ContinuousOn.congr (f := e ∘ f ∘ e.symm) ?_ fun y hy => ?_) x ⟨hx, hxA⟩
      · refine e.continuousOn.comp (hf.comp (e.continuousOn_symm.mono fun y hy => ?_)
          fun y hy => ?_) fun y hy => ?_
        · obtain ⟨p, hp, rfl⟩ := hy.2
          exact e.map_source (hsub hp)
        all_goals obtain ⟨hyU, p, hp, rfl⟩ := hy
        all_goals simp only [comp_apply, e.left_inv (hsub hp)]
        exacts [⟨hp, hyU⟩, hsub (hmem p hp hyU)]
      · obtain ⟨p, hp, rfl⟩ := hy.2
        simp [hFin p hp, e.left_inv (hsub hp)]
    · exact continuousWithinAt_of_notMem_closure fun h =>
        hxA (closure_minimal inter_subset_right hA h)
  · by_cases hxA : x ∈ A'
    · refine (continuousOn_id.congr fun y hy => ?_) x ⟨hx, hxA⟩
      by_cases hyA : y ∈ A
      · obtain ⟨p, hp, rfl⟩ := hyA
        have hτp : |p.2| = τ := by
          by_contra hne
          exact hy.2 (mem_image_of_mem e ⟨mem_ball_zero_iff.2 (hU p hp hy.1),
            abs_lt.1 ((abs_le.2 hp.2).lt_of_ne hne)⟩)
        rw [hFin p hp, hfix p hp hy.1 hτp, id_eq]
      · exact hFout y hyA
    · exact continuousWithinAt_of_notMem_closure fun h =>
        hxA (closure_minimal inter_subset_right hA' h)

/-- The open side less the disc of a cut and a closed set off the handle is homeomorphic to the open
cut side less that set. -/
theorem IsHandleCut.nonempty_homeomorph_pos_diff (hc : IsHandleCut h e τ h₁)
    (he : IsMeridianChart h e) {B : Set N} (hB : IsClosed B)
    (hBH : Disjoint B (e '' handleRegion τ)) :
    Nonempty (↥({x | 0 < h x} \ (B ∪ e '' (closedBall 0 1 ×ˢ {0}))) ≃ₜ
      ↥({x | 0 < h₁ x} \ B)) := by
  classical
  have hτ := hc.pos
  have hsub : column τ ⊆ e.source := (Set.prod_mono (closedBall_subset_closedBall
    (le_add_of_nonneg_right hτ.le)) subset_rfl).trans hc.slab_subset
  obtain ⟨η, hη, hηB⟩ : ∃ η > (0 : ℝ), ∀ p ∈ column τ, e p ∈ B → η ≤ handleModel τ p := by
    have hcol : IsCompact (column τ) := (isCompact_closedBall _ _).prod isCompact_Icc
    have hK : IsCompact (column τ ∩ e ⁻¹' B) := hcol.of_isClosed_subset
      ((e.continuousOn.mono hsub).preimage_isClosed_of_isClosed hcol.isClosed hB) inter_subset_left
    rcases (column τ ∩ e ⁻¹' B).eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun p hp hpB => absurd (h0.le ⟨hp, hpB⟩) (notMem_empty p)⟩
    obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne (contDiff_handleModel τ).continuous.continuousOn
    refine ⟨_, not_le.1 fun hle => disjoint_left.1 hBH hq.2 (mem_image_of_mem e
      ⟨mem_closedBall_zero_iff.1 hq.1.1, abs_le.2 hq.1.2, hle⟩), fun p hp hpB => hmin ⟨hp, hpB⟩⟩
  set U₁ := {x | 0 < h x} \ (B ∪ e '' (closedBall 0 1 ×ˢ {0}))
  set U₂ := {x | 0 < h₁ x} \ B
  let push := fun r : ℂ × ℝ => pushValue τ η r
  let pull := fun r : ℂ × ℝ => pullValue τ η r
  let Fwd : N → N := fun x =>
    if x ∈ e '' column τ then e (columnMap τ push (e.symm x)) else x
  let Bwd : N → N := fun x =>
    if x ∈ e '' column τ then e (columnMap τ pull (e.symm x)) else x
  have hFin : ∀ p ∈ column τ, Fwd (e p) = e (columnMap τ push p) := fun p hp => by
    simp only [Fwd, if_pos (mem_image_of_mem e hp), e.left_inv (hsub hp)]
  have hBin : ∀ p ∈ column τ, Bwd (e p) = e (columnMap τ pull p) := fun p hp => by
    simp only [Bwd, if_pos (mem_image_of_mem e hp), e.left_inv (hsub hp)]
  have hl₁ : ∀ w : ℂ, pushLevel η w ≤ 1 - ‖w‖ ^ 2 := fun w => min_le_right _ _
  -- the points of the two sets in the column
  have hp₁ : ∀ p ∈ column τ, e p ∈ U₁ →
      ‖p.1‖ < 1 ∧ p.2 ≠ 0 ∧ handleModel τ (p.1, 0) < handleModel τ p := fun p hp hx => by
    have h0 : p.2 ≠ 0 := fun h0 =>
      hx.2 (.inr (mem_image_of_mem e ⟨hp.1, h0⟩))
    exact ⟨(he.pos_iff p (hsub hp)).1 hx.1, h0, zero_lt_handleModel hτ hp h0⟩
  have hp₂ : ∀ p ∈ column τ, e p ∈ U₂ → ‖p.1‖ < 1 ∧ p.2 ≠ 0 ∧ 0 < handleModel τ p :=
    fun p hp hx => by
    have hm : 0 < handleModel τ p := (hc.pos_iff_chart p (hsub hp)).1 hx.1
    exact ⟨by nlinarith [norm_nonneg p.1, handleModel_le τ p],
      fun h0 => (handleModel_neg p.1).not_gt
      (by rwa [show p = (p.1, (0 : ℝ)) from Prod.ext rfl h0] at hm), hm⟩
  have hpush : ∀ p ∈ column τ, e p ∈ U₁ → (columnMap τ push p ∈ column τ ∧
      e (columnMap τ push p) ∈ U₂ ∧ columnMap τ pull (columnMap τ push p) = p ∧
      (|p.2| = τ → columnMap τ push p = p)) ∧
      handleModel τ (p.1, 0) < push (p.1, handleModel τ p) ∧
      push (p.1, handleModel τ p) ≤ 1 - ‖p.1‖ ^ 2 := fun p hp hx => by
    obtain ⟨hw, -, hlt⟩ := hp₁ p hp hx
    obtain ⟨hpos, hinv, hhigh, hlow⟩ := pushValue_facts hη hw hlt
    have hlo : handleModel τ (p.1, 0) < push (p.1, handleModel τ p) :=
      (handleModel_neg p.1).trans hpos
    have hhi : push (p.1, handleModel τ p) ≤ 1 - ‖p.1‖ ^ 2 := by
      rcases le_or_gt (pushLevel η p.1) (handleModel τ p) with h | h
      · exact (hhigh h).trans_le (handleModel_le τ p)
      · exact (hlow h).le.trans (hl₁ _)
    obtain ⟨hr, hr1, hrm, hrs, hr0⟩ := columnMap_spec hτ hp hlo hhi
    set r := columnMap τ push p
    refine ⟨⟨hr, ⟨(hc.pos_iff_chart r (hsub hr)).2 (hrm ▸ hpos), fun hrB => ?_⟩, ?_,
      fun ht => columnMap_eq_self hτ hp (hhigh ((hl₁ _).trans_eq
        (handleModel_of_le hτ ht.ge).symm))⟩, hlo, hhi⟩
    · rcases le_or_gt (pushLevel η p.1) (handleModel τ p) with h | h
      · rw [show r = p from columnMap_eq_self hτ hp (hhigh h)] at hrB
        exact hx.2 (.inl hrB)
      · exact ((hrm.trans_lt (hlow h)).trans_le (min_le_left _ _)).not_ge (hηB r hr hrB)
    · have hval : pull (r.1, handleModel τ r) = handleModel τ p := by
        rw [hr1, hrm]
        exact hinv
      obtain ⟨hs, hs1, hsm, hss, -⟩ := columnMap_spec hτ hr (φ := pull)
        (hval ▸ hr1.symm ▸ hlt) (hval ▸ hr1.symm ▸ handleModel_le τ p)
      exact eq_of_handleModel_eq hτ hp hs (hs1.trans hr1) (hsm.trans hval) (hss.trans hrs)
  have hpull : ∀ p ∈ column τ, e p ∈ U₂ → (columnMap τ pull p ∈ column τ ∧
      e (columnMap τ pull p) ∈ U₁ ∧ columnMap τ push (columnMap τ pull p) = p ∧
      (|p.2| = τ → columnMap τ pull p = p)) ∧
      handleModel τ (p.1, 0) < pull (p.1, handleModel τ p) ∧
      pull (p.1, handleModel τ p) ≤ 1 - ‖p.1‖ ^ 2 := fun p hp hx => by
    obtain ⟨hw, -, hpos⟩ := hp₂ p hp hx
    obtain ⟨hlo, hle, hinv, hhigh, hlow⟩ := pullValue_facts hη hw hpos
    have hhi : pull (p.1, handleModel τ p) ≤ 1 - ‖p.1‖ ^ 2 := hle.trans (handleModel_le τ p)
    obtain ⟨hr, hr1, hrm, hrs, hr0⟩ := columnMap_spec hτ hp hlo hhi
    set r := columnMap τ pull p
    refine ⟨⟨hr, ⟨(he.pos_iff r (hsub hr)).2 (hr1 ▸ hw), ?_⟩, ?_,
      fun ht => columnMap_eq_self hτ hp (hhigh ((hl₁ _).trans_eq
        (handleModel_of_le hτ ht.ge).symm))⟩, hlo, hhi⟩
    · rintro (hrB | ⟨q, ⟨hq₁, hq⟩, hqr⟩)
      · rcases le_or_gt (pushLevel η p.1) (handleModel τ p) with h | h
        · rw [show r = p from columnMap_eq_self hτ hp (hhigh h)] at hrB
          exact hx.2 hrB
        · exact ((hrm.trans_lt (hlow h)).trans_le (min_le_left _ _)).not_ge (hηB r hr hrB)
      · have hq' : q = r := e.injOn (hsub ⟨hq₁, by
          rw [show q.2 = (0 : ℝ) from hq]; exact ⟨neg_nonpos.2 hτ.le, hτ.le⟩⟩) (hsub hr) hqr
        exact hr0 (hq' ▸ hq)
    · have hval : push (r.1, handleModel τ r) = handleModel τ p := by
        rw [hr1, hrm]
        exact hinv
      obtain ⟨hs, hs1, hsm, hss, -⟩ := columnMap_spec hτ hr (φ := push)
        (hval ▸ hr1.symm ▸ (handleModel_neg p.1).trans hpos)
        (hval ▸ hr1.symm ▸ handleModel_le τ p)
      exact eq_of_handleModel_eq hτ hp hs (hs1.trans hr1) (hsm.trans hval) (hss.trans hrs)
  have hout : ∀ x ∉ e '' column τ, (x ∈ U₁ ↔ x ∈ U₂) := fun x hx => by
    have hn : x ∉ e '' handleRegion τ := fun hm => hx (image_mono
      (show handleRegion τ ⊆ column τ from fun p hp =>
        ⟨mem_closedBall_zero_iff.2 hp.1, abs_le.1 hp.2.1⟩) hm)
    have hD : x ∉ e '' (closedBall 0 1 ×ˢ {0}) := fun hm => hx (image_mono (Set.prod_mono subset_rfl
      (singleton_subset_iff.2 (show (0 : ℝ) ∈ Icc (-τ) τ from ⟨neg_nonpos.2 hτ.le, hτ.le⟩))) hm)
    simp only [U₁, U₂, Set.mem_sdiff, mem_union, mem_ofPred_eq, hD, or_false,
      (hc.sign_iff_of_notMem he hn).1]
  have hmaps₁ : ∀ x ∈ U₁, Fwd x ∈ U₂ ∧ Bwd (Fwd x) = x := fun x hx => by
    by_cases hxc : x ∈ e '' column τ
    · obtain ⟨p, hp, rfl⟩ := hxc
      obtain ⟨⟨hr, hrU, hinv, -⟩, -⟩ := hpush p hp hx
      rw [hFin p hp]
      exact ⟨hrU, by rw [hBin _ hr, hinv]⟩
    · simp only [Fwd, Bwd, if_neg hxc]
      exact ⟨(hout x hxc).1 hx, trivial⟩
  have hmaps₂ : ∀ x ∈ U₂, Bwd x ∈ U₁ ∧ Fwd (Bwd x) = x := fun x hx => by
    by_cases hxc : x ∈ e '' column τ
    · obtain ⟨p, hp, rfl⟩ := hxc
      obtain ⟨⟨hr, hrU, hinv, -⟩, -⟩ := hpull p hp hx
      rw [hBin p hp]
      exact ⟨hrU, by rw [hFin _ hr, hinv]⟩
    · simp only [Fwd, Bwd, if_neg hxc]
      exact ⟨(hout x hxc).2 hx, trivial⟩
  have hmc : Continuous fun p : ℂ × ℝ => handleModel τ p := (contDiff_handleModel τ).continuous
  have hm0 : Continuous fun p : ℂ × ℝ => handleModel τ (p.1, 0) :=
    hmc.comp (continuous_fst.prodMk continuous_const)
  have hlc : Continuous fun p : ℂ × ℝ => pushLevel η p.1 :=
    continuous_const.min (continuous_const.sub (continuous_fst.norm.pow 2))
  have hcF : ContinuousOn Fwd U₁ := continuousOn_columnPiecewise hsub
    (fun p hp hx => (hp₁ p hp hx).1) (fun p hp hx => (hpush p hp hx).1.1)
    (fun p hp hx => (hpush p hp hx).1.2.2.2)
    (continuousOn_columnMap hτ (fun p hp => ⟨hp.1, (hp₁ p hp.1 hp.2).2.1⟩)
      (continuous_max.comp_continuousOn (hmc.continuousOn.prodMk
        ((hlc.mul (hmc.sub hm0)).continuousOn.div (hlc.sub hm0).continuousOn
        fun p hp => (sub_pos.2 ((handleModel_neg p.1).trans
          (pushLevel_pos hη (hp₁ p hp.1 hp.2).1))).ne')))
      (fun p hp => (hpush p hp.1 hp.2).2.1) fun p hp => (hpush p hp.1 hp.2).2.2)
    hFin (fun x hx => if_neg hx)
  have hcB : ContinuousOn Bwd U₂ := continuousOn_columnPiecewise hsub
    (fun p hp hx => (hp₂ p hp hx).1) (fun p hp hx => (hpull p hp hx).1.1)
    (fun p hp hx => (hpull p hp hx).1.2.2.2)
    (continuousOn_columnMap hτ (fun p hp => ⟨hp.1, (hp₂ p hp.1 hp.2).2.1⟩)
      (continuous_min.comp_continuousOn
        (hmc.continuousOn.prodMk (hm0.continuousOn.add ((hmc.mul (hlc.sub hm0)).continuousOn.div
        hlc.continuousOn fun p hp => (pushLevel_pos hη (hp₂ p hp.1 hp.2).1).ne'))))
      (fun p hp => (hpull p hp.1 hp.2).2.1) fun p hp => (hpull p hp.1 hp.2).2.2)
    hBin (fun x hx => if_neg hx)
  exact ⟨{
    toFun := fun x => ⟨Fwd x, (hmaps₁ x x.2).1⟩
    invFun := fun x => ⟨Bwd x, (hmaps₂ x x.2).1⟩
    left_inv := fun x => Subtype.ext (hmaps₁ x x.2).2
    right_inv := fun x => Subtype.ext (hmaps₂ x x.2).2
    continuous_toFun := (hcF.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _
    continuous_invFun := (hcB.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _ }⟩

end Canon.Chartwise

end
