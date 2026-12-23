import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Lift
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# The handles of a filling

In the chart about a handle the filling is, over the closed disc, the points between a top and a
bottom level. So the middle slab is a handle, the top and the bottom are caps that replace the
inside of a band on the cylinder, the chart level is a level function, and a map to the circle
with a lift on the piece has one on the filling.

## Main results

* `Canon.Sutured.IsHandleChart.exists_levels`
* `Canon.Sutured.IsFilling.exists_handles`
* `Canon.Sutured.IsFilling.hasLiftOn`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured

/-- The height over the disc at which the band of a cylinder has a given parameter: zero at zero,
the bottom and the top at minus one and one, and half way to the ends of the box at the ends. -/
private def bandHeight (bot top : ℝ) (s : ℝ) : ℝ :=
  top * max 0 (min s 1) + (2 - top) / 2 * max 0 (s - 1) +
    (bot * max 0 (min (-s) 1) + (-2 - bot) / 2 * max 0 (-s - 1))

private theorem bandHeight_spec {bot top : ℝ} (hb : bot ∈ Ioo (-2 : ℝ) (-1))
    (ht : top ∈ Ioo (1 : ℝ) 2) :
    bandHeight bot top 0 = 0 ∧ bandHeight bot top 1 = top ∧ bandHeight bot top (-1) = bot ∧
      StrictMonoOn (bandHeight bot top) (Icc (-2) 2) ∧
      MapsTo (bandHeight bot top) (Icc (-2) 2) (Ioo (-2) 2) := by
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨ht1, ht2⟩ := ht
  have hmono : StrictMonoOn (bandHeight bot top) (Icc (-2) 2) := by
    intro s hs t ht' hst
    simp only [bandHeight]
    rcases le_total 0 s with hs0 | hs0
    · have ht0 : 0 ≤ t := hs0.trans hst.le
      simp only [max_eq_left (show min (-s) 1 ≤ 0 from (min_le_left _ _).trans (by linarith)),
        max_eq_left (show -s - 1 ≤ 0 by linarith), max_eq_left (show -t - 1 ≤ 0 by linarith),
        max_eq_left (show min (-t) 1 ≤ 0 from (min_le_left _ _).trans (by linarith))]
      rcases le_total s 1 with h1 | h1 <;> rcases le_total t 1 with h2 | h2 <;>
        simp only [h1, h2, min_eq_left, min_eq_right, max_eq_right, max_eq_left, hs0, ht0,
          sub_nonneg, sub_nonpos, zero_le_one, mul_zero, add_zero] <;> nlinarith
    · rcases le_total 0 t with ht0 | ht0
      · simp only [max_eq_left (show min s 1 ≤ 0 from (min_le_left _ _).trans hs0),
          max_eq_left (show s - 1 ≤ 0 by linarith),
          max_eq_left (show min (-t) 1 ≤ 0 from (min_le_left _ _).trans (by linarith)),
          max_eq_left (show -t - 1 ≤ 0 by linarith), mul_zero, add_zero, zero_add]
        have hA : 0 ≤ top * max 0 (min t 1) + (2 - top) / 2 * max 0 (t - 1) :=
          add_nonneg (mul_nonneg (by linarith) (le_max_left _ _))
            (mul_nonneg (by linarith) (le_max_left _ _))
        have hB : bot * max 0 (min (-s) 1) + (-2 - bot) / 2 * max 0 (-s - 1) ≤ 0 :=
          add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_left _ _))
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_left _ _))
        rcases hs0.lt_or_eq with h | rfl
        · have : 0 < max 0 (min (-s) 1) := lt_max_of_lt_right (lt_min (by linarith) one_pos)
          nlinarith [mul_nonpos_of_nonpos_of_nonneg (show (-2 - bot) / 2 ≤ 0 by linarith)
            (le_max_left (0 : ℝ) (-s - 1))]
        · have : 0 < max 0 (min t 1) := lt_max_of_lt_right (lt_min hst one_pos)
          simp only [neg_zero, min_eq_left zero_le_one, zero_sub]
          norm_num
          nlinarith [mul_nonneg (show 0 ≤ (2 - top) / 2 by linarith) (le_max_left (0 : ℝ) (t - 1))]
      · simp only [max_eq_left (show min s 1 ≤ 0 from (min_le_left _ _).trans hs0),
          max_eq_left (show s - 1 ≤ 0 by linarith), max_eq_left (show t - 1 ≤ 0 by linarith),
          max_eq_left (show min t 1 ≤ 0 from (min_le_left _ _).trans ht0)]
        rcases le_total (-s) 1 with h1 | h1 <;> rcases le_total (-t) 1 with h2 | h2 <;>
          simp only [h1, h2, min_eq_left, min_eq_right, max_eq_right, max_eq_left,
            sub_nonneg, sub_nonpos, zero_le_one, mul_zero, add_zero, zero_add, neg_nonneg,
            hs0, ht0] <;> nlinarith
  refine ⟨by norm_num [bandHeight], by norm_num [bandHeight], by norm_num [bandHeight], hmono,
    fun s hs => ?_⟩
  have h2 : bandHeight bot top 2 = top + (2 - top) / 2 := by norm_num [bandHeight]
  have h2' : bandHeight bot top (-2) = bot + (-2 - bot) / 2 := by norm_num [bandHeight]
  have e1 := hmono.monotoneOn hs (right_mem_Icc.2 (by norm_num)) hs.2
  have e2 := hmono.monotoneOn (left_mem_Icc.2 (by norm_num)) hs hs.1
  constructor <;> linarith

/-- The cylinder over a set, between two levels. -/
private def levelMap (bot top : ℂ → ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (p.1, bot p.1 + p.2 * (top p.1 - bot p.1))

private theorem levelMap_spec {bot top : ℂ → ℝ} {S : Set ℂ} (hb : ContinuousOn bot S)
    (ht : ContinuousOn top S) (hlt : ∀ z ∈ S, bot z < top z) :
    ContinuousOn (levelMap bot top) (S ×ˢ Icc 0 1) ∧ InjOn (levelMap bot top) (S ×ˢ Icc 0 1) ∧
      levelMap bot top '' (S ×ˢ Icc 0 1) = {p | p.1 ∈ S ∧ p.2 ∈ Icc (bot p.1) (top p.1)} := by
  refine ⟨?_, fun p hp q hq h => ?_, ?_⟩
  · have hb' := hb.comp (continuousOn_fst (s := S ×ˢ Icc (0 : ℝ) 1)) fun p hp => hp.1
    have ht' := ht.comp (continuousOn_fst (s := S ×ˢ Icc (0 : ℝ) 1)) fun p hp => hp.1
    exact continuousOn_fst.prodMk (hb'.add (continuousOn_snd.mul (ht'.sub hb')))
  · simp only [levelMap, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1, add_right_inj] at h2
    exact Prod.ext h1 (mul_right_cancel₀ (sub_pos.2 (hlt _ hq.1)).ne' h2)
  · ext ⟨z, t⟩
    constructor
    · rintro ⟨⟨w, u⟩, ⟨hw, hu0, hu1⟩, h⟩
      simp only [levelMap, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hd : 0 < top w - bot w := sub_pos.2 (hlt w hw)
      refine ⟨hw, le_add_of_nonneg_right (mul_nonneg hu0 hd.le), ?_⟩
      have := mul_le_mul_of_nonneg_right hu1 hd.le
      show bot w + u * (top w - bot w) ≤ top w
      linarith
    · rintro ⟨hz, h1, h2⟩
      have hd : 0 < top z - bot z := sub_pos.2 (hlt z hz)
      refine ⟨(z, (t - bot z) / (top z - bot z)), ⟨hz, div_nonneg (sub_nonneg.2 h1) hd.le,
        (div_le_one hd).2 (sub_le_sub_right h2 _)⟩, ?_⟩
      simp [levelMap, div_mul_cancel₀ _ hd.ne']

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
variable {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {x : N} {e : ℂ × ℝ → M}
  {τ : ℝ → ℝ}

namespace IsHandleChart

variable (h : IsHandleChart ι γ P Q x e τ)
include h

theorem injOn : InjOn e handleBox := injOn_iff_injective.2 h.isOpenEmbedding.injective

theorem continuousOn : ContinuousOn e handleBox := h.contMDiffOn.continuousOn

theorem isOpen_image {s : Set (ℂ × ℝ)} (hs : IsOpen s) (hsub : s ⊆ handleBox) :
    IsOpen (e '' s) := by
  have := h.isOpenEmbedding.isOpenMap _ (hs.preimage continuous_subtype_val)
  convert this using 1
  exact Set.ext fun y => ⟨fun ⟨p, hp, hy⟩ => ⟨⟨p, hsub hp⟩, hp, hy⟩,
    fun ⟨p, hp, hy⟩ => ⟨p, hp, hy⟩⟩

theorem continuousOn_model : ContinuousOn (handleHeight τ) handleBox :=
  ((continuous_fst.norm.pow 2).sub continuous_const).continuousOn.add
    (h.isHandleProfile.contDiffOn.continuousOn.comp continuousOn_snd fun _ hp => hp.2)

/-- The zeros of the model are the edge of the filling. -/
theorem height_pos_iff {p : ℂ × ℝ} (hp : p ∈ handleBox) :
    0 < Q.height (e p) ↔ 0 < handleHeight τ p := by
  have hbox : IsOpen handleBox := isOpen_ball.prod isOpen_Ioo
  constructor
  · intro h0
    -- nearer the axis, or lower where the profile falls, the model is smaller
    have hev : ∀ᶠ q in 𝓝 p, 0 ≤ handleHeight τ q := by
      filter_upwards [hbox.mem_nhds hp, (h.continuousOn.continuousAt (hbox.mem_nhds hp))
        ((Q.isCompactSide.isOpen_pos).mem_nhds h0)] with q hq hq'
      exact (h.mem_filling q hq).1 (show 0 ≤ Q.height (e q) from le_of_lt hq')
    refine hev.self_of_nhds.lt_of_ne fun h1 => ?_
    have h1' : ‖p.1‖ ^ 2 - 1 + τ p.2 = 0 := h1.symm
    rcases eq_or_ne p.1 0 with hz | hz
    · rw [hz, norm_zero] at h1'
      have hτ : τ p.2 = 1 := by linarith
      have hmin : IsLocalMin τ p.2 := by
        have hc : ContinuousAt (fun t : ℝ => (p.1, t)) p.2 := by fun_prop
        filter_upwards [hc.preimage_mem_nhds (show _ ∈ 𝓝 (p.1, p.2) from hev)] with t ht
        rw [mem_preimage, mem_ofPred_eq, handleHeight, hz, norm_zero] at ht
        linarith
      have hge : 1 ≤ |p.2| := by
        by_contra! hlt
        exact (h.isHandleProfile.one_lt p.2 (abs_le.1 hlt.le)).ne' hτ
      have := h.isHandleProfile.deriv_neg p.2 hp.2 hge (hτ ▸ one_pos)
      rw [hmin.deriv_eq_zero, mul_zero] at this
      exact lt_irrefl 0 this
    · have hc : ContinuousAt (fun r : ℝ => (r • p.1, p.2)) 1 := by fun_prop
      have hev' := hc.preimage_mem_nhds (show _ ∈ 𝓝 ((1 : ℝ) • p.1, p.2) by rwa [one_smul])
      obtain ⟨r, hr, hr'⟩ := ((eventually_nhdsWithin_of_eventually_nhds hev').and
        (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
      have hr2 : 0 ≤ ‖r • p.1‖ ^ 2 - 1 + τ p.2 := hr
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr'.1, mul_pow] at hr2
      have h2 : 0 < ‖p.1‖ ^ 2 := by positivity
      nlinarith [mul_pos (mul_pos (sub_pos.2 hr'.2) (by linarith [hr'.1] : (0 : ℝ) < 1 + r)) h2]
  · intro h0
    have hO : IsOpen (handleBox ∩ handleHeight τ ⁻¹' Ioi 0) :=
      h.continuousOn_model.isOpen_inter_preimage hbox isOpen_Ioi
    have hsub : e '' (handleBox ∩ handleHeight τ ⁻¹' Ioi 0) ⊆ Q.side := by
      rintro _ ⟨q, hq, rfl⟩
      exact (h.mem_filling q hq.1).2 hq.2.le
    have := interior_maximal hsub (h.isOpen_image hO inter_subset_left) ⟨p, ⟨hp, h0⟩, rfl⟩
    rw [show interior Q.side = _ from Q.isCompactSide.interior_eq] at this
    exact this

theorem mem_edge_iff {p : ℂ × ℝ} (hp : p ∈ handleBox) : e p ∈ Q.edge ↔ handleHeight τ p = 0 := by
  refine ⟨fun h0 => le_antisymm (not_lt.1 fun hK => ((h.height_pos_iff hp).2 hK).ne' h0)
    ((h.mem_filling p hp).1 (show 0 ≤ Q.height (e p) from h0.ge)), fun h0 => ?_⟩
  exact le_antisymm (not_lt.1 fun hK => ((h.height_pos_iff hp).1 hK).ne' h0)
    ((h.mem_filling p hp).2 h0.ge)

/-- The closed middle of the handle is inside. -/
theorem pos : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, 0 < handleHeight τ p := fun p hp => by
  have := h.isHandleProfile.one_lt p.2 hp.2
  rw [handleHeight]
  nlinarith [sq_nonneg ‖p.1‖]

/-- The top and the bottom of the handle. -/
theorem exists_levels :
    ∃ bot top : ℂ → ℝ, ContinuousOn bot (closedBall 0 1) ∧ ContinuousOn top (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, bot z ∈ Ioo (-2 : ℝ) (-1) ∧ top z ∈ Ioo (1 : ℝ) 2 ∧
        handleHeight τ (z, bot z) = 0 ∧ handleHeight τ (z, top z) = 0 ∧
        (∀ t ∈ Ioo (bot z) (top z), 0 < handleHeight τ (z, t)) ∧
        ∀ t ∈ Ioo (-2 : ℝ) 2, t < bot z ∨ top z < t →
          (‖z‖ < 1 → handleHeight τ (z, t) < 0) ∧ (‖z‖ = 1 → handleHeight τ (z, t) = 0) := by
  have hτ := h.isHandleProfile
  obtain ⟨a, ha, b, hb, hab⟩ := hτ.exists_ends
  have hsub : Icc a b ⊆ Ioo (-2 : ℝ) 2 := Icc_subset_Ioo ha.1 hb.2
  have hτa : τ a = 0 := (hab a (hsub ⟨le_rfl, by linarith [ha.2, hb.1]⟩)).2 (.inl le_rfl)
  have hτb : τ b = 0 := (hab b (hsub ⟨by linarith [ha.2, hb.1], le_rfl⟩)).2 (.inr le_rfl)
  have hpos : ∀ t ∈ Ioo a b, 0 < τ t := fun t ht =>
    lt_of_le_of_ne (hτ.nonneg t (hsub (Ioo_subset_Icc_self ht))) fun h0 =>
      ((hab t (hsub (Ioo_subset_Icc_self ht))).1 h0.symm).elim ht.1.not_ge ht.2.not_ge
  have hc : ContinuousOn τ (Icc a b) := hτ.contDiffOn.continuousOn.mono hsub
  have hanti : StrictAntiOn τ (Icc 1 b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hc.mono (Icc_subset_Icc (by linarith [ha.2]) le_rfl)) fun t ht => ?_
    rw [interior_Icc] at ht
    exact neg_of_mul_neg_right (hτ.deriv_neg t ⟨by linarith [ht.1], ht.2.trans hb.2⟩
      (ht.1.le.trans (le_abs_self t)) (hpos t ⟨by linarith [ha.2, ht.1], ht.2⟩))
      (by linarith [ht.1])
  have hmono : StrictMonoOn τ (Icc a (-1)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hc.mono (Icc_subset_Icc le_rfl (by linarith [hb.1]))) fun t ht => ?_
    rw [interior_Icc] at ht
    exact pos_of_mul_neg_right (hτ.deriv_neg t ⟨ha.1.trans ht.1, by linarith [ht.2]⟩
      (by rw [abs_of_neg (by linarith [ht.2] : t < 0)]; linarith [ht.2])
      (hpos t ⟨ht.1, by linarith [hb.1, ht.2]⟩)) (by linarith [ht.2])
  have h1 := hτ.one_lt 1 (by norm_num)
  have h1' := hτ.one_lt (-1) (by norm_num)
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, 1 - ‖z‖ ^ 2 ∈ Icc (0 : ℝ) 1 := fun z hz =>
    ⟨by nlinarith [mem_closedBall_zero_iff.1 hz, norm_nonneg z], by nlinarith [sq_nonneg ‖z‖]⟩
  have htop : Icc (0 : ℝ) 1 ⊆ τ '' Icc 1 b := fun s hs => intermediate_value_Icc' hb.1.le
    (hc.mono (Icc_subset_Icc (by linarith [ha.2]) le_rfl)) ⟨hτb.trans_le hs.1, hs.2.trans h1.le⟩
  have hbot : Icc (0 : ℝ) 1 ⊆ τ '' Icc a (-1) := fun s hs => intermediate_value_Icc ha.2.le
    (hc.mono (Icc_subset_Icc le_rfl (by linarith [hb.1]))) ⟨hτa.trans_le hs.1, hs.2.trans h1'.le⟩
  refine ⟨fun z => invFunOn τ (Icc a (-1)) (1 - ‖z‖ ^ 2),
    fun z => invFunOn τ (Icc 1 b) (1 - ‖z‖ ^ 2),
    (continuousOn_invFunOn isCompact_Icc (hc.mono (Icc_subset_Icc le_rfl (by linarith [hb.1])))
      hmono.injOn).comp (by fun_prop) fun z hz => hbot (hu z hz),
    (continuousOn_invFunOn isCompact_Icc (hc.mono (Icc_subset_Icc (by linarith [ha.2]) le_rfl))
      hanti.injOn).comp (by fun_prop) fun z hz => htop (hu z hz), fun z hz => ?_⟩
  set u := 1 - ‖z‖ ^ 2 with hudef
  have hK : ∀ t, handleHeight τ (z, t) = τ t - u := fun t => by rw [handleHeight, hudef]; ring
  have hlI : invFunOn τ (Icc a (-1)) u ∈ Icc a (-1) := invFunOn_mem (hbot (hu z hz))
  have hle : τ (invFunOn τ (Icc a (-1)) u) = u := invFunOn_eq (hbot (hu z hz))
  have htI : invFunOn τ (Icc 1 b) u ∈ Icc 1 b := invFunOn_mem (htop (hu z hz))
  have hte : τ (invFunOn τ (Icc 1 b) u) = u := invFunOn_eq (htop (hu z hz))
  set l := invFunOn τ (Icc a (-1)) u
  set m := invFunOn τ (Icc 1 b) u
  have hl1 : l < -1 := hlI.2.lt_of_ne fun h => by
    rw [h] at hle; linarith [(hu z hz).2]
  have hm1 : 1 < m := htI.1.lt_of_ne fun h => by
    rw [← h] at hte; linarith [(hu z hz).2]
  simp only [hK]
  refine ⟨⟨ha.1.trans_le hlI.1, hl1⟩, ⟨hm1, htI.2.trans_lt hb.2⟩, by linarith, by linarith,
    fun t ht => ?_, fun t ht hout => ?_⟩
  · rcases le_or_gt 1 t with ht1 | ht1
    · have := hanti ⟨ht1, ht.2.le.trans htI.2⟩ htI ht.2
      linarith
    rcases le_or_gt t (-1) with ht2 | ht2
    · have := hmono hlI ⟨hlI.1.trans ht.1.le, ht2⟩ ht.1
      linarith
    · linarith [hτ.one_lt t ⟨ht2.le, ht1.le⟩, (hu z hz).2]
  have hle' : τ t ≤ u ∧ (τ t = u → τ t = 0) := by
    rcases hout with h' | h'
    · rcases le_or_gt t a with h2 | h2
      · have := (hab t ht).2 (.inl h2)
        exact ⟨by linarith [(hu z hz).1], fun _ => this⟩
      · have := hmono ⟨h2.le, h'.le.trans hlI.2⟩ hlI h'
        exact ⟨by linarith, fun h => by linarith⟩
    · rcases le_or_gt b t with h2 | h2
      · have := (hab t ht).2 (.inr h2)
        exact ⟨by linarith [(hu z hz).1], fun _ => this⟩
      · have := hanti htI ⟨htI.1.trans h'.le, h2.le⟩ h'
        exact ⟨by linarith, fun h => by linarith⟩
  refine ⟨fun hz1 => ?_, fun hz1 => ?_⟩
  · refine sub_neg.2 (hle'.1.lt_of_ne fun h => ?_)
    have h0 := hle'.2 h
    rw [h0, hudef] at h
    nlinarith [norm_nonneg z]
  · have hu0 : u = 0 := by rw [hudef, hz1]; norm_num
    linarith [hle'.1, hτ.nonneg t ht]

/-- The closed handle is parametrised by the closed cylinder, fibre to fibre. -/
theorem exists_param :
    ∃ Φ : ℂ × ℝ → ℂ × ℝ, ContinuousOn Φ (closedBall 0 1 ×ˢ Icc 0 1) ∧
      InjOn Φ (closedBall 0 1 ×ˢ Icc 0 1) ∧
      (∀ q ∈ (closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1),
        (Φ q).1 = q.1 ∧ Φ q ∈ handleBox ∧ 0 ≤ handleHeight τ (Φ q)) ∧
      ∀ p ∈ handleBox, ‖p.1‖ < 1 → 0 ≤ handleHeight τ p → p ∈ Φ '' (closedBall 0 1 ×ˢ Icc 0 1) := by
  obtain ⟨bot, top, hbc, htc, hlev⟩ := h.exists_levels
  obtain ⟨hΦc, hΦi, hΦim⟩ := levelMap_spec hbc htc fun z hz => by
    linarith [(hlev z hz).1.2, (hlev z hz).2.1.1]
  refine ⟨levelMap bot top, hΦc, hΦi, fun q hq => ?_, fun p hp hp1 hK => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hΦim.subset (mem_image_of_mem _ hq)
    obtain ⟨hb, ht, hKb, hKt, hmid, -⟩ := hlev _ h1
    refine ⟨rfl, ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 h1).trans_lt one_lt_two),
      hb.1.trans_le h2, h3.trans_lt ht.2⟩, ?_⟩
    rcases eq_or_lt_of_le h2 with h | h
    · rw [← Prod.mk.eta (p := levelMap bot top q), ← h, hKb]
    rcases eq_or_lt_of_le h3 with h' | h'
    · rw [← Prod.mk.eta (p := levelMap bot top q), h', hKt]
    · exact (hmid _ ⟨h, h'⟩).le
  · have hout := (hlev p.1 (mem_closedBall_zero_iff.2 hp1.le)).2.2.2.2.2
    rw [hΦim]
    exact ⟨mem_closedBall_zero_iff.2 hp1.le,
      not_lt.1 fun h => ((hout p.2 hp.2 (.inl h)).1 hp1).not_ge hK,
      not_lt.1 fun h => ((hout p.2 hp.2 (.inr h)).1 hp1).not_ge hK⟩

end IsHandleChart

variable [IsManifold (𝓡 3) ∞ N] [T2Space M]

/-- The filled sutures have finitely many components. -/
private theorem finite_filled : (connectedComponentIn P.filled '' P.filled).Finite := by
  refine P.finite_sutures_components.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, P.filled_subset hx, Subset.antisymm (connectedComponentIn_mono x P.filled_subset)
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (P.filled_subset hx)) (P.filled_components x hx))⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space M] in
/-- A band of the cylinder goes to the edge of the piece, with the signs of the chart. -/
theorem IsHandleChart.exists_edge_point {U : Set N} (hU : IsOpen U) (hPU : P.side ⊆ U)
    (hιo : IsOpenEmbedding (U.domRestrict ι)) (hc : IsHandleChart ι γ P Q x e τ)
    {p : ℂ × ℝ} (hp : p ∈ handleBox) (h1 : ‖p.1‖ = 1) :
    ∃ y ∈ P.edge, ι y = e p ∧ (0 < P.sign y ↔ 0 < p.2) ∧ (P.sign y = 0 ↔ p.2 = 0) := by
  obtain ⟨y, hy, hye⟩ := (hc.mem_side p hp).2 h1.ge
  have hy0 : y ∈ P.edge := by
    by_contra hne
    have hpos : 0 < P.height y := lt_of_le_of_ne hy fun h => hne h.symm
    have hO : IsOpen (ι '' (U ∩ {w | 0 < P.height w})) := by
      have h := hιo.isOpenMap _ ((hU.inter P.isCompactSide.isOpen_pos).preimage
        (continuous_subtype_val (p := (· ∈ U))))
      convert h using 1
      exact Set.ext fun z => ⟨fun ⟨w, hw, hz⟩ => ⟨⟨w, hw.1⟩, hw, hz⟩,
        fun ⟨w, hw, hz⟩ => ⟨w, hw, hz⟩⟩
    have hlim : Tendsto (fun r : ℝ => e (r • p.1, p.2)) (𝓝[<] 1) (𝓝 (e p)) := by
      refine ((hc.continuousOn.continuousAt
        ((isOpen_ball.prod isOpen_Ioo).mem_nhds hp)).tendsto.comp
        ?_).mono_left nhdsWithin_le_nhds
      have hcont : Continuous fun r : ℝ => (r • p.1, p.2) := by fun_prop
      simpa using hcont.tendsto 1
    obtain ⟨r, hr, hr'⟩ := ((hlim.eventually (hO.mem_nhds ⟨y, ⟨hPU hy, hpos⟩, hye⟩)).and
      (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
    obtain ⟨w, ⟨-, hw⟩, hwe⟩ := hr
    have hn : ‖r • p.1‖ = r := by
      rw [norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_pos hr'.1]
    have := (hc.mem_side (r • p.1, p.2)
      ⟨mem_ball_zero_iff.2 (by rw [hn]; linarith [hr'.2]), hp.2⟩).1
      ⟨w, show 0 ≤ P.height w from le_of_lt hw, hwe⟩
    linarith [hn ▸ this, hr'.2]
  exact ⟨y, hy0, hye, hc.sign_edge p hp y hy0 hye⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space M] in
/-- In a box the edge of the piece is on the cylinder over the unit circle. -/
theorem IsHandleChart.norm_eq_one_of_mem_edge {U : Set N} (hU : IsOpen U) (hPU : P.side ⊆ U)
    (hιo : IsOpenEmbedding (U.domRestrict ι)) (hc : IsHandleChart ι γ P Q x e τ)
    {p : ℂ × ℝ} (hp : p ∈ handleBox) {y : N} (hy : y ∈ P.edge) (hpe : e p = ι y) :
    ‖p.1‖ = 1 := by
  have hyU : y ∈ U := hPU (show 0 ≤ P.height y from (show P.height y = 0 from hy).ge)
  refine le_antisymm (not_lt.1 fun hgt => ?_)
    ((hc.mem_side p hp).1 (hpe ▸ mem_image_of_mem ι (show y ∈ P.side from hy.ge)))
  have hO : IsOpen (e '' (handleBox ∩ {q | 1 < ‖q.1‖})) :=
    hc.isOpen_image ((isOpen_ball.prod isOpen_Ioo).inter
      (isOpen_lt continuous_const continuous_fst.norm)) inter_subset_left
  have hev : P.side ∈ 𝓝 y := by
    filter_upwards [((continuousOn_iff_continuous_domRestrict.2 hιo.continuous).continuousAt
      (hU.mem_nhds hyU)) (hO.mem_nhds ⟨p, ⟨hp, hgt⟩, hpe⟩), hU.mem_nhds hyU]
      with a ⟨q, hq, hqa⟩ haU
    obtain ⟨a', ha', haa⟩ := (hc.mem_side q hq.1).2 (le_of_lt hq.2)
    have heq : a' = a :=
      congrArg Subtype.val (hιo.injective (a₁ := ⟨a', hPU ha'⟩) (a₂ := ⟨a, haU⟩) (haa.trans hqa))
    rwa [← heq]
  have := mem_interior_iff_mem_nhds.2 hev
  rw [show interior P.side = _ from P.isCompactSide.interior_eq] at this
  exact (this : 0 < P.height y).ne' hy

omit [IsManifold (𝓡 3) ∞ N] [T2Space M] in
/-- The open piece goes into the open filling. -/
theorem IsFilling.height_pos_image (hQ : IsFilling ι γ P Q) {a : N} (ha : 0 < P.height a) :
    0 < Q.height (ι a) := by
  obtain ⟨U, hU, hPU, hιo, -, -⟩ := hQ.exists_nhds
  have : Q.side ∈ 𝓝 (ι a) := by
    show Q.side ∈ 𝓝 (U.domRestrict ι ⟨a, hPU ha.le⟩)
    rw [← hιo.map_nhds_eq ⟨a, hPU ha.le⟩, mem_map]
    filter_upwards [(continuous_subtype_val (p := (· ∈ U))).continuousAt
      (P.isCompactSide.isOpen_pos.mem_nhds ha)] with b hb
    exact hQ.subset (mem_image_of_mem ι (show 0 ≤ P.height b.1 from le_of_lt hb))
  have := mem_interior_iff_mem_nhds.2 this
  rw [show interior Q.side = _ from Q.isCompactSide.interior_eq] at this
  exact this

/-- The middle slabs, caps and a level function of a filling. -/
theorem IsFilling.exists_handles (hQ : IsFilling ι γ P Q) :
    ∃ (e : N → ℂ × ℝ → M) (η : N → ℝ) (c : N → Circle × ℝ → N) (fp fm : N → ℂ → M) (k : M → ℝ),
    (∀ x ∈ P.filled, IsHandle ι γ P Q x (e x) (η x) ∧ IsCaps ι P Q x (c x) (fp x) (fm x) ∧
      (fp x '' ball 0 1 ∪ fm x '' ball 0 1) \ ι '' P.side ⊆
        connectedComponentIn (Q.side \ ι '' P.side) (e x (0, 0)) ∧
      closure (connectedComponentIn (Q.side \ ι '' P.side) (e x (0, 0))) ∩ ι '' P.side ⊆
        ι '' (c x '' (univ ×ˢ Icc (-1) 1))) ∧
    (∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x,
      e y = e x ∧ η y = η x ∧ c y = c x ∧ fp y = fp x ∧ fm y = fm x) ∧
    (∀ x ∈ P.filled, ∀ y ∈ P.filled, y ∉ connectedComponentIn P.filled x →
      Disjoint (e x '' handleSlab (η x)) (e y '' handleSlab (η y)) ∧
      Disjoint (c x '' (univ ×ˢ Icc (-2) 2)) (c y '' (univ ×ˢ Icc (-2) 2)) ∧
      Disjoint (fp x '' ball 0 1 ∪ fm x '' ball 0 1) (fp y '' ball 0 1 ∪ fm y '' ball 0 1) ∧
      Disjoint (connectedComponentIn (Q.side \ ι '' P.side) (e x (0, 0)))
        (connectedComponentIn (Q.side \ ι '' P.side) (e y (0, 0)))) ∧
    (∀ y ∈ Q.side \ ι '' P.side,
      ∃ x ∈ P.filled, y ∈ connectedComponentIn (Q.side \ ι '' P.side) (e x (0, 0))) ∧
    (∀ y ∈ P.edge, (∀ x ∈ P.filled, y ∉ c x '' (univ ×ˢ Ioo (-1) 1)) →
      ι y ∈ Q.edge ∧ ∀ x ∈ P.filled, ι y ∉ fp x '' ball 0 1 ∪ fm x '' ball 0 1) ∧
    (∀ y ∈ Q.edge, (∃ z ∈ P.edge, ι z = y ∧ ∀ x ∈ P.filled, z ∉ c x '' (univ ×ˢ Ioo (-1) 1)) ∨
      ∃ x ∈ P.filled, y ∈ fp x '' ball 0 1 ∪ fm x '' ball 0 1) ∧
    ContinuousOn k (closure (Q.side \ ι '' P.side)) ∧
    (∀ x ∈ P.filled, ∀ p ∈ handleSlab (η x),
      e x p ∈ closure (Q.side \ ι '' P.side) → k (e x p) = p.2) ∧
    ∀ y ∈ closure (Q.side \ ι '' P.side),
      (k y = 0 → ∃ x ∈ P.filled, y ∈ e x '' (closedBall 0 1 ×ˢ {0})) ∧
      (y ∈ Q.edge → (0 < k y ↔ 0 < Q.sign y) ∧ (k y < 0 ↔ Q.sign y < 0)) ∧
      ∀ z ∈ P.edge, ι z = y → (0 < k y ↔ 0 < P.sign z) ∧ (k y < 0 ↔ P.sign z < 0) := by
  classical
  have : Nonempty N := P.isConnected.nonempty.to_type
  obtain ⟨e, τ, hch, hconst, hdisj, hcover⟩ := hQ.exists_charts
  set K : N → ℂ × ℝ → ℝ := fun x => handleHeight (τ x)
  obtain ⟨U, hU, hPU, hιo, hιs, -⟩ := hQ.exists_nhds
  have hinj : InjOn ι U := injOn_iff_injective.2 hιo.injective
  set g := invFunOn ι P.side
  have hιi : InjOn ι P.side := hinj.mono hPU
  have hg : ∀ a ∈ P.side, g (ι a) = a := fun a ha => hιi.leftInvOn_invFunOn ha
  have hgc : ContinuousOn g (ι '' P.side) :=
    continuousOn_invFunOn P.isCompact_side (hιs.continuousOn.mono hPU) hιi
  have hA : IsClosed (ι '' P.side) :=
    (P.isCompact_side.image_of_continuousOn (hιs.continuousOn.mono hPU)).isClosed
  choose! bot top hbc htc hlev using fun x hx => (hch x hx).exists_levels
  -- choices constant on the components
  set r : N → N := fun x => if hx : x ∈ P.filled then
    (connectedComponentIn_nonempty_iff.2 hx).some else x
  have hr : ∀ x ∈ P.filled, r x ∈ connectedComponentIn P.filled x := fun x hx => by
    simp only [r, dif_pos hx]
    exact (connectedComponentIn_nonempty_iff.2 hx).some_mem
  have hrf : ∀ x ∈ P.filled, r x ∈ P.filled := fun x hx => connectedComponentIn_subset _ _ (hr x hx)
  have hre : ∀ x ∈ P.filled, e (r x) = e x ∧ K (r x) = K x := fun x hx =>
    ⟨(hconst x hx _ (hr x hx)).1, congrArg handleHeight (hconst x hx _ (hr x hx)).2⟩
  have hrc : ∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x, r y = r x := fun x hx y hy => by
    have hy' : y ∈ P.filled := connectedComponentIn_subset _ _ hy
    simp only [r, dif_pos hx, dif_pos hy', connectedComponentIn_eq hy]
  set T : N → ℂ → ℝ → ℝ := fun x z => bandHeight (bot (r x) z) (top (r x) z)
  set c : N → Circle × ℝ → N := fun x p => g (e x ((p.1 : ℂ), T x p.1 p.2))
  set fp : N → ℂ → M := fun x z => e x (z, top (r x) z)
  set fm : N → ℂ → M := fun x z => e x (z, bot (r x) z)
  -- one chart
  have hL : ∀ x ∈ P.filled, ∀ z ∈ closedBall (0 : ℂ) 1,
      bot (r x) z ∈ Ioo (-2 : ℝ) (-1) ∧ top (r x) z ∈ Ioo (1 : ℝ) 2 ∧
      K x (z, bot (r x) z) = 0 ∧ K x (z, top (r x) z) = 0 ∧
      (∀ t ∈ Ioo (bot (r x) z) (top (r x) z), 0 < K x (z, t)) ∧
      ∀ t ∈ Ioo (-2 : ℝ) 2, t < bot (r x) z ∨ top (r x) z < t →
        (‖z‖ < 1 → K x (z, t) < 0) ∧ (‖z‖ = 1 → K x (z, t) = 0) := fun x hx z hz => by
    rw [← (hre x hx).2]; exact hlev _ (hrf x hx) z hz
  have hbox : ∀ {z : ℂ} {t : ℝ}, ‖z‖ ≤ 1 → t ∈ Ioo (-2 : ℝ) 2 → (z, t) ∈ handleBox :=
    fun hz ht => ⟨mem_ball_zero_iff.2 (hz.trans_lt one_lt_two), ht⟩
  have hnz : ∀ z : Circle, ‖(z : ℂ)‖ = 1 := Circle.norm_coe
  have hT : ∀ x ∈ P.filled, ∀ z : Circle, T x z 0 = 0 ∧ T x z 1 = top (r x) z ∧
      T x z (-1) = bot (r x) z ∧ StrictMonoOn (T x z) (Icc (-2) 2) ∧
      MapsTo (T x z) (Icc (-2) 2) (Ioo (-2) 2) := fun x hx z =>
    have h := hL x hx z (mem_closedBall_zero_iff.2 (hnz z).le)
    bandHeight_spec h.1 h.2.1
  have hTc : ∀ x ∈ P.filled, Continuous fun p : Circle × ℝ => T x p.1 p.2 := fun x hx => by
    have hb : Continuous fun p : Circle × ℝ => bot (r x) p.1 :=
      (hbc _ (hrf x hx)).comp_continuous (by fun_prop) fun p =>
        mem_closedBall_zero_iff.2 (hnz p.1).le
    have ht : Continuous fun p : Circle × ℝ => top (r x) p.1 :=
      (htc _ (hrf x hx)).comp_continuous (by fun_prop) fun p =>
        mem_closedBall_zero_iff.2 (hnz p.1).le
    simp only [T, bandHeight]
    exact ((ht.mul (by fun_prop)).add (((continuous_const.sub ht).div_const 2).mul
      (by fun_prop))).add ((hb.mul (by fun_prop)).add
        (((continuous_const.sub hb).div_const 2).mul (by fun_prop)))
  have hband : ∀ x ∈ P.filled, ∀ p ∈ (univ : Set Circle) ×ˢ Icc (-2 : ℝ) 2,
      c x p ∈ P.edge ∧ ι (c x p) = e x ((p.1 : ℂ), T x p.1 p.2) ∧
      (0 < P.sign (c x p) ↔ 0 < p.2) ∧ (P.sign (c x p) = 0 ↔ p.2 = 0) := fun x hx p hp => by
    obtain ⟨h0, -, -, hm, hmap⟩ := hT x hx p.1
    obtain ⟨y, hy, hye, hs1, hs2⟩ := (hch x hx).exists_edge_point hU hPU hιo
      (hbox (hnz p.1).le (hmap hp.2)) (hnz p.1)
    have hcy : c x p = y := by simp only [c]; rw [← hye, hg y hy.ge]
    have h2 : (0 : ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num
    refine ⟨hcy ▸ hy, by rw [hcy, hye], hcy ▸ hs1.trans ?_, hcy ▸ hs2.trans ?_⟩
    · show 0 < T x p.1 p.2 ↔ _
      have h := hm.lt_iff_lt h2 hp.2
      rwa [h0] at h
    · show T x p.1 p.2 = 0 ↔ _
      have h := hm.injOn.eq_iff hp.2 h2
      rwa [h0] at h
  have hcinj : ∀ x ∈ P.filled, InjOn (c x) (univ ×ˢ Icc (-2) 2) := fun x hx p hp q hq hpq => by
    have h := (hband x hx p hp).2.1.symm.trans ((congrArg ι hpq).trans (hband x hx q hq).2.1)
    have h' := (hch x hx).injOn (hbox (hnz p.1).le ((hT x hx p.1).2.2.2.2 hp.2))
      (hbox (hnz q.1).le ((hT x hx q.1).2.2.2.2 hq.2)) h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    have h1' : p.1 = q.1 := Circle.coe_injective h1
    refine Prod.ext h1' ((hT x hx q.1).2.2.2.1.injOn hp.2 hq.2 ?_)
    simpa [h1'] using h2
  -- the handle in the chart
  set D : N → Set M := fun x => e x '' (handleBox ∩ {p | ‖p.1‖ < 1 ∧ 0 ≤ K x p})
  have hlt : ∀ x ∈ P.filled, ∀ z ∈ closedBall (0 : ℂ) 1, bot (r x) z < top (r x) z :=
    fun x hx z hz => by linarith [(hL x hx z hz).1.2, (hL x hx z hz).2.1.1]
  have hDpre : ∀ x ∈ P.filled, IsPreconnected (D x) := fun x hx => by
    obtain ⟨hΦ, -, hΦi⟩ := levelMap_spec ((hbc _ (hrf x hx)).mono ball_subset_closedBall)
      ((htc _ (hrf x hx)).mono ball_subset_closedBall)
      fun z hz => hlt x hx z (ball_subset_closedBall hz)
    have himg : handleBox ∩ {p | ‖p.1‖ < 1 ∧ 0 ≤ K x p} =
        levelMap (bot (r x)) (top (r x)) '' (ball 0 1 ×ˢ Icc 0 1) := by
      rw [hΦi]
      ext ⟨z, t⟩
      constructor
      · rintro ⟨⟨-, ht⟩, hz, hK⟩
        obtain ⟨-, -, -, -, -, hout⟩ := hL x hx z (mem_closedBall_zero_iff.2 (le_of_lt hz))
        exact ⟨mem_ball_zero_iff.2 hz, not_lt.1 fun h => ((hout t ht (.inl h)).1 hz).not_ge hK,
          not_lt.1 fun h => ((hout t ht (.inr h)).1 hz).not_ge hK⟩
      · rintro ⟨hw, e1, e2⟩
        have hw1 := mem_ball_zero_iff.1 hw
        obtain ⟨hb, ht', hKb, hKt, hmid, -⟩ := hL x hx z (mem_closedBall_zero_iff.2 hw1.le)
        refine ⟨hbox hw1.le ⟨hb.1.trans_le e1, e2.trans_lt ht'.2⟩, hw1, ?_⟩
        rcases eq_or_lt_of_le e1 with h1 | h1
        · exact (h1 ▸ hKb).ge
        rcases eq_or_lt_of_le e2 with h2 | h2
        · exact (h2 ▸ hKt).ge
        · exact (hmid t ⟨h1, h2⟩).le
    show IsPreconnected (e x '' _)
    rw [himg]
    exact ((isPreconnected_ball.prod isPreconnected_Icc).image _ hΦ).image _
      ((hch x hx).continuousOn.mono (himg ▸ inter_subset_left))
  have hDQ : ∀ x ∈ P.filled, D x = (Q.side \ ι '' P.side) ∩ e x '' handleBox := fun x hx => by
    ext y
    constructor
    · rintro ⟨p, ⟨hp, hp1, hpK⟩, rfl⟩
      exact ⟨⟨((hch x hx).mem_filling p hp).2 hpK,
        fun h => hp1.not_ge (((hch x hx).mem_side p hp).1 h)⟩, mem_image_of_mem _ hp⟩
    · rintro ⟨⟨hy, hyA⟩, p, hp, rfl⟩
      exact ⟨p, ⟨hp, not_le.1 fun h => hyA (((hch x hx).mem_side p hp).2 h),
        ((hch x hx).mem_filling p hp).1 hy⟩, rfl⟩
  have h00 : ∀ x ∈ P.filled, e x (0, 0) ∈ D x := fun x hx =>
    mem_image_of_mem _ ⟨hbox (by simp) (by norm_num), by simp,
      ((hch x hx).pos (0, 0) ⟨mem_closedBall_self zero_le_one, by norm_num⟩).le⟩
  have hcomp : ∀ x ∈ P.filled,
      connectedComponentIn (Q.side \ ι '' P.side) (e x (0, 0)) = D x := fun x hx => by
    refine Subset.antisymm ?_ ((hDpre x hx).subset_connectedComponentIn (h00 x hx)
      (hDQ x hx ▸ inter_subset_left))
    rw [hDQ x hx]
    refine subset_inter (connectedComponentIn_subset _ _) ?_
    set others := ⋃ y ∈ P.filled \ connectedComponentIn P.filled x, e y '' handleBox
    have hbo : ∀ y ∈ P.filled, IsOpen (e y '' handleBox) := fun y hy =>
      (hch y hy).isOpen_image (isOpen_ball.prod isOpen_Ioo) subset_rfl
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (v := others) (hbo x hx)
      (isOpen_biUnion fun (y : N) (hy : y ∈ P.filled \ connectedComponentIn P.filled x) =>
        hbo y hy.1) (disjoint_iUnion₂_right.2 fun y hy =>
        hdisj x hx y hy.1 hy.2) (fun y hy => ?_) ⟨_, mem_connectedComponentIn ?_,
        mem_image_of_mem _ (hbox (by simp) (by norm_num))⟩
    · obtain ⟨w, hw, hyw⟩ := hcover y (connectedComponentIn_subset _ _ hy)
      by_cases hwx : w ∈ connectedComponentIn P.filled x
      · exact .inl ((hconst x hx w hwx).1 ▸ hyw)
      · exact .inr (mem_iUnion₂.2 ⟨w, ⟨hw, hwx⟩, hyw⟩)
    · exact (hDQ x hx ▸ h00 x hx : _ ∈ (_ : Set M) ∩ _).1
  -- the closed handle in the chart
  set Z : N → Set (ℂ × ℝ) := fun x =>
    {p | ‖p.1‖ ≤ 1 ∧ p.2 ∈ Icc (bot (r x) p.1) (top (r x) p.1)}
  have hZbox : ∀ x ∈ P.filled, Z x ⊆ handleBox := fun x hx p ⟨hp, h1, h2⟩ =>
    have h := hL x hx p.1 (mem_closedBall_zero_iff.2 hp)
    hbox hp ⟨h.1.1.trans_le h1, h2.trans_lt h.2.1.2⟩
  have hZc : ∀ x ∈ P.filled, IsCompact (Z x) := fun x hx => by
    obtain ⟨hΦ, -, hΦi⟩ := levelMap_spec (hbc _ (hrf x hx)) (htc _ (hrf x hx)) (hlt x hx)
    have hZe : Z x = levelMap (bot (r x)) (top (r x)) '' (closedBall 0 1 ×ˢ Icc 0 1) := by
      rw [hΦi]
      ext p
      simp [Z]
    rw [hZe]
    exact ((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn hΦ
  have hDZ : ∀ x ∈ P.filled, D x ⊆ e x '' Z x := fun x hx => image_mono fun p ⟨hp, hz, hK⟩ => by
    have hout := (hL x hx p.1 (mem_closedBall_zero_iff.2 (le_of_lt hz))).2.2.2.2.2
    exact ⟨le_of_lt hz, not_lt.1 fun h => ((hout p.2 hp.2 (.inl h)).1 hz).not_ge hK,
      not_lt.1 fun h => ((hout p.2 hp.2 (.inr h)).1 hz).not_ge hK⟩
  have hZi : ∀ x ∈ P.filled, IsCompact (e x '' Z x) := fun x hx =>
    (hZc x hx).image_of_continuousOn ((hch x hx).continuousOn.mono (hZbox x hx))
  -- one suture in each component
  obtain ⟨S, hS, hSf, hScov⟩ : ∃ S : Set N, S.Finite ∧ S ⊆ P.filled ∧
      ∀ x ∈ P.filled, ∃ y ∈ S, x ∈ connectedComponentIn P.filled y := by
    have hfin := finite_filled (P := P)
    choose f hf hfC using fun C : connectedComponentIn P.filled '' P.filled => C.2
    have := hfin.to_subtype
    refine ⟨range f, finite_range f, range_subset_iff.2 hf, fun x hx => ?_⟩
    exact ⟨f ⟨_, mem_image_of_mem _ hx⟩, mem_range_self _,
      (hfC ⟨_, mem_image_of_mem _ hx⟩).ge (mem_connectedComponentIn hx)⟩
  have hclos : closure (Q.side \ ι '' P.side) ⊆ ⋃ x ∈ P.filled, e x '' Z x := by
    refine (closure_minimal (fun y hy => ?_) (hS.isClosed_biUnion fun x hx =>
      (hZi x (hSf hx)).isClosed)).trans (biUnion_subset_biUnion_left hSf)
    obtain ⟨x, hx, hyx⟩ := hcover y hy
    obtain ⟨w, hw, hxw⟩ := hScov x hx
    rw [(hconst w (hSf hw) x hxw).1] at hyx
    exact mem_iUnion₂.2 ⟨w, hw, hDZ w (hSf hw) ((hDQ w (hSf hw)).ge ⟨hy, hyx⟩)⟩
  have hone : ∀ x ∈ P.filled, ∀ w ∈ P.filled, ∀ p ∈ handleBox, ∀ q ∈ handleBox,
      e x p = e w q → e x = e w ∧ K x = K w ∧ r x = r w ∧ p = q := fun x hx w hw p hp q hq he => by
    by_cases hwx : w ∈ connectedComponentIn P.filled x
    · obtain ⟨h1, h2⟩ := hconst x hx w hwx
      exact ⟨h1.symm, congrArg handleHeight h2.symm, (hrc x hx w hwx).symm,
        (hch x hx).injOn hp hq (h1 ▸ he)⟩
    · exact (disjoint_left.1 (hdisj x hx w hw hwx) (mem_image_of_mem _ hp)
        ⟨q, hq, he.symm⟩).elim
  set k : M → ℝ := fun y => if h : ∃ x ∈ P.filled, y ∈ e x '' handleBox then
    (invFunOn (e h.choose) handleBox y).2 else 0
  have hk : ∀ x ∈ P.filled, ∀ p ∈ handleBox, k (e x p) = p.2 := fun x hx p hp => by
    have h : ∃ w ∈ P.filled, e x p ∈ e w '' handleBox := ⟨x, hx, mem_image_of_mem _ hp⟩
    obtain ⟨hw, q, hq, hqe⟩ := h.choose_spec
    obtain ⟨-, -, -, hpq⟩ := hone x hx _ hw p hp q hq hqe.symm
    simp only [k, dif_pos h]
    calc (invFunOn (e h.choose) handleBox (e x p)).2
        = (invFunOn (e h.choose) handleBox (e h.choose q)).2 := by rw [hqe]
      _ = q.2 := congrArg Prod.snd ((hch _ hw).injOn.leftInvOn_invFunOn hq)
      _ = p.2 := by rw [hpq]
  have hkc : ∀ x ∈ P.filled, ContinuousOn k (e x '' Z x) := fun x hx =>
    ((continuous_snd.comp_continuousOn (continuousOn_invFunOn (hZc x hx)
      ((hch x hx).continuousOn.mono (hZbox x hx)) ((hch x hx).injOn.mono (hZbox x hx))))).congr
      fun y hy => by
        obtain ⟨p, hp, rfl⟩ := hy
        rw [hk x hx p (hZbox x hx hp)]
        exact congrArg Prod.snd
          (((hch x hx).injOn.mono (hZbox x hx)).leftInvOn_invFunOn hp).symm
  have hιU : ∀ a ∈ P.side, ι a ∈ Q.side := fun a ha => hQ.subset (mem_image_of_mem ι ha)
  -- the parameter of a level of the cylinder
  have hTinv : ∀ x ∈ P.filled, ∀ (z : Circle), ∀ t ∈ Icc (bot (r x) z) (top (r x) z),
      ∃ s ∈ Icc (-1 : ℝ) 1, T x z s = t := fun x hx z t ht => by
    obtain ⟨-, h1, h2, -, -⟩ := hT x hx z
    refine intermediate_value_Icc (by norm_num) ?_ (by rwa [h2, h1])
    exact ((hTc x hx).comp (Continuous.prodMk_right z)).continuousOn
  have hcirc : ∀ p : ℂ × ℝ, ‖p.1‖ = 1 → ∃ z : Circle, (z : ℂ) = p.1 := fun p hp =>
    ⟨⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩, rfl⟩
  refine ⟨e, fun _ => 1, c, fp, fm, k, fun x hx => ⟨?_, ?_, ?_, ?_⟩, fun x hx y hy => ?_,
    fun x hx y hy hne => ?_, fun y hy => ?_, fun y hy hout => ?_, fun y hy => ?_, ?_,
    fun x hx p hp _ => hk x hx p ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩,
    fun y hy => ?_⟩
  · have hsub : handleSlab 1 ⊆ handleBox :=
      prod_mono_right (Ioo_subset_Ioo (by norm_num) (by norm_num))
    have h := hch x hx
    refine ⟨one_pos, h.contMDiffOn.mono hsub,
      h.isOpenEmbedding.comp (.inclusion hsub ((isOpen_ball.prod isOpen_Ioo).preimage
        continuous_subtype_val)),
      fun p hp => h.bijective p (hsub hp), h.circle, fun p hp => h.mem_side p (hsub hp),
      fun p hp => h.sign_edge p (hsub hp), fun p hp => ?_, h.axis, h.core⟩
    exact (h.height_pos_iff (hbox (mem_closedBall_zero_iff.1 hp.1)
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)).2 (h.pos p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩)
  · have hcap : ∀ f : ℂ → ℝ, ContinuousOn f (closedBall 0 1) →
        (∀ z ∈ closedBall (0 : ℂ) 1, K x (z, f z) = 0 ∧ f z ∈ Ioo (-2 : ℝ) 2) →
        ContinuousOn (fun z => e x (z, f z)) (closedBall 0 1) ∧
        InjOn (fun z => e x (z, f z)) (closedBall 0 1) ∧
        MapsTo (fun z => e x (z, f z)) (ball 0 1)
          {y | y ∈ Q.edge ∧ (0 < Q.sign y ↔ 0 < k y) ∧ Q.sign y ≠ 0} := fun f hf h0 => by
      refine ⟨(hch x hx).continuousOn.comp (continuousOn_id.prodMk hf) fun z hz =>
        hbox (mem_closedBall_zero_iff.1 hz) (h0 z hz).2, fun z hz w hw he => ?_, fun z hz => ?_⟩
      · exact congrArg Prod.fst ((hch x hx).injOn (hbox (mem_closedBall_zero_iff.1 hz) (h0 z hz).2)
          (hbox (mem_closedBall_zero_iff.1 hw) (h0 w hw).2) he)
      · have hz1 := mem_ball_zero_iff.1 hz
        obtain ⟨hK0, hf2⟩ := h0 z (ball_subset_closedBall hz)
        obtain ⟨hs1, hs2⟩ := (hch x hx).sign_cap _ (hbox hz1.le hf2) hz1 hK0
        exact ⟨((hch x hx).mem_edge_iff (hbox hz1.le hf2)).2 hK0,
          by rw [hk x hx _ (hbox hz1.le hf2)]; exact hs1, hs2⟩
    obtain ⟨hp1, hp2, hp3⟩ := hcap _ (htc _ (hrf x hx)) fun z hz =>
      ⟨(hL x hx z hz).2.2.2.1, by linarith [(hL x hx z hz).2.1.1], (hL x hx z hz).2.1.2⟩
    obtain ⟨hm1, hm2, hm3⟩ := hcap _ (hbc _ (hrf x hx)) fun z hz =>
      ⟨(hL x hx z hz).2.2.1, (hL x hx z hz).1.1, by linarith [(hL x hx z hz).1.2]⟩
    have hrim : ∀ (f : ℂ → ℝ), ∀ s ∈ Icc (-2 : ℝ) 2, (∀ z : Circle, T x z s = f z) →
        (fun z => e x (z, f z)) '' sphere 0 1 = ι '' (c x '' (univ ×ˢ {s})) := fun f s hs hTf => by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨c x (⟨z, hz⟩, s), mem_image_of_mem _ ⟨mem_univ _, rfl⟩, ?_⟩
        rw [(hband x hx (⟨z, hz⟩, s) ⟨mem_univ _, hs⟩).2.1]
        exact congrArg (fun t => e x (z, t)) (hTf ⟨z, hz⟩)
      · rintro ⟨_, ⟨⟨z, s'⟩, ⟨-, hs'⟩, rfl⟩, rfl⟩
        rw [mem_singleton_iff] at hs'
        subst hs'
        refine ⟨z, z.2, ?_⟩
        rw [(hband x hx (z, s') ⟨mem_univ _, hs⟩).2.1]
        exact congrArg (fun t => e x ((z : ℂ), t)) (hTf z).symm
    refine ⟨?_, hcinj x hx, fun p hp => (hband x hx p hp).1, ?_, fun z t ht =>
      (hband x hx (z, t) ⟨mem_univ _, ht⟩).2.2, ?_, ⟨hp1, hp2, fun z hz => ?_,
        hrim _ 1 (by norm_num) fun z => (hT x hx z).2.1⟩, ⟨hm1, hm2, fun z hz => ?_,
        hrim _ (-1) (by norm_num) fun z => (hT x hx z).2.2.1⟩⟩
    · refine hgc.comp ((hch x hx).continuousOn.comp ((by fun_prop : Continuous fun p : Circle × ℝ =>
        (p.1 : ℂ)).prodMk (hTc x hx)).continuousOn fun p hp =>
          hbox (hnz p.1).le ((hT x hx p.1).2.2.2.2 hp.2)) fun p hp => ?_
      obtain ⟨h1, h2, -⟩ := hband x hx p hp
      exact h2 ▸ mem_image_of_mem ι (show c x p ∈ P.side from h1.ge)
    · refine Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩
        obtain ⟨y, hy, hye⟩ : e x ((z : ℂ), T x z 0) ∈ ι '' connectedComponentIn P.filled x := by
          rw [(hT x hx z).1, ← (hch x hx).circle]
          exact mem_image_of_mem _ ⟨mem_sphere_zero_iff_norm.2 (hnz z), rfl⟩
        show g (e x ((z : ℂ), T x z 0)) ∈ _
        rw [← hye, hg y (P.filled_subset (connectedComponentIn_subset _ _ hy)).1.ge]
        exact hy
      · obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, hze⟩ := (hch x hx).circle.ge (mem_image_of_mem ι hy)
        rw [mem_singleton_iff] at ht
        subst ht
        refine ⟨(⟨z, hz⟩, 0), ⟨mem_univ _, rfl⟩, ?_⟩
        show g (e x (z, T x z 0)) = y
        rw [show T x z 0 = 0 from (hT x hx ⟨z, hz⟩).1, hze,
          hg y (P.filled_subset (connectedComponentIn_subset _ _ hy)).1.ge]
    · -- the band is open in the edge
      set π : ℂ → ℂ := fun z => (max 1 ‖z‖)⁻¹ • z
      have hπ : Continuous π :=
        ((continuous_const.max continuous_norm).inv₀ fun z => (lt_max_of_lt_left one_pos).ne').smul
          continuous_id
      have hπB : ∀ z, π z ∈ closedBall (0 : ℂ) 1 := fun z => by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_pos (lt_max_of_lt_left one_pos), inv_mul_le_iff₀ (lt_max_of_lt_left one_pos),
          mul_one]
        exact le_max_right _ _
      have hπ1 : ∀ z : Circle, π z = z := fun z => by simp [π, hnz]
      set lo : ℂ → ℝ := fun z => bandHeight (bot (r x) (π z)) (top (r x) (π z)) (-2)
      set hi : ℂ → ℝ := fun z => bandHeight (bot (r x) (π z)) (top (r x) (π z)) 2
      have hbπ : Continuous fun z => bot (r x) (π z) := (hbc _ (hrf x hx)).comp_continuous hπ hπB
      have htπ : Continuous fun z => top (r x) (π z) := (htc _ (hrf x hx)).comp_continuous hπ hπB
      have hlh : ∀ s : ℝ, Continuous fun z => bandHeight (bot (r x) (π z)) (top (r x) (π z)) s :=
        fun s => by
          simp only [bandHeight]
          exact ((htπ.mul continuous_const).add (((continuous_const.sub htπ).div_const 2).mul
            continuous_const)).add ((hbπ.mul continuous_const).add
              (((continuous_const.sub hbπ).div_const 2).mul continuous_const))
      have hlo : Continuous lo := hlh _
      have hhi : Continuous hi := hlh _
      have hW : IsOpen (e x '' (handleBox ∩ {p | lo p.1 < p.2 ∧ p.2 < hi p.1})) :=
        (hch x hx).isOpen_image ((isOpen_ball.prod isOpen_Ioo).inter
          ((isOpen_lt (hlo.comp continuous_fst) continuous_snd).inter
            (isOpen_lt continuous_snd (hhi.comp continuous_fst)))) inter_subset_left
      have hιc : Continuous fun y : P.edge => ι y :=
        hιs.continuousOn.comp_continuous continuous_subtype_val fun y => hPU y.2.ge
      have heq : ((↑) ⁻¹' (c x '' (univ ×ˢ Ioo (-2) 2)) : Set P.edge) =
          (fun y : P.edge => ι y) ⁻¹' (e x '' (handleBox ∩ {p | lo p.1 < p.2 ∧ p.2 < hi p.1})) := by
        ext y
        constructor
        · rintro ⟨⟨z, s⟩, ⟨-, hs⟩, hy⟩
          have hs' := Ioo_subset_Icc_self hs
          refine ⟨((z : ℂ), T x z s), ⟨hbox (hnz z).le ((hT x hx z).2.2.2.2 hs'), ?_, ?_⟩, ?_⟩
          · show lo z < T x z s
            simp only [lo, hπ1]
            exact (hT x hx z).2.2.2.1 (left_mem_Icc.2 (by norm_num)) hs' hs.1
          · show T x z s < hi z
            simp only [hi, hπ1]
            exact (hT x hx z).2.2.2.1 hs' (right_mem_Icc.2 (by norm_num)) hs.2
          · show e x ((z : ℂ), T x z s) = ι y.1
            rw [← hy]
            exact ((hband x hx (z, s) ⟨mem_univ _, hs'⟩).2.1).symm
        · rintro ⟨p, ⟨hp, h1, h2⟩, hpe⟩
          have hn : ‖p.1‖ = 1 := (hch x hx).norm_eq_one_of_mem_edge hU hPU hιo hp y.2 hpe
          obtain ⟨z, hz⟩ := hcirc p hn
          simp only [lo, hi, ← hz, hπ1] at h1 h2
          obtain ⟨s, hs, hsT⟩ := intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ 2)
            ((hTc x hx).comp (Continuous.prodMk_right z)).continuousOn ⟨h1, h2⟩
          refine ⟨(z, s), ⟨mem_univ _, hs⟩, hιi ?_ y.2.ge ?_⟩
          · exact (hband x hx (z, s) ⟨mem_univ _, Ioo_subset_Icc_self hs⟩).1.ge
          · rw [(hband x hx (z, s) ⟨mem_univ _, Ioo_subset_Icc_self hs⟩).2.1,
              show T x z s = p.2 from hsT, hz, hpe]
      rw [heq]
      exact hW.preimage hιc
    · obtain ⟨h1, h2, -⟩ := hp3 hz
      refine ⟨h1, h2.2 ?_⟩
      show 0 < k (fp x z)
      rw [hk x hx _ (hbox (mem_ball_zero_iff.1 hz).le
        ⟨by linarith [(hL x hx z (ball_subset_closedBall hz)).2.1.1],
          (hL x hx z (ball_subset_closedBall hz)).2.1.2⟩)]
      linarith [(hL x hx z (ball_subset_closedBall hz)).2.1.1]
    · obtain ⟨h1, h2, h3⟩ := hm3 hz
      refine ⟨h1, lt_of_le_of_ne (not_lt.1 fun h => ?_) h3⟩
      have := h2.1 h
      rw [show k (fm x z) = bot (r x) z from hk x hx _ (hbox (mem_ball_zero_iff.1 hz).le
        ⟨(hL x hx z (ball_subset_closedBall hz)).1.1,
          by linarith [(hL x hx z (ball_subset_closedBall hz)).1.2]⟩)] at this
      linarith [(hL x hx z (ball_subset_closedBall hz)).1.2]
  · rw [hcomp x hx, hDQ x hx]
    rintro y ⟨hy, hyA⟩
    rcases hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    all_goals
      have hz' := ball_subset_closedBall hz
      obtain ⟨hb, ht, hKb, hKt, -⟩ := hL x hx z hz'
      refine ⟨⟨((hch x hx).mem_filling _ (hbox (mem_closedBall_zero_iff.1 hz') ?_)).2 ?_, hyA⟩,
        mem_image_of_mem _ (hbox (mem_closedBall_zero_iff.1 hz') ?_)⟩
    exacts [⟨by linarith [ht.1], ht.2⟩, hKt.ge, ⟨by linarith [ht.1], ht.2⟩,
      ⟨hb.1, by linarith [hb.2]⟩, hKb.ge, ⟨hb.1, by linarith [hb.2]⟩]
  · rintro y ⟨hy, hyA⟩
    rw [hcomp x hx] at hy
    obtain ⟨p, hp, rfl⟩ := closure_minimal (hDZ x hx) (hZi x hx).isClosed hy
    have hn : ‖p.1‖ = 1 := le_antisymm hp.1 (((hch x hx).mem_side p (hZbox x hx hp)).1 hyA)
    obtain ⟨z, hz⟩ := hcirc p hn
    obtain ⟨s, hs, hsT⟩ := hTinv x hx z p.2 (hz ▸ hp.2)
    refine ⟨c x (z, s), mem_image_of_mem _ ⟨mem_univ _, hs⟩, ?_⟩
    rw [(hband x hx (z, s) ⟨mem_univ _, Icc_subset_Icc (by norm_num) (by norm_num) hs⟩).2.1]
    show e x ((z : ℂ), T x z s) = e x p
    rw [hsT, hz]
  · obtain ⟨h1, -⟩ := hconst x hx y hy
    have h2 := hrc x hx y hy
    refine ⟨h1, rfl, ?_, ?_, ?_⟩ <;> funext p <;> simp only [c, fp, fm, T, h1, h2]
  · have hd := hdisj x hx y hy hne
    have hsub : handleSlab 1 ⊆ handleBox :=
      prod_mono_right (Ioo_subset_Ioo (by norm_num) (by norm_num))
    have hcapbox : ∀ w ∈ P.filled,
        fp w '' ball 0 1 ∪ fm w '' ball 0 1 ⊆ e w '' handleBox := fun w hw => by
      rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      all_goals
        have h := hL w hw z (ball_subset_closedBall hz)
      · exact mem_image_of_mem _ (hbox (mem_ball_zero_iff.1 hz).le
          ⟨by linarith [h.2.1.1], h.2.1.2⟩)
      · exact mem_image_of_mem _ (hbox (mem_ball_zero_iff.1 hz).le ⟨h.1.1, by linarith [h.1.2]⟩)
    refine ⟨hd.mono (image_mono hsub) (image_mono hsub), disjoint_left.2 ?_,
      hd.mono (hcapbox x hx) (hcapbox y hy), ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
      refine disjoint_left.1 hd (mem_image_of_mem _ (hbox (hnz p.1).le
        ((hT x hx p.1).2.2.2.2 hp.2))) ?_
      rw [← (hband x hx p hp).2.1, ← hqp, (hband y hy q hq).2.1]
      exact mem_image_of_mem _ (hbox (hnz q.1).le ((hT y hy q.1).2.2.2.2 hq.2))
    · rw [hcomp x hx, hcomp y hy, hDQ x hx, hDQ y hy]
      exact hd.mono inter_subset_right inter_subset_right
  · obtain ⟨x, hx, hyx⟩ := hcover y hy
    exact ⟨x, hx, (hcomp x hx).ge ((hDQ x hx).ge ⟨hy, hyx⟩)⟩
  · refine ⟨?_, fun x hx hcap => ?_⟩
    · by_contra hne
      have hQy : 0 < Q.height (ι y) := lt_of_le_of_ne (hιU y hy.ge) fun h => hne h.symm
      have hcl : ι y ∈ closure (Q.side \ ι '' P.side) := by
        have hy' : y ∈ closure P.sideᶜ := by
          rw [closure_compl, mem_compl_iff,
            show interior P.side = _ from P.isCompactSide.interior_eq]
          exact fun h => (h : 0 < P.height y).ne' hy
        rw [_root_.mem_closure_iff]
        intro O hO hyO
        have hy'' : y ∈ U ∩ ι ⁻¹' (O ∩ {w | 0 < Q.height w}) := ⟨hPU hy.ge, hyO, hQy⟩
        obtain ⟨a, ⟨haU, haO, haQ⟩, ha⟩ := _root_.mem_closure_iff.1 hy' _
          (hιs.continuousOn.isOpen_inter_preimage hU (hO.inter Q.isCompactSide.isOpen_pos)) hy''
        exact ⟨ι a, haO, show 0 ≤ Q.height _ from haQ.le,
          fun ⟨b, hb, hba⟩ => ha (hinj (hPU hb) haU hba ▸ hb)⟩
      obtain ⟨x, hx, p, hp, hpy⟩ := mem_iUnion₂.1 (hclos hcl)
      have hn : ‖p.1‖ = 1 := le_antisymm hp.1
        (((hch x hx).mem_side p (hZbox x hx hp)).1
          (hpy ▸ mem_image_of_mem ι (show y ∈ P.side from hy.ge)))
      obtain ⟨z, hz⟩ := hcirc p hn
      have hKp : 0 < K x p := ((hch x hx).height_pos_iff (hZbox x hx hp)).1 (hpy ▸ hQy)
      have hL' := hL x hx z (mem_closedBall_zero_iff.2 (hnz z).le)
      obtain ⟨s, hs, hsT⟩ := hTinv x hx z p.2 (hz ▸ hp.2)
      have hs' : s ∈ Ioo (-1 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne hs.1 fun h => ?_, lt_of_le_of_ne hs.2 fun h => ?_⟩
        · rw [← h, (hT x hx z).2.2.1] at hsT
          rw [show p = ((z : ℂ), bot (r x) z) from Prod.ext hz.symm hsT.symm, hL'.2.2.1] at hKp
          exact lt_irrefl _ hKp
        · rw [h, (hT x hx z).2.1] at hsT
          rw [show p = ((z : ℂ), top (r x) z) from Prod.ext hz.symm hsT.symm, hL'.2.2.2.1] at hKp
          exact lt_irrefl _ hKp
      refine hout x hx ⟨(z, s), ⟨mem_univ _, hs'⟩, ?_⟩
      show g (e x ((z : ℂ), T x z s)) = y
      rw [hsT, hz, show ((p.1, p.2) : ℂ × ℝ) = p from rfl, hpy, hg y hy.ge]
    · have hmem : ι y ∈ ι '' P.side := mem_image_of_mem ι hy.ge
      rcases hcap with ⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩ <;>
        refine (mem_ball_zero_iff.1 hz).not_ge (((hch x hx).mem_side _ ?_).1 (hzy ▸ hmem))
      · exact hbox (mem_ball_zero_iff.1 hz).le ⟨by
          linarith [(hL x hx z (ball_subset_closedBall hz)).2.1.1],
          (hL x hx z (ball_subset_closedBall hz)).2.1.2⟩
      · exact hbox (mem_ball_zero_iff.1 hz).le ⟨(hL x hx z (ball_subset_closedBall hz)).1.1, by
          linarith [(hL x hx z (ball_subset_closedBall hz)).1.2]⟩
  · have hyQ : y ∈ Q.side := show 0 ≤ Q.height y from hy.ge
    by_cases hyA : y ∈ ι '' P.side
    · obtain ⟨a, ha, rfl⟩ := hyA
      refine .inl ⟨a, ?_, rfl, fun x hx hax => ?_⟩
      · by_contra hne
        have hpos : 0 < P.height a := lt_of_le_of_ne ha fun h => hne h.symm
        exact (hQ.height_pos_image hpos).ne' hy
      · obtain ⟨⟨z, s⟩, ⟨-, hs⟩, hsa⟩ := hax
        have hs' : s ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hb := (hband x hx (z, s) ⟨mem_univ _, hs'⟩).2.1
        rw [hsa] at hb
        have hK := ((hch x hx).mem_edge_iff (hbox (hnz z).le ((hT x hx z).2.2.2.2 hs'))).1 (hb ▸ hy)
        refine (((hL x hx z (mem_closedBall_zero_iff.2 (hnz z).le)).2.2.2.2.1 _ ⟨?_, ?_⟩).ne') hK
        · show bot (r x) z < T x z s
          rw [← (hT x hx z).2.2.1]
          exact (hT x hx z).2.2.2.1 (by norm_num) hs' hs.1
        · show T x z s < top (r x) z
          rw [← (hT x hx z).2.1]
          exact (hT x hx z).2.2.2.1 hs' (by norm_num) hs.2
    · obtain ⟨x, hx, p, hp, rfl⟩ := hcover y ⟨hyQ, hyA⟩
      have hz1 : ‖p.1‖ < 1 := not_le.1 fun h => hyA (((hch x hx).mem_side p hp).2 h)
      have hK := ((hch x hx).mem_edge_iff hp).1 hy
      obtain ⟨-, -, -, -, hmid, hout'⟩ := hL x hx p.1 (mem_closedBall_zero_iff.2 hz1.le)
      refine .inr ⟨x, hx, ?_⟩
      rcases lt_trichotomy p.2 (top (r x) p.1) with h | h | h
      · rcases lt_trichotomy p.2 (bot (r x) p.1) with h' | h' | h'
        · exact absurd hK ((hout' p.2 hp.2 (.inl h')).1 hz1).ne
        · exact .inr ⟨p.1, mem_ball_zero_iff.2 hz1, by show e x (p.1, _) = e x p; rw [← h']⟩
        · exact absurd hK (hmid p.2 ⟨h', h⟩).ne'
      · exact .inl ⟨p.1, mem_ball_zero_iff.2 hz1, by show e x (p.1, _) = e x p; rw [← h]⟩
      · exact absurd hK ((hout' p.2 hp.2 (.inr h)).1 hz1).ne
  · refine ContinuousOn.mono ?_ (hclos.trans (iUnion₂_subset fun x hx => ?_) :
      _ ⊆ ⋃ w : S, e w '' Z w)
    · have := hS.to_subtype
      exact (locallyFinite_of_finite _).continuousOn_iUnion
        (fun w => (hZi w (hSf w.2)).isClosed) fun w => hkc w (hSf w.2)
    · obtain ⟨w, hw, hxw⟩ := hScov x hx
      refine subset_iUnion_of_subset ⟨w, hw⟩ ?_
      rw [(hconst w (hSf hw) x hxw).1,
        show Z x = Z w by simp only [Z, hrc w (hSf hw) x hxw]]
  · obtain ⟨x, hx, p, hp, rfl⟩ := mem_iUnion₂.1 (hclos hy)
    have hpb := hZbox x hx hp
    rw [hk x hx p hpb]
    obtain ⟨hb, ht, -⟩ := hL x hx p.1 (mem_closedBall_zero_iff.2 hp.1)
    refine ⟨fun h0 => ⟨x, hx, p, ⟨mem_closedBall_zero_iff.2 hp.1, h0⟩, rfl⟩, fun he => ?_,
      fun a ha hae => ?_⟩
    · have hK := ((hch x hx).mem_edge_iff hpb).1 he
      rcases hp.1.lt_or_eq with h1 | h1
      · obtain ⟨hs1, hs2⟩ := (hch x hx).sign_cap p hpb h1 hK
        refine ⟨hs1.symm, fun h => lt_of_le_of_ne (not_lt.1 fun h' => (hs1.1 h').not_ge h.le) hs2,
          fun h => lt_of_le_of_ne (not_lt.1 fun h' => h.not_gt (hs1.2 h')) fun h0 => ?_⟩
        exact ((hch x hx).pos p ⟨mem_closedBall_zero_iff.2 hp.1, by rw [h0]; norm_num⟩).ne' hK
      · obtain ⟨a, ha, hae, hsa, hsa0⟩ := (hch x hx).exists_edge_point hU hPU hιo hpb h1
        obtain ⟨hq1, hq2⟩ := hQ.sign a ha (hae ▸ he)
        rw [← hae]
        refine ⟨hsa.symm.trans hq1, fun h => lt_of_le_of_ne (not_lt.1 fun h' =>
          ((hsa.1 (hq1.2 h'))).not_ge h.le) fun h0 => h.ne ((hsa0.1 (hq2.2 h0))),
          fun h => lt_of_le_of_ne (not_lt.1 fun h' => h.not_gt (hq1.1 (hsa.2 h')))
          fun h0 => h.ne (hq2.1 (hsa0.2 h0))⟩
    · obtain ⟨hsa, hsa0⟩ := (hch x hx).sign_edge p hpb a ha hae
      exact ⟨hsa.symm, fun h => lt_of_le_of_ne (not_lt.1 fun h' => (hsa.1 h').not_ge h.le)
          fun h0 => h.ne (hsa0.1 h0),
        fun h => lt_of_le_of_ne (not_lt.1 fun h' => h.not_gt (hsa.2 h'))
          fun h0 => h.ne (hsa0.2 h0)⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A lift on the moved piece goes on over the closed handle in the chart. -/
private theorem exists_lift_handle {g : M → Circle} (hg : ContinuousOn g Q.side) {θ : M → ℝ}
    (hθ : ContinuousOn θ (ι '' P.side)) (hθg : ∀ y ∈ ι '' P.side, Circle.exp (θ y) = g y)
    (hc : IsHandleChart ι γ P Q x e τ) :
    ∃ (C : Set M) (L : M → ℝ), IsCompact C ∧ C ⊆ e '' handleBox ∧
      (Q.side \ ι '' P.side) ∩ e '' handleBox ⊆ C ∧ ContinuousOn L C ∧
      (∀ y ∈ C, Circle.exp (L y) = g y) ∧ EqOn L θ (C ∩ ι '' P.side) := by
  obtain ⟨Φ, hΦc, hΦi, hΦ, hcov⟩ := hc.exists_param
  set B : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ Icc 0 1
  have hBbox : ∀ q ∈ B, Φ q ∈ handleBox ∧ e (Φ q) ∈ Q.side := fun q hq =>
    ⟨(hΦ q hq).2.1, (hc.mem_filling _ (hΦ q hq).2.1).2 (hΦ q hq).2.2⟩
  have hEc : ContinuousOn (e ∘ Φ) B := hc.continuousOn.comp hΦc fun q hq => (hBbox q hq).1
  have hEi : InjOn (e ∘ Φ) B := hc.injOn.comp hΦi fun q hq => (hBbox q hq).1
  have hB : IsCompact B := (isCompact_closedBall _ _).prod isCompact_Icc
  have h0 : (0 : ℂ × ℝ) ∈ B := ⟨mem_closedBall_self zero_le_one, by norm_num⟩
  obtain ⟨l, hl, hle⟩ := exists_lift_of_starConvex (s := B) (((convex_closedBall _ _).prod
    (convex_Icc _ _)).starConvex h0) h0 (f := fun q => g (e (Φ q)))
    ((hg.comp hEc fun q hq => (hBbox q hq).2).comp_continuous continuous_subtype_val fun q => q.2)
  set A : Set (ℂ × ℝ) := sphere 0 1 ×ˢ Icc 0 1
  have hAB : A ⊆ B := prod_mono_left sphere_subset_closedBall
  have hAP : ∀ q ∈ A, e (Φ q) ∈ ι '' P.side := fun q hq =>
    (hc.mem_side _ (hBbox q (hAB hq)).1).2 (by
      rw [(hΦ q (hAB hq)).1]; exact (mem_sphere_zero_iff_norm.1 hq.1).ge)
  have : PreconnectedSpace A := Subtype.preconnectedSpace ((isPreconnected_sphere
    (by simp [Complex.rank_real_complex]) 0 1).prod isPreconnected_Icc)
  have hdiff := sub_eq_sub_of_exp_eq (a := fun q : A => θ (e (Φ q)))
    (b := fun q : A => l ⟨q, hAB q.2⟩)
    (hθ.comp_continuous ((hEc.mono hAB).comp_continuous continuous_subtype_val fun q => q.2)
      fun q => hAP q q.2) (hl.comp (continuous_subtype_val.subtype_mk _))
    fun q => (hθg _ (hAP q q.2)).trans (hle ⟨q, hAB q.2⟩).symm
  let q₀ : A := ⟨(1, 0), mem_sphere_zero_iff_norm.2 (by simp), by norm_num⟩
  set d := θ (e (Φ q₀)) - l ⟨q₀, hAB q₀.2⟩
  have hd : Circle.exp d = 1 := by
    rw [Circle.exp_sub, hθg _ (hAP q₀ q₀.2), hle, div_self']
  classical
  let l' : ℂ × ℝ → ℝ := fun q => if h : q ∈ B then l ⟨q, h⟩ + d else 0
  have hl' : ContinuousOn l' B := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hl.add (continuous_const (y := d))).congr fun q => ?_
    simp [l', domRestrict_apply]
  set u := invFunOn (e ∘ Φ) B
  have hu : ∀ q ∈ B, u (e (Φ q)) = q := fun q hq => hEi.leftInvOn_invFunOn hq
  refine ⟨(e ∘ Φ) '' B, l' ∘ u, hB.image_of_continuousOn hEc,
    image_subset_iff.2 fun q hq => mem_image_of_mem e (hBbox q hq).1, ?_,
    hl'.comp (continuousOn_invFunOn hB hEc hEi) ?_, ?_, ?_⟩
  · rintro _ ⟨⟨hy, hyA⟩, p, hp, rfl⟩
    have hp1 : ‖p.1‖ < 1 := not_le.1 fun h => hyA ((hc.mem_side p hp).2 h)
    obtain ⟨q, hq, hqp⟩ := hcov p hp hp1 ((hc.mem_filling p hp).1 hy)
    exact ⟨q, hq, congrArg e hqp⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (hu q hq).symm ▸ hq
  · rintro _ ⟨q, hq, rfl⟩
    show Circle.exp (l' (u (e (Φ q)))) = g (e (Φ q))
    simp only [hu q hq, l', dif_pos hq]
    rw [Circle.exp_add, hd, mul_one, hle]
  · rintro _ ⟨⟨q, hq, rfl⟩, hqA⟩
    have hqA' : q ∈ A := ⟨mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hq.1)
      ((hΦ q hq).1 ▸ (hc.mem_side _ (hBbox q hq).1).1 hqA)), hq.2⟩
    show l' (u (e (Φ q))) = θ (e (Φ q))
    simp only [hu q hq, l', dif_pos hq]
    linarith [hdiff ⟨q, hqA'⟩ q₀]

/-- A map to the circle with a lift on the moved piece has one on the filling. -/
theorem IsFilling.hasLiftOn (hQ : IsFilling ι γ P Q) {g : M → Circle} (hg : ContinuousOn g Q.side)
    (hl : HasLiftOn g (ι '' P.side)) : HasLiftOn g Q.side := by
  classical
  obtain ⟨θ, hθ, hθg⟩ := hl
  obtain ⟨e, K, hch, hconst, hdisj, hcover⟩ := hQ.exists_charts
  choose! C L hC hCbox hDC hL hLg hLθ using
    fun x hx => exists_lift_handle hg hθ hθg (hch x hx)
  obtain ⟨U, -, hPU, -, hιs, -⟩ := hQ.exists_nhds
  have hA : IsClosed (ι '' P.side) :=
    (P.isCompact_side.image_of_continuousOn (hιs.continuousOn.mono hPU)).isClosed
  choose f hf hfC using fun S : connectedComponentIn P.filled '' P.filled => S.2
  have := (finite_filled (P := P)).to_subtype
  have hone : ∀ S T : connectedComponentIn P.filled '' P.filled, ∀ y, y ∈ C (f S) → y ∈ C (f T) →
      S = T := fun S T y hS hT => by
    by_contra hne
    exact disjoint_left.1 (hdisj _ (hf S) _ (hf T) fun hm => hne (Subtype.ext (by
      rw [← hfC S, ← hfC T]; exact connectedComponentIn_eq hm)))
      (hCbox _ (hf S) hS) (hCbox _ (hf T) hT)
  let Θ : M → ℝ := fun y => if y ∈ ι '' P.side then θ y else
    if h : ∃ S, y ∈ C (f S) then L (f h.choose) y else 0
  have hΘC : ∀ S, EqOn Θ (L (f S)) (C (f S)) := fun S y hy => by
    by_cases hyA : y ∈ ι '' P.side
    · simp only [Θ, if_pos hyA, hLθ _ (hf S) ⟨hy, hyA⟩]
    · have h : ∃ T, y ∈ C (f T) := ⟨S, hy⟩
      simp only [Θ, if_neg hyA, dif_pos h, hone _ S y h.choose_spec hy]
  have hcov : Q.side ⊆ ι '' P.side ∪ ⋃ S, C (f S) := fun y hy => by
    by_cases hyA : y ∈ ι '' P.side
    · exact .inl hyA
    obtain ⟨x, hx, hyx⟩ := hcover y ⟨hy, hyA⟩
    refine .inr (mem_iUnion.2 ⟨⟨_, mem_image_of_mem _ hx⟩, hDC _ (hf _) ⟨⟨hy, hyA⟩, ?_⟩⟩)
    rwa [← (hconst _ (hf _) x ((hfC ⟨_, mem_image_of_mem _ hx⟩).ge
      (mem_connectedComponentIn hx))).1]
  refine ⟨Θ, ((hθ.congr fun y hy => if_pos hy).union_of_isClosed
    ((locallyFinite_of_finite _).continuousOn_iUnion (fun S => (hC _ (hf S)).isClosed)
      fun S => (hL _ (hf S)).congr (hΘC S)) hA
    (isClosed_iUnion_of_finite fun S => (hC _ (hf S)).isClosed)).mono hcov, fun y hy => ?_⟩
  rcases hcov hy with hyA | hyC
  · rw [show Θ y = θ y from if_pos hyA, hθg y hyA]
  · obtain ⟨S, hS⟩ := mem_iUnion.1 hyC
    rw [hΘC S hS, hLg _ (hf S) y hS]

end Canon.Sutured

end
