/-
Diffeomorphisms of space-time that carry one foam with dots onto another.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.IntermediateValue
import Canon.FurtherTheorems.DottedFoams.DottedFoam

/-!
# Moves of foams with dots

A move is a diffeomorphism of space-time that carries one foam with dots onto another and fixes the
events outside the slab and those far away in space.  As foams are products near their ends, a move
may be changed so that it is the identity near the ends too.

## Main definitions and results

* `WebFoams.IsMove`: moves of foams with dots.
* `WebFoams.IsMove.exists_fixed_near_ends`: moves that are the identity near the ends.
-/

open scoped ContDiff
open Set InstantonWeb FurtherTheorems.DottedFoams

namespace WebFoams

variable {K₀ K₁ : Web} {F F' : DottedFoam K₀ K₁} {h k : SpaceTime → SpaceTime}

/-- The diffeomorphism `h` of space-time, with inverse `k`, carries the foam `F` onto `F'` and the
dots of `F` onto those of `F'`, and is the identity outside the open slab and far away in space. -/
structure IsMove (F F' : DottedFoam K₀ K₁) (h k : SpaceTime → SpaceTime) : Prop where
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ h
  /-- Its inverse is smooth. -/
  contDiff_inv : ContDiff ℝ ∞ k
  /-- The inverse undoes the map. -/
  left_inv : ∀ q, k (h q) = q
  /-- The map undoes the inverse. -/
  right_inv : ∀ q, h (k q) = q
  /-- Events outside the open slab are fixed. -/
  fixed_of_time : ∀ q : SpaceTime, q.1 ∉ Ioo 0 1 → h q = q
  /-- Events far away in space are fixed. -/
  exists_radius : ∃ R, ∀ q : SpaceTime, R ≤ ‖q.2‖ → h q = q
  /-- The first foam is carried onto the second. -/
  carrier_iff : ∀ q, h q ∈ F'.foam.carrier ↔ q ∈ F.foam.carrier
  /-- The dots are carried along. -/
  dots_iff : ∀ q, h q ∈ F'.dots ↔ q ∈ F.dots

/-- A move keeps the open slab. -/
theorem IsMove.time_mem (H : IsMove F F' h k) {q : SpaceTime} (hq : q.1 ∈ Ioo 0 1) :
    (h q).1 ∈ Ioo 0 1 := by
  by_contra hn
  have e := congrArg k (H.fixed_of_time _ hn)
  rw [H.left_inv, H.left_inv] at e
  exact hn (by rwa [e])

/-- A smooth change of time that fixes the times in `[ε, 1 - ε]` and moves `0` and `1` out of the
unit interval. -/
private theorem exists_time {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ φ χ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ χ ∧ (∀ t, χ (φ t) = t) ∧ (∀ t, φ (χ t) = t) ∧
      StrictMono φ ∧ (∀ t ∈ Icc ε (1 - ε), φ t = t) ∧ φ 0 < 0 ∧ 1 < φ 1 := by
  let σ := Real.smoothTransition
  let m : ℝ → ℝ := fun t => σ (t - (1 - ε)) - σ (ε - t)
  have hs : ContDiff ℝ ∞ m :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hm : Monotone m := fun s t hst => sub_le_sub
    (Real.smoothTransition.monotone (by linarith)) (Real.smoothTransition.monotone (by linarith))
  have hb : ∀ t, m t ∈ Icc (-1) 1 := fun t =>
    ⟨by linarith [Real.smoothTransition.nonneg (t - (1 - ε)), Real.smoothTransition.le_one (ε - t)],
      by linarith [Real.smoothTransition.nonneg (ε - t),
        Real.smoothTransition.le_one (t - (1 - ε))]⟩
  let φ : ℝ → ℝ := fun t => t + m t
  have hφ : ContDiff ℝ ∞ φ := contDiff_id.add hs
  have hd : ∀ t, HasDerivAt φ (1 + deriv m t) t := fun t =>
    (hasDerivAt_id t).add (hs.differentiable (by simp) t).hasDerivAt
  have hp : ∀ t, 0 < 1 + deriv m t := fun t => add_pos_of_pos_of_nonneg one_pos hm.deriv_nonneg
  have hφm : StrictMono φ := strictMono_id.add_monotone hm
  have hsurj : Function.Surjective φ := hφ.continuous.surjective
    (Filter.tendsto_atTop_mono (fun t => by linarith [(hb t).1] : ∀ t, t + -1 ≤ φ t)
      (Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id))
    (Filter.tendsto_atBot_mono (fun t => by linarith [(hb t).2] : ∀ t, φ t ≤ t + 1)
      (Filter.tendsto_atBot_add_const_right _ _ Filter.tendsto_id))
  let e : ℝ ≃ₜ ℝ := (hφm.orderIsoOfSurjective φ hsurj).toHomeomorph
  refine ⟨φ, e.symm, hφ, e.contDiff_symm_deriv (fun t => (hp t).ne') hd hφ, e.symm_apply_apply,
    e.apply_symm_apply, hφm, fun t ht => ?_, ?_, ?_⟩
  · simp [φ, m, σ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht.1),
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht.2)]
  · have := Real.smoothTransition.pos_of_pos hε
    simp [φ, m, σ, this, Real.smoothTransition.zero_of_nonpos (by linarith : ε - 1 ≤ 0)]
  · have := Real.smoothTransition.pos_of_pos hε
    simp [φ, m, σ, this, Real.smoothTransition.zero_of_nonpos (by linarith : ε - 1 ≤ 0)]

/-- Finitely many dots keep away from the ends. -/
private theorem exists_dots_time (F : DottedFoam K₀ K₁) :
    ∃ ε > 0, ∀ q ∈ F.dots, q.1 ∈ Icc ε (1 - ε) := by
  have hp : ∀ q ∈ F.dots, 0 < min q.1 (1 - q.1) := fun q hq =>
    lt_min (F.isFacetPoint q hq).1 (sub_pos.2 (F.isFacetPoint q hq).2.1)
  obtain ⟨ε, hε, h⟩ : ∃ ε > 0, ∀ q ∈ F.dots, ε ≤ min q.1 (1 - q.1) := by
    rcases F.dots.eq_empty_or_nonempty with he | he
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨q, hq, h⟩ := F.finite_dots.exists_minimalFor (fun q => min q.1 (1 - q.1)) _ he
      exact ⟨_, hp q hq, fun r hr => (le_total _ _).elim id (h hr)⟩
  exact ⟨ε, hε, fun q hq => ⟨(h q hq).trans (min_le_left _ _), by
    linarith [(h q hq).trans (min_le_right _ _)]⟩⟩

/-- **A move may be taken to be the identity near the ends.** -/
theorem IsMove.exists_fixed_near_ends (H : IsMove F F' h k) :
    ∃ h' k', IsMove F F' h' k' ∧ ∃ ε > 0, ∀ q : SpaceTime, q.1 ∉ Ioo ε (1 - ε) → h' q = q := by
  obtain ⟨a, ha, hF⟩ := F.foam.exists_collar
  obtain ⟨a', ha', hF'⟩ := F'.foam.exists_collar
  obtain ⟨d, hd, hD⟩ := exists_dots_time F
  obtain ⟨d', hd', hD'⟩ := exists_dots_time F'
  obtain ⟨ε, hε, hε2, hεa, hεa', hεd, hεd'⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ε ≤ a ∧ ε ≤ a' ∧
      ε ≤ d ∧ ε ≤ d' :=
    ⟨min (min (min a a') (min d d')) (1 / 2), by positivity, by simp, by simp, by simp, by simp,
      by simp⟩
  obtain ⟨φ, χ, hφ, hχ, hχφ, hφχ, hm, hid, h0, h1⟩ := exists_time hε (by linarith)
  have e0 : φ ε = ε := hid ε ⟨le_rfl, by linarith⟩
  have e1 : φ (1 - ε) = 1 - ε := hid (1 - ε) ⟨by linarith, le_rfl⟩
  -- near the ends a foam is a product, so the change of time keeps it
  have key : ∀ {G : Foam K₀ K₁} {c : ℝ}, ε ≤ c → (∀ (t : ℝ) (x : Space),
      (0 ≤ t → t < c → ((t, x) ∈ G.carrier ↔ x ∈ K₀.carrier)) ∧
        (1 - c < t → t ≤ 1 → ((t, x) ∈ G.carrier ↔ x ∈ K₁.carrier))) →
      ∀ (t : ℝ) (x : Space), φ t ∈ Icc 0 1 → ((φ t, x) ∈ G.carrier ↔ (t, x) ∈ G.carrier) := by
    intro G c hc hG t x ht
    have t0 : 0 < t := hm.lt_iff_lt.1 (h0.trans_le ht.1)
    have t1 : t < 1 := hm.lt_iff_lt.1 (ht.2.trans_lt h1)
    rcases lt_or_ge t ε with hl | hl
    · have := hm hl
      exact ((hG _ x).1 ht.1 (by linarith)).trans ((hG t x).1 t0.le (by linarith)).symm
    rcases lt_or_ge (1 - ε) t with hr | hr
    · have := hm hr
      exact ((hG _ x).2 (by linarith) ht.2).trans ((hG t x).2 (by linarith) t1.le).symm
    · rw [hid t ⟨hl, hr⟩]
  let Φ : SpaceTime → SpaceTime := fun q => (φ q.1, q.2)
  let Χ : SpaceTime → SpaceTime := fun q => (χ q.1, q.2)
  have hΧΦ : ∀ q, Χ (Φ q) = q := fun q => Prod.ext (hχφ _) rfl
  have hΦΧ : ∀ q, Φ (Χ q) = q := fun q => Prod.ext (hφχ _) rfl
  have hΦ : ContDiff ℝ ∞ Φ := (hφ.comp contDiff_fst).prodMk contDiff_snd
  have hΧ : ContDiff ℝ ∞ Χ := (hχ.comp contDiff_fst).prodMk contDiff_snd
  have fix : ∀ q : SpaceTime, φ q.1 ∉ Ioo 0 1 → Χ (h (Φ q)) = q := fun q hq =>
    (congrArg Χ (H.fixed_of_time (Φ q) hq)).trans (hΧΦ q)
  have dots : ∀ {G : DottedFoam K₀ K₁} {c : ℝ}, ε ≤ c → (∀ q ∈ G.dots, q.1 ∈ Icc c (1 - c)) →
      ∀ q, Φ q ∈ G.dots ↔ q ∈ G.dots := by
    intro G c hc hG q
    have hfix : ∀ q ∈ G.dots, Φ q = q := fun q hq =>
      Prod.ext (hid _ ⟨hc.trans (hG q hq).1, by linarith [(hG q hq).2]⟩) rfl
    refine ⟨fun hq => ?_, fun hq => by rwa [hfix q hq]⟩
    have := congrArg Χ (hfix _ hq)
    rw [hΧΦ, hΧΦ] at this
    rwa [← this]
  refine ⟨Χ ∘ h ∘ Φ, Χ ∘ k ∘ Φ, ⟨hΧ.comp (H.contDiff.comp hΦ), hΧ.comp (H.contDiff_inv.comp hΦ),
    fun q => ?_, fun q => ?_, fun q hq => fix q fun hq' => hq ?_, ?_, fun q => ?_, fun q => ?_⟩,
    min (χ 0) (1 - χ 1), ?_, fun q hq => fix q fun hq' => hq ?_⟩
  · simp only [Function.comp_apply, hΦΧ, H.left_inv, hΧΦ]
  · simp only [Function.comp_apply, hΦΧ, H.right_inv, hΧΦ]
  · exact ⟨hm.lt_iff_lt.1 (h0.trans hq'.1), hm.lt_iff_lt.1 (hq'.2.trans h1)⟩
  · obtain ⟨R, hR⟩ := H.exists_radius
    exact ⟨R, fun q hq => (congrArg Χ (hR (Φ q) hq)).trans (hΧΦ q)⟩
  · by_cases hq : φ q.1 ∈ Ioo 0 1
    · have e := key hεa' hF' (χ (h (Φ q)).1) (h (Φ q)).2
        (by rw [hφχ]; exact Ioo_subset_Icc_self (H.time_mem hq))
      rw [hφχ] at e
      exact e.symm.trans ((H.carrier_iff _).trans (key hεa hF q.1 q.2 (Ioo_subset_Icc_self hq)))
    · rw [Function.comp_apply, Function.comp_apply, fix q hq]
      rcases le_or_gt (φ q.1) 0 with hl | hl
      · have hε' : q.1 < ε := hm.lt_iff_lt.1 (by linarith)
        rcases lt_or_ge q.1 0 with h0 | h0
        · exact iff_of_false (fun h' => (F'.foam.subset_slab h').1.1.not_gt h0)
            fun h' => (F.foam.subset_slab h').1.1.not_gt h0
        · exact ((hF' q.1 q.2).1 h0 (by linarith)).trans ((hF q.1 q.2).1 h0 (by linarith)).symm
      · have hr : 1 ≤ φ q.1 := le_of_not_gt fun hr => hq ⟨hl, hr⟩
        have hε' : 1 - ε < q.1 := hm.lt_iff_lt.1 (by linarith)
        rcases lt_or_ge 1 q.1 with h1 | h1
        · exact iff_of_false (fun h' => (F'.foam.subset_slab h').1.2.not_gt h1)
            fun h' => (F.foam.subset_slab h').1.2.not_gt h1
        · exact ((hF' q.1 q.2).2 (by linarith) h1).trans ((hF q.1 q.2).2 (by linarith) h1).symm
  · exact (dots hεd' hD' _).symm.trans ((by rw [Function.comp_apply, hΦΧ]; exact H.dots_iff _ :
      Φ ((Χ ∘ h ∘ Φ) q) ∈ F'.dots ↔ Φ q ∈ F.dots).trans (dots hεd hD q))
  · refine lt_min (hm.lt_iff_lt.1 (by rwa [hφχ])) (sub_pos.2 (hm.lt_iff_lt.1 (by rwa [hφχ])))
  · refine ⟨(min_le_left _ _).trans_lt (hm.lt_iff_lt.1 (by rw [hφχ]; exact hq'.1)), ?_⟩
    have : q.1 < χ 1 := hm.lt_iff_lt.1 (by rw [hφχ]; exact hq'.2)
    linarith [min_le_right (χ 0) (1 - χ 1)]

end WebFoams
