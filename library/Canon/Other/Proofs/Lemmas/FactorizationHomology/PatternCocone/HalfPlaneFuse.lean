import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.Fuse
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.HalfPlaneDiscs
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.PathValue
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.UprightValue

/-!
# Fusion at round discs in the half plane

At round discs in the half plane with positive factors, the halves of the first disc are neighbours
in the order and fusion is the identification of the block they form with the merged label.

## Main results

* `Canon.GluingPattern.keyList_split`: families with the first of round discs split in two.
* `Canon.GluingPattern.patternFuse_app_halfPlane`: fusion is the block isomorphism.
-/

open CategoryTheory MonoidalCategory Set Topology Filter Complex Metric
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

universe v u

variable {n : ℕ} {P : GluingPattern n} {r : ℕ}

/-- A family with the points in strips over the discs, the two in the first strip in this order,
lists the points as the discs with the first one split. -/
theorem keyList_split {e : DiscEmbeddings P.orientation (r + 1)} {a : Fin (r + 1) → ℝ}
    (h : P.IsHalfPlaneRound e a) {y : P.PointFamily (r + 2)} (h01 : P.key y 0 < P.key y 1)
    (hy : ∀ j, |(P.position (y.point j)).re -
        (P.position (e.centres ((DiscConfiguration.pair r).target j))).re| <
      a ((DiscConfiguration.pair r).target j)) :
    keyList (P.key y) =
      (keyList (P.key (P.shadow (r + 1) e))).flatMap (DiscTuple.mergeBlocks r) := by
  have hblock : ∀ b, ∀ x ∈ DiscTuple.mergeBlocks r b, (DiscConfiguration.pair r).target x = b := by
    intro b x hx
    induction b using Fin.cases <;>
      simp only [DiscTuple.mergeBlocks, Fin.cases_zero, Fin.cases_succ, List.mem_cons,
        List.not_mem_nil, or_false] at hx
    · rcases hx with rfl | rfl <;> simp [DiscConfiguration.pair]
    · subst hx
      simp [DiscConfiguration.pair]
  refine (keyList_eq_iff (P.injective_key y)).2 ⟨?_, fun j => ?_⟩
  · refine List.pairwise_flatMap.2 ⟨fun b _ => ?_,
      (pairwise_keyList (P.injective_key _)).imp fun {b b'} hbb x hx x' hx' => ?_⟩
    · induction b using Fin.cases with
      | zero => simpa [DiscTuple.mergeBlocks] using h01
      | succ i => simp [DiscTuple.mergeBlocks]
    · obtain rfl := hblock b x hx
      obtain rfl := hblock b' x' hx'
      have hne : (DiscConfiguration.pair r).target x ≠ (DiscConfiguration.pair r).target x' :=
        fun e => hbb.ne (by rw [e])
      have hs := h.separated _ _ hne
      have h₁ := abs_lt.1 (hy x)
      have h₂ := abs_lt.1 (hy x')
      have hp := h.pos ((DiscConfiguration.pair r).target x)
      have hp' := h.pos ((DiscConfiguration.pair r).target x')
      rw [key, key, lexKey_lt_lexKey] at hbb ⊢
      change (P.position (e.centres _)).re < (P.position (e.centres _)).re ∨
        (P.position (e.centres _)).re = (P.position (e.centres _)).re ∧ _ at hbb
      refine Or.inl ?_
      rcases hbb with hbb | ⟨hbb, -⟩
      · rw [abs_of_neg (sub_neg.2 hbb)] at hs
        linarith
      · rw [hbb, sub_self, abs_zero] at hs
        linarith
  · refine List.mem_flatMap.2 ?_
    refine Fin.cases ⟨0, mem_keyList _ _, by simp [DiscTuple.mergeBlocks]⟩
      (Fin.cases ⟨0, mem_keyList _ _, by simp [DiscTuple.mergeBlocks]⟩
        fun i => ⟨i.succ, mem_keyList _ _, by simp [DiscTuple.mergeBlocks]⟩) j

/-- The shadow of the halves of round discs in the half plane lists the halves as neighbours. -/
theorem keyList_pair {e : DiscEmbeddings P.orientation (r + 1)} {a : Fin (r + 1) → ℝ}
    (h : P.IsHalfPlaneRound e a) :
    keyList (P.key (P.shadow (r + 2) ((DiscConfiguration.pair r).precomp e))) =
      (keyList (P.key (P.shadow (r + 1) e))).flatMap (DiscTuple.mergeBlocks r) := by
  have hp := h.position_centres_precomp (DiscConfiguration.pair r)
  refine keyList_split h (lexKey_lt_lexKey.2 (.inl ?_)) fun j => ?_
  · show (P.position (((DiscConfiguration.pair r).precomp e).centres 0)).re <
      (P.position (((DiscConfiguration.pair r).precomp e).centres 1)).re
    rw [hp, hp]
    have := h.pos 0
    simp [DiscConfiguration.pair]
    linarith
  · show |(P.position (((DiscConfiguration.pair r).precomp e).centres j)).re - _| < _
    rw [hp]
    simp only [add_re, re_ofReal_mul, add_sub_cancel_left, abs_mul, abs_of_pos (h.pos _)]
    refine mul_lt_of_lt_one_right (h.pos _) ?_
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j <;>
      norm_num [DiscConfiguration.pair]

/-- Near a point in the half plane the chart of the developing map is the identity of positions. -/
theorem developChart_symm_eq_unfold {x : P.Surface} (hx : 0 < (P.position x).im) {R : ℝ}
    (hR : ball (P.develop x) R ⊆ (P.developChart x).target) {z : ℂ}
    (hz : z ∈ ball (P.develop x) R) (hz' : 0 < z.im) :
    (P.developChart x).symm z = P.unfold z := by
  have hd : P.develop x = P.position x := P.develop_eq_position hx
  let T : Set ℂ := ball (P.develop x) R ∩ {w | 0 < w.im}
  have : PreconnectedSpace T :=
    Subtype.preconnectedSpace ((convex_ball _ R).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hR' : 0 < R := dist_nonneg.trans_lt (mem_ball.1 hz)
  exact congrFun ((T2Space.isSeparatedMap P.develop).eq_of_comp_eq
    P.isLocalHomeomorph_develop.isLocallyInjective (A := T)
    (g₁ := fun w : T => (P.developChart x).symm (w : ℂ)) (g₂ := fun w : T => P.unfold (w : ℂ))
    ((P.developChart x).continuousOn_symm.comp_continuous continuous_subtype_val
      fun w => hR w.2.1)
    (P.continuousOn_unfold.comp_continuous continuous_subtype_val
      fun w => P.mem_range_position_of_im_pos w.2.2)
    (funext fun w => by
      simp only [Function.comp_apply]
      rw [P.develop_developChart_symm x (hR w.2.1), P.develop_eq_position (by
        rw [P.position_unfold_of_im_pos w.2.2]; exact w.2.2), P.position_unfold_of_im_pos w.2.2])
    ⟨P.develop x, mem_ball_self hR', by show 0 < (P.develop x).im; rwa [hd]⟩ (by
      show (P.developChart x).symm (P.develop x) = P.unfold (P.develop x)
      rw [hd, P.unfold_position, ← hd, P.coe_developChart x]
      exact (P.developChart x).left_inv (P.mem_developChart_source x)))
    ⟨z, hz, hz'⟩

/-- A family in the half plane with framings in the slit plane and one point in the strip over each
of round discs but two in this order in the first. -/
structure IsSplitOver (e : DiscEmbeddings P.orientation (r + 1)) (a : Fin (r + 1) → ℝ)
    (y : P.PointFamily (r + 2)) : Prop where
  /-- It is in the half plane. -/
  inHalfPlane : P.InHalfPlane y
  /-- The framings are in the slit plane. -/
  framing_mem : ∀ j, y.framing j ∈ slitPlane
  /-- The first two points are in this order. -/
  key_lt : P.key y 0 < P.key y 1
  /-- The points are in the strips. -/
  abs_re_sub_lt : ∀ j, |(P.position (y.point j)).re -
      (P.position (e.centres ((DiscConfiguration.pair r).target j))).re| <
    a ((DiscConfiguration.pair r).target j)

/-- The route from the halves of small round discs to a short upright pair stays over the split
discs. -/
theorem isSplitOver_uprightRoute {e : DiscEmbeddings P.orientation (r + 1)} {a : Fin (r + 1) → ℝ}
    (h : P.IsHalfPlaneRound e a) {ε κ : ℝ}
    (hu : P.IsUprightIn (P.shadow (r + 1) e) (P.shadow (r + 1) e) ε)
    (hκ : κ < Real.log (P.room (P.shadow (r + 1) e) / 8))
    (hΛ : P.IsFramingLog (P.shadow (r + 1) e)
      fun i => log ((P.shadow (r + 1) e).framing i))
    (hεa : ε < a 0 / 4) (hκa : κ < Real.log (a 0 / 4)) (t : I) :
    IsSplitOver e a (P.uprightRoute hu hκ hΛ t) := by
  set c := P.shadow (r + 1) e with hc
  have hpt : ∀ i, c.point i = e.centres i := fun _ => rfl
  have hfr : ∀ i, ∃ t : ℝ, 0 < t ∧ c.framing i = t := fun i => by
    obtain ⟨t, ht, e'⟩ := h.isRound.exists_shadow_framing i
    exact ⟨t * a i, mul_pos ht (h.pos i), by rw [hc, e', ofReal_mul]⟩
  have harg : ∀ i, (log (c.framing i)).im = 0 := fun i => by
    obtain ⟨t, ht, e'⟩ := hfr i
    rw [e', log_im, arg_ofReal_of_nonneg ht.le]
  have himc : ∀ i, 0 < (P.position (c.point i)).im := fun i => by
    rw [hpt]
    exact h.im_centres_pos i
  have hεpos := hu.length.1.1
  have hκ4 : Real.exp κ < a 0 / 4 :=
    (Real.lt_log_iff_exp_lt (by linarith [h.pos 0])).1 hκa
  set z := P.uprightDiscCoords hu hκ fun i => log (c.framing i) with hz
  have hball : ∀ w : P.PairCoords c, ∀ j, 0 < (P.pairPoints w j).im →
      P.position ((P.pairFamily c w).point j) = P.pairPoints w j := fun w j hj => by
    show P.position ((P.developChart _).symm (P.pairPoints w j)) = _
    rw [developChart_symm_eq_unfold (himc _) ((P.isRoom_room c).subset_target _)
      (P.pairPoints_mem_ball w j) hj, P.position_unfold_of_im_pos hj]
  have hpd : ∀ i, P.develop (c.point i) = P.position (c.point i) := fun i =>
    P.develop_eq_position (himc i)
  have hchord : P.uprightChord c ε = (ε : ℂ) * Complex.I := by
    have hl' : P.position (P.liftPoint (c.point 0) ε) = P.position (c.point 0) + ε * Complex.I :=
      P.position_liftPoint _ hεpos.le
    rw [uprightChord, P.develop_eq_position (by rw [hl']; simp; linarith [himc 0]), hl', hpd]
    ring
  -- the coordinates of the segment
  have hseg : ∀ s : I, ∀ w, w = P.coordSegment (P.halvesCoords c z) (P.uprightCoords hu hΛ) s →
      P.InHalfPlane (P.pairFamily c w) ∧ (∀ j, (P.pairFamily c w).framing j ∈ slitPlane) ∧
        P.key (P.pairFamily c w) 0 < P.key (P.pairFamily c w) 1 ∧
        ∀ j, |(P.position ((P.pairFamily c w).point j)).re -
            (P.position (e.centres ((DiscConfiguration.pair r).target j))).re| <
          a ((DiscConfiguration.pair r).target j) := by
    intro s w hw
    obtain ⟨s₀, s₁⟩ := s.2
    have hm0 : w.1.1 0 = P.position (c.point 0) - ((1 - (s : ℝ)) * Real.exp κ / 2 : ℝ) := by
      rw [hw, coe_coordSegment]
      simp [z, halvesCoords, uprightCoords, uprightDiscCoords, harg, hpd]
      ring
    have hms : ∀ i : Fin r, w.1.1 i.succ = P.position (c.point i.succ) := fun i => by
      rw [hw, coe_coordSegment]
      simp [z, halvesCoords, uprightCoords, uprightDiscCoords, hpd]
      ring
    have hL : w.1.2.1 = (((1 - (s : ℝ)) * κ + (s : ℝ) * Real.log ε : ℝ) : ℂ) +
        (((s : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
      rw [hw, coe_coordSegment]
      have : log ((ε : ℂ) * Complex.I) =
          (Real.log ε : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [log_re, log_im, arg_real_mul _ hεpos, abs_of_pos hεpos]
      simp [z, halvesCoords, uprightCoords, uprightDiscCoords, harg, hchord, this]
      ring
    obtain ⟨ρ, hρe⟩ : ∃ x, x = Real.exp ((1 - (s : ℝ)) * κ + (s : ℝ) * Real.log ε) := ⟨_, rfl⟩
    have hρ : ρ < a 0 / 4 := by
      rw [hρe]
      refine (Real.lt_log_iff_exp_lt (by linarith [h.pos 0])).1 ?_
      have := convex_Iio (Real.log (a 0 / 4)) hκa
        (show Real.log ε < Real.log (a 0 / 4) from Real.log_lt_log hεpos hεa)
        (sub_nonneg.2 s₁) s₀ (sub_add_cancel _ _)
      simpa using this
    have hρ0 : 0 < ρ := hρe ▸ Real.exp_pos _
    obtain ⟨θ, hθ⟩ : ∃ x, x = (s : ℝ) * (Real.pi / 2) := ⟨_, rfl⟩
    rw [← hθ] at hL
    have hθ0 : 0 ≤ θ := hθ ▸ mul_nonneg s₀ (by positivity)
    have hθ1 : θ ≤ Real.pi / 2 := hθ ▸ mul_le_of_le_one_left (by positivity) s₁
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
    have hexp : exp w.1.2.1 = ((ρ * Real.cos θ : ℝ) : ℂ) + ((ρ * Real.sin θ : ℝ) : ℂ) *
        Complex.I := by
      rw [hL]
      apply Complex.ext <;>
        simp only [exp_re, exp_im, add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul,
          im_ofReal_mul, I_re, I_im, mul_zero, mul_one, add_zero, zero_add, hρe]
    have hp0 : P.pairPoints w 0 = P.position (c.point 0) - ((1 - (s : ℝ)) * Real.exp κ / 2 : ℝ) :=
      hm0
    have hp1 : P.pairPoints w 1 = P.position (c.point 0) +
        ((ρ * Real.cos θ - (1 - (s : ℝ)) * Real.exp κ / 2 : ℝ) : ℂ) +
          ((ρ * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      show w.1.1 0 + exp w.1.2.1 = _
      rw [hm0, hexp]
      push_cast
      ring
    have hp2 : ∀ i : Fin r, P.pairPoints w i.succ.succ = P.position (c.point i.succ) := hms
    have him : ∀ j, 0 < (P.pairPoints w j).im := by
      refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
      · rw [hp0]; simpa using himc 0
      · show 0 < (P.pairPoints w 1).im
        rw [hp1]
        simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, add_zero]
        linarith [himc 0, mul_nonneg hρ0.le hsin]
      · rw [hp2]; exact himc _
    have hk0 : 0 ≤ (1 - (s : ℝ)) * Real.exp κ / 2 := by
      have := mul_nonneg (sub_nonneg.2 s₁) (Real.exp_pos κ).le
      linarith
    have hk1 : (1 - (s : ℝ)) * Real.exp κ / 2 < a 0 / 4 := by
      have := mul_le_of_le_one_left (Real.exp_pos κ).le (show 1 - (s : ℝ) ≤ 1 by linarith)
      linarith [hκ4, h.pos 0]
    have hrc : ρ * Real.cos θ ≤ ρ := mul_le_of_le_one_right hρ0.le (Real.cos_le_one θ)
    refine ⟨fun j => by rw [hball w j (him j)]; exact him j, fun j => ?_, ?_, fun j => ?_⟩
    · show exp (w.1.2.2 j) ∈ slitPlane
      refine Or.inl ?_
      have : (w.1.2.2 j).im = 0 := by
        rw [hw, coe_coordSegment]
        refine Fin.cases ?_ (fun i => ?_) j <;>
          simp [z, halvesCoords, uprightCoords, uprightDiscCoords, harg]
      rw [exp_re, this, Real.cos_zero, mul_one]
      exact Real.exp_pos _
    · show lexKey _ < lexKey _
      rw [hball w 0 (him 0), hball w 1 (him 1), hp0, hp1, lexKey_lt_lexKey]
      simp only [add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul,
        I_re, I_im, mul_zero, mul_one, add_zero, sub_zero]
      rcases (mul_nonneg hρ0.le hcos).eq_or_lt with h₀ | h₀
      · refine Or.inr ⟨by linarith, ?_⟩
        have : Real.sin θ = 1 := by
          have hc0 : Real.cos θ = 0 := (mul_eq_zero.1 h₀.symm).resolve_left hρ0.ne'
          nlinarith [Real.sin_sq_add_cos_sq θ]
        rw [this]
        linarith
      · exact Or.inl (by linarith)
    · rw [hball w j (him j)]
      refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j
      · rw [hp0, hpt]
        simp only [DiscConfiguration.pair, Fin.cons_zero, sub_re, ofReal_re, sub_sub_cancel_left,
          abs_neg, abs_of_nonneg hk0]
        linarith [h.pos 0]
      · show |(P.pairPoints w 1).re - _| < _
        rw [hp1, hpt]
        simp only [DiscConfiguration.pair, Fin.cons_succ, id_eq, add_re, ofReal_re,
          re_ofReal_mul, I_re, mul_zero, add_zero, add_sub_cancel_left, abs_lt]
        have := mul_nonneg hρ0.le hcos
        constructor <;> linarith [h.pos 0]
      · rw [hp2, hpt]
        simp [DiscConfiguration.pair, h.pos]
  -- the straightening of the framings
  have hev : ∀ s : I, P.InHalfPlane ((P.shadowPairHomotopy c).evalAt z s) ∧
      (∀ j, ((P.shadowPairHomotopy c).evalAt z s).framing j ∈ slitPlane) ∧
      P.key ((P.shadowPairHomotopy c).evalAt z s) 0 <
        P.key ((P.shadowPairHomotopy c).evalAt z s) 1 ∧
      ∀ j, |(P.position (((P.shadowPairHomotopy c).evalAt z s).point j)).re -
          (P.position (e.centres ((DiscConfiguration.pair r).target j))).re| <
        a ((DiscConfiguration.pair r).target j) := fun s => by
    obtain ⟨hs₁, hs₂, hs₃, hs₄⟩ := hseg 0 (P.halvesCoords c z) (P.coordSegment _ _).source.symm
    have hpe : ∀ j, ((P.shadowPairHomotopy c).evalAt z s).point j =
        (P.pairFamily c (P.halvesCoords c z)).point j := fun j => by
      have := congrArg (fun y : P.PointFamily (r + 2) => y.point j)
        ((P.shadowPairHomotopy c).apply_one z)
      exact this
    refine ⟨fun j => by rw [hpe]; exact hs₁ j, fun j => ?_,
      by rw [key, key, hpe, hpe]; exact hs₃, fun j => by rw [hpe]; exact hs₄ j⟩
    obtain ⟨u, hu', e'⟩ :=
      ((P.isRound_coordDiscs z).precomp (DiscConfiguration.pair r)).exists_shadow_framing j
    have hsc : ∃ v : ℝ, 0 < v ∧ exp (z.1.2 ((DiscConfiguration.pair r).target j)) *
        (DiscConfiguration.pair r).scale j = v := by
      refine ⟨Real.exp κ * ((DiscConfiguration.pair r).scale j).re, mul_pos (Real.exp_pos _) ?_, ?_⟩
      · refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j <;> norm_num [DiscConfiguration.pair]
      · refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j <;>
          simp [DiscConfiguration.pair, z, uprightDiscCoords, harg, ofReal_exp]
    obtain ⟨v, hv, ev⟩ := hsc
    have hw2 : ((P.pairFamily c (P.halvesCoords c z)).framing j) = (Real.exp κ : ℂ) := by
      show exp ((P.halvesCoords c z).1.2.2 j) = _
      refine Fin.cases ?_ (fun i => ?_) j <;>
        simp [halvesCoords, z, uprightDiscCoords, harg, ofReal_exp]
    show ((1 - (s : ℝ) : ℝ) : ℂ) * (P.shadowPair c z).framing j +
        ((s : ℝ) : ℂ) * (P.pairFamily c (P.halvesCoords c z)).framing j ∈ slitPlane
    rw [show (P.shadowPair c z).framing j = _ from e', ev, hw2, ← ofReal_mul, ← ofReal_mul,
      ← ofReal_mul, ← ofReal_add]
    refine ofReal_mem_slitPlane.2 ?_
    rcases s.2.1.eq_or_lt with h0 | h0
    · simpa [← h0] using mul_pos hu' hv
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.2 s.2.2) (mul_pos hu' hv).le) (mul_pos h0 (Real.exp_pos _))
  obtain ⟨h₁, h₂, h₃, h₄⟩ : P.InHalfPlane (P.uprightRoute hu hκ hΛ t) ∧
      (∀ j, (P.uprightRoute hu hκ hΛ t).framing j ∈ slitPlane) ∧
      P.key (P.uprightRoute hu hκ hΛ t) 0 < P.key (P.uprightRoute hu hκ hΛ t) 1 ∧
      ∀ j, |(P.position ((P.uprightRoute hu hκ hΛ t).point j)).re -
          (P.position (e.centres ((DiscConfiguration.pair r).target j))).re| <
        a ((DiscConfiguration.pair r).target j) := by
    simp only [uprightRoute, Path.cast_coe, Path.trans_apply]
    split_ifs
    · exact hev _
    · exact hseg _ _ rfl
  exact ⟨h₁, h₂, h₃, h₄⟩

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {am : Mon A} {J : Fin n → (freeModule am ≅ freeModule am)} {hJ : P.JumpsExchange J}

/-- A path of families with positive framings over the split discs changes nothing. -/
theorem patternValue_map_of_split {e : DiscEmbeddings P.orientation (r + 1)} {a : Fin (r + 1) → ℝ}
    (h : P.IsHalfPlaneRound e a) {c c' : P.PointFamily (r + 2)} (p : Path c c')
    (hp : ∀ t, IsSplitOver e a (p t))
    (he : keyList (P.key c) = keyList (P.key c')) :
    (patternValue J hJ (r + 2)).map (pathHom p) = eqToHom (congrArg (ListedMove.value am) he) := by
  have hk : ∀ t, keyList (P.key (p t)) = keyList (P.key c) := fun t => by
    rw [keyList_split h (hp t).key_lt (hp t).abs_re_sub_lt,
      ← keyList_split h (hp 0).key_lt (hp 0).abs_re_sub_lt, p.source]
  refine patternValue_map_of_order_eq hJ p
    (fun t i => P.notMem_cocore_of_inHalfPlane (hp t).inHalfPlane i)
    (fun t => (hp t).framing_mem) fun t i j hij => ?_
  rwa [← idxOf_lt_idxOf_iff (P.injective_key (p t)), hk t,
    idxOf_lt_idxOf_iff (P.injective_key c)]

/-- At round discs in the half plane fusion is the identification of the block of the halves. -/
theorem patternFuse_app_halfPlane (hf : P.IsFusionNatural hJ)
    {e : DiscEmbeddings P.orientation (r + 1)} {a : Fin (r + 1) → ℝ}
    (h : P.IsHalfPlaneRound e a) :
    (P.patternFuse hf r).hom.app ⟨e⟩ =
      (ListedMove.blockValueIso am (DiscTuple.mergeBlockIso A) (keyList_pair h)).hom := by
  set c := P.shadow (r + 1) e with hc
  have hpt : ∀ i, c.point i = e.centres i := fun _ => rfl
  have hfr : ∀ i, ∃ t : ℝ, 0 < t ∧ c.framing i = t := fun i => by
    obtain ⟨t, ht, e'⟩ := h.isRound.exists_shadow_framing i
    exact ⟨t * a i, mul_pos ht (h.pos i), by rw [hc, e', ofReal_mul]⟩
  have harg : ∀ i, (log (c.framing i)).im = 0 := fun i => by
    obtain ⟨t, ht, e'⟩ := hfr i
    rw [e', log_im, arg_ofReal_of_nonneg ht.le]
  have himc : ∀ i, 0 < (P.position (c.point i)).im := fun i => by
    rw [hpt]
    exact h.im_centres_pos i
  have hB : IsUprightNatural (patternValue J hJ (r + 2))
      (patternValue J hJ (r + 1) ⋙ (Functor.whiskeringLeft _ _ _).obj (DiscTuple.merge A r))
      (fun c _ h => mergeValue hJ c h) :=
    fun _ _ _ _ q hp hl g hg h h' => patternValue_uprightPath hJ q hp hl g hg h h'
  have hR := (P.isRoom_room c).pos
  -- a short upright pair and small discs
  obtain ⟨ε, hεpos, hεR, hεa, hεb, hT⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < P.room c / 4 ∧ ε < a 0 / 4 ∧
      ε ∈ Ioc 0 (P.uprightBound c) ∧ _ :=
    (eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (by linarith : (0 : ℝ) < P.room c / 4))).and
      ((eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (by linarith [h.pos 0] : (0 : ℝ) < a 0 / 4))).and
      (Eventually.and (Ioc_mem_nhdsGT (isUprightIn_uprightBound c).length.1.1)
        (exists_shrink hB (c := c) (y := c) fun i => P.mem_developChart_source _))))).exists
  let hu : P.IsUprightIn c c ε := isUprightIn_of_mem_Ioc hεb
  let hΛ := P.isFramingLog_log c
  obtain ⟨κ, hκ, hκa, hκR, hκT⟩ : ∃ κ : ℝ, κ < Real.log (P.room c / 8) ∧
      (∀ i, κ < Real.log (a i / 4)) ∧ κ < Real.log (P.room c / 4) ∧ _ :=
    ((eventually_lt_atBot _).and ((eventually_all.2 fun i => eventually_lt_atBot _).and
      ((eventually_lt_atBot _).and (hT hu hΛ)))).exists
  set z := P.uprightDiscCoords hu hκ fun i => log (c.framing i) with hz
  obtain ⟨T, hTo, hTv⟩ := hκT hκ
  have hκ4 : ∀ i, Real.exp κ < a i / 4 := fun i =>
    (Real.lt_log_iff_exp_lt (by linarith [h.pos i])).1 (hκa i)
  -- the discs shrunk to the small ones
  let l : I → Fin (r + 1) → ℝ := fun t i => (1 - (t : ℝ)) + (t : ℝ) * (Real.exp κ / a i)
  have hl : ∀ t i, 0 < l t i ∧ l t i ≤ 1 := fun t i => by
    have h₁ : Real.exp κ / a i ≤ 1 := by
      rw [div_le_one (h.pos i)]
      linarith [hκ4 i, h.pos i]
    have h₂ : 0 < Real.exp κ / a i := div_pos (Real.exp_pos κ) (h.pos i)
    obtain ⟨t₀, t₁⟩ := t.2
    constructor
    · rcases t₁.eq_or_lt with e | e
      · simp [l, e, h₂]
      · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg t₀ h₂.le)
    · simp only [l]
      nlinarith
  let m : DiscMotion (r + 1) (r + 1) :=
    { config := fun t =>
        { target := id
          centre := 0
          scale := fun i => (l t i : ℂ)
          scale_ne_zero := fun i => ofReal_ne_zero.2 (hl t i).1.ne'
          inside := fun i => by
            simpa [abs_of_pos (hl t i).1] using (hl t i).2
          separated := fun i j hij ht => absurd ht hij }
      target := id
      target_eq := fun _ => rfl
      continuous_centre := continuous_const
      continuous_scale := continuous_pi fun i => by
        simp only [l]
        fun_prop }
  have hm : ∀ t, P.IsHalfPlaneRound ((m.config t).precomp e) fun i => a i * l t i := fun t =>
    h.precomp (m.config t) (fun i => (hl t i).1) (fun i => rfl) fun i => rfl
  have hmc : ∀ t i, ((m.config t).precomp e).centres i = e.centres i := fun t i =>
    P.injective_position (by rw [h.position_centres_precomp]; simp [m])
  have hend : (m.config 1).precomp e = P.coordDiscs c (P.uprightDiscCoords hu hκ
      fun i => log (c.framing i)) := by
    refine (hm 1).isRound.ext (a := fun i => ((a i * l 1 i : ℝ) : ℂ)) ?_ fun i => ?_
    · convert P.isRound_coordDiscs (P.uprightDiscCoords hu hκ fun i => log (c.framing i))
        using 1
      funext i
      simp [uprightDiscCoords, harg, l, mul_div_cancel₀ _ (h.pos i).ne', ofReal_exp]
    · rw [hmc]
      exact ((P.centres_coordDiscs _ i).trans (hu.developChart_symm i)).symm
  let S : Path e (P.coordDiscs c z) :=
    m.path e (DiscEmbeddings.ext fun i z => congrArg e.1 (Prod.ext rfl (Subtype.ext (by
      simp [DiscConfiguration.toFun, m, l])))) hend
  have over : pathHom (S.map (P.shadow (r + 1)).continuous) ≫ pathHom (discScale hu hκ hΛ) =
      𝟙 _ := by
    refine (shadow_scale_square S (Path.refl c) (fun t i => (hmc t i).symm) (fun t i => ?_)
      (Path.refl c) (discScale hu hκ hΛ) (fun s i => Prod.ext rfl (by simp [← hc]; ring))
      fun s i => PointFamily.scalePath_apply P _ _ _ _ s i).trans (Category.id_comp _)
    obtain ⟨u, hu', e'⟩ := (hm t).isRound.exists_shadow_framing i
    obtain ⟨w, hw, e''⟩ := hfr i
    refine ⟨w / (u * (a i * l t i)), div_pos hw (mul_pos hu' (mul_pos (h.pos i) (hl t i).1)), ?_⟩
    show c.framing i = _ * (P.shadow (r + 1) ((m.config t).precomp e)).framing i
    rw [e', e'', ← ofReal_mul, ← ofReal_mul, div_mul_cancel₀ _
      (mul_pos hu' (mul_pos (h.pos i) (hl t i).1)).ne']
  have hU : P.discLiftUnit.hom.app ⟨e⟩ ≫ T = pathHom S := by
    refine (FundamentalGroupoid.map (P.shadow (r + 1))).map_injective ?_
    refine (cancel_mono (pathHom (discScale hu hκ hΛ))).1 ?_
    refine Eq.trans ?_ over.symm
    have hunit : (FundamentalGroupoid.map (P.shadow (r + 1))).map (P.discLiftUnit.hom.app ⟨e⟩) =
        (P.baseScaleIso c).inv :=
      (FundamentalGroupoid.map (P.shadow (r + 1))).map_preimage _
    exact ((congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _)).trans
      (((congrArg (_ ≫ ·) hTo).trans (congrArg (· ≫ _) hunit)).trans (Iso.inv_hom_id _))
  rw [patternFuse_app, ← hTv]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((halvesValue (patternValue J hJ (r + 2))).map_comp _ _).symm).trans ?_)
  rw [hU, routeIso_hom]
  -- all families on the way list the halves as neighbours
  have hk : keyList (P.key (P.shadow (r + 2) ((DiscConfiguration.pair r).precomp e))) =
      keyList (P.key (P.upright c ε hu.length)) :=
    (keyList_pair h).trans (P.keyList_upright c hu.length).symm
  have hkz : keyList (P.key (P.shadowPair c z)) =
      keyList (P.key (P.upright c ε hu.length)) := by
    have := keyList_pair (hm 1)
    rw [hend] at this
    refine this.trans (Eq.trans ?_ (P.keyList_upright c hu.length).symm)
    exact congrArg (fun k => (keyList k).flatMap (DiscTuple.mergeBlocks r))
      (funext fun i => congrArg (fun x => lexKey (P.position x))
        ((P.centres_coordDiscs _ i).trans (hu.developChart_symm i)))
  have first : (halvesValue (patternValue J hJ (r + 2))).map (pathHom S) =
      eqToHom (congrArg (ListedMove.value am) (hk.trans hkz.symm)) := by
    refine patternValue_map_of_split (hJ := hJ) h
      ((S.map (DiscConfiguration.pair r).precomp.continuous).map (P.shadow (r + 2)).continuous)
      (fun t => ⟨fun j => ((hm t).pair.im_centres_pos j : _), fun j => ?_, ?_, fun j => ?_⟩)
      (hk.trans hkz.symm)
    · obtain ⟨u, hu', e'⟩ := (hm t).pair.isRound.exists_shadow_framing j
      show (P.shadow (r + 2) ((DiscConfiguration.pair r).precomp
        ((m.config t).precomp e))).framing j ∈ slitPlane
      rw [e', ← ofReal_mul]
      exact ofReal_mem_slitPlane.2 (mul_pos hu' ((hm t).pair.pos j))
    · refine lexKey_lt_lexKey.2 (.inl ?_)
      show (P.position (((DiscConfiguration.pair r).precomp
          ((m.config t).precomp e)).centres 0)).re <
        (P.position (((DiscConfiguration.pair r).precomp ((m.config t).precomp e)).centres 1)).re
      rw [(hm t).position_centres_precomp, (hm t).position_centres_precomp]
      have := (hm t).pos 0
      simp [DiscConfiguration.pair] at this ⊢
      linarith
    · show |(P.position (((DiscConfiguration.pair r).precomp
        ((m.config t).precomp e)).centres j)).re
        - _| < _
      rw [(hm t).position_centres_precomp, hmc]
      simp only [add_re, re_ofReal_mul, add_sub_cancel_left, abs_mul,
        abs_of_pos ((hm t).pos _)]
      refine lt_of_lt_of_le ((mul_lt_iff_lt_one_right ((hm t).pos _)).2 ?_)
        (mul_le_of_le_one_right (h.pos _).le (hl t _).2)
      refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j <;> norm_num [DiscConfiguration.pair]
  have second : (patternValue J hJ (r + 2)).map (pathHom (P.uprightRoute hu hκ hΛ)) =
      eqToHom (congrArg (ListedMove.value am) hkz) := by
    exact patternValue_map_of_split (hJ := hJ) h _
      (isSplitOver_uprightRoute h hu hκ hΛ hεa (hκa 0)) hkz
  rw [first]
  refine (congrArg (fun f => _ ≫ f ≫ _) second).trans ?_
  have key : ∀ {L₁ L₂ L₃ : List (Fin (r + 2))} (h₁ : L₁ = L₂) (h₂ : L₂ = L₃)
      (h₃ : L₃ = (keyList (P.key c)).flatMap (DiscTuple.mergeBlocks r))
      (h₄ : L₁ = (keyList (P.key c)).flatMap (DiscTuple.mergeBlocks r)),
      eqToHom (congrArg (ListedMove.value am) h₁) ≫ eqToHom (congrArg (ListedMove.value am) h₂) ≫
          (ListedMove.blockValueIso am (DiscTuple.mergeBlockIso A) h₃).hom =
        (ListedMove.blockValueIso am (DiscTuple.mergeBlockIso A) h₄).hom := by
    intro L₁ L₂ L₃ h₁ h₂ h₃ h₄
    subst h₁ h₂
    simp
  exact key (hk.trans hkz.symm) hkz (P.keyList_upright c hu.length) (keyList_pair h)

end Canon.GluingPattern

end
