import Canon.Other.Proofs.Lemmas.Braid.Braiding.Estimates
import Mathlib.Topology.DiscreteSubset

/-!
# The arcs on which a link turns clockwise

On a centred link the angular momentum has simple zeros only, so in each period it is negative on
finitely many arcs, each running from a zero at which it falls to one at which it rises. Near the
ends it grows linearly, and seen from a point at a short way along an arc the shadow near an end
stays on one side.
-/

noncomputable section

open Set Filter Topology Function

namespace Canon.Braiding

open Link (planeCross)

/-- A maximal arc on which the shadow turns clockwise about the origin. -/
structure IsClockwiseArc (L : Link) (i : Fin L.numComponents) (a b : ℝ) : Prop where
  lt : a < b
  left_eq : L.turn i a = 0
  right_eq : L.turn i b = 0
  neg : ∀ t ∈ Ioo a b, L.turn i t < 0
  left_slope : planeCross (L.shadow i a) (deriv (deriv (L.shadow i)) a) < 0
  right_slope : 0 < planeCross (L.shadow i b) (deriv (deriv (L.shadow i)) b)

/-- The clockwise arcs in the open period from `t₀`. -/
def arcs (L : Link) (i : Fin L.numComponents) (t₀ : ℝ) : Set (ℝ × ℝ) :=
  {x | IsClockwiseArc L i x.1 x.2 ∧ t₀ < x.1 ∧ x.2 < t₀ + 1}

variable {L : Link} {i : Fin L.numComponents} {a b : ℝ}

theorem eventually_abs_turn_sub_le (ha : L.turn i a = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 a, |L.turn i t -
      planeCross (L.shadow i a) (deriv (deriv (L.shadow i)) a) * (t - a)| ≤ ε * |t - a| := by
  filter_upwards [(hasDerivAt_iff_isLittleO.1 (L.hasDerivAt_turn i a)).def hε] with t ht
  simpa [ha, mul_comm (t - a)] using ht

/-- Near a zero the angular momentum has the sign of its tangent and at least half its size. -/
theorem exists_forall_turn_near (hc : L.IsCentred) (ha : L.turn i a = 0) :
    ∃ δ > 0, ∀ t, |t - a| ≤ δ → (t - a) ≠ 0 →
      (0 < L.turn i t ↔
        0 < planeCross (L.shadow i a) (deriv (deriv (L.shadow i)) a) * (t - a)) ∧
      |planeCross (L.shadow i a) (deriv (deriv (L.shadow i)) a)| / 2 * |t - a| ≤ |L.turn i t| := by
  set σ := planeCross (L.shadow i a) (deriv (deriv (L.shadow i)) a) with hσ
  have hσ0 : 0 < |σ| := abs_pos.2 (hc.simple_zero i a ha)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_abs_turn_sub_le ha (half_pos hσ0))
  refine ⟨δ / 2, half_pos hδ, fun t ht hne => ?_⟩
  have hb := hball (y := t) (by rw [Real.dist_eq]; linarith)
  rw [← hσ] at hb
  have hpos : 0 < |σ * (t - a)| := abs_pos.2 (mul_ne_zero (hc.simple_zero i a ha) hne)
  have hm : |σ| / 2 * |t - a| = |σ * (t - a)| / 2 := by rw [abs_mul]; ring
  rw [hm] at hb ⊢
  obtain ⟨h₁, h₂⟩ := abs_le.1 hb
  constructor
  · constructor <;> intro h
    · by_contra! hle
      rw [abs_of_nonpos hle] at h₁ h₂ hpos
      linarith
    · rw [abs_of_pos h] at h₁ h₂
      linarith
  · rcases le_total (σ * (t - a)) 0 with h | h
    · rw [abs_of_nonpos h] at h₁ h₂ ⊢
      exact le_abs.2 (.inr (by linarith))
    · rw [abs_of_nonneg h] at h₁ h₂ ⊢
      exact le_abs.2 (.inl (by linarith))

theorem IsClockwiseArc.unique {b' : ℝ} (h : IsClockwiseArc L i a b)
    (h' : IsClockwiseArc L i a b') : b = b' := by
  rcases lt_trichotomy b b' with hb | hb | hb
  · exact absurd h.right_eq (h'.neg b ⟨h.lt, hb⟩).ne
  · exact hb
  · exact absurd h'.right_eq (h.neg b' ⟨h'.lt, hb⟩).ne

theorem IsClockwiseArc.lt_of_lt {a' b' : ℝ} (h : IsClockwiseArc L i a b)
    (h' : IsClockwiseArc L i a' b') (ha : a < a') : b < a' := by
  rcases lt_trichotomy b a' with hb | hb | hb
  · exact hb
  · exact absurd (hb ▸ h.right_slope) h'.left_slope.not_gt
  · exact absurd h'.left_eq (h.neg a' ⟨ha, hb⟩).ne

/-- A centred link has only finitely many clockwise arcs in a period. -/
theorem finite_arcs (hc : L.IsCentred) (i : Fin L.numComponents) (t₀ : ℝ) :
    (arcs L i t₀).Finite := by
  set Z := {t | t ∈ Icc t₀ (t₀ + 1) ∧ L.turn i t = 0} with hZ
  have hK : IsCompact Z :=
    isCompact_Icc.inter_right (isClosed_eq (L.continuous_turn i) continuous_const)
  have hdisc : IsDiscrete Z := isDiscrete_iff_nhdsNE.2 fun a ha => inf_principal_eq_bot.2
    (((L.hasDerivAt_turn i a).eventually_ne (hc.simple_zero i a ha.2)).mono
      fun t ht h => ht h.2)
  have hfin : Z.Finite := hK.finite hdisc
  refine (hfin.prod hfin).subset fun x ⟨h, h₁, h₂⟩ => ⟨⟨⟨h₁.le, ?_⟩, h.left_eq⟩,
    ⟨⟨?_, h₂.le⟩, h.right_eq⟩⟩ <;> linarith [h.lt]

/-- Every clockwise parameter lies on an arc of the period, up to whole turns. -/
theorem exists_mem_arcs (hc : L.IsCentred) {t₀ t : ℝ} (h₀ : 0 < L.turn i t₀)
    (ht : L.turn i t ≤ 0) : ∃ x ∈ arcs L i t₀, ∃ k : ℤ, t - k ∈ Icc x.1 x.2 := by
  set y := t - ⌊t - t₀⌋ with hy
  have hy₀ : t₀ ≤ y := by linarith [Int.floor_le (t - t₀)]
  have hy₁ : y < t₀ + 1 := by linarith [Int.lt_floor_add_one (t - t₀)]
  have hfy : L.turn i y ≤ 0 := by
    rw [← L.turn_add_int i y ⌊t - t₀⌋, hy, sub_add_cancel]
    exact ht
  have hf₁ : 0 < L.turn i (t₀ + 1) := by
    rw [L.turn_periodic i t₀]
    exact h₀
  have hty : t₀ < y := hy₀.lt_of_ne fun e => by rw [← e] at hfy; linarith
  set S := Icc t₀ y ∩ {x | 0 < L.turn i x}
  have hS : t₀ ∈ S := ⟨left_mem_Icc.2 hy₀, h₀⟩
  have hSb : BddAbove S := ⟨y, fun x hx => hx.1.2⟩
  set a := sSup S
  have hat₀ : t₀ ≤ a := le_csSup hSb hS
  have hay : a ≤ y := csSup_le ⟨t₀, hS⟩ fun x hx => hx.1.2
  have hafter : ∀ x ∈ Ioc a y, L.turn i x ≤ 0 := fun x hx => not_lt.1 fun h =>
    (le_csSup hSb ⟨⟨hat₀.trans hx.1.le, hx.2⟩, h⟩).not_gt hx.1
  have hfa : L.turn i a = 0 := by
    have h₁ : 0 ≤ L.turn i a := closure_minimal
      (fun x hx => le_of_lt (show 0 < L.turn i x from hx.2))
          (isClosed_le continuous_const (L.continuous_turn i))
      (csSup_mem_closure ⟨t₀, hS⟩ hSb)
    refine le_antisymm ?_ h₁
    rcases hay.eq_or_lt with e | e
    · exact e ▸ hfy
    · exact (isClosed_le (L.continuous_turn i) continuous_const).closure_subset_iff.2
        (fun x hx => hafter x hx) (closure_Ioc e.ne ▸ left_mem_Icc.2 hay)
  have ha0 : t₀ < a := hat₀.lt_of_ne fun e => by rw [← e] at hfa; linarith
  obtain ⟨δ, hδ, hnear⟩ := exists_forall_turn_near hc hfa
  set σ := planeCross (L.shadow i a) (deriv (deriv (L.shadow i)) a)
  have hσ : σ < 0 := (hc.simple_zero i a hfa).lt_of_le <| not_lt.1 fun hσ => by
    obtain ⟨x, hxS, hx⟩ := exists_lt_of_lt_csSup ⟨t₀, hS⟩ (sub_lt_self a hδ)
    have hxa : x < a := (le_csSup hSb hxS).lt_of_ne fun e => by
      rw [show x = a from e] at hxS
      linarith [show 0 < L.turn i a from hxS.2]
    have := ((hnear x (by rw [abs_of_neg (sub_neg.2 hxa)]; linarith) (sub_neg.2 hxa).ne).1).1 hxS.2
    nlinarith
  have hright : ∀ x ∈ Ioc a (a + δ), L.turn i x < 0 := fun x hx => by
    obtain ⟨h₁, h₂⟩ := hnear x (by rw [abs_of_pos (sub_pos.2 hx.1)]; linarith [hx.2])
      (sub_pos.2 hx.1).ne'
    refine lt_of_le_of_ne (not_lt.1 fun h => by nlinarith [h₁.1 h, hx.1]) fun h => ?_
    rw [h, abs_zero] at h₂
    nlinarith [abs_pos.2 hσ.ne, abs_pos.2 (sub_pos.2 hx.1).ne']
  set T := Icc a (t₀ + 1) ∩ {x | a < x ∧ 0 ≤ L.turn i x}
  have hT : t₀ + 1 ∈ T := ⟨⟨by linarith, le_rfl⟩, by linarith, hf₁.le⟩
  have hTb : BddBelow T := ⟨a, fun x hx => hx.1.1⟩
  have hTc : IsClosed T := by
    have : T = Icc (a + δ) (t₀ + 1) ∩ {x | 0 ≤ L.turn i x} := by
      ext x
      constructor
      · exact fun ⟨hx, hax, hf⟩ => ⟨⟨le_of_lt (not_le.1 fun h =>
          (hright x ⟨hax, h⟩).not_ge hf), hx.2⟩, hf⟩
      · exact fun ⟨hx, hf⟩ => ⟨⟨by linarith [hx.1], hx.2⟩, by linarith [hx.1], hf⟩
    rw [this]
    exact isClosed_Icc.inter (isClosed_le continuous_const (L.continuous_turn i))
  set b := sInf T
  obtain ⟨⟨-, hb1⟩, hab, hfb'⟩ : b ∈ T := hTc.csInf_mem ⟨_, hT⟩ hTb
  have hneg : ∀ x ∈ Ioo a b, L.turn i x < 0 := fun x hx => not_le.1 fun h =>
    (csInf_le hTb ⟨⟨hx.1.le, hx.2.le.trans hb1⟩, hx.1, h⟩).not_gt hx.2
  have hfb : L.turn i b = 0 := by
    refine le_antisymm ((isClosed_le (L.continuous_turn i) continuous_const).closure_subset_iff.2
      (fun x hx => (hneg x hx).le) (closure_Ioo hab.ne ▸ right_mem_Icc.2 hab.le)) hfb'
  have hb₁ : b < t₀ + 1 := hb1.lt_of_ne fun e => by rw [e] at hfb; linarith
  obtain ⟨η, hη, hnearb⟩ := exists_forall_turn_near hc hfb
  have hσb : 0 < planeCross (L.shadow i b) (deriv (deriv (L.shadow i)) b) :=
    (hc.simple_zero i b hfb).symm.lt_of_le <| not_lt.1 fun hσb => by
      have hx : max a (b - η) < b := max_lt hab (by linarith)
      obtain ⟨x, hx₁, hx₂⟩ := exists_between hx
      have hxa := (le_max_left a (b - η)).trans_lt hx₁
      have hxη := (le_max_right a (b - η)).trans_lt hx₁
      have h := (hnearb x (by rw [abs_of_neg (sub_neg.2 hx₂)]; linarith)
        (sub_neg.2 hx₂).ne).1.2 (mul_pos_of_neg_of_neg hσb (sub_neg.2 hx₂))
      linarith [hneg x ⟨hxa, hx₂⟩]
  refine ⟨(a, b), ⟨⟨hab, hfa, hfb, hneg, hσ, hσb⟩, ha0, hb₁⟩, ⌊t - t₀⌋, hay, ?_⟩
  by_contra! hby
  obtain ⟨x, hx₁, hx₂⟩ := exists_between (lt_min hby (lt_add_of_pos_right b hη))
  have h := (hnearb x (by rw [abs_of_pos (sub_pos.2 hx₁)]; linarith [min_le_right y (b + η)])
    (sub_pos.2 hx₁).ne').1.2 (mul_pos hσb (sub_pos.2 hx₁))
  linarith [hafter x ⟨hab.trans hx₁, hx₂.le.trans (min_le_left _ _)⟩]

/-- Beyond the ends of an arc the shadow turns anticlockwise, and away from them the angular
momentum is at least linear in the step size. -/
theorem IsClockwiseArc.eventually_turn (hc : L.IsCentred) (h : IsClockwiseArc L i a b) :
    ∃ c > 0, ∀ᶠ w in 𝓝[>] (0 : ℝ), (∀ t ∈ Ico (a - w) a, 0 < L.turn i t) ∧
      (∀ t ∈ Ioc b (b + w), 0 < L.turn i t) ∧
      ∀ t ∈ Icc (a - w) (b + w), w / 5 ≤ |t - a| → w / 5 ≤ |t - b| →
        c * w ≤ |L.turn i t| := by
  obtain ⟨δ, hδ, hna⟩ := exists_forall_turn_near hc h.left_eq
  obtain ⟨η, hη, hnb⟩ := exists_forall_turn_near hc h.right_eq
  set α := |planeCross (L.shadow i a) (deriv (deriv (L.shadow i)) a)|
  set β := |planeCross (L.shadow i b) (deriv (deriv (L.shadow i)) b)|
  have hα : 0 < α := abs_pos.2 h.left_slope.ne
  have hβ : 0 < β := abs_pos.2 h.right_slope.ne'
  obtain ⟨ε, hε, hmid⟩ : ∃ ε > 0, ∀ t ∈ Icc (a + δ) (b - η), ε ≤ -L.turn i t :=
    isCompact_Icc.exists_forall_le' (L.continuous_turn i).neg.continuousOn
      fun t ht => neg_pos.2 (h.neg t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  refine ⟨min α β / 10, by positivity, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ),
    nhdsWithin_le_nhds (Iio_mem_nhds hη),
    nhdsWithin_le_nhds (Iio_mem_nhds (show 0 < 10 * ε / min α β by positivity))]
    with w hw hwδ hwη hwε
  simp only [mem_Ioi, mem_Iio] at hw hwδ hwη hwε
  rw [lt_div_iff₀ (lt_min hα hβ)] at hwε
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht hta htb => ?_⟩
  · exact (hna t (by rw [abs_of_neg (sub_neg.2 ht.2)]; linarith [ht.1])
      (sub_neg.2 ht.2).ne).1.2 (mul_pos_of_neg_of_neg h.left_slope (sub_neg.2 ht.2))
  · exact (hnb t (by rw [abs_of_pos (sub_pos.2 ht.1)]; linarith [ht.2])
      (sub_pos.2 ht.1).ne').1.2 (mul_pos h.right_slope (sub_pos.2 ht.1))
  · have ha' : t - a ≠ 0 := fun e => by rw [e, abs_zero] at hta; linarith
    have hb' : t - b ≠ 0 := fun e => by rw [e, abs_zero] at htb; linarith
    rcases le_or_gt |t - a| δ with hd | hd
    · nlinarith [(hna t hd ha').2, min_le_left α β]
    rcases le_or_gt |t - b| η with he | he
    · nlinarith [(hnb t he hb').2, min_le_right α β]
    have h₁ : a + δ ≤ t := by
      rcases lt_abs.1 hd with h' | h' <;> linarith [ht.1]
    have h₂ : t ≤ b - η := by
      rcases lt_abs.1 he with h' | h' <;> linarith [ht.2]
    exact le_abs.2 (.inr (by linarith [hmid t ⟨h₁, h₂⟩]))

/-- Seen from a point at two to four steps from an end of an arc, the shadow within one step of
the end stays on one side. -/
theorem eventually_ahead {m M : ℝ} (hB : Bounds L m M) (ha : L.turn i a = 0)
    (hσ : planeCross (L.shadow i a) (deriv (deriv (L.shadow i)) a) ≠ 0) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ T, 2 * w ≤ |T - a| → |T - a| ≤ 4 * w → ∀ x, |x - a| ≤ w →
      planeCross (L.shadow i a) (deriv (deriv (L.shadow i)) a) *
        planeCross (L.shadow i T) (L.shadow i x) < 0 := by
  set σ := planeCross (L.shadow i a) (deriv (deriv (L.shadow i)) a) with hσdef
  have hσ0 : 0 < |σ| := abs_pos.2 hσ
  set ε := |σ| / 30 with hε'
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_abs_turn_sub_le ha hε)
  have hM := hB.pos'
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show 0 < δ / 5 by positivity)),
    nhdsWithin_le_nhds (Iio_mem_nhds (show 0 < ε / (50 * M ^ 2) by positivity))]
    with w hw hwδ hwε T hT₁ hT₂ x hx
  simp only [mem_Ioi, mem_Iio] at hw hwδ hwε
  rw [lt_div_iff₀ (by positivity)] at hwε
  have hφ : ∀ y ∈ uIcc T x, HasDerivWithinAt
      (fun y => planeCross (L.shadow i T) (L.shadow i y) - σ / 2 * (y - a) ^ 2)
      (planeCross (L.shadow i T) (deriv (L.shadow i) y) - σ * (y - a)) (uIcc T x) y :=
    fun y _ => ((hasDerivAt_planeCross_const _ i y).sub
      ((((hasDerivAt_id y).sub_const a).pow 2).const_mul (σ / 2))).congr_deriv
      (by simp; ring) |>.hasDerivWithinAt
  have hbound : ∀ y ∈ uIcc T x,
      ‖planeCross (L.shadow i T) (deriv (L.shadow i) y) - σ * (y - a)‖ ≤ 5 * ε * w := by
    intro y hy
    obtain ⟨hy₁, hy₂⟩ := hy
    have hTa := abs_le.1 hT₂
    have hxa := abs_le.1 hx
    have hya : |y - a| ≤ 4 * w := abs_le.2
      ⟨by rcases min_le_iff.1 hy₁ with h | h <;> linarith,
        by rcases le_max_iff.1 hy₂ with h | h <;> linarith⟩
    have hTy : |T - y| ≤ 5 * w := abs_le.2
      ⟨by rcases le_max_iff.1 hy₂ with h | h <;> linarith,
        by rcases min_le_iff.1 hy₁ with h | h <;> linarith⟩
    have h₁ := hB.abs_planeCross_sub_turn_le (i := i) y T
    have h₂ := hball (y := y) (by rw [Real.dist_eq]; linarith)
    rw [← hσdef] at h₂
    have h₃ : 2 * M ^ 2 * |T - y| ^ 2 ≤ ε * w := by
      calc 2 * M ^ 2 * |T - y| ^ 2 ≤ 2 * M ^ 2 * (5 * w) ^ 2 := by gcongr
        _ = w * (50 * M ^ 2) * w := by ring
        _ ≤ ε * w := mul_le_mul_of_nonneg_right hwε.le hw.le
    rw [Real.norm_eq_abs]
    calc _ = |(planeCross (L.shadow i T) (deriv (L.shadow i) y) - L.turn i y) +
          (L.turn i y - σ * (y - a))| := by ring_nf
      _ ≤ ε * w + ε * (4 * w) := (abs_add_le _ _).trans (add_le_add (h₁.trans h₃)
          (h₂.trans (mul_le_mul_of_nonneg_left hya hε.le)))
      _ = _ := by ring
  have hxT : |x - T| ≤ 5 * w := by
    have := abs_sub_le x a T
    rw [abs_sub_comm a T] at this
    linarith
  have hmvt := (convex_uIcc T x).norm_image_sub_le_of_norm_hasDerivWithin_le hφ hbound
    left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, planeCross_self, zero_sub, sub_neg_eq_add] at hmvt
  have hmvt' : |planeCross (L.shadow i T) (L.shadow i x) -
      σ / 2 * ((x - a) ^ 2 - (T - a) ^ 2)| ≤ 25 * ε * w ^ 2 := by
    calc _ = |planeCross (L.shadow i T) (L.shadow i x) - σ / 2 * (x - a) ^ 2 +
          σ / 2 * (T - a) ^ 2| := by ring_nf
      _ ≤ 5 * ε * w * |x - T| := hmvt
      _ ≤ 5 * ε * w * (5 * w) := by gcongr
      _ = _ := by ring
  have hsq : (x - a) ^ 2 - (T - a) ^ 2 ≤ -3 * w ^ 2 := by
    rw [← sq_abs (x - a), ← sq_abs (T - a)]
    nlinarith [abs_nonneg (x - a)]
  obtain ⟨h₁, h₂⟩ := abs_le.1 hmvt'
  rcases lt_or_gt_of_ne hσ with hneg | hpos
  · refine mul_neg_of_neg_of_pos hneg ?_
    rw [hε', abs_of_neg hneg] at h₁
    nlinarith [mul_le_mul_of_nonpos_left hsq (by linarith : σ / 2 ≤ 0),
      mul_neg_of_neg_of_pos hneg (pow_pos hw 2)]
  · refine mul_neg_of_pos_of_neg hpos ?_
    rw [hε', abs_of_pos hpos] at h₂
    nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ σ / 2),
      mul_pos hpos (pow_pos hw 2)]

end Canon.Braiding
