import Canon.Other.Proofs.Lemmas.Braid.Braiding.Local

/-!
# The pushed curves are embedded

Two parameters that are not neighbours never meet during the push: where both profiles are small
the link itself keeps them apart, and otherwise the lifts separate them, because every piece
stands free on its side and ranks are ordered so that no base of a piece lies under the sweep of a
lower one.
-/

noncomputable section

open Set Function Filter

namespace Canon.Braiding

open Link (planeCross)

theorem le_step_sub_step {e x y d : ℝ} (he : 0 < e) (he' : e ≤ 1 / 24) (hd : d ≤ 1 / 32)
    (hxy : x + d ≤ y) (hx : x ≤ 13 / 15) (hy : 7 / 15 ≤ y) : d ≤ step e y - step e x := by
  have ha : step e x ≤ max x e := (monotone_step he (le_max_left x e)).trans_eq
    (step_eq_self he (le_max_right _ _) (max_le (by linarith) (by linarith)))
  have hb : min y (1 - e) ≤ step e y :=
    ((step_eq_self he (le_min (by linarith) (by linarith)) (min_le_right _ _)).symm.trans_le
      (monotone_step he (min_le_left _ _)))
  rcases max_choice x e with h₁ | h₁ <;> rcases min_choice y (1 - e) with h₂ | h₂ <;>
    rw [h₁] at ha <;> rw [h₂] at hb <;> linarith

namespace Cutting

variable {L : Link} {ι : Type} [Fintype ι] {C : Cutting L ι} {e ℓ K ρ c R s : ℝ}
  (h : C.Tuned ρ c R e ℓ K)
include h

theorem Tuned.c_le (i : Fin L.numComponents) : c ≤ R :=
  (h.margins.le_norm_dslope i 0 0 (by simpa using h.margins.ρ_pos.le)).trans
    (h.margins.norm_dslope_le _ _ _)

theorem Tuned.norm_smul_push_le {σ : ℝ} (hσ : 0 ≤ σ) (k : ι) (i : Fin L.numComponents) (t : ℝ) :
    ‖σ • push (C.dir k) (L.shadow i t)‖ ≤ 3 * R * σ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ, mul_comm (3 * R)]
  gcongr
  exact (norm_push_le _ _).trans (by linarith [h.margins.norm_shadow_le i t])

theorem Tuned.le_of_height {σ x : ℝ} {k : ι} (hσ : 0 ≤ σ) (hx : σ * |C.height K k| ≤ x) :
    σ * K ≤ x :=
  (mul_le_mul_of_nonneg_left (h.le_abs_height k) hσ).trans hx

theorem Tuned.light_bounds (hs : s ∈ Icc (0 : ℝ) 1) {i : Fin L.numComponents} {a : ℝ}
    (hsmall : ∀ k, C.comp k = i → C.profile e ℓ k a ≤ e) :
    ‖s • C.shadowPush e ℓ i a‖ ≤ c / 4 ∧ |s * C.lift e ℓ K i a| ≤ c / 4 := by
  have hA := h.toAdmissible
  have hM := h.margins
  have he := hA.e_pos; have hc := hM.c_pos; have hR := hM.one_le
  have hcard : ((Finset.univ.filter (C.comp · = i)).card : ℝ) ≤ Fintype.card ι :=
    Nat.cast_le.2 (Finset.card_le_univ _)
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans ?_
    refine (norm_sum_le_of_le _ fun k hk => (h.norm_smul_push_le (hA.profile_mem k a).1 k i a).trans
      (mul_le_mul_of_nonneg_left (hsmall k (Finset.mem_filter.1 hk).2) (by positivity))).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have := (h.e_bounds (h.c_le i)).2
    have : ((Finset.univ.filter (C.comp · = i)).card : ℝ) * (3 * R * e) ≤
        (Fintype.card ι + 1) * (3 * R * e) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · rw [abs_mul, abs_of_nonneg hs.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      (c / (4 * (Fintype.card ι + 1))) fun k hk => ?_).trans ?_)
    · rw [abs_mul, abs_of_nonneg (hA.profile_mem k a).1, le_div_iff₀ (by positivity)]
      refine le_trans ?_ (h.e_height k).le
      have := hsmall k (Finset.mem_filter.1 hk).2
      nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg (abs_nonneg (C.height K k))
        (by positivity : (0 : ℝ) ≤ 4 * (Fintype.card ι + 1)))]
    · rw [nsmul_eq_mul, mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

/-- A piece with all the weight against a parameter with none to speak of. -/
private theorem Tuned.false_heavy_light {k : ι} {a b σ ε : ℝ} {m : ℤ} {j : Fin L.numComponents}
    {v : ℝ × ℝ} (hσ : 0 ≤ σ) (ha : a - m ∈ Icc (C.lo k - C.w) (C.hi k + C.w))
    (hfar : Far ρ (C.comp k, a) (j, b)) (hv : ‖v‖ ≤ c / 4) (hε : |ε| ≤ c / 4)
    (e₁ : L.shadow (C.comp k) a + σ • push (C.dir k) (L.shadow (C.comp k) a) = L.shadow j b + v)
    (e₂ : L.curve (C.comp k) a 2 + σ * C.height K k = L.curve j b 2 + ε) : False := by
  have hM := h.margins
  have hc := hM.c_pos; have hR := hM.one_le
  have hcR := h.c_le j
  obtain ⟨-, hK, -, -, -⟩ := h.K_bounds
  have hz : σ * C.height K k = L.curve j b 2 - L.curve (C.comp k) a 2 + ε := by linarith
  have hza := abs_le.1 (hM.abs_curve_le (C.comp k) a)
  have hzb := abs_le.1 (hM.abs_curve_le j b)
  have hε' := abs_le.1 hε
  have hσK : σ * K ≤ 3 * R := h.le_of_height hσ (k := k) (by
    rw [← abs_of_nonneg hσ, ← abs_mul, hz, abs_le]
    constructor <;> linarith)
  have hnear : ‖L.shadow (C.comp k) a - L.shadow j b‖ < c := by
    rw [show L.shadow (C.comp k) a - L.shadow j b = v - σ • push (C.dir k) (L.shadow (C.comp k) a)
      by rw [sub_eq_sub_iff_add_eq_add, e₁, add_comm]]
    refine (norm_sub_le _ _).trans_lt ?_
    have := h.norm_smul_push_le hσ k (C.comp k) a
    have : 3 * R * σ < 3 * c / 4 := by
      refine lt_of_mul_lt_mul_right (a := K) ?_ (by linarith [h.one_lt])
      nlinarith
    linarith
  have hf : Far ρ (C.comp k, a - m) (j, b) := by
    simpa [sub_eq_add_neg] using hfar.add_int (-m) 0
  have hle := hM.le_free k _ ha (j, b) hf (by rwa [shadow_sub_int])
  rw [show L.curve (C.comp k) (a - m) = L.curve (C.comp k) a by
    simpa [sub_eq_add_neg] using L.curve_add_int (C.comp k) a (-m)] at hle
  have h1 : C.side k * (L.curve (C.comp k) a 2 - L.curve j b 2) =
      -(σ * |C.height K k|) + C.side k * ε := by
    rw [← h.side_mul_height k]
    linear_combination C.side k * e₂
  have h2 : C.side k * ε ≤ c / 4 := (le_abs_self _).trans (by rwa [abs_mul, abs_side, one_mul])
  have h3 : 0 ≤ σ * |C.height K k| := by positivity
  linarith

/-- Two pieces on opposite sides. -/
private theorem Tuned.false_opposite {j k : ι} {a b x y : ℝ} {m : ℤ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a - m ∈ Icc (C.lo j - C.w) (C.hi j + C.w))
    (hfar : Far ρ (C.comp j, a) (C.comp k, b)) (hside : C.over j ≠ C.over k)
    (e₁ : L.shadow (C.comp j) a + x • push (C.dir j) (L.shadow (C.comp j) a) =
      L.shadow (C.comp k) b + y • push (C.dir k) (L.shadow (C.comp k) b))
    (e₂ : L.curve (C.comp j) a 2 + x * C.height K j =
      L.curve (C.comp k) b 2 + y * C.height K k) : False := by
  have hM := h.margins
  have hc := hM.c_pos; have hR := hM.one_le
  obtain ⟨-, hK, -, -, -⟩ := h.K_bounds
  have hs : C.side k = -C.side j := by
    unfold side
    revert hside
    cases C.over j <;> cases C.over k <;> simp
  have h1 : C.side j * (L.curve (C.comp j) a 2 - L.curve (C.comp k) b 2) =
      -(x * |C.height K j| + y * |C.height K k|) := by
    rw [← h.side_mul_height j, ← h.side_mul_height k, hs]
    linear_combination C.side j * e₂
  have hsum : x * |C.height K j| + y * |C.height K k| ≤ 2 * R := by
    have : |C.side j * (L.curve (C.comp j) a 2 - L.curve (C.comp k) b 2)| ≤ 2 * R := by
      rw [abs_mul, abs_side, one_mul]
      exact (abs_sub _ _).trans (by
        linarith [hM.abs_curve_le (C.comp j) a, hM.abs_curve_le (C.comp k) b])
    rw [h1, abs_neg] at this
    exact (le_abs_self _).trans this
  have hpx : 0 ≤ x * |C.height K j| := by positivity
  have hpy : 0 ≤ y * |C.height K k| := by positivity
  have hxy : x * K + y * K ≤ 2 * R :=
    le_trans (add_le_add (h.le_of_height hx le_rfl) (h.le_of_height hy le_rfl)) hsum
  have hnear : ‖L.shadow (C.comp j) a - L.shadow (C.comp k) b‖ < c := by
    rw [show L.shadow (C.comp j) a - L.shadow (C.comp k) b =
      y • push (C.dir k) (L.shadow (C.comp k) b) - x • push (C.dir j) (L.shadow (C.comp j) a)
      by rw [sub_eq_sub_iff_add_eq_add, e₁, add_comm]]
    refine ((norm_sub_le _ _).trans (add_le_add (h.norm_smul_push_le hy _ _ _)
      (h.norm_smul_push_le hx _ _ _))).trans_lt ?_
    refine lt_of_mul_lt_mul_right (a := K) ?_ (by linarith [h.one_lt])
    nlinarith
  have hf : Far ρ (C.comp j, a - m) (C.comp k, b) := by
    simpa [sub_eq_add_neg] using hfar.add_int (-m) 0
  have hle := hM.le_free j _ ha (C.comp k, b) hf (by rwa [shadow_sub_int])
  rw [show L.curve (C.comp j) (a - m) = L.curve (C.comp j) a by
    simpa [sub_eq_add_neg] using L.curve_add_int (C.comp j) a (-m)] at hle
  linarith

/-- Two pieces on one side, the first of lower rank. -/
private theorem Tuned.false_sameSide {j k : ι} {a b x y : ℝ} {m n : ℤ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : 0 ≤ y)
    (ha : a - m ∈ Ioo (C.lo j - 3 * C.w / 4) (C.hi j + 3 * C.w / 4))
    (hb : b - n ∈ Ioo (C.lo k - 3 * C.w / 4) (C.hi k + 3 * C.w / 4))
    (hfar : Far ρ (C.comp j, a) (C.comp k, b))
    (hside : C.over j = C.over k) (hr : C.rank j < C.rank k)
    (e₁ : L.shadow (C.comp j) a + x • push (C.dir j) (L.shadow (C.comp j) a) =
      L.shadow (C.comp k) b + y • push (C.dir k) (L.shadow (C.comp k) b))
    (e₂ : L.curve (C.comp j) a 2 + x * C.height K j =
      L.curve (C.comp k) b 2 + y * C.height K k) : False := by
  have hM := h.margins
  have hc := hM.c_pos; have hR := hM.one_le; have hw := C.w_pos; have hρ := hM.ρ_pos
  have hK0 : 0 < K := zero_lt_one.trans h.one_lt
  obtain ⟨-, hK, hK3, -, -⟩ := h.K_bounds
  have hyK : y * K ≤ 3 * R := by
    have h1 : y * |C.height K k| ≤ 2 * R + |C.height K j| := by
      rw [← abs_of_nonneg hy, ← abs_mul,
        show y * C.height K k = L.curve (C.comp j) a 2 - L.curve (C.comp k) b 2 + x * C.height K j
        by linarith]
      refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by
        linarith [hM.abs_curve_le (C.comp j) a, hM.abs_curve_le (C.comp k) b])) ?_)
      rw [abs_mul, abs_of_nonneg hx.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hx.2
    have h2 : y * K * |C.height K j| ≤ 2 * R + |C.height K j| := le_trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.mul_abs_height_le hr) hy) h1
    have h3 : 1 ≤ |C.height K j| := h.one_lt.le.trans (h.le_abs_height j)
    nlinarith [mul_nonneg hy hK0.le]
  have hsmall : ‖y • push (C.dir k) (L.shadow (C.comp k) b)‖ * K ≤ 9 * R ^ 2 :=
    (mul_le_mul_of_nonneg_right (h.norm_smul_push_le hy _ _ _) hK0.le).trans (by nlinarith)
  have haw : a - m ∈ Icc (C.lo j - C.w) (C.hi j + C.w) :=
    ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hbw : b - n ∈ Icc (C.lo k - C.w) (C.hi k + C.w) :=
    ⟨by linarith [hb.1], by linarith [hb.2]⟩
  by_cases hnear : C.comp j = C.comp k → ∀ q : ℤ, C.w / 4 ≤ |a - m - (b - n) - q|
  · have := hM.le_order j k hside hr _ haw _ hbw hnear x hx
    rw [shadow_sub_int, shadow_sub_int, e₁, sub_add_cancel_left, norm_neg] at this
    nlinarith
  -- otherwise both lie near the common end of two consecutive pieces
  push Not at hnear
  obtain ⟨hcomp, q, hq⟩ := hnear
  obtain ⟨hq1, hq2⟩ := abs_lt.1 hq
  have hne : j ≠ k := fun e => absurd (congrArg C.rank e) hr.ne
  have := C.long j; have := C.long k
  set α := a - m
  set β := b - n + q with hβ
  have hαk : α + ((-q : ℤ) : ℝ) ∈ Icc (C.lo k - C.w) (C.hi k + C.w) := by
    push_cast
    constructor <;> linarith [hb.1, hb.2]
  have hβj : β ∈ Icc (C.lo j - C.w) (C.hi j + C.w) := by
    constructor <;> linarith [ha.1, ha.2, hβ]
  obtain ⟨hq0, hα⟩ := C.overlap j k hne hcomp α (-q) haw hαk
  obtain rfl : q = 0 := by omega
  obtain ⟨-, hβ'⟩ := C.overlap j k hne hcomp β 0 hβj
    (by simpa [hβ] using hbw)
  have hq' : L.shadow (C.comp k) β = L.shadow (C.comp k) b := by
    simp [hβ, shadow_sub_int]
  have hcross : |planeCross (C.dir j) (L.shadow (C.comp k) β - L.shadow (C.comp k) α)| * K ≤
      18 * R ^ 3 := by
    have h1 : L.shadow (C.comp k) b - L.shadow (C.comp k) a =
        x • push (C.dir j) (L.shadow (C.comp k) a) -
          y • push (C.dir k) (L.shadow (C.comp k) b) := by
      rw [hcomp] at e₁
      rw [sub_eq_sub_iff_add_eq_add, ← e₁, add_comm]
    have h2 : planeCross (C.dir j) (L.shadow (C.comp k) b - L.shadow (C.comp k) a) =
        planeCross (C.dir j) (-(y • push (C.dir k) (L.shadow (C.comp k) b))) := by
      rw [h1, sub_eq_add_neg, planeCross_add_right, planeCross_smul_right,
        planeCross_comm (C.dir j) (push _ _), planeCross_push_self]
      ring
    rw [hq', show L.shadow (C.comp k) α = L.shadow (C.comp k) a from shadow_sub_int _ _ _ _, h2]
    refine (mul_le_mul_of_nonneg_right (abs_planeCross_le _ _) hK0.le).trans ?_
    rw [norm_neg, mul_assoc]
    calc 2 * ‖C.dir j‖ * (‖y • push (C.dir k) (L.shadow (C.comp k) b)‖ * K)
        ≤ 2 * R * (9 * R ^ 2) := by
          gcongr
          exact hM.norm_dir_le j
      _ = 18 * R ^ 3 := by ring
  have hdist : ρ ≤ |β - α| := by
    have := hfar hcomp (m - n)
    rw [abs_sub_comm]
    convert this using 2
    simp [α, hβ]
    ring
  have key : c ≤ |planeCross (C.dir j) (dslope (L.shadow (C.comp k)) α β)| := by
    rcases hα with ⟨e, hα⟩ | ⟨e, hα⟩ <;> rcases hβ' with ⟨e', hβ'⟩ | ⟨e', hβ'⟩
    · obtain ⟨-, hneg⟩ := C.turn_neg_of_join hcomp e
      have := hM.le_join_hi j hneg α (mem_Icc.2 (by constructor <;> linarith [abs_le.1 hα]))
        β (mem_Icc.2 (by constructor <;> linarith [abs_le.1 hβ']))
      rwa [hcomp] at this
    · linarith
    · linarith
    · obtain ⟨hneg, -⟩ := C.turn_neg_of_join hcomp.symm e
      have := hM.le_join_lo j hneg α (mem_Icc.2 (by constructor <;> linarith [abs_le.1 hα]))
        β (mem_Icc.2 (by constructor <;> linarith [abs_le.1 hβ']))
      rwa [hcomp] at this
  have hne' : β ≠ α := fun e => by simp [e] at hdist; linarith
  have h3 : L.shadow (C.comp k) β - L.shadow (C.comp k) α =
      (β - α) • dslope (L.shadow (C.comp k)) α β := (sub_smul_dslope _ _ _).symm
  rw [h3, planeCross_smul_right, abs_mul] at hcross
  nlinarith [mul_le_mul hdist key hc.le (abs_nonneg _)]

/-- Where the component at right angles to the direction comes back, the profile has moved. -/
private theorem Tuned.le_abs_bump_sub {k : ι} {a b : ℝ}
    (ha : a ∈ Icc (C.lo k - C.w) (C.hi k + C.w)) (hb : b ∈ Icc (C.lo k - C.w) (C.hi k + C.w))
    (hab : a + ρ ≤ b) (hg : planeCross (C.dir k) (L.shadow (C.comp k) a) =
      planeCross (C.dir k) (L.shadow (C.comp k) b)) :
    ρ / C.w ≤ |C.bump e ℓ k b - C.bump e ℓ k a| := by
  have hA := h.toAdmissible
  have hM := h.margins
  have hw := C.w_pos; have hc := hM.c_pos; have := C.long k
  have hd : ρ / C.w ≤ 1 / 32 := by
    rw [div_le_iff₀ hw]
    linarith [hM.ρ_le]
  have hlt : a < b := by linarith [hM.ρ_pos]
  obtain ⟨ξ, hξ, h0⟩ := exists_hasDerivAt_eq_zero hlt
    (((continuous_const.mul (L.contDiff_shadow_infty _).continuous.snd).sub
      (continuous_const.mul (L.contDiff_shadow_infty _).continuous.fst)).continuousOn)
    hg fun x _ => hasDerivAt_planeCross (differentiable_shadow L _ x).hasDerivAt _
  have hξw : ξ ∈ Icc (C.lo k - C.w) (C.hi k + C.w) :=
    ⟨by linarith [ha.1, hξ.1], by linarith [hb.2, hξ.2]⟩
  by_cases hlo : L.turn (C.comp k) (C.lo k) = 0 ∧ |ξ - C.lo k| < C.w / 5
  · obtain ⟨hz, hn⟩ := hlo
    obtain ⟨hn1, hn2⟩ := abs_lt.1 hn
    have hga := hM.le_ahead_lo k a ⟨ha.1, by linarith [hξ.1]⟩
    have hbhi : b < C.hi k - C.w / 2 := by
      by_contra hb'
      have := hM.le_ahead_hi k b ⟨by linarith, hb.2⟩
      rw [planeCross_comm, ← hg] at this
      linarith
    rw [hA.bump_eq_rise hbhi.le, hA.bump_eq_rise (t := a) (by linarith [hξ.1])]
    refine le_trans ?_ (le_abs_self _)
    simp only [rise, lenLo, shiftLo, hz, if_true]
    refine le_step_sub_step hA.e_pos hA.e_le hd ?_ ?_ ?_
    · rw [show (a - C.lo k) / C.w + 2 / 3 + ρ / C.w = (a + ρ - C.lo k) / C.w + 2 / 3 by ring]
      gcongr
    · have : (a - C.lo k) / C.w ≤ 1 / 5 := by
        rw [div_le_iff₀ hw]; linarith [hξ.1]
      linarith
    · have : -(1 / 5) ≤ (b - C.lo k) / C.w := by
        rw [le_div_iff₀ hw]; linarith [hξ.2]
      linarith
  by_cases hhi : L.turn (C.comp k) (C.hi k) = 0 ∧ |ξ - C.hi k| < C.w / 5
  · obtain ⟨hz, hn⟩ := hhi
    obtain ⟨hn1, hn2⟩ := abs_lt.1 hn
    have hgb := hM.le_ahead_hi k b ⟨by linarith [hξ.2], hb.2⟩
    have halo : C.lo k + C.w / 2 < a := by
      by_contra ha'
      have := hM.le_ahead_lo k a ⟨ha.1, by linarith⟩
      rw [planeCross_comm, ← hg] at hgb
      linarith
    rw [hA.bump_eq_fall halo.le, hA.bump_eq_fall (t := b) (by linarith [hξ.2]), abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    simp only [fall, lenHi, shiftHi, hz, if_true]
    refine le_step_sub_step hA.e_pos hA.e_le hd ?_ ?_ ?_
    · rw [show (C.hi k - b) / C.w + 2 / 3 + ρ / C.w = (C.hi k - (b - ρ)) / C.w + 2 / 3 by ring]
      gcongr
      linarith
    · have : (C.hi k - b) / C.w ≤ 1 / 5 := by
        rw [div_le_iff₀ hw]; linarith [hξ.2]
      linarith
    · have : -(1 / 5) ≤ (C.hi k - a) / C.w := by
        rw [le_div_iff₀ hw]; linarith [hξ.1]
      linarith
  exact absurd h0 (C.cross_ne k ξ hξw (fun hl => not_lt.1 fun hn => hlo ⟨hl, hn⟩)
    fun hl => not_lt.1 fun hn => hhi ⟨hl, hn⟩)

/-- One piece at both parameters. -/
private theorem Tuned.false_samePiece (hs : s ∈ Icc (0 : ℝ) 1) {k : ι} {a b : ℝ}
    (ha : a ∈ Icc (C.lo k - C.w) (C.hi k + C.w)) (hb : b ∈ Icc (C.lo k - C.w) (C.hi k + C.w))
    (hfar : Far ρ (C.comp k, a) (C.comp k, b))
    (e₁ : L.shadow (C.comp k) a + (s * C.bump e ℓ k a) • push (C.dir k) (L.shadow (C.comp k) a) =
      L.shadow (C.comp k) b + (s * C.bump e ℓ k b) • push (C.dir k) (L.shadow (C.comp k) b))
    (e₂ : L.curve (C.comp k) a 2 + s * C.bump e ℓ k a * C.height K k =
      L.curve (C.comp k) b 2 + s * C.bump e ℓ k b * C.height K k) : False := by
  have hA := h.toAdmissible
  have hM := h.margins
  have hc := hM.c_pos; have hR := hM.one_le; have hw := C.w_pos; have hρ := hM.ρ_pos
  have hK0 : 0 < K := zero_lt_one.trans h.one_lt
  obtain ⟨-, -, -, hK4, -⟩ := h.K_bounds
  have hg : planeCross (C.dir k) (L.shadow (C.comp k) a) =
      planeCross (C.dir k) (L.shadow (C.comp k) b) := by
    have := congrArg (fun v => planeCross v (C.dir k)) e₁
    simp only [planeCross_pushed_self] at this
    rw [planeCross_comm, this, ← planeCross_comm]
  have hd : ρ / C.w ≤ |C.bump e ℓ k a - C.bump e ℓ k b| := by
    have hdist : ρ ≤ |a - b| := by simpa using hfar rfl 0
    rcases le_abs.1 hdist with h1 | h1
    · exact h.le_abs_bump_sub hb ha (by linarith) hg.symm
    · rw [abs_sub_comm]
      exact h.le_abs_bump_sub ha hb (by linarith) hg
  have hsd : s * (ρ / C.w) * K ≤ 2 * R := by
    have h1 : s * |C.bump e ℓ k a - C.bump e ℓ k b| * |C.height K k| ≤ 2 * R := by
      rw [← abs_of_nonneg hs.1, ← abs_mul, ← abs_mul,
        show s * (C.bump e ℓ k a - C.bump e ℓ k b) * C.height K k =
          L.curve (C.comp k) b 2 - L.curve (C.comp k) a 2 by linarith]
      exact (abs_sub _ _).trans (by
        linarith [hM.abs_curve_le (C.comp k) a, hM.abs_curve_le (C.comp k) b])
    refine le_trans ?_ h1
    gcongr
    · exact mul_nonneg hs.1 (abs_nonneg _)
    · exact hs.1
    · exact h.le_abs_height k
  have hnear : ‖L.shadow (C.comp k) a - L.shadow (C.comp k) b‖ < c := by
    rw [show L.shadow (C.comp k) a - L.shadow (C.comp k) b =
        (s * C.bump e ℓ k b) • push (C.dir k) (L.shadow (C.comp k) b) -
          (s * C.bump e ℓ k a) • push (C.dir k) (L.shadow (C.comp k) a)
      by rw [sub_eq_sub_iff_add_eq_add, e₁, add_comm]]
    refine ((norm_sub_le _ _).trans (add_le_add
      (h.norm_smul_push_le (mul_nonneg hs.1 (hA.bump_mem k b).1) _ _ _)
      (h.norm_smul_push_le (mul_nonneg hs.1 (hA.bump_mem k a).1) _ _ _))).trans_lt ?_
    have h2 : 3 * R * (s * C.bump e ℓ k b) + 3 * R * (s * C.bump e ℓ k a) ≤ 6 * R * s := by
      nlinarith [mul_le_mul_of_nonneg_left (hA.bump_mem k b).2 hs.1,
        mul_le_mul_of_nonneg_left (hA.bump_mem k a).2 hs.1]
    refine h2.trans_lt (lt_of_mul_lt_mul_right (a := ρ * K) ?_ (by positivity))
    have h3 : s * ρ * K ≤ 2 * R * C.w := by
      rw [show s * (ρ / C.w) * K = s * ρ * K / C.w by ring, div_le_iff₀ hw] at hsd
      exact hsd
    nlinarith
  have h1 := hM.le_free k a ha (C.comp k, b) hfar hnear
  have h2 := hM.le_free k b hb (C.comp k, a) hfar.symm (by rwa [norm_sub_rev])
  linarith

omit h in
theorem shadowPush_eq {i : Fin L.numComponents} {a : ℝ} {k : ι} (hk : C.comp k = i)
    (hone : ∀ l, C.comp l = i → l ≠ k → C.profile e ℓ l a = 0) :
    C.shadowPush e ℓ i a = C.profile e ℓ k a • push (C.dir k) (L.shadow i a) ∧
      C.lift e ℓ K i a = C.profile e ℓ k a * C.height K k := by
  constructor <;> refine Finset.sum_eq_single_of_mem k (by simp [hk]) fun l hl hlk => ?_ <;>
    simp [hone l (Finset.mem_filter.1 hl).2 hlk]

/-- A parameter has small profiles only, or the weight of one piece only. -/
theorem Tuned.light_or_heavy (i : Fin L.numComponents) (a : ℝ) :
    (∀ k, C.comp k = i → C.profile e ℓ k a ≤ e) ∨
      ∃ k, C.comp k = i ∧
        (∃ m : ℤ, a - m ∈ Ioo (C.lo k - 3 * C.w / 4) (C.hi k + 3 * C.w / 4)) ∧
        ∀ l, C.comp l = i → l ≠ k → C.profile e ℓ l a = 0 := by
  have hA := h.toAdmissible
  rcases hA.active_cases i (a := a) (b := a) (by simpa using by linarith [C.w_pos]) with
    hnone | ⟨k, hk, -, hone⟩ | ⟨j, k, hj, hk, hjk, ⟨m, hm, -⟩, hjne, hkne, hone⟩
  · exact Or.inl fun k hk => (hnone k hk).1 ▸ hA.e_pos.le
  · by_cases h0 : C.profile e ℓ k a = 0
    · refine Or.inl fun l hl => ?_
      rcases eq_or_ne l k with rfl | hlk
      exacts [h0 ▸ hA.e_pos.le, (hone l hl hlk).1 ▸ hA.e_pos.le]
    · exact Or.inr ⟨k, hk, hA.exists_of_profile_ne_zero h0, fun l hl hlk => (hone l hl hlk).1⟩
  · refine Or.inl fun l hl => ?_
    rcases eq_or_ne l j with rfl | hlj
    · exact hA.fall_le_of_rise_ne_zero (hj.trans hk.symm) hjk hm (hkne.elim id id)
    rcases eq_or_ne l k with rfl | hlk
    · exact hA.rise_le_of_fall_ne_zero (hj.trans hk.symm) hjk hm (hjne.elim id id)
    · exact (hone l hl hlj hlk).1 ▸ hA.e_pos.le

private theorem Tuned.false_of_far (hs : s ∈ Icc (0 : ℝ) 1) {i j : Fin L.numComponents}
    {a b : ℝ} (hfar : Far ρ (i, a) (j, b))
    (e₁ : C.movedShadow e ℓ s i a = C.movedShadow e ℓ s j b)
    (e₂ : C.movedHeight e ℓ K s i a = C.movedHeight e ℓ K s j b) : False := by
  have hA := h.toAdmissible
  have hM := h.margins
  have hc := hM.c_pos
  simp only [movedShadow] at e₁
  simp only [movedHeight] at e₂
  have hnn : ∀ k x, s * C.profile e ℓ k x ∈ Icc (0 : ℝ) 1 := fun k x =>
    ⟨mul_nonneg hs.1 (hA.profile_mem k x).1,
      mul_le_one₀ hs.2 (hA.profile_mem k x).1 (hA.profile_mem k x).2⟩
  rcases h.light_or_heavy i a with hi | ⟨k, rfl, ⟨m, hm⟩, honei⟩ <;>
    rcases h.light_or_heavy j b with hj | ⟨k', rfl, ⟨n, hn⟩, honej⟩
  · obtain ⟨hi1, hi2⟩ := h.light_bounds hs hi
    obtain ⟨hj1, hj2⟩ := h.light_bounds hs hj
    rcases hM.le_far (i, a) (j, b) hfar with hle | hle <;> dsimp only at hle
    · rw [show L.shadow i a - L.shadow j b = s • C.shadowPush e ℓ j b - s • C.shadowPush e ℓ i a
        by rw [sub_eq_sub_iff_add_eq_add, e₁, add_comm]] at hle
      linarith [norm_sub_le (s • C.shadowPush e ℓ j b) (s • C.shadowPush e ℓ i a)]
    · rw [show L.curve i a 2 - L.curve j b 2 = s * C.lift e ℓ K j b - s * C.lift e ℓ K i a
        by linarith] at hle
      linarith [abs_sub (s * C.lift e ℓ K j b) (s * C.lift e ℓ K i a)]
  · obtain ⟨hi1, hi2⟩ := h.light_bounds hs hi
    obtain ⟨q₁, q₂⟩ := shadowPush_eq (K := K) rfl honej
    rw [q₁, smul_smul] at e₁
    rw [q₂, ← mul_assoc] at e₂
    exact h.false_heavy_light (hnn k' b).1
      ⟨by linarith [hn.1, C.w_pos], by linarith [hn.2, C.w_pos]⟩ hfar.symm hi1 hi2 e₁.symm e₂.symm
  · obtain ⟨hj1, hj2⟩ := h.light_bounds hs hj
    obtain ⟨q₁, q₂⟩ := shadowPush_eq (K := K) rfl honei
    rw [q₁, smul_smul] at e₁
    rw [q₂, ← mul_assoc] at e₂
    exact h.false_heavy_light (hnn k a).1
      ⟨by linarith [hm.1, C.w_pos], by linarith [hm.2, C.w_pos]⟩ hfar hj1 hj2 e₁ e₂
  · obtain ⟨p₁, p₂⟩ := shadowPush_eq (K := K) rfl honei
    obtain ⟨q₁, q₂⟩ := shadowPush_eq (K := K) rfl honej
    rw [p₁, q₁, smul_smul, smul_smul] at e₁
    rw [p₂, q₂, ← mul_assoc, ← mul_assoc] at e₂
    rcases eq_or_ne k k' with rfl | hne
    · have hma : a - m ∈ Icc (C.lo k - C.w) (C.hi k + C.w) :=
        ⟨by linarith [hm.1, C.w_pos], by linarith [hm.2, C.w_pos]⟩
      have hnb : b - n ∈ Icc (C.lo k - C.w) (C.hi k + C.w) :=
        ⟨by linarith [hn.1, C.w_pos], by linarith [hn.2, C.w_pos]⟩
      rw [C.profile_eq hma, C.profile_eq hnb] at e₁ e₂
      refine h.false_samePiece hs hma hnb
        (by simpa [sub_eq_add_neg] using hfar.add_int (-m) (-n)) ?_ ?_
      · rwa [shadow_sub_int, shadow_sub_int]
      · have hz : ∀ (t : ℝ) (p : ℤ), L.curve (C.comp k) (t - p) = L.curve (C.comp k) t :=
          fun t p => by simpa [sub_eq_add_neg] using L.curve_add_int (C.comp k) t (-p)
        rwa [hz, hz]
    rcases eq_or_ne (C.over k) (C.over k') with hside | hside
    · rcases lt_trichotomy (C.rank k) (C.rank k') with hr | hr | hr
      · exact h.false_sameSide (hnn k a) (hnn k' b).1 hm hn hfar hside hr e₁ e₂
      · exact hne (C.rank_injective hr)
      · exact h.false_sameSide (hnn k' b) (hnn k a).1 hn hm hfar.symm hside.symm hr e₁.symm e₂.symm
    · exact h.false_opposite (hnn k a).1 (hnn k' b).1
        ⟨by linarith [hm.1, C.w_pos], by linarith [hm.2, C.w_pos]⟩ hfar hside e₁ e₂

/-- The members of the tuned family are embedded. -/
theorem Tuned.sameParam_of_moved_eq (hs : s ∈ Icc (0 : ℝ) 1) {i j : Fin L.numComponents}
    {a b : ℝ} (heq : C.moved e ℓ K s i a = C.moved e ℓ K s j b) : SameParam (i, a) (j, b) := by
  by_contra hne
  by_cases hfar : Far ρ (i, a) (j, b)
  · exact h.false_of_far hs hfar (eq_of_moved_eq heq).1 (eq_of_moved_eq heq).2
  simp only [Far, not_forall, not_le] at hfar
  obtain ⟨rfl, m, hm⟩ := hfar
  have hab : b + m ≠ a := fun e => hne ⟨rfl, -m, by push_cast; linarith⟩
  have hp : C.moved e ℓ K s i (b + m) = C.moved e ℓ K s i b := by
    simpa using (moved_periodic i).int_mul m b
  obtain ⟨h₁, h₂⟩ := eq_of_moved_eq (heq.trans hp.symm)
  refine h.no_secant hs i (a := a) (b := b + m) (by rw [sub_add_eq_sub_sub]; exact hm.le) ⟨?_, ?_⟩
  · rw [dslope_of_ne _ hab, slope_def_module, ← h₁, sub_self, smul_zero]
  · rw [dslope_of_ne _ hab, slope_def_field, ← h₂, sub_self, zero_div]

end Cutting

end Canon.Braiding
