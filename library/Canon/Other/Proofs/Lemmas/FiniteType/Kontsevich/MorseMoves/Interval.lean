import Canon.Other.Proofs.Lemmas.Knot.Move
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Simple zeros on an interval and changes of parameter

Two functions with the same simple zeros on an interval and the same sign at its start have the
same sign throughout; comparing with a polynomial, the number of zeros has the parity given by the
signs at the two ends. Any two sets of as many points inside an interval shorter than a period
are exchanged by a change of parameter of the circle fixed outside the interval.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function MeasureTheory

namespace Canon.Kontsevich

/-- Two functions with the same simple zeros on an interval and one sign at its start have one
sign throughout, and their derivatives have one sign at the zeros. -/
theorem mul_pos_of_same_zeros {f g : ℝ → ℝ} {a b : ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (hzero : ∀ x ∈ Icc a b, f x = 0 ↔ g x = 0)
    (hf' : ∀ x ∈ Icc a b, f x = 0 → deriv f x ≠ 0)
    (hg' : ∀ x ∈ Icc a b, g x = 0 → deriv g x ≠ 0) (ha : 0 < f a * g a) :
    ∀ x ∈ Icc a b, (g x ≠ 0 → 0 < f x * g x) ∧ (g x = 0 → 0 < deriv f x * deriv g x) := by
  classical
  set q : ℝ → ℝ := fun x => if g x = 0 then deriv f x / deriv g x else f x / g x with hq
  have hcont : ContinuousOn q (Icc a b) := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h0 : g x = 0
    · rw [continuousAt_iff_punctured_nhds, show q x = deriv f x / deriv g x by simp [hq, h0]]
      have hsf := hasDerivAt_iff_tendsto_slope.1 (hf x).hasDerivAt
      have hsg := hasDerivAt_iff_tendsto_slope.1 (hg x).hasDerivAt
      refine (hsf.div hsg (hg' x hx h0)).congr' ?_
      filter_upwards [hsg.eventually_ne (hg' x hx h0), self_mem_nhdsWithin] with y hy hne
      have hgy : g y ≠ 0 := fun e => hy (by simp [slope_def_field, e, h0])
      have hxy : y - x ≠ 0 := sub_ne_zero.2 hne
      simp only [Pi.div_apply, slope_def_field, hq, if_neg hgy, h0, (hzero x hx).2 h0, sub_zero]
      field_simp
    · refine (((hf x).continuousAt).div (hg x).continuousAt h0).congr ?_
      filter_upwards [(hg x).continuousAt.eventually_ne h0] with y hy
      simp [hq, hy]
  have hne : ∀ x ∈ Icc a b, q x ≠ 0 := by
    intro x hx
    by_cases h0 : g x = 0
    · simp [hq, h0, hg' x hx h0, hf' x hx ((hzero x hx).2 h0)]
    · simp [hq, h0, (hzero x hx).not.2 h0]
  intro x hx
  have hqa : 0 < q a := by
    have hga : g a ≠ 0 := fun e => by simp [e] at ha
    simp only [hq, if_neg hga]
    exact div_pos_iff.2 (mul_pos_iff.1 ha)
  have hpos : 0 < q x := by
    by_contra hle
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx.1
      (hcont.mono (Icc_subset_Icc_right hx.2)) (show (0 : ℝ) ∈ Icc (q x) (q a) from
        ⟨not_lt.1 hle, hqa.le⟩)
    exact hne y ⟨hy.1, hy.2.trans hx.2⟩ hy0
  constructor <;> intro h0
  · simp only [hq, if_neg h0] at hpos
    exact mul_pos_iff.2 (div_pos_iff.1 hpos)
  · simp only [hq, if_pos h0] at hpos
    exact mul_pos_iff.2 (div_pos_iff.1 hpos)

/-- A function with simple zeros, exactly `S` on the interval, changes its sign `|S|` times. -/
theorem mul_pos_neg_one_pow_card {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Differentiable ℝ f)
    (S : Finset ℝ) (hS : ∀ x ∈ Icc a b, f x = 0 ↔ x ∈ S) (hsub : ↑S ⊆ Ioo a b)
    (hf' : ∀ x ∈ S, deriv f x ≠ 0) : 0 < f a * f b * (-1) ^ S.card := by
  classical
  have hne : ∀ x, x = a ∨ x = b → f x ≠ 0 := fun x hx e => by
    have hxI : x ∈ Icc a b := by rcases hx with rfl | rfl <;> simp [hab.le]
    have := hsub ((hS x hxI).1 e)
    rcases hx with rfl | rfl <;> simp at this
  set g : ℝ → ℝ := fun t => f a * (-1) ^ S.card * ∏ x ∈ S, (t - x) with hg
  have hgd : Differentiable ℝ g := by fun_prop
  have hg0 : ∀ t, g t = 0 ↔ t ∈ S := fun t => by
    simp [hg, hne a (.inl rfl), Finset.prod_eq_zero_iff, sub_eq_zero]
  have hg' : ∀ x ∈ S, deriv g x ≠ 0 := fun x hx => by
    have hd : HasDerivAt (fun t => ∏ y ∈ S, (t - y))
        (∑ i ∈ S, (∏ y ∈ S.erase i, (x - y)) • (1 : ℝ)) x :=
      HasDerivAt.fun_finsetProd fun y _ => (hasDerivAt_id x).sub_const y
    rw [hg, (hd.const_mul _).deriv, Finset.sum_eq_single x]
    · simp [hne a (.inl rfl), Finset.prod_eq_zero_iff, sub_eq_zero]
    · intro y _ hy
      simp [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hy.symm, hx⟩) (sub_self x)]
    · exact fun h => absurd hx h
  have hga : 0 < f a * g a := by
    have e : (-1 : ℝ) ^ S.card * ∏ x ∈ S, (a - x) = ∏ x ∈ S, (x - a) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun x _ => by ring
    have hp : 0 < ∏ x ∈ S, (x - a) := Finset.prod_pos fun x hx => sub_pos.2 (hsub hx).1
    simp only [hg, mul_assoc, e]
    rw [← mul_assoc]
    exact mul_pos (mul_self_pos.2 (hne a (.inl rfl))) hp
  have h := (mul_pos_of_same_zeros hf hgd (fun x hx => (hS x hx).trans (hg0 x).symm)
    (fun x hx e => hf' x ((hS x hx).1 e)) (fun x _ e => hg' x ((hg0 x).1 e)) hga b
    (right_mem_Icc.2 hab.le)).1 fun e => by simpa using hsub ((hg0 b).1 e)
  have hp : 0 < ∏ x ∈ S, (b - x) := Finset.prod_pos fun x hx => sub_pos.2 (hsub hx).2
  simp only [hg] at h
  refine pos_of_mul_pos_left (b := ∏ x ∈ S, (b - x)) ?_ hp.le
  linarith

/-- A smooth periodic function above `-1`, zero outside an interval, with a prescribed integral
over it. -/
theorem exists_periodic_integral_eq {p q c : ℝ} (hpq : p < q) (hq : q ≤ p + 1)
    (hc : p - q < c) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ Periodic η 1 ∧ (∀ t, -1 < η t) ∧
      (∀ t ∈ Icc q (p + 1), η t = 0) ∧ ∫ t in p..q, η t = c := by
  set R := (q - p) / 2 with hR
  set r := (R + max 0 (-c / 2)) / 2 with hr
  set m := (p + q) / 2 with hm
  have hmax : max 0 (-c / 2) < R := max_lt (by linarith) (by linarith)
  have h₀ := le_max_left (0 : ℝ) (-c / 2)
  have h₁ := le_max_right (0 : ℝ) (-c / 2)
  have hd : 0 < Real.cos (2 * Real.pi * r) - Real.cos (2 * Real.pi * R) :=
    sub_pos.2 (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
  set β : ℝ → ℝ := fun t => Real.smoothTransition
    ((Real.cos (2 * Real.pi * (t - m)) - Real.cos (2 * Real.pi * R)) /
      (Real.cos (2 * Real.pi * r) - Real.cos (2 * Real.pi * R))) with hβ
  have hβs : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hβp : Periodic β 1 := fun t => by
    simp only [hβ, show 2 * Real.pi * (t + 1 - m) = 2 * Real.pi * (t - m) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have hβ0 : ∀ t, 0 ≤ β t := fun t => Real.smoothTransition.nonneg _
  have hβ1 : ∀ t, β t ≤ 1 := fun t => Real.smoothTransition.le_one _
  have hint : ∀ u v, IntervalIntegrable β volume u v := fun u v =>
    hβs.continuous.intervalIntegrable u v
  have hplateau : ∀ t ∈ Icc (m - r) (m + r), β t = 1 := by
    intro t ht
    refine Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (sub_le_sub_right ?_ _))
    rw [← Real.cos_abs (2 * Real.pi * (t - m))]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [Real.pi_pos]) ?_
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      Real.two_pi_pos.le
  have hzero : ∀ t ∈ Icc q (p + 1), β t = 0 := by
    intro t ht
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_)
      hd.le)
    rcases le_total (t - m) (1 / 2) with h | h
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
        (mul_le_mul_of_nonneg_left (by linarith [ht.1]) Real.two_pi_pos.le)
    · rw [← Real.cos_two_pi_sub (2 * Real.pi * (t - m))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, ht.2])
  have hM : -c < ∫ t in p..q, β t := by
    have h2 : ∫ t in (m - r)..(m + r), β t = 2 * r := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht =>
        hplateau t (by rwa [uIcc_of_le (by linarith)] at ht)]
      simp; ring
    have h3 : ∫ t in (m - r)..(m + r), β t ≤ ∫ t in p..q, β t :=
      intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (Eventually.of_forall fun t => hβ0 t) (hint _ _)
    linarith
  have hM0 : 0 < ∫ t in p..q, β t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hint _ _) (fun t ht =>
      Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 ?_) hd)) hpq
  refine ⟨fun t => c / (∫ t in p..q, β t) * β t, contDiff_const.mul hβs,
    fun t => by simp only [hβp t], fun t => ?_, fun t ht => by simp [hzero t ht], ?_⟩
  · have : -1 < c / ∫ t in p..q, β t := by rw [lt_div_iff₀ hM0]; linarith
    rcases le_total 0 (c / ∫ t in p..q, β t) with h | h
    · nlinarith [hβ0 t]
    · nlinarith [hβ0 t, hβ1 t]
  · rw [intervalIntegral.integral_const_mul, div_mul_cancel₀ _ hM0.ne']
  · rw [← Real.cos_abs (2 * Real.pi * (t - m))]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [Real.pi_pos]) ?_
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    exact mul_lt_mul_of_pos_left (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      Real.two_pi_pos

/-- A change of parameter fixed outside `(p, q)` carries any point of it to any other. -/
theorem exists_circleReparam_move {p q y x : ℝ} (hy : y ∈ Ioo p q) (hx : x ∈ Ioo p q)
    (hq : q < p + 1) :
    ∃ φ : CircleReparam, EqOn φ.toFun id (Icc q (p + 1)) ∧ φ.toFun y = x := by
  obtain ⟨η₁, s₁, per₁, lt₁, z₁, i₁⟩ := exists_periodic_integral_eq (p := p) (q := y)
    (c := x - y) hy.1 (by linarith [hy.2]) (by linarith [hx.1])
  obtain ⟨η₂, s₂, per₂, lt₂, z₂, i₂⟩ := exists_periodic_integral_eq (p := y) (q := q)
    (c := y - x) hy.2 (by linarith [hy.1]) (by linarith [hx.2])
  set ρ : ℝ → ℝ := fun t => 1 + η₁ t + η₂ t with hρ
  have sρ : ContDiff ℝ ∞ ρ := (contDiff_const.add s₁).add s₂
  have perρ : Periodic ρ 1 := fun t => by simp only [hρ, per₁ t, per₂ t]
  have z₂' : ∀ t ∈ Icc (q - 1) y, η₂ t = 0 := fun t ht => by
    rw [← per₂ t]; exact z₂ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have posρ : ∀ t, 0 < ρ t := by
    intro t
    obtain ⟨u, hu, e⟩ : ∃ u ∈ Ico p (p + 1), ρ t = ρ u := perρ.exists_mem_Ico one_pos t p
    rw [e]
    rcases le_total u y with h | h
    · simp only [hρ, z₂' u ⟨by linarith [hu.1], h⟩]; linarith [lt₁ u]
    · simp only [hρ, z₁ u ⟨h, hu.2.le⟩]; linarith [lt₂ u]
  set φ : ℝ → ℝ := fun t => p + ∫ u in p..t, ρ u with hφ
  have hI : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ u v, IntervalIntegrable f volume u v :=
    fun hf u v => hf.continuous.intervalIntegrable u v
  have hderiv : ∀ t, HasDerivAt φ (ρ t) t := fun t =>
    ((sρ.continuous.integral_hasStrictDerivAt p t).hasDerivAt).const_add p
  have hφy : φ y = x := by
    simp only [hφ, hρ]
    rw [intervalIntegral.integral_add (hI (contDiff_const.add s₁) _ _) (hI s₂ _ _),
      intervalIntegral.integral_add (hI contDiff_const _ _) (hI s₁ _ _), i₁,
      intervalIntegral.integral_congr (f := η₂) (g := fun _ => (0 : ℝ)) fun t ht => ?_]
    · simp
    · rw [uIcc_of_le hy.1.le] at ht
      exact z₂' t ⟨by linarith [ht.1], ht.2⟩
  have hφq : φ q = q := by
    have h2 : ∫ u in y..q, ρ u = q - y + (y - x) := by
      simp only [hρ]
      rw [intervalIntegral.integral_add (hI (contDiff_const.add s₁) _ _) (hI s₂ _ _),
        intervalIntegral.integral_add (hI contDiff_const _ _) (hI s₁ _ _), i₂,
        intervalIntegral.integral_congr (f := η₁) (g := fun _ => (0 : ℝ)) fun t ht => ?_]
      · simp
      · rw [uIcc_of_le hy.2.le] at ht
        exact z₁ t ⟨ht.1, by linarith [ht.2]⟩
    simp only [hφ] at hφy ⊢
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI sρ p y) (hI sρ y q), h2]
    linarith
  have hid : EqOn φ id (Icc q (p + 1)) := by
    intro t ht
    have h2 : ∫ u in q..t, ρ u = t - q := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun u hu => ?_]
      · simp
      · rw [uIcc_of_le ht.1] at hu
        simp [hρ, z₁ u ⟨by linarith [hu.1, hy.2], by linarith [hu.2, ht.2]⟩,
          z₂ u ⟨hu.1, by linarith [hu.2, ht.2, hy.1]⟩]
    simp only [hφ, id] at hφq ⊢
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI sρ p q) (hI sρ q t), h2]
    linarith
  refine ⟨⟨φ, contDiff_infty_iff_deriv.2 ⟨fun t => (hderiv t).differentiableAt, ?_⟩,
    fun t => by rw [(hderiv t).deriv]; exact posρ t, fun t => ?_⟩, hid, hφy⟩
  · rwa [show deriv φ = ρ from funext fun t => (hderiv t).deriv]
  · have hfull : ∫ u in p..p + 1, ρ u = 1 := by
      have := hid ⟨by linarith, le_rfl⟩
      simp only [hφ, id] at this
      linarith
    simp only [hφ]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI sρ p t) (hI sρ t (t + 1)),
      perρ.intervalIntegral_add_eq t p, hfull]
    ring

/-- A change of parameter fixed outside `(a, b)` carries any finite set in it onto any other one
with as many points. -/
theorem exists_circleReparam_image {a b : ℝ} (hab : a < b) (hb : b < a + 1) {S T : Finset ℝ}
    (hS : ↑S ⊆ Ioo a b) (hT : ↑T ⊆ Ioo a b) (hcard : S.card = T.card) :
    ∃ φ : CircleReparam, EqOn φ.toFun id (Icc b (a + 1)) ∧
      ∀ z ∈ Icc a b, z ∈ S ↔ φ.toFun z ∈ T := by
  classical
  induction hk : S.card generalizing a S T with
  | zero =>
    rw [Finset.card_eq_zero.1 hk, Finset.card_eq_zero.1 (hcard ▸ hk : T.card = 0)]
    exact ⟨.id, fun _ _ => rfl, fun _ _ => by simp⟩
  | succ k ih =>
    have neS : S.Nonempty := Finset.card_pos.1 (by omega)
    have neT : T.Nonempty := Finset.card_pos.1 (by omega)
    set y := S.min' neS
    set x := T.min' neT
    have hy : y ∈ Ioo a b := hS (S.min'_mem neS)
    have hx : x ∈ Ioo a b := hT (T.min'_mem neT)
    obtain ⟨φ₁, id₁, hyx⟩ := exists_circleReparam_move hy hx hb
    have fb : φ₁.toFun b = b := id₁ ⟨le_rfl, hb.le⟩
    have fa : φ₁.toFun a = a := by
      have := φ₁.map_add_one a
      rw [id₁ ⟨hb.le, le_rfl⟩, id] at this
      linarith
    have inj₁ := φ₁.strictMono.injective
    have hS' : ↑((S.erase y).image φ₁.toFun) ⊆ Ioo x b := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨hne, hw⟩ := Finset.mem_erase.1 hw
      exact ⟨hyx ▸ φ₁.strictMono (lt_of_le_of_ne (S.min'_le w hw) hne.symm),
        fb ▸ φ₁.strictMono (hS hw).2⟩
    have hT' : ↑(T.erase x) ⊆ Ioo x b := fun z hz => by
      obtain ⟨hne, hz⟩ := Finset.mem_erase.1 hz
      exact ⟨lt_of_le_of_ne (T.min'_le z hz) hne.symm, (hT hz).2⟩
    have hc : ((S.erase y).image φ₁.toFun).card = k := by
      rw [Finset.card_image_of_injective _ inj₁, Finset.card_erase_of_mem (S.min'_mem neS)]
      omega
    obtain ⟨φ₂, id₂, h₂⟩ := ih hx.2 (by linarith [hx.1]) hS' hT'
      (by rw [hc, Finset.card_erase_of_mem (T.min'_mem neT)]; omega) hc
    have low : ∀ w ∈ Icc a x, φ₂.toFun w = w := fun w hw => by
      have := φ₂.map_add_one w
      rw [id₂ ⟨by linarith [hw.1], by linarith [hw.2]⟩, id] at this
      linarith
    refine ⟨φ₁.trans φ₂, fun z hz => ?_, fun z hz => ?_⟩
    · show φ₂.toFun (φ₁.toFun z) = z
      rw [id₁ hz, id, id₂ ⟨hz.1, by linarith [hz.2, hx.1]⟩, id]
    · show z ∈ S ↔ φ₂.toFun (φ₁.toFun z) ∈ T
      have hmem : φ₁.toFun z ∈ Icc a b :=
        ⟨fa ▸ φ₁.strictMono.monotone hz.1, fb ▸ φ₁.strictMono.monotone hz.2⟩
      rcases lt_trichotomy z y with h | rfl | h
      · have hl : φ₁.toFun z < x := hyx ▸ φ₁.strictMono h
        rw [low _ ⟨hmem.1, hl.le⟩]
        exact iff_of_false (fun e => (S.min'_le z e).not_gt h)
          fun e => (T.min'_le _ e).not_gt hl
      · rw [hyx, low _ ⟨hx.1.le, le_rfl⟩]
        exact iff_of_true (S.min'_mem neS) (T.min'_mem neT)
      · have hl : x < φ₁.toFun z := hyx ▸ φ₁.strictMono h
        have hne : φ₂.toFun (φ₁.toFun z) ≠ x := fun e => hl.ne'
          (φ₂.strictMono.injective (e.trans (low _ ⟨hx.1.le, le_rfl⟩).symm))
        refine Iff.trans ?_ ((h₂ _ ⟨hl.le, hmem.2⟩).trans (by simp [hne]))
        simp [Finset.mem_image, inj₁.eq_iff, h.ne']

end Canon.Kontsevich
