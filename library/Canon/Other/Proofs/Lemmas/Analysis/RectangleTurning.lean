import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Data.Real.Sign

/-!
# Counting zeros in a rectangle from the values on its boundary

A map of a rectangle into `ℂ` with non-degenerate zeros only, none on the boundary, turns along
the boundary as often as the signs of its derivatives at the zeros add up to. The map divided by
the product of its linearisations has a continuous logarithm, so no integral is needed.
-/

noncomputable section

open Complex Set Filter Topology
open scoped ComplexConjugate

namespace Canon

/-- The determinant of a linear map from `ℝ × ℝ` to `ℂ`. -/
def planeDet (L : ℝ × ℝ →L[ℝ] ℂ) : ℝ := (conj (L (1, 0)) * L (0, 1)).im

/-- The turning along the boundary of a rectangle, side by side. -/
def rectTurning (H : ℝ × ℝ → ℂ) (t₀ t₁ u₀ u₁ : ℝ) : ℝ :=
  (log (H (t₁, u₀) / H (t₀, u₀)) + log (H (t₁, u₁) / H (t₁, u₀)) +
    log (H (t₀, u₁) / H (t₁, u₁)) + log (H (t₀, u₀) / H (t₀, u₁))).im

lemma map_eq_smul_add (L : ℝ × ℝ →L[ℝ] ℂ) (v : ℝ × ℝ) :
    L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  simp

lemma im_conj_mul_map (L : ℝ × ℝ →L[ℝ] ℂ) (v w : ℝ × ℝ) :
    (conj (L v) * L w).im = planeDet L * (v.1 * w.2 - v.2 * w.1) := by
  rw [map_eq_smul_add L v, map_eq_smul_add L w, planeDet]
  simp
  ring

lemma map_ne_zero_of_planeDet {L : ℝ × ℝ →L[ℝ] ℂ} (hL : planeDet L ≠ 0) {v : ℝ × ℝ} (hv : v ≠ 0) :
    L v ≠ 0 := by
  intro h
  have h₁ := im_conj_mul_map L v (1, 0)
  have h₂ := im_conj_mul_map L v (0, 1)
  simp [h, hL] at h₁ h₂
  exact hv (Prod.ext h₂ h₁)

lemma div_im_eq (z w : ℂ) : (w / z).im = (conj z * w).im / normSq z := by
  simp [Complex.div_im]
  ring

/-- A linear map turns once round a rectangle about the origin, in the sense of its determinant. -/
theorem rectTurning_linear {L : ℝ × ℝ →L[ℝ] ℂ} (hL : planeDet L ≠ 0) {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : a₀ < 0) (ha₁ : 0 < a₁) (hb₀ : b₀ < 0) (hb₁ : 0 < b₁) :
    rectTurning L a₀ a₁ b₀ b₁ = 2 * Real.pi * Real.sign (planeDet L) := by
  have hne : ∀ v : ℝ × ℝ, v.1 ≠ 0 → L v ≠ 0 := fun v hv =>
    map_ne_zero_of_planeDet hL fun e => hv (by simp [e])
  set c₁ := L (a₀, b₀)
  set c₂ := L (a₁, b₀)
  set c₃ := L (a₁, b₁)
  set c₄ := L (a₀, b₁)
  have h₁ : c₁ ≠ 0 := hne _ ha₀.ne
  have h₂ : c₂ ≠ 0 := hne _ ha₁.ne'
  have h₃ : c₃ ≠ 0 := hne _ ha₁.ne'
  have h₄ : c₄ ≠ 0 := hne _ ha₀.ne
  have hsum : exp (log (c₂ / c₁) + log (c₃ / c₂) + log (c₄ / c₃) + log (c₁ / c₄)) = 1 := by
    simp only [exp_add, exp_log (div_ne_zero h₂ h₁), exp_log (div_ne_zero h₃ h₂),
      exp_log (div_ne_zero h₄ h₃), exp_log (div_ne_zero h₁ h₄)]
    field_simp
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 hsum
  have him := congrArg Complex.im hk
  simp [log_im] at him
  have hturn : rectTurning L a₀ a₁ b₀ b₁ = k * (2 * Real.pi) := by
    simp only [rectTurning, add_im, log_im]
    exact him
  have key : ∀ v w : ℝ × ℝ, 0 < v.1 * w.2 - v.2 * w.1 →
      (0 < planeDet L → arg (L w / L v) ∈ Ioo 0 Real.pi) ∧
      (planeDet L < 0 → arg (L w / L v) ∈ Ioo (-Real.pi) 0) := by
    intro v w hvw
    have hv : L v ≠ 0 := map_ne_zero_of_planeDet hL fun e => by simp [e] at hvw
    have him : (L w / L v).im = planeDet L * (v.1 * w.2 - v.2 * w.1) / normSq (L v) := by
      rw [div_im_eq, im_conj_mul_map]
    have hn := normSq_pos.2 hv
    constructor <;> intro hd
    · have : 0 < (L w / L v).im := him ▸ div_pos (mul_pos hd hvw) hn
      refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 this.le) fun e => ?_, ?_⟩
      · exact this.ne' (arg_eq_zero_iff.1 e.symm).2
      · exact arg_lt_pi_iff.2 (Or.inr this.ne')
    · have : (L w / L v).im < 0 := him ▸ div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hd hvw) hn
      exact ⟨neg_pi_lt_arg _, arg_neg_iff.2 this⟩
  have k₁ := key (a₀, b₀) (a₁, b₀) (by nlinarith)
  have k₂ := key (a₁, b₀) (a₁, b₁) (by nlinarith)
  have k₃ := key (a₁, b₁) (a₀, b₁) (by nlinarith)
  have k₄ := key (a₀, b₁) (a₀, b₀) (by nlinarith)
  have hπ := Real.pi_pos
  rw [hturn]
  rcases lt_or_gt_of_ne hL with hd | hd
  · obtain ⟨l₁, u₁⟩ := k₁.2 hd
    obtain ⟨l₂, u₂⟩ := k₂.2 hd
    obtain ⟨l₃, u₃⟩ := k₃.2 hd
    obtain ⟨l₄, u₄⟩ := k₄.2 hd
    have e₁ : (k : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; nlinarith
    have e₂ : ((-2 : ℤ) : ℝ) < (k : ℝ) := by push_cast; nlinarith
    rw [Int.cast_lt] at e₁ e₂
    obtain rfl : k = -1 := by omega
    rw [Real.sign_of_neg hd]
    push_cast
    ring
  · obtain ⟨l₁, u₁⟩ := k₁.1 hd
    obtain ⟨l₂, u₂⟩ := k₂.1 hd
    obtain ⟨l₃, u₃⟩ := k₃.1 hd
    obtain ⟨l₄, u₄⟩ := k₄.1 hd
    have e₁ : (k : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; nlinarith
    have e₂ : ((0 : ℤ) : ℝ) < (k : ℝ) := by push_cast; nlinarith
    rw [Int.cast_lt] at e₁ e₂
    obtain rfl : k = 1 := by omega
    rw [Real.sign_of_pos hd]
    push_cast
    ring

/-- A map divided by its linearisation at a simple zero, with value one there. -/
def linearQuotient (H : ℝ × ℝ → ℂ) (L : ℝ × ℝ →L[ℝ] ℂ) (s v : ℝ × ℝ) : ℂ :=
  if v = s then 1 else H v / L (v - s)

lemma continuousAt_linearQuotient {H : ℝ × ℝ → ℂ} {L : ℝ × ℝ →L[ℝ] ℂ} {s : ℝ × ℝ}
    (hH : HasFDerivAt H L s) (hs : H s = 0) (hL : planeDet L ≠ 0) :
    ContinuousAt (linearQuotient H L s) s := by
  obtain ⟨K, hK, hanti⟩ := LinearMap.exists_antilipschitzWith L.toLinearMap
    (LinearMap.ker_eq_bot'.2 fun v hv => by_contra fun h => map_ne_zero_of_planeDet hL h hv)
  rw [ContinuousAt, linearQuotient, if_pos rfl, Metric.tendsto_nhds]
  intro ε hε
  have hc : (0 : ℝ) < ε / 2 / K := div_pos (half_pos hε) hK
  filter_upwards [hH.isLittleO.def hc] with v hv
  simp only [linearQuotient]
  split_ifs with h
  · simpa using hε
  · have hvs : v - s ≠ 0 := sub_ne_zero.2 h
    have hne := map_ne_zero_of_planeDet hL hvs
    have hle : ‖v - s‖ ≤ K * ‖L (v - s)‖ := by simpa using hanti.le_mul_dist (v - s) 0
    rw [dist_eq_norm, div_sub_one hne, norm_div, div_lt_iff₀ (norm_pos_iff.2 hne)]
    rw [hs, sub_zero] at hv
    calc ‖H v - L (v - s)‖ ≤ ε / 2 / K * ‖v - s‖ := hv
      _ ≤ ε / 2 / K * (K * ‖L (v - s)‖) := mul_le_mul_of_nonneg_left hle hc.le
      _ = ε / 2 * ‖L (v - s)‖ := by field_simp
      _ < ε * ‖L (v - s)‖ := by nlinarith [norm_pos_iff.2 hne]

/-- The turning along the boundary counts the zeros inside with the signs of the derivatives. -/
theorem rectTurning_eq_sum {H : ℝ × ℝ → ℂ} {t₀ t₁ u₀ u₁ : ℝ} (ht : t₀ ≤ t₁) (hu : u₀ ≤ u₁)
    (hH : ContinuousOn H (Icc t₀ t₁ ×ˢ Icc u₀ u₁)) {S : Finset (ℝ × ℝ)}
    {L : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ} (hS : ∀ s ∈ S, s ∈ Ioo t₀ t₁ ×ˢ Ioo u₀ u₁)
    (hL : ∀ s ∈ S, HasFDerivAt H (L s) s ∧ planeDet (L s) ≠ 0)
    (hz : ∀ v ∈ Icc t₀ t₁ ×ˢ Icc u₀ u₁, H v = 0 ↔ v ∈ S)
    (htop : ∀ u ∈ ({u₀, u₁} : Set ℝ), ∀ t ∈ Icc t₀ t₁, ∀ t' ∈ Icc t₀ t₁,
      H (t, u) / H (t', u) ∈ slitPlane)
    (hside : ∀ t ∈ ({t₀, t₁} : Set ℝ), ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
      H (t, u) / H (t, u') ∈ slitPlane) :
    rectTurning H t₀ t₁ u₀ u₁ = 2 * Real.pi * ∑ s ∈ S, Real.sign (planeDet (L s)) := by
  classical
  let clamp : ℝ × ℝ → ℝ × ℝ := fun v => (projIcc t₀ t₁ ht v.1, projIcc u₀ u₁ hu v.2)
  have hclamp : Continuous clamp :=
    ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)
  have hmem : ∀ v, clamp v ∈ Icc t₀ t₁ ×ˢ Icc u₀ u₁ := fun v => ⟨Subtype.coe_prop _, Subtype.coe_prop _⟩
  have hid : ∀ v ∈ Icc t₀ t₁ ×ˢ Icc u₀ u₁, clamp v = v := fun v hv => by
    simp [clamp, projIcc_of_mem _ hv.1, projIcc_of_mem _ hv.2]
  let q : ℝ × ℝ → ℂ := fun v =>
    if v ∈ S then (∏ s ∈ S.erase v, L s (v - s))⁻¹ else H v / ∏ s ∈ S, L s (v - s)
  have hq0 : ∀ v ∈ Icc t₀ t₁ ×ˢ Icc u₀ u₁, q v ≠ 0 := by
    intro v hv
    simp only [q]
    split_ifs with h
    · exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun s hs => map_ne_zero_of_planeDet
        (hL s (Finset.mem_of_mem_erase hs)).2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hs).symm))
    · exact div_ne_zero (fun e => h ((hz v hv).1 e)) (Finset.prod_ne_zero_iff.2 fun s hs =>
        map_ne_zero_of_planeDet (hL s hs).2 (sub_ne_zero.2 fun e => h (e ▸ hs)))
  have hqc : ContinuousOn q (Icc t₀ t₁ ×ˢ Icc u₀ u₁) := by
    intro v hv
    by_cases h : v ∈ S
    · have hother : ContinuousAt (fun w => (∏ s ∈ S.erase v, L s (w - s))⁻¹) v :=
        (ContinuousAt.inv₀ (by fun_prop) (Finset.prod_ne_zero_iff.2 fun s hs =>
          map_ne_zero_of_planeDet (hL s (Finset.mem_of_mem_erase hs)).2
            (sub_ne_zero.2 (Finset.ne_of_mem_erase hs).symm)))
      have hquot := (continuousAt_linearQuotient (hL v h).1 ((hz v hv).2 h) (hL v h).2).mul hother
      refine (hquot.congr ?_).continuousWithinAt
      have hev : ∀ᶠ w in 𝓝 v, ∀ s ∈ S.erase v, w ≠ s := by
        rw [Filter.eventually_all_finset]
        exact fun s hs => eventually_ne_nhds (Finset.ne_of_mem_erase hs).symm
      filter_upwards [hev] with w hw
      by_cases hwv : w = v
      · subst hwv
        simp [q, linearQuotient, h]
      · have hwS : w ∉ S := fun hS' => hw w (Finset.mem_erase.2 ⟨hwv, hS'⟩) rfl
        simp only [Pi.mul_apply, q, linearQuotient, if_neg hwv, if_neg hwS]
        rw [← Finset.mul_prod_erase S (fun s => L s (w - s)) h]
        field_simp
    · refine ((hH v hv).div (g := fun w => ∏ s ∈ S, L s (w - s)) ?_ ?_).congr_of_eventuallyEq ?_
        (by simp [q, h])
      · exact Continuous.continuousWithinAt (by fun_prop)
      · exact Finset.prod_ne_zero_iff.2 fun s hs =>
          map_ne_zero_of_planeDet (hL s hs).2 (sub_ne_zero.2 fun e => h (e ▸ hs))
      · have : ∀ᶠ w in 𝓝 v, w ∉ S := S.finite_toSet.isClosed.isOpen_compl.mem_nhds h
        filter_upwards [this.filter_mono nhdsWithin_le_nhds] with w hw
        simp [q, hw]
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℂ, exp e₀ = q (t₀, u₀) :=
    ⟨log (q (t₀, u₀)), exp_log (hq0 _ ⟨left_mem_Icc.2 ht, left_mem_Icc.2 hu⟩)⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun v => ⟨q (clamp v), hq0 _ (hmem v)⟩,
      (hqc.comp_continuous hclamp hmem).subtype_mk _⟩ (t₀, u₀) e₀
    (Subtype.ext (by simp [he₀, hid (t₀, u₀) ⟨left_mem_Icc.2 ht, left_mem_Icc.2 hu⟩]))
  have hexp : ∀ v, exp (F v) = q (clamp v) := fun v => congrArg Subtype.val (congrFun hF v)
  have hsegment : ∀ a ∈ Icc t₀ t₁ ×ˢ Icc u₀ u₁, ∀ b ∈ Icc t₀ t₁ ×ˢ Icc u₀ u₁,
      (∀ x ∈ Icc (0 : ℝ) 1, H (a + x • (b - a)) / H a ∈ slitPlane) →
      (∀ s ∈ S, (a - s).1 * (b - s).2 - (a - s).2 * (b - s).1 ≠ 0) →
      F b - F a = log (H b / H a) - ∑ s ∈ S, log (L s (b - s) / L s (a - s)) := by
    intro a ha b hb hslit hcross
    let v : ℝ → ℝ × ℝ := fun x => a + (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) • (b - a)
    have hvc : Continuous v :=
      continuous_const.add ((continuous_subtype_val.comp continuous_projIcc).smul continuous_const)
    have hvm : ∀ x, v x ∈ Icc t₀ t₁ ×ˢ Icc u₀ u₁ := fun x =>
      ((convex_Icc t₀ t₁).prod (convex_Icc u₀ u₁)).add_smul_sub_mem ha hb (Subtype.coe_prop _)
    have hvS : ∀ x, v x ∉ S := fun x h => by
      have := hslit _ (Subtype.coe_prop (projIcc (0 : ℝ) 1 zero_le_one x))
      rw [(hz _ (hvm x)).2 h, zero_div] at this
      exact slitPlane_ne_zero this rfl
    have hLslit : ∀ s ∈ S, ∀ x, L s (v x - s) / L s (a - s) ∈ slitPlane := by
      intro s hs x
      set y := (projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
      have hne : L s (a - s) ≠ 0 :=
        map_ne_zero_of_planeDet (hL s hs).2 fun e => hcross s hs (by simp [e])
      have hv' : L s (v x - s) = L s (a - s) + y • (L s (b - s) - L s (a - s)) := by
        rw [← map_sub, ← map_smul, ← map_add]
        congr 1
        simp only [v, sub_sub_sub_cancel_right]
        abel
      rcases eq_or_ne y 0 with h0 | h0
      · rw [hv', h0, zero_smul, add_zero, div_self hne]
        simp
      · refine Or.inr ?_
        rw [div_im_eq, im_conj_mul_map]
        have hn : normSq (L s (a - s)) ≠ 0 := (normSq_pos.2 hne).ne'
        refine div_ne_zero (mul_ne_zero (hL s hs).2 ?_) hn
        have : (a - s).1 * (v x - s).2 - (a - s).2 * (v x - s).1 =
            y * ((a - s).1 * (b - s).2 - (a - s).2 * (b - s).1) := by
          simp [v, y]; ring
        rw [this]
        exact mul_ne_zero h0 (hcross s hs)
    let G : ℝ → ℂ := fun x => F a + (log (H (v x) / H a) - ∑ s ∈ S, log (L s (v x - s) / L s (a - s)))
    have hG : Continuous G := by
      refine continuous_const.add (Continuous.sub ?_ ?_)
      · exact Continuous.clog ((hH.comp_continuous hvc hvm).div_const _)
          fun x => hslit _ (Subtype.coe_prop _)
      · exact continuous_finsetSum _ fun s hs => Continuous.clog (by fun_prop) (hLslit s hs)
    have hv0 : v 0 = a := by simp [v]
    have hv1 : v 1 = b := by simp [v]
    have haS : a ∉ S := hv0 ▸ hvS 0
    have heq : (fun x => F (v x)) = G := by
      refine Complex.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) hG
        (funext fun x => Subtype.ext ?_) 0 ?_
      · show exp (F (v x)) = exp (G x)
        have hL0 : ∀ y, y ∉ S → ∀ s ∈ S, L s (y - s) ≠ 0 := fun y hy s hs =>
          map_ne_zero_of_planeDet (hL s hs).2 (sub_ne_zero.2 fun e => hy (e ▸ hs))
        simp only [G, exp_add, exp_sub, exp_sum, hexp,
          hid _ (hvm x), hid _ ha, q, if_neg (hvS x), if_neg haS]
        rw [Finset.prod_congr rfl fun s hs => exp_log (slitPlane_ne_zero (hLslit s hs x))]
        simp only [Finset.prod_div_distrib]
        have hHa : H a ≠ 0 := fun e => haS ((hz a ha).1 e)
        have p₁ := Finset.prod_ne_zero_iff.2 (hL0 a haS)
        have p₂ := Finset.prod_ne_zero_iff.2 (hL0 (v x) (hvS x))
        rw [exp_log (slitPlane_ne_zero (show H (v x) / H a ∈ slitPlane from
          hslit _ (Subtype.coe_prop _)))]
        field_simp
      · simp only [G, hv0]
        rw [div_self (fun e => haS ((hz a ha).1 e)), log_one, zero_sub,
          Finset.sum_eq_zero fun s hs => by
            rw [div_self (map_ne_zero_of_planeDet (hL s hs).2 fun e => hcross s hs (by simp [e])), log_one]]
        simp
    have := congrFun heq 1
    simp only [G, hv1] at this
    rw [this]
    ring
  have hI : ∀ {p q : ℝ}, p ≤ q → p ∈ Icc p q ∧ q ∈ Icc p q := fun h =>
    ⟨left_mem_Icc.2 h, right_mem_Icc.2 h⟩
  obtain ⟨⟨mt₀, mt₁⟩, mu₀, mu₁⟩ := hI ht, hI hu
  have hpt : ∀ {p q x : ℝ}, p ∈ Icc t₀ t₁ → q ∈ Icc t₀ t₁ → x ∈ Icc (0 : ℝ) 1 →
      p + x * (q - p) ∈ Icc t₀ t₁ := fun {p q x} hp hq hx => by
    simpa using (convex_Icc t₀ t₁).add_smul_sub_mem hp hq hx
  have e₁ := hsegment (t₀, u₀) ⟨mt₀, mu₀⟩ (t₁, u₀) ⟨mt₁, mu₀⟩
    (fun x hx => by
      simpa using htop u₀ (Or.inl rfl) _ (hpt mt₀ mt₁ hx) _ mt₀)
    fun s hs => by have := hS s hs; simp at this ⊢; nlinarith
  have hpu : ∀ {p q x : ℝ}, p ∈ Icc u₀ u₁ → q ∈ Icc u₀ u₁ → x ∈ Icc (0 : ℝ) 1 →
      p + x * (q - p) ∈ Icc u₀ u₁ := fun {p q x} hp hq hx => by
    simpa using (convex_Icc u₀ u₁).add_smul_sub_mem hp hq hx
  have e₂ := hsegment (t₁, u₀) ⟨mt₁, mu₀⟩ (t₁, u₁) ⟨mt₁, mu₁⟩
    (fun x hx => by simpa using hside t₁ (Or.inr rfl) _ (hpu mu₀ mu₁ hx) _ mu₀)
    fun s hs => by have := hS s hs; simp at this ⊢; nlinarith
  have e₃ := hsegment (t₁, u₁) ⟨mt₁, mu₁⟩ (t₀, u₁) ⟨mt₀, mu₁⟩
    (fun x hx => by
      simpa using htop u₁ (Or.inr rfl) _ (hpt mt₁ mt₀ hx) _ mt₁)
    fun s hs => by have := hS s hs; simp at this ⊢; nlinarith
  have e₄ := hsegment (t₀, u₁) ⟨mt₀, mu₁⟩ (t₀, u₀) ⟨mt₀, mu₀⟩
    (fun x hx => by simpa using hside t₀ (Or.inl rfl) _ (hpu mu₁ mu₀ hx) _ mu₁)
    fun s hs => by have := hS s hs; simp at this ⊢; nlinarith
  have hlin : ∀ s ∈ S, (log (L s ((t₁, u₀) - s) / L s ((t₀, u₀) - s)) +
      log (L s ((t₁, u₁) - s) / L s ((t₁, u₀) - s)) +
      log (L s ((t₀, u₁) - s) / L s ((t₁, u₁) - s)) +
      log (L s ((t₀, u₀) - s) / L s ((t₀, u₁) - s))).im =
      2 * Real.pi * Real.sign (planeDet (L s)) := fun s hs => by
    obtain ⟨⟨p₁, p₂⟩, p₃, p₄⟩ := hS s hs
    exact rectTurning_linear (hL s hs).2 (sub_neg.2 p₁) (sub_pos.2 p₂) (sub_neg.2 p₃) (sub_pos.2 p₄)
  rw [Finset.mul_sum, ← Finset.sum_congr rfl hlin]
  have hall := congrArg Complex.im (congrArg₂ (· + ·) (congrArg₂ (· + ·) e₁ e₂) (congrArg₂ (· + ·) e₃ e₄))
  simp only [add_im, sub_im, Complex.im_sum] at hall
  simp only [rectTurning, add_im, Finset.sum_add_distrib]
  linarith

end Canon
