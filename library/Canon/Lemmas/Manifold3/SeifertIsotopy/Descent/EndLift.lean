/-
A curve near its crossing of the bottom circle, in polar coordinates of the bank chart.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Banks

/-!
# The end of a lifted segment at a bank

Where a lifted segment starts at a spot, the curve of the level starts on the bottom circle. In
the chart across the bank it is `ρ * exp (α * I)` with `ρ = 1` at the start and `ρ < 1` after, and
near enough to the start the angle varies little.

## Main definitions

* `Manifold3.SeifertIsotopy.polarPoint`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_endLift`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Complex
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The point with polar coordinates `ρ`, `α`. -/
def polarPoint (ρ α : ℝ) : ℂ :=
  (ρ : ℂ) * Circle.exp α

theorem norm_polarPoint {ρ α : ℝ} (h : 0 ≤ ρ) : ‖polarPoint ρ α‖ = ρ := by
  rw [polarPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h]

theorem continuous_polarPoint : Continuous fun x : ℝ × ℝ => polarPoint x.1 x.2 := by
  unfold polarPoint
  fun_prop

theorem polarPoint_mem_band {ρ α : ℝ} (h : ρ ∈ Ioo (4 / 5 : ℝ) (6 / 5)) :
    polarPoint ρ α ∈ LevelFrame.bankBand := by
  rw [LevelFrame.bankBand, mem_ofPred_eq, norm_polarPoint (by linarith [h.1])]
  exact h

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (F : LevelFrame L A A' D D' α β)

theorem bankMap_polarPoint_one (p : ℂ) (t : ℝ) :
    F.bankMap p (polarPoint 1 t) = F.bank p (Circle.exp t) := by
  rw [polarPoint, Complex.ofReal_one, one_mul, F.bankMap_circle]

theorem bankMap_polarPoint_of_lt (p : ℂ) {ρ : ℝ} (t : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    F.bankMap p (polarPoint ρ t) = F.chart (p + (ρ⁻¹ - 1 : ℝ) * Circle.exp t) := by
  rw [F.bankMap_inside (by rwa [norm_polarPoint h0.le]), norm_polarPoint h0.le, polarPoint,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 h0.ne')]

/-- **The lift at an end.** Near enough to the start every point of the segment has a lift in
polar coordinates from the start, with any of its angles and with little variation. -/
theorem exists_endLift (hS : Port.HasPlaneCharts L) {e : ℝ → L} (he : Continuous e) {Q : ℂ}
    (hQ : Q ∈ spots) {a b : ℝ} {c : ℝ → ℂ} (hab : a < b) (hc : ContinuousOn c (Icc a b))
    (hca : c a = Q) (heD : (e a : M) ∈ D)
    (hlift : ∀ t ∈ Ioo a b, c t ∉ spots ∧ F.chart (c t) = e t) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ε < b - a ∧ (∀ t ∈ Icc a (a + ε), ‖c t - Q‖ < 1 / 4) ∧
      ∀ t₁ ∈ Ioc a (a + ε), ∀ α₁ : ℝ, c t₁ = Q + (‖c t₁ - Q‖ : ℝ) * Circle.exp α₁ →
        ∃ ρ θ : ℝ → ℝ, ContinuousOn ρ (Icc a t₁) ∧ ContinuousOn θ (Icc a t₁) ∧ ρ a = 1 ∧
          (∀ t ∈ Icc a t₁, ρ t ∈ Ioc (4 / 5 : ℝ) 1 ∧ (e t : M) = F.bankMap Q (polarPoint (ρ t) (θ t))) ∧
          ρ t₁ = (1 + ‖c t₁ - Q‖)⁻¹ ∧ θ t₁ = α₁ ∧ |θ a - α₁| < η := by
  obtain ⟨E, htgt, hmap, hcirc⟩ := F.exists_bankChart hS hQ
  obtain ⟨u, hu⟩ := (F.range_bank Q hQ).ge ⟨heD, (e a).2⟩
  have huB : (u : ℂ) ∈ bankBand := by
    rw [bankBand, mem_ofPred_eq, Circle.norm_coe]
    constructor <;> norm_num
  have hsymm : E.symm (u : ℂ) = e a := Subtype.ext <| by rw [hmap _ huB, F.bankMap_circle, hu]
  have hsrc : e a ∈ E.source := hsymm ▸ E.map_target (htgt.symm ▸ huB)
  have hEa : E (e a) = u := by rw [← hsymm, E.right_inv (htgt.symm ▸ huB)]
  set W : ℝ → ℂ := fun t => E (e t)
  have hWc : ContinuousAt W a := (E.continuousAt hsrc).comp he.continuousAt
  -- the quotient by the direction at the start stays next to `1`
  set V : ℝ → ℂ := fun t => W t / u
  have hVa : V a = 1 := by simp [V, W, hEa]
  have hargc : ContinuousAt (fun t => arg (V t)) a :=
    (continuousAt_arg (by rw [hVa]; exact Complex.one_mem_slitPlane)).comp
      (hWc.div_const _)
  have hcw : ContinuousWithinAt c (Icc a b) a := hc a (left_mem_Icc.2 hab.le)
  have hev : ∀ᶠ t in 𝓝 a, e t ∈ E.source ∧ V t ∈ slitPlane ∧ |arg (V t)| < η / 2 ∧
      (t ∈ Icc a b → ‖c t - Q‖ < 1 / 4) := by
    refine (he.continuousAt.eventually (E.open_source.mem_nhds hsrc)).and
      (((hWc.div_const _).eventually (isOpen_slitPlane.mem_nhds
        (show W a / (u : ℂ) ∈ slitPlane by
          rw [show W a / (u : ℂ) = 1 from hVa]; exact Complex.one_mem_slitPlane))).and
      ((hargc.abs.eventually (gt_mem_nhds (show |arg (V a)| < η / 2 by
        rw [hVa, arg_one, abs_zero]; linarith))).and ?_))
    have := (hcw.sub continuousWithinAt_const).norm.eventually
      (gt_mem_nhds (show ‖c a - Q‖ < 1 / 4 by rw [hca, sub_self, norm_zero]; norm_num))
    exact eventually_nhdsWithin_iff.1 this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (δ / 2) ((b - a) / 2), lt_min (by linarith) (by linarith),
    (min_le_right _ _).trans_lt (by linarith), ?_⟩
  have hnear : ∀ t ∈ Icc a (a + min (δ / 2) ((b - a) / 2)), e t ∈ E.source ∧ V t ∈ slitPlane ∧
      |arg (V t)| < η / 2 ∧ ‖c t - Q‖ < 1 / 4 := fun t ht => by
    have h1 := min_le_left (δ / 2) ((b - a) / 2)
    have h2 := min_le_right (δ / 2) ((b - a) / 2)
    obtain ⟨g1, g2, g3, g4⟩ := hball (show dist t a < δ by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])
    exact ⟨g1, g2, g3, g4 ⟨ht.1, by linarith [ht.2]⟩⟩
  refine ⟨fun t ht => (hnear t ht).2.2.2, fun t₁ ht₁ α₁ hα₁ => ?_⟩
  -- the coordinates inside
  have hW : ∀ t ∈ Ioc a t₁, W t = ((1 + ‖c t - Q‖)⁻¹ : ℝ) * ((c t - Q) / (‖c t - Q‖ : ℂ)) ∧
      0 < ‖c t - Q‖ := fun t ht => by
    have htI : t ∈ Icc a (a + min (δ / 2) ((b - a) / 2)) := ⟨ht.1.le, ht.2.trans ht₁.2⟩
    have htb : t ∈ Ioo a b := ⟨ht.1, by
      linarith [htI.2, min_le_right (δ / 2) ((b - a) / 2)]⟩
    obtain ⟨hns, hch⟩ := hlift t htb
    have hpos : 0 < ‖c t - Q‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => hns (e ▸ hQ))
    refine ⟨?_, hpos⟩
    have h4 := (hnear t htI).2.2.2
    set n := ‖c t - Q‖
    set w : ℂ := ((1 + n)⁻¹ : ℝ) * ((c t - Q) / (n : ℂ)) with hw
    have hnw : ‖w‖ = (1 + n)⁻¹ := by
      rw [hw, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hpos.le, div_self hpos.ne',
        mul_one]
    have hlt : ‖w‖ < 1 := by rw [hnw]; exact inv_lt_one_of_one_lt₀ (by linarith)
    have hwB : w ∈ bankBand := by
      refine ⟨?_, by linarith⟩
      rw [hnw, lt_inv_comm₀ (by norm_num) (by linarith)]
      norm_num
      linarith
    have hval : F.bankMap Q w = e t := by
      rw [F.bankMap_inside hlt, hnw, inv_inv, add_sub_cancel_left, hw,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by positivity : (1 + n)⁻¹ ≠ 0)),
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hpos.ne'), add_sub_cancel, hch]
    show E (e t) = w
    rw [show e t = E.symm w from Subtype.ext (by rw [hmap w hwB, hval]),
      E.right_inv (htgt.symm ▸ hwB)]
  have hI : ∀ {t}, t ∈ Icc a t₁ → t ∈ Icc a (a + min (δ / 2) ((b - a) / 2)) := fun ht =>
    ⟨ht.1, ht.2.trans ht₁.2⟩
  obtain ⟨β₀, hβ₀⟩ := Circle.exp_surjective u
  have hWne : ∀ t ∈ Icc a t₁, V t ≠ 0 := fun t ht => Complex.slitPlane_ne_zero (hnear t (hI ht)).2.1
  -- the angle, shifted to the given one at `t₁`
  set θ : ℝ → ℝ := fun t => α₁ + (arg (V t) - arg (V t₁))
  have hWt : ∀ t ∈ Icc a t₁, W t = polarPoint ‖W t‖ (β₀ + arg (V t)) := fun t ht => by
    have hn : ‖V t‖ = ‖W t‖ := by simp [V, Circle.norm_coe]
    conv_lhs => rw [show W t = V t * u by simp [V]]
    rw [polarPoint, Circle.exp_add, hβ₀, Circle.coe_mul, Circle.coe_exp]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (V t), hn]
    ring
  obtain ⟨hW₁, hn₁⟩ := hW t₁ (right_mem_Ioc.2 ht₁.1)
  have hnorm₁ : ‖W t₁‖ = (1 + ‖c t₁ - Q‖)⁻¹ := by
    rw [hW₁, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), norm_norm, div_self hn₁.ne', mul_one]
  have hexp : Circle.exp (β₀ + arg (V t₁)) = Circle.exp α₁ := by
    have h := (hWt t₁ (right_mem_Icc.2 ht₁.1.le)).symm.trans hW₁
    rw [polarPoint, hnorm₁] at h
    have h' := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)) h
    rw [show c t₁ - Q = (‖c t₁ - Q‖ : ℂ) * Circle.exp α₁ by
      nth_rw 1 [hα₁]; ring, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hn₁.ne')] at h'
    exact Subtype.ext h'
  refine ⟨fun t => ‖W t‖, θ, ?_, ?_, ?_, fun t ht => ⟨?_, ?_⟩, hnorm₁, by simp [θ], ?_⟩
  · exact ((E.continuousOn.comp he.continuousOn fun t ht => (hnear t (hI ht)).1).norm :)
  · exact (continuousOn_const.add ((show ContinuousOn (fun t => arg (V t)) (Icc a t₁) from fun t ht =>
      ((continuousAt_arg (hnear t (hI ht)).2.1).comp_continuousWithinAt
        (((E.continuousAt (hnear t (hI ht)).1).comp he.continuousAt).continuousWithinAt.div_const _))
      ).sub continuousOn_const) :)
  · show ‖E (e a)‖ = 1
    rw [hEa, Circle.norm_coe]
  · rcases ht.1.eq_or_lt with rfl | h1
    · show ‖E (e a)‖ ∈ _
      rw [hEa, Circle.norm_coe]
      constructor <;> norm_num
    · obtain ⟨hWe, hn⟩ := hW t ⟨h1, ht.2⟩
      have := (hnear t (hI ht)).2.2.2
      show ‖W t‖ ∈ _
      rw [hWe, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), norm_norm, div_self hn.ne', mul_one]
      refine ⟨?_, inv_le_one_of_one_le₀ (by linarith)⟩
      rw [lt_inv_comm₀ (by norm_num) (by linarith)]
      norm_num
      linarith
  · have hsrct := (hnear t (hI ht)).1
    have hWB : W t ∈ bankBand := htgt ▸ E.map_source hsrct
    calc (e t : M) = E.symm (W t) := by rw [E.left_inv hsrct]
      _ = F.bankMap Q (W t) := hmap _ hWB
      _ = _ := by
        congr 1
        conv_lhs => rw [hWt t ht]
        simp only [polarPoint, θ]
        congr 2
        rw [Circle.exp_add, Circle.exp_add, Circle.exp_sub, ← hexp, Circle.exp_add,
          mul_assoc, mul_div_cancel]
  · show |α₁ + (arg (V a) - arg (V t₁)) - α₁| < η
    rw [hVa, arg_one, zero_sub, add_sub_cancel_left, abs_neg]
    linarith [(hnear t₁ (hI (right_mem_Icc.2 ht₁.1.le))).2.2.1]

end LevelFrame

end Manifold3.SeifertIsotopy

end
