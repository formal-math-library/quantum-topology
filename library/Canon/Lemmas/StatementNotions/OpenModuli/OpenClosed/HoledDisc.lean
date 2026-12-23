import Canon.StatementNotions.OpenModuli.OpenClosedFamily
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Lifting

/-!
# Discs with two holes

A closed disc with two holes is no retract of a closed ring, because the functions `z - 2` and
`z + 2` turn once about one of the holes and not about the other, while on a ring any two functions
without zeros turn in proportion. So it is neither a disc nor an annulus.

## Main result

* `StatementNotions.OpenModuli.not_isExceptional_holedDisc`
-/

open Complex Function Set Topology

namespace StatementNotions.OpenModuli

/-- The closed disc of radius `4` about `0` without the open discs of radius `1` about `2` and
`-2`. -/
def holedDisc : Set ℂ :=
  {z | ‖z‖ ≤ 4 ∧ 1 ≤ ‖z - 2‖ ∧ 1 ≤ ‖z + 2‖}

/-- Two logarithms of one function have the same changes. -/
theorem sub_eq_sub_of_exp_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {u v : A → ℂ}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ x, exp (u x) = exp (v x)) (x y : A) :
    u x - u y = v x - v y := by
  have : u x - v x = u y - v y := isCoveringMap_exp.const_of_comp (hu.sub hv)
    (fun a b => Subtype.ext (by simp [exp_sub, h])) x y
  linear_combination this

/-- A closed disc with two holes is no retract of a ring. -/
theorem not_leftInverse_holedDisc {e : holedDisc → {z : ℂ // 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}}
    {s : {z : ℂ // 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} → holedDisc} (he : Continuous e) (hs : Continuous s) :
    ¬ LeftInverse s e := fun hse => by
  have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  let q (z : ℂ) : {z : ℂ // 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} :=
    ⟨exp ((projIcc _ _ h2 z.re : ℝ) + z.im * I), by
      have h := (projIcc _ _ h2 z.re).2
      rw [norm_exp]
      simpa using ⟨h.1, (Real.exp_le_exp.2 h.2).trans_eq (Real.exp_log two_pos)⟩⟩
  have hq : Continuous q := by fun_prop
  have hqe (z : ℂ) (w : {z : ℂ // 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) (h : exp z = w.1) : q z = w := by
    have h1 := w.2
    rw [← h, norm_exp] at h1
    have h3 : z.re ∈ Icc 0 (Real.log 2) :=
      ⟨by simpa using h1.1, (Real.le_log_iff_exp_le two_pos).2 h1.2⟩
    exact Subtype.ext (by simp only [q, projIcc_of_mem h2 h3, re_add_im, h])
  -- a function without zeros turns `k` times as often as the loop
  have hL (d : ℂ) (hd : d ∉ holedDisc) : ∃ k : ℤ, ∀ (a u : ℝ → ℂ) (m : ℤ), Continuous a →
      Continuous u → a 1 = a 0 + m * (2 * Real.pi * I) → (∀ t, exp (u t) = s (q (a t)) - d) →
        u 1 - u 0 = k * m * (2 * Real.pi * I) := by
    have h0 (z : ℂ) : (s (q z) : ℂ) - d ≠ 0 := fun h => hd (sub_eq_zero.1 h ▸ (s (q z)).2)
    obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      ⟨fun z => (s (q z) : ℂ) - d, by fun_prop⟩ (a₀ := 0) (exp_log (h0 0)) h0
    replace hL (z : ℂ) : exp (L z) = s (q z) - d := congrFun hL z
    have hp (z : ℂ) : exp (L (z + 2 * Real.pi * I)) = exp (L z) := by
      have : q (z + 2 * Real.pi * I) = q z := Subtype.ext (by
        simp [q, add_mul, ← add_assoc, exp_add])
      rw [hL, hL, this]
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (hp 0)
    refine ⟨k, fun a u m ha hu ham hua => ?_⟩
    have hper : Periodic (fun z => L z - k * z) (2 * Real.pi * I) := fun z => by
      have := sub_eq_sub_of_exp_eq (u := fun z => L (z + 2 * Real.pi * I)) (by fun_prop)
        L.continuous hp z 0
      linear_combination this + hk
    have h3 := hper.int_mul m (a 0)
    rw [← ham] at h3
    have h4 := sub_eq_sub_of_exp_eq hu (L.continuous.comp ha)
      (fun t => (hua t).trans (hL _).symm) 1 0
    simp only [comp_apply] at h4
    rw [h4]
    linear_combination h3 + k * ham
  have hγ (γ : ℝ → holedDisc) (hγ : Continuous γ) (h1 : γ 1 = γ 0) : ∃ (a : ℝ → ℂ) (m : ℤ),
      Continuous a ∧ a 1 = a 0 + m * (2 * Real.pi * I) ∧ ∀ t, s (q (a t)) = γ t := by
    have h0 (t : ℝ) : (e (γ t) : ℂ) ≠ 0 := norm_pos_iff.1 (one_pos.trans_le (e (γ t)).2.1)
    obtain ⟨a, ⟨-, ha⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      ⟨fun t => (e (γ t) : ℂ), by fun_prop⟩ (a₀ := 0) (exp_log (h0 0)) h0
    replace ha (t : ℝ) : exp (a t) = e (γ t) := congrFun ha t
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (show exp (a 1) = exp (a 0) by rw [ha, ha, h1])
    exact ⟨a, m, a.continuous, hm, fun t => (congrArg s (hqe _ _ (ha t))).trans (hse _)⟩
  let w (t : ℝ) : ℂ := exp ((2 * Real.pi * t : ℝ) * I)
  have hw (t : ℝ) : ‖w t‖ = 1 := norm_exp_ofReal_mul_I _
  have hw1 : w 1 = w 0 := by simp [w]
  have h4 (t : ℝ) (c : ℂ) (hc : ‖c‖ = 4) : 1 ≤ ‖w t + c‖ := by
    have := norm_sub_le (w t + c) (w t)
    rw [add_sub_cancel_left, hc, hw] at this
    linarith
  have h2' (t : ℝ) (c : ℂ) (hc : ‖c‖ = 2) : ‖w t + c‖ ≤ 4 :=
    (norm_add_le _ _).trans (by rw [hw, hc]; norm_num)
  obtain ⟨a, m, ha, ham, hsa⟩ := hγ (fun t => ⟨w t + 2, h2' t 2 (by simp), by simp [hw], by
    simpa [add_assoc] using h4 t (2 + 2) (by norm_num)⟩) (by fun_prop) (by simp [hw1])
  obtain ⟨b, n, hb, hbn, hsb⟩ := hγ (fun t => ⟨w t - 2, h2' t (-2) (by simp), by
    simpa [sub_eq_add_neg, add_assoc] using h4 t (-2 + -2) (by norm_num), by simp [hw]⟩)
      (by fun_prop) (by simp [hw1])
  obtain ⟨k, hk⟩ := hL 2 (by simp [holedDisc])
  obtain ⟨l, hl⟩ := hL (-2) (by simp [holedDisc])
  have h5 := hk a (fun t => (2 * Real.pi * t : ℝ) * I) m ha (by fun_prop) ham (by simp [hsa, w])
  have h6 (t : ℝ) : w t + 4 ∈ slitPlane := .inl (by
    have := (abs_le.1 ((abs_re_le_norm (w t)).trans_eq (hw t))).1
    simp only [add_re, re_ofNat]
    linarith)
  have h7 := hl a (fun t => log (w t + 4)) m ha (.clog (by fun_prop) h6) ham fun t => by
    rw [exp_log (slitPlane_ne_zero (h6 t)), hsa]
    ring
  have h8 := hl b (fun t => (2 * Real.pi * t : ℝ) * I) n hb (by fun_prop) hbn (by simp [hsb, w])
  simp [hw1, Real.pi_ne_zero] at h5 h7 h8
  rcases h7 with rfl | rfl <;> simp at h5 h8

/-- The disc with two holes in terms of real and imaginary parts. -/
theorem mem_holedDisc_iff {z : ℂ} : z ∈ holedDisc ↔ z.re ^ 2 + z.im ^ 2 ≤ 16 ∧
    1 ≤ (z.re - 2) ^ 2 + z.im ^ 2 ∧ 1 ≤ (z.re + 2) ^ 2 + z.im ^ 2 := by
  simp [holedDisc, norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff]
  norm_num

/-- A closed disc with two holes is connected: vertical segments lead to the outer circle. -/
theorem isPreconnected_holedDisc : IsPreconnected holedDisc := by
  refine isPreconnected_of_forall (4 : ℂ) fun z hz => ?_
  obtain ⟨σ, hσ, hzσ⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ σ * |z.im| = z.im := by
    rcases abs_choice z.im with h | h
    exacts [⟨1, by simp, by rw [h, one_mul]⟩, ⟨-1, by simp, by rw [h]; ring⟩]
  rw [mem_holedDisc_iff] at hz
  have h := Real.sq_sqrt (sub_nonneg.2 ((le_add_of_nonneg_right (sq_nonneg z.im)).trans hz.1))
  have h' : |z.im| ≤ √(16 - z.re ^ 2) := Real.abs_le_sqrt (by linarith)
  let f (v : ℝ) : ℂ := z.re + (σ * v : ℝ) * I
  have hf (v : ℝ) : (f v).re = z.re ∧ (f v).im = σ * v := by simp [f]
  refine ⟨Metric.sphere 0 4 ∪ f '' Icc |z.im| √(16 - z.re ^ 2), union_subset (fun w hw => ?_) ?_,
    .inl (by simp), .inr ⟨_, left_mem_Icc.2 h', Complex.ext (hf _).1 ((hf _).2.trans hzσ)⟩, ?_⟩
  · have h1 := norm_sub_norm_le w 2
    have h2 := norm_sub_norm_le w (-2)
    rw [mem_sphere_zero_iff_norm.1 hw] at h1 h2
    norm_num at h1 h2
    exact ⟨(mem_sphere_zero_iff_norm.1 hw).le, one_le_two.trans h1, one_le_two.trans h2⟩
  · rintro _ ⟨v, hv, rfl⟩
    have h1 : z.im ^ 2 ≤ v ^ 2 := sq_le_sq.2 (hv.1.trans (le_abs_self v))
    have h2 : v ^ 2 ≤ 16 - z.re ^ 2 := h ▸ pow_le_pow_left₀ ((abs_nonneg _).trans hv.1) hv.2 2
    simp only [mem_holedDisc_iff, hf, mul_pow, hσ, one_mul]
    exact ⟨by linarith, by linarith, by linarith⟩
  · refine (isPreconnected_sphere (by simp) 0 4).union (f √(16 - z.re ^ 2)) ?_
      (mem_image_of_mem _ (right_mem_Icc.2 h'))
      (isPreconnected_Icc.image f (Continuous.continuousOn (by fun_prop)))
    rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_sq_add_sq, (hf _).1, (hf _).2, mul_pow, hσ, one_mul,
      h, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num

/-- **A closed disc with two holes** is neither a disc nor an annulus. -/
theorem not_isExceptional_holedDisc (x : holedDisc) : ¬ IsExceptional x := by
  have := isPreconnected_iff_preconnectedSpace.1 isPreconnected_holedDisc
  let c : holedDisc ≃ₜ connectedComponent x :=
    ((Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ x)).trans
      (Homeomorph.Set.univ _)).symm
  rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
  · -- a disc is a retract of a ring
    let ι (z : Metric.closedBall (0 : ℂ) 1) : {z : ℂ // 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := ⟨(3 + z) / 2, by
      have h1 := norm_add_le 3 (z : ℂ)
      have h2 := norm_sub_norm_le 3 (-z : ℂ)
      have h3 := mem_closedBall_zero_iff.1 z.2
      simp only [norm_neg, sub_neg_eq_add, norm_ofNat, norm_div] at h1 h2 ⊢
      constructor <;> linarith⟩
    let r (w : {z : ℂ // 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) : Metric.closedBall (0 : ℂ) 1 :=
      ⟨(2 * w - 3) / (max 1 ‖(2 * w - 3 : ℂ)‖ : ℝ), by
        rw [mem_closedBall_zero_iff, norm_div, norm_real, Real.norm_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (le_max_right _ _) (by positivity)⟩
    have hr : Continuous r := .subtype_mk (.div (by fun_prop) (by fun_prop) fun w =>
      ofReal_ne_zero.2 (one_pos.trans_le (le_max_left _ _)).ne') _
    have hrι (z) : r (ι z) = z := Subtype.ext (by
      have h1 : (2 * (ι z) - 3 : ℂ) = z := by simp only [ι]; ring
      simp only [r, h1, max_eq_left (mem_closedBall_zero_iff.1 z.2), ofReal_one, div_one])
    exact not_leftInverse_holedDisc (e := ι ∘ c.trans e) (s := (c.trans e).symm ∘ r)
      (by fun_prop) (by fun_prop) fun y => by simp [hrι]
  · exact not_leftInverse_holedDisc (c.trans e).continuous (c.trans e).symm.continuous
      (c.trans e).left_inv

end StatementNotions.OpenModuli
