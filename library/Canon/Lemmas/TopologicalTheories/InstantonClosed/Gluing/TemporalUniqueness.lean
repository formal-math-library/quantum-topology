/-
A solution near a reference in temporal gauge is the reference.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniqueness in temporal gauge

Let `b` be the difference of two solutions in temporal gauge, so `b' = H b + N` with `N` small of
second order, let `d` be the infinitesimal gauge action along the reference, so `(d ψ)' = H (d ψ)`,
and let `G` give the constraint that the flow is orthogonal to the orbits, so that `⟪b, G ψ⟫` grows
no faster than a fixed integrable rate times `‖b‖`.  If the adjoint of the linearisation with
gauge fixing can be solved, up to finitely many test paths orthogonal to the orbits, by paths of
bounded integral, then the part of `b` orthogonal to the orbits is controlled by `N`: a test
vector orthogonal to the orbits gives an adjoint solution whose function is small.  So a small
`b` that vanishes at `-∞` and is orthogonal to the test paths vanishes, without any gauge
fixing.

* `FarTopology.InstantonClosed.exists_nearly_orthogonal`: almost orthogonal decompositions.
* `FarTopology.InstantonClosed.integral_le_of_convex`: the tail of the function of an adjoint
  solution.
* `FarTopology.InstantonClosed.norm_le_of_adjoint_pairing`: the bound at one time;
  `FarTopology.InstantonClosed.norm_le_of_weightedAdjoint` for paths orthogonal to the test paths,
  `FarTopology.InstantonClosed.norm_le_of_adjoint` for the weight one.
* `FarTopology.InstantonClosed.eq_zero_of_bound`: uniqueness.
-/

open Set Filter Topology intervalIntegral
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace FarTopology.InstantonClosed

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y]

/-- Almost nearest points of the range of a linear map are almost orthogonal to it. -/
theorem exists_nearly_orthogonal (d : Y →ₗ[ℝ] X) (x : X) {η : ℝ} (hη : 0 < η) :
    ∃ ψ, ‖x - d ψ‖ ≤ 3 * ‖x‖ ∧ ‖d ψ‖ ≤ 3 * ‖x‖ ∧ ∀ φ, |⟪x - d ψ, d φ⟫| ≤ η * ‖d φ‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp, by simp, fun φ => by simpa using mul_nonneg hη.le (norm_nonneg _)⟩
  set m := min (η ^ 2) (‖x‖ ^ 2)
  have hm : 0 < m := lt_min (pow_pos hη 2) (pow_pos (norm_pos_iff.2 hx) 2)
  have hbdd : BddBelow (range fun ψ => ‖x - d ψ‖ ^ 2) :=
    ⟨0, forall_mem_range.2 fun ψ => sq_nonneg _⟩
  obtain ⟨ψ, hψ⟩ := exists_lt_of_ciInf_lt (show (⨅ ψ, ‖x - d ψ‖ ^ 2) <
    (⨅ ψ, ‖x - d ψ‖ ^ 2) + m by linarith)
  have hmin : ∀ ψ', ‖x - d ψ‖ ^ 2 ≤ ‖x - d ψ'‖ ^ 2 + m := fun ψ' => by
    linarith [ciInf_le hbdd ψ']
  have h0 := hmin 0
  rw [map_zero, sub_zero] at h0
  have hm2 : m ≤ ‖x‖ ^ 2 := min_le_right _ _
  have hle : ‖x - d ψ‖ ≤ 2 * ‖x‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rw [mul_pow]; nlinarith)
  refine ⟨ψ, hle.trans (by linarith [norm_nonneg x]), ?_, fun φ => ?_⟩
  · have h := norm_sub_le x (x - d ψ)
    rw [sub_sub_cancel] at h
    linarith
  rcases eq_or_ne (d φ) 0 with h | h
  · simp [h]
  set I := ⟪x - d ψ, d φ⟫
  set W := ‖d φ‖
  have hW : 0 < W := norm_pos_iff.2 h
  have h1 := hmin (ψ + (I / W ^ 2) • φ)
  rw [map_add, map_smul, ← sub_sub, norm_sub_sq_real (x - d ψ) ((I / W ^ 2) • d φ),
    real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
  have h2 : I ^ 2 / W ^ 2 ≤ m := by
    have e : 2 * (I / W ^ 2 * I) - (I / W ^ 2) ^ 2 * W ^ 2 = I ^ 2 / W ^ 2 := by
      field_simp
      ring
    linarith [e]
  rw [div_le_iff₀ (pow_pos hW 2)] at h2
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  exact h2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg W))

/-- **The tail bound.**  Let `r' = 2 c + e` with `c² ≤ r v` and `|e| ≤ ν r`.  Where
`c' ≥ a W² + v` and `κ √r ≤ W`, the integral of `W` is at most the change of `√v`, up to the
integral of `ν √v`. -/
theorem integral_le_of_convex {r c c' v e W ν : ℝ → ℝ} {a κ lo hi : ℝ} (hlh : lo ≤ hi)
    (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hr : ∀ t, HasDerivAt r (2 * c t + e t) t)
    (hc : ∀ t, HasDerivAt c (c' t) t) (hc'c : Continuous c') (hec : Continuous e)
    (hvc : Continuous v) (hW : Continuous W) (hνc : Continuous ν) (hr0 : ∀ t, 0 ≤ r t)
    (hv0 : ∀ t, 0 ≤ v t) (hν0 : ∀ t, 0 ≤ ν t) (hcs : ∀ t, c t ^ 2 ≤ r t * v t)
    (he : ∀ t, |e t| ≤ ν t * r t) (hle : ∀ t, κ * √(r t) ≤ W t)
    (hconv : ∀ t ∈ Icc lo hi, a * W t ^ 2 + v t ≤ c' t) :
    a * κ * ∫ t in lo..hi, W t ≤ √(v lo) + √(v hi) + ∫ t in lo..hi, ν t * √(v t) := by
  refine le_of_forall_pos_le_add fun ζ hζ => ?_
  set z := ζ / (a * κ * κ * (hi - lo) + 1) with hz
  have hz0 : 0 < z := div_pos hζ (by nlinarith [mul_nonneg (mul_nonneg ha hκ) hκ])
  set w : ℝ → ℝ := fun t => √(r t + z ^ 2)
  have hpos : ∀ t, 0 < r t + z ^ 2 := fun t => add_pos_of_nonneg_of_pos (hr0 t) (pow_pos hz0 2)
  have hw0 : ∀ t, 0 < w t := fun t => Real.sqrt_pos.2 (hpos t)
  have hsq : ∀ t, w t ^ 2 = r t + z ^ 2 := fun t => Real.sq_sqrt (hpos t).le
  have hwz : ∀ t, w t ≤ √(r t) + z := fun t => by
    nlinarith [hsq t, Real.sq_sqrt (hr0 t), Real.sqrt_nonneg (r t), hw0 t]
  have hcw : ∀ t, |c t| ≤ w t * √(v t) := fun t => by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg (hw0 t).le (Real.sqrt_nonneg _))
    rw [mul_pow, hsq t, Real.sq_sqrt (hv0 t)]
    nlinarith [hcs t, hv0 t, sq_nonneg z]
  have hw : ∀ t, HasDerivAt w ((2 * c t + e t) / (2 * w t)) t := fun t =>
    ((hr t).add_const (z ^ 2)).sqrt (hpos t).ne'
  set g' : ℝ → ℝ := fun t => (c' t * w t - c t * ((2 * c t + e t) / (2 * w t))) / w t ^ 2
  have hg : ∀ t, HasDerivAt (fun s => c s / w s) (g' t) t := fun t =>
    (hc t).div (hw t) (hw0 t).ne'
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun t => (hc t).continuousAt
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun t => (hw t).continuousAt
  have hg'c : Continuous g' :=
    ((hc'c.mul hwc).sub (hcc.mul (((hcc.const_mul 2).add hec).div (hwc.const_mul 2)
      fun t => (mul_pos two_pos (hw0 t)).ne'))).div (hwc.pow 2) fun t => (pow_pos (hw0 t) 2).ne'
  have hνv : Continuous fun t => ν t * √(v t) := hνc.mul hvc.sqrt
  have hkey : ∀ t ∈ Icc lo hi, a * κ * W t - a * κ * κ * z - ν t * √(v t) ≤ g' t := fun t ht => by
    have hw' := hw0 t
    have h1 : a * W t ^ 2 / w t - ν t * √(v t) ≤ g' t := by
      have e1 : g' t = (c' t - c t ^ 2 / w t ^ 2) / w t - c t * e t / (2 * w t ^ 3) := by
        simp only [g']
        field_simp
        ring
      have e2 : c t ^ 2 / w t ^ 2 ≤ v t := by
        rw [div_le_iff₀ (pow_pos hw' 2)]
        nlinarith [hcs t, hsq t, hv0 t, sq_nonneg z]
      have e3 : a * W t ^ 2 / w t ≤ (c' t - c t ^ 2 / w t ^ 2) / w t :=
        div_le_div_of_nonneg_right (by linarith [hconv t ht]) hw'.le
      have e4 : c t * e t / (2 * w t ^ 3) ≤ ν t * √(v t) := by
        rw [div_le_iff₀ (by positivity)]
        have h2 : |e t| ≤ ν t * w t ^ 2 :=
          (he t).trans (mul_le_mul_of_nonneg_left (by nlinarith [hsq t]) (hν0 t))
        have h3 := mul_le_mul (hcw t) h2 (abs_nonneg _) (by positivity)
        rw [← abs_mul] at h3
        have h4 : 0 ≤ ν t * √(v t) * w t ^ 3 :=
          mul_nonneg (mul_nonneg (hν0 t) (Real.sqrt_nonneg _)) (by positivity)
        nlinarith [le_abs_self (c t * e t)]
      linarith
    refine le_trans (sub_le_sub_right ?_ _) h1
    rw [le_div_iff₀ hw']
    have h4 : κ * w t ≤ W t + κ * z := by nlinarith [hle t, hwz t]
    rcases le_or_gt (W t) (κ * z) with h | h
    · have h5 : a * κ * W t - a * κ * κ * z ≤ 0 := by nlinarith [mul_nonneg ha hκ]
      nlinarith [hw0 t, mul_nonneg ha (sq_nonneg (W t))]
    · nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg ha (sub_pos.2 h).le),
        mul_nonneg ha (sq_nonneg (κ * z))]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
    (hg'c.intervalIntegrable lo hi)
  have hb : ∀ t, |c t / w t| ≤ √(v t) := fun t => by
    rw [abs_div, abs_of_pos (hw0 t), div_le_iff₀ (hw0 t), mul_comm]
    exact hcw t
  have hmono : a * κ * (∫ t in lo..hi, W t) - a * κ * κ * z * (hi - lo) -
      ∫ t in lo..hi, ν t * √(v t) ≤ ∫ t in lo..hi, g' t := by
    have hWi := (hW.const_mul (a * κ)).intervalIntegrable (μ := MeasureTheory.volume) lo hi
    have hci := _root_.intervalIntegrable_const (μ := MeasureTheory.volume) (a := lo) (b := hi)
      (c := a * κ * κ * z)
    have hνi := hνv.intervalIntegrable (μ := MeasureTheory.volume) lo hi
    have h := intervalIntegral.integral_mono_on hlh ((hWi.sub hci).sub hνi)
      (hg'c.intervalIntegrable lo hi) fun t ht => (hkey t ht)
    rw [intervalIntegral.integral_sub (hWi.sub hci) hνi, intervalIntegral.integral_sub hWi hci,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have hzb : a * κ * κ * z * (hi - lo) ≤ ζ := by
    rw [hz, mul_comm (a * κ * κ), mul_assoc, div_mul_eq_mul_div,
      div_le_iff₀ (by nlinarith [mul_nonneg (mul_nonneg ha hκ) hκ])]
    nlinarith
  rw [hint] at hmono
  linarith [(abs_le.1 (hb hi)).2, (abs_le.1 (hb lo)).1]

/-- A continuous function is somewhere at most twice its integral over an interval of length one
half. -/
theorem exists_le_two_mul_integral {g : ℝ → ℝ} (hg : Continuous g) (l : ℝ) :
    ∃ s ∈ Icc l (l + 1 / 2), g s ≤ 2 * ∫ t in l..l + 1 / 2, g t := by
  obtain ⟨s, hs, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by norm_num : l ≤ l + 1 / 2)) hg.continuousOn
  refine ⟨s, hs, ?_⟩
  have h := intervalIntegral.integral_mono_on (by norm_num : l ≤ l + 1 / 2)
    (_root_.intervalIntegrable_const (μ := MeasureTheory.volume) (c := g s))
    (hg.intervalIntegrable l _) hmin
  simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h
  linarith

variable {d G : ℝ → Y →ₗ[ℝ] X} {H : ℝ → X →ₗ[ℝ] X} {a κ : ℝ}

/-- **The function of an adjoint solution is small** where the right hand side is nearly
orthogonal to the orbits: the bound of the integral of `‖d p‖` over every long interval.  Here
`r = ⟪p, Φ p⟫`, `c = ⟪p, Φ p'⟫` and `v = ⟪p', Φ p'⟫` for a weight `Φ` which is constant outside
`[lo, hi]`. -/
theorem eventually_integral_norm_le {p : ℝ → Y} {f : ℝ → X} {r c c' v e ν : ℝ → ℝ}
    {t₀ τ δ A Ω lo hi : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hA : 0 < A) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4)
    (hκd : ∀ t, κ * √(r t) ≤ ‖d t (p t)‖) (hrd : ∀ t, HasDerivAt r (2 * c t + e t) t)
    (hc : ∀ t, HasDerivAt c (c' t) t) (hc'c : Continuous c') (hec : Continuous e)
    (hvc : Continuous v) (hr0 : ∀ t, 0 ≤ r t) (hv0 : ∀ t, 0 ≤ v t)
    (hcs : ∀ t, c t ^ 2 ≤ r t * v t) (he : ∀ t, |e t| ≤ ν t * r t)
    (hνc : Continuous ν) (hν : ∀ t, ν t ∈ Icc 0 Ω)
    (hlh : lo ≤ hi) (hν1 : ∀ t, t ∉ Icc lo hi → ν t = 0)
    (hdp : Continuous fun t => d t (p t))
    (hineq : ∀ t, a * ‖d t (p t)‖ ^ 2 + v t + ⟪f t, d t (p t)⟫ ≤ c' t)
    (hsupp : ∀ t, t ∉ Icc (t₀ - τ) (t₀ + τ) → f t = 0)
    (hf : ∀ t, |⟪f t, d t (p t)⟫| ≤ δ * ‖d t (p t)‖) (hfc : Continuous f)
    (hrl : Tendsto r (cocompact ℝ) (𝓝 0)) (hvl : Tendsto v (cocompact ℝ) (𝓝 0))
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ R in atTop, ∫ t in -R..R, ‖d t (p t)‖ ≤
      (2 / a + (4 + 2 * (Ω * max 1 (hi - lo))) / (a * κ) + 1) * (A * (δ ^ 2 * τ / a + ζ) + 1 / A) +
        2 * ζ / (a * κ) := by
  set W : ℝ → ℝ := fun t => ‖d t (p t)‖
  have hWc : Continuous W := hdp.norm
  have hsmall : ∀ᶠ R in atTop, (√(r R) * √(v R) + √(r (-R)) * √(v (-R)) < ζ) ∧
      √(v R) < ζ ∧ √(v (-R)) < ζ := by
    have hpos : Tendsto (fun R : ℝ => R) atTop (cocompact ℝ) :=
      tendsto_id.mono_right atTop_le_cocompact
    have hneg : Tendsto (fun R : ℝ => -R) atTop (cocompact ℝ) :=
      tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact
    have hr' : Tendsto (fun t => √(r t)) (cocompact ℝ) (𝓝 0) := by simpa using hrl.sqrt
    have hv' : Tendsto (fun t => √(v t)) (cocompact ℝ) (𝓝 0) := by simpa using hvl.sqrt
    have h := ((hr'.comp hpos).mul (hv'.comp hpos)).add ((hr'.comp hneg).mul (hv'.comp hneg))
    simp only [mul_zero, add_zero] at h
    exact (h.eventually_lt_const hζ).and (((hv'.comp hpos).eventually_lt_const hζ).and
      ((hv'.comp hneg).eventually_lt_const hζ))
  filter_upwards [hsmall, eventually_ge_atTop (|t₀| + 1),
    eventually_ge_atTop (max (-lo) hi)] with R hR hR1 hRwin
  obtain ⟨hR₀, hR₂, hR₃⟩ := hR
  have hl : -R ≤ t₀ - 1 := by linarith [neg_abs_le t₀]
  have hr : t₀ + 1 ≤ R := by linarith [le_abs_self t₀]
  -- the energy
  set F : ℝ → ℝ := fun t => v t + a / 2 * W t ^ 2
  have hFc : Continuous F := hvc.add ((hWc.pow 2).const_mul _)
  have hF0 : ∀ t, 0 ≤ F t := fun t =>
    add_nonneg (hv0 t) (by positivity)
  set k : ℝ → ℝ := fun t => -⟪f t, d t (p t)⟫ - a / 2 * W t ^ 2
  have hkc : Continuous k := (hfc.inner hdp).neg.sub ((hWc.pow 2).const_mul _)
  set E := δ ^ 2 * τ / a + ζ
  have henergy : ∫ t in -R..R, F t ≤ E := by
    have h1 : ∫ t in -R..R, (F t - k t) ≤ ∫ t in -R..R, c' t :=
      intervalIntegral.integral_mono_on (by linarith) ((hFc.sub hkc).intervalIntegrable _ _)
        (hc'c.intervalIntegrable _ _) fun t _ => by
          simp only [F, k, W]
          linarith [hineq t]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hc t)
      (hc'c.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hFc.intervalIntegrable _ _) (hkc.intervalIntegrable _ _)] at h1
    have hk0 : ∀ t, t ∉ Icc (t₀ - τ) (t₀ + τ) → k t ≤ 0 := fun t ht => by
      simp only [k, hsupp t ht, inner_zero_left, neg_zero, zero_sub]
      have : 0 ≤ a / 2 * W t ^ 2 := by positivity
      linarith
    have hkb : ∀ t, k t ≤ δ ^ 2 / (2 * a) := fun t => by
      simp only [k]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [(abs_le.1 (hf t)).1, sq_nonneg (δ - a * W t), norm_nonneg (d t (p t))]
    have h2 : ∫ t in -R..R, k t ≤ δ ^ 2 * τ / a := by
      rw [← integral_add_adjacent_intervals (hkc.intervalIntegrable (-R) (t₀ - τ))
        (hkc.intervalIntegrable _ R),
        ← integral_add_adjacent_intervals (hkc.intervalIntegrable (t₀ - τ) (t₀ + τ))
        (hkc.intervalIntegrable _ R)]
      have hside : ∀ {l r : ℝ}, l ≤ r → (∀ t ∈ Ioo l r, t ∉ Icc (t₀ - τ) (t₀ + τ)) →
          ∫ t in l..r, k t ≤ 0 := fun {l r} hlr h => by
        refine (intervalIntegral.integral_mono_on_of_le_Ioo hlr (hkc.intervalIntegrable _ _)
          (continuous_zero.intervalIntegrable _ _) fun t ht => hk0 t (h t ht)).trans_eq ?_
        simp
      have e1 := hside (show -R ≤ t₀ - τ by linarith) fun t ht h => ht.2.not_ge h.1
      have e2 := hside (show t₀ + τ ≤ R by linarith) fun t ht h => ht.1.not_ge h.2
      have e3 : ∫ t in (t₀ - τ)..(t₀ + τ), k t ≤ δ ^ 2 * τ / a := by
        refine (intervalIntegral.integral_mono_on (by linarith) (hkc.intervalIntegrable _ _)
          _root_.intervalIntegrable_const fun t _ => hkb t).trans_eq ?_
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        field_simp
        ring
      linarith
    have hcb : ∀ t, |c t| ≤ √(r t) * √(v t) := fun t => by
      rw [← Real.sqrt_mul (hr0 t)]
      exact Real.abs_le_sqrt (hcs t)
    have h3 := abs_le.1 (hcb R)
    have h4 := abs_le.1 (hcb (-R))
    simp only [E]
    linarith [h3.2, h4.1]
  have hE0 : 0 ≤ E := by positivity
  have hsub : ∀ {l r : ℝ}, -R ≤ l → l ≤ r → r ≤ R → ∫ t in l..r, F t ≤ E := fun {l r} h1 h2 h3 =>
    (intervalIntegral.integral_mono_interval h1 h2 h3
      (MeasureTheory.ae_of_all _ hF0) (hFc.intervalIntegrable _ _)).trans henergy
  have hlin : ∀ {l r : ℝ}, -R ≤ l → l ≤ r → r ≤ R → r - l ≤ 2 →
      (∫ t in l..r, W t ≤ 2 / a * (A * E) + 1 / A) ∧
        ∫ t in l..r, √(v t) ≤ A * E + 1 / A := fun {l r} h1 h2 h3 h4 => by
    have hg : ∀ {g : ℝ → ℝ} {C : ℝ}, Continuous g → (∀ t, C * g t ^ 2 ≤ F t) → 0 < C →
        ∫ t in l..r, g t ≤ A * E / C + 1 / A := fun {g C} hgc hgF hC => by
      have hle : ∀ t, g t ≤ A / C * F t + 1 / (4 * A) := fun t => by
        have e : A * g t ^ 2 ≤ A / C * F t := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hC]
          nlinarith [mul_le_mul_of_nonneg_left (hgF t) hA.le]
        have e' : g t ≤ A * g t ^ 2 + 1 / (4 * A) := by
          rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (2 * A * g t - 1)]
        linarith
      refine (intervalIntegral.integral_mono_on h2 (hgc.intervalIntegrable _ _)
        (((hFc.const_mul _).add continuous_const).intervalIntegrable _ _) fun t _ => hle t).trans ?_
      simp only [Pi.add_apply]
      rw [intervalIntegral.integral_add ((hFc.const_mul _).intervalIntegrable _ _)
        _root_.intervalIntegrable_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      refine add_le_add ((mul_le_mul_of_nonneg_left (hsub h1 h2 h3) (by positivity)).trans_eq
        (by ring)) ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hA]
      nlinarith
    refine ⟨(hg hWc (fun t => ?_) (half_pos ha)).trans_eq (by ring),
      (hg hvc.sqrt (fun t => ?_) one_pos).trans_eq (by ring)⟩
    · exact le_add_of_nonneg_left (hv0 t)
    · rw [one_mul, Real.sq_sqrt (hv0 t)]; exact le_add_of_nonneg_right (by positivity)
  have hmid := (hlin hl (by linarith) hr (by linarith)).1
  -- the tails
  have hνv : Continuous fun t => ν t * √(v t) := hνc.mul hvc.sqrt
  have hνv0 : ∀ t, 0 ≤ ν t * √(v t) := fun t => mul_nonneg (hν t).1 (Real.sqrt_nonneg _)
  have hΩ0 : 0 ≤ Ω := (hν 0).1.trans (hν 0).2
  set Ω₁ := Ω * max 1 (hi - lo)
  have hνI : ∫ t in -R..R, ν t * √(v t) ≤ Ω₁ * (A * E + 1 / A) := by
    have hR0 : -R ≤ lo := by linarith [le_max_left (-lo) hi]
    have hR1' : hi ≤ R := (le_max_right _ _).trans hRwin
    rw [← integral_add_adjacent_intervals (hνv.intervalIntegrable (-R) lo)
      (hνv.intervalIntegrable _ R),
      ← integral_add_adjacent_intervals (hνv.intervalIntegrable lo hi)
      (hνv.intervalIntegrable _ R)]
    have hside : ∀ {l r : ℝ}, l ≤ r → (∀ t ∈ Ioo l r, t ∉ Icc lo hi) →
        ∫ t in l..r, ν t * √(v t) ≤ 0 := fun {l r} hlr h => by
      refine (intervalIntegral.integral_mono_on_of_le_Ioo hlr (hνv.intervalIntegrable _ _)
        (continuous_zero.intervalIntegrable _ _) fun t ht => ?_).trans_eq (by simp)
      simp [hν1 t (h t ht)]
    have e1 := hside hR0 fun t ht h => ht.2.not_ge h.1
    have e2 := hside hR1' fun t ht h => ht.1.not_ge h.2
    have hle : ∀ t, ν t * √(v t) ≤ Ω * (A * F t + 1 / (4 * A)) := fun t => by
      refine mul_le_mul (hν t).2 ?_ (Real.sqrt_nonneg _) hΩ0
      have h1 : A * v t ≤ A * F t :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hA.le
      have h2 : √(v t) - A * v t ≤ 1 / (4 * A) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (2 * A * √(v t) - 1),
          congrArg (A ^ 2 * ·) (Real.mul_self_sqrt (hv0 t))]
      linarith
    have e3 := intervalIntegral.integral_mono_on hlh
      (hνv.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (((hFc.const_mul A).add continuous_const).const_mul Ω |>.intervalIntegrable _ _)
      fun t _ => hle t
    simp only [Pi.add_apply] at e3
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hFc.const_mul _).intervalIntegrable _ _)
        _root_.intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at e3
    have e4 : A * (∫ t in lo..hi, F t) + (hi - lo) * (1 / (4 * A)) ≤
        max 1 (hi - lo) * (A * E + 1 / A) := by
      have h1 := mul_le_mul_of_nonneg_left (hsub hR0 hlh hR1') hA.le
      have h2 : 0 ≤ A * E := by positivity
      have h3 : (1 : ℝ) ≤ max 1 (hi - lo) := le_max_left _ _
      have h4 : (hi - lo) * (1 / (4 * A)) ≤ max 1 (hi - lo) * (1 / A) :=
        mul_le_mul (le_max_right _ _) (one_div_le_one_div_of_le hA (by linarith)) (by positivity)
          (by linarith)
      nlinarith
    have e5 := mul_le_mul_of_nonneg_left e4 hΩ0
    simp only [Ω₁]
    linarith
  have htail : ∀ {l r : ℝ}, -R ≤ l → l ≤ r → r ≤ R → (∀ t ∈ Icc l r, f t = 0) →
      a * κ * ∫ t in l..r, W t ≤ √(v l) + √(v r) + Ω₁ * (A * E + 1 / A) :=
    fun {l r} h1 hlr h2 h0 => by
    refine (integral_le_of_convex hlr ha.le hκ.le hrd hc hc'c hec hvc hWc hνc hr0 hv0
      (fun t => (hν t).1) hcs he hκd fun t ht => ?_).trans (add_le_add le_rfl ?_)
    · simpa [h0 t ht] using hineq t
    · exact (intervalIntegral.integral_mono_interval h1 hlr h2
        (MeasureTheory.ae_of_all _ hνv0) (hνv.intervalIntegrable _ _)).trans hνI
  obtain ⟨s, hs, hs'⟩ := exists_le_two_mul_integral hvc.sqrt (t₀ + 1 / 2)
  obtain ⟨s₁, hs₁, hs₁'⟩ := exists_le_two_mul_integral hvc.sqrt (t₀ - 1)
  have hs2 := (hlin (l := t₀ + 1 / 2) (r := t₀ + 1 / 2 + 1 / 2) (by linarith) (by linarith)
    (by linarith) (by norm_num)).2
  have hs3 := (hlin (l := t₀ - 1) (r := t₀ - 1 + 1 / 2) (by linarith) (by linarith)
    (by linarith) (by norm_num)).2
  have hW0 : ∀ t, 0 ≤ W t := fun t => norm_nonneg _
  have hrr : a * κ * ∫ t in (t₀ + 1)..R, W t ≤ (2 + Ω₁) * (A * E + 1 / A) + ζ := by
    refine le_trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
      (c := s) (d := R) (by linarith [hs.2]) hr le_rfl (MeasureTheory.ae_of_all _ hW0)
      (hWc.intervalIntegrable _ _)) (by positivity)) ?_
    refine (htail (by linarith [hs.1]) (by linarith [hs.2]) le_rfl fun t ht =>
      hsupp t fun h => ?_).trans (by linarith)
    linarith [h.2, hs.1, ht.1]
  have hll : a * κ * ∫ t in -R..(t₀ - 1), W t ≤ (2 + Ω₁) * (A * E + 1 / A) + ζ := by
    refine le_trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
      (c := -R) (d := s₁) le_rfl hl (by linarith [hs₁.1]) (MeasureTheory.ae_of_all _ hW0)
      (hWc.intervalIntegrable _ _)) (by positivity)) ?_
    exact (htail le_rfl (by linarith [hs₁.1]) (by linarith [hs₁.2]) fun t ht => hsupp t fun h => by
      linarith [h.1, ht.2, hs₁.2]).trans (by linarith)
  show ∫ t in -R..R, W t ≤ _
  rw [← integral_add_adjacent_intervals (hWc.intervalIntegrable (-R) (t₀ - 1))
    (hWc.intervalIntegrable _ R),
    ← integral_add_adjacent_intervals (hWc.intervalIntegrable (t₀ - 1) (t₀ + 1))
    (hWc.intervalIntegrable _ R)]
  have hak : 0 < a * κ := mul_pos ha hκ
  rw [mul_comm (a * κ), ← le_div_iff₀ hak] at hrr hll
  have e : (2 / a + (4 + 2 * Ω₁) / (a * κ) + 1) * (A * E + 1 / A) + 2 * ζ / (a * κ) =
      (2 / a * (A * E) + 1 / A) + 2 / a * (1 / A) + A * E +
        2 * (((2 + Ω₁) * (A * E + 1 / A) + ζ) / (a * κ)) := by ring
  rw [e]
  have : 0 ≤ 2 / a * (1 / A) + A * E := by positivity
  linarith

/-- The second derivative of the function of an adjoint solution, against the function. -/
theorem mul_sq_add_inner_le {p p' p'' : ℝ → Y} {u u' f g : ℝ → X}
    (hG : ∀ t ψ, a * ‖d t ψ‖ ^ 2 ≤ ⟪G t ψ, d t ψ⟫)
    (hd : ∀ t ψ, HasDerivAt (fun s => d s ψ) (H t (d t ψ)) t)
    (hp' : ∀ t, HasDerivAt p' (p'' t) t) (hu : ∀ t, HasDerivAt u (u' t) t)
    (hrow : ∀ t ψ, ⟪u t, d t ψ⟫ = -⟪p' t, ψ⟫)
    (hrow' : ∀ t x, ⟪u' t + G t (p t) + f t - g t, x⟫ + ⟪u t, H t x⟫ = 0)
    (hg : ∀ t ψ, ⟪g t, d t ψ⟫ = 0) (t : ℝ) :
    a * ‖d t (p t)‖ ^ 2 + ⟪f t, d t (p t)⟫ ≤ ⟪p t, p'' t⟫ := by
  have h1 : HasDerivAt (fun s => ⟪u s, d s (p t)⟫)
      (⟪u t, H t (d t (p t))⟫ + ⟪u' t, d t (p t)⟫) t := (hu t).inner ℝ (hd t (p t))
  have h2 : HasDerivAt (fun s => ⟪u s, d s (p t)⟫) (-⟪p'' t, p t⟫) t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (.of_eq (funext fun s => hrow s (p t)))
    simpa using ((hp' t).inner ℝ (hasDerivAt_const t (p t))).fun_neg
  have h3 := h1.unique h2
  have h4 := hrow' t (d t (p t))
  simp only [inner_sub_left, inner_add_left, hg, sub_zero] at h4
  have h5 := hG t (p t)
  rw [real_inner_comm (p'' t) (p t)]
  linarith

/-- A smooth cut-off of height and width `τ` around `t₀`. -/
theorem exists_cutoff (t₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, ρ t ∈ Icc 0 τ) ∧
      (∀ t, t ∉ Icc (t₀ - τ) (t₀ + τ) → ρ t = 0) ∧
      ∀ t ∈ Icc (t₀ - τ / 2) (t₀ + τ / 2), τ / 2 ≤ ρ t := by
  let φ : ContDiffBump t₀ := ⟨τ / 2, τ, half_pos hτ, half_lt_self hτ⟩
  refine ⟨fun t => τ * φ t, contDiff_const.mul φ.contDiff, fun t =>
    ⟨mul_nonneg hτ.le φ.nonneg, mul_le_of_le_one_right hτ.le φ.le_one⟩, fun t ht => ?_,
    fun t ht => ?_⟩
  · show τ * φ t = 0
    rw [φ.zero_of_le_dist ?_, mul_zero]
    show τ ≤ dist t t₀
    rw [Real.dist_eq]
    by_contra! hlt
    exact ht ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩
  · show τ / 2 ≤ τ * φ t
    rw [φ.one_of_mem_closedBall ?_, mul_one]
    · linarith
    · rw [Metric.mem_closedBall, Real.dist_eq, show φ.rIn = τ / 2 from rfl]
      exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] in
/-- Against a cut-off around `t₀` a continuous path is nearly constant. -/
theorem mul_inner_sub_le_integral_cutoff {b : ℝ → X} (hb : Continuous b) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (hρ0 : ∀ t, 0 ≤ ρ t) {t₀ τ ν : ℝ} (hτ : 0 ≤ τ) (f₀ : X)
    (h : ∀ t ∈ Icc (t₀ - τ) (t₀ + τ), ‖b t - b t₀‖ ≤ ν) :
    (∫ t in (t₀ - τ)..(t₀ + τ), ρ t) * (⟪b t₀, f₀⟫ - ν * ‖f₀‖) ≤
      ∫ t in (t₀ - τ)..(t₀ + τ), ⟪b t, ρ t • f₀⟫ := by
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on (by linarith) ((hρ.mul_const _).intervalIntegrable _ _)
    ((hb.inner (hρ.smul continuous_const)).intervalIntegrable _ _) fun t ht => ?_
  simp only [real_inner_smul_right]
  refine mul_le_mul_of_nonneg_left ?_ (hρ0 t)
  have h2 := (abs_le.1 (abs_real_inner_le_norm (b t - b t₀) f₀)).1
  rw [inner_sub_left] at h2
  linarith [mul_le_mul_of_nonneg_right (h t ht) (norm_nonneg f₀)]

/-- A cut-off of height at least `τ / 2` on an interval of length `τ` has at least half the square
of `τ` as integral. -/
theorem sq_div_two_le_integral_cutoff {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ t, 0 ≤ ρ t)
    {t₀ τ : ℝ} (hτ : 0 ≤ τ) (h : ∀ t ∈ Icc (t₀ - τ / 2) (t₀ + τ / 2), τ / 2 ≤ ρ t) :
    τ ^ 2 / 2 ≤ ∫ t in (t₀ - τ)..(t₀ + τ), ρ t := by
  refine le_trans ?_ (intervalIntegral.integral_mono_interval (a := t₀ - τ / 2) (b := t₀ + τ / 2)
    (by linarith) (by linarith) (by linarith)
    (MeasureTheory.ae_of_all _ hρ0) (hρ.intervalIntegrable _ _))
  refine le_trans (le_of_eq ?_) (intervalIntegral.integral_mono_on (f := fun _ => τ / 2)
    (by linarith) _root_.intervalIntegrable_const (hρ.intervalIntegrable _ _) h)
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] in
/-- A cut-off of width and height `τ` times a vector nearly orthogonal to the orbits at its centre
is nearly orthogonal to them, with an error of the square of `τ`. -/
theorem abs_inner_cutoff_le {Z : Type*} {δ : ℝ → Z → X} {f₀ : X} {ρ : ℝ → ℝ} {t₀ τ L M : ℝ}
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hρ : ∀ t, ρ t ∈ Icc 0 τ)
    (hρs : ∀ t, t ∉ Icc (t₀ - τ) (t₀ + τ) → ρ t = 0) (hL : 0 ≤ L) (hf : ‖f₀‖ ≤ M)
    (hlip : ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ∀ φ, ‖δ t φ - δ t₀ φ‖ ≤ L * |t - t₀| * ‖δ t φ‖)
    (horth : ∀ φ, |⟪f₀, δ t₀ φ⟫| ≤ τ * ‖δ t₀ φ‖) (t : ℝ) (φ : Z) :
    |⟪ρ t • f₀, δ t φ⟫| ≤ (1 + L + M * L) * τ ^ 2 * ‖δ t φ‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hf
  by_cases h : t ∈ Icc (t₀ - τ) (t₀ + τ)
  swap
  · rw [hρs t h, zero_smul, inner_zero_left, abs_zero]
    positivity
  have htt : |t - t₀| ≤ τ := abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  have ht : t ∈ Icc (t₀ - 1) (t₀ + 1) := ⟨by linarith [h.1], by linarith [h.2]⟩
  have h1 : ‖δ t φ - δ t₀ φ‖ ≤ L * τ * ‖δ t φ‖ := (hlip t ht φ).trans (by gcongr)
  have h2 : ‖δ t₀ φ‖ ≤ (1 + L) * ‖δ t φ‖ := by
    have h' := norm_le_insert' (δ t₀ φ) (δ t φ)
    rw [norm_sub_rev] at h'
    nlinarith [mul_le_mul_of_nonneg_left hτ1 (mul_nonneg hL (norm_nonneg (δ t φ)))]
  have h3 : |⟪f₀, δ t φ⟫| ≤ (1 + L + M * L) * τ * ‖δ t φ‖ := by
    rw [show δ t φ = δ t₀ φ + (δ t φ - δ t₀ φ) by abel, inner_add_right, add_sub_cancel]
    refine (abs_add_le _ _).trans (le_trans (add_le_add ((horth φ).trans
      (mul_le_mul_of_nonneg_left h2 hτ)) ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul hf h1 (norm_nonneg _) hM))) (le_of_eq ?_))
    ring
  rw [real_inner_smul_left, abs_mul, abs_of_nonneg (hρ t).1]
  calc ρ t * |⟪f₀, δ t φ⟫| ≤ τ * ((1 + L + M * L) * τ * ‖δ t φ‖) :=
        mul_le_mul (hρ t).2 h3 (abs_nonneg _) hτ
    _ = _ := by ring

/-- The inequality of Cauchy and Schwarz for a weight. -/
theorem sq_inner_le_of_weight {L : Y →ₗ[ℝ] Y} (hL : ∀ φ ψ, ⟪L φ, ψ⟫ = ⟪φ, L ψ⟫)
    (hL0 : ∀ φ, 0 ≤ ⟪φ, L φ⟫) (φ ψ : Y) : ⟪φ, L ψ⟫ ^ 2 ≤ ⟪φ, L φ⟫ * ⟪ψ, L ψ⟫ := by
  have h : ∀ s : ℝ, 0 ≤ ⟪ψ, L ψ⟫ * (s * s) + 2 * ⟪φ, L ψ⟫ * s + ⟪φ, L φ⟫ := fun s => by
    have e : ⟪φ + s • ψ, L (φ + s • ψ)⟫ =
        ⟪ψ, L ψ⟫ * (s * s) + 2 * ⟪φ, L ψ⟫ * s + ⟪φ, L φ⟫ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]
      rw [show ⟪ψ, L φ⟫ = ⟪φ, L ψ⟫ by rw [← hL, real_inner_comm]]
      ring
    exact e ▸ hL0 _
  have hdisc := discrim_le_zero h
  rw [discrim] at hdisc
  nlinarith

variable {Φ Φ' : ℝ → Y →ₗ[ℝ] Y} {σ : ℝ → ℝ} {Ω : ℝ}
variable {ι : Type*} [Fintype ι] {h : ι → ℝ → X} {b N : ℝ → X} {y : ℝ → ℝ}
  {D S ε c Yb : ℝ}

/-- **The pairing with a right hand side**: of the derivative of `⟪u, b⟫` only the terms with `N`
and with the test paths and the one with the small function of the adjoint solution remain. -/
theorem integral_inner_le_of_adjoint {p p' p'' : ℝ → Y} {u u' f : ℝ → X} {m : ι → ℝ}
    {t₀ τ δ A U ζ lo hi : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hΦ : ∀ t φ ψ, ⟪Φ t φ, ψ⟫ = ⟪φ, Φ t ψ⟫)
    (hΦ0 : ∀ t ψ, 0 ≤ ⟪ψ, Φ t ψ⟫) (hΦ' : ∀ t ψ, |⟪ψ, Φ' t ψ⟫| ≤ σ t * ⟪ψ, Φ t ψ⟫)
    (hσc : Continuous σ) (hσ : ∀ t, σ t ∈ Icc 0 Ω) (hlh : lo ≤ hi)
    (hσ0 : ∀ t, t ∉ Icc lo hi → σ t = 0)
    (hκd : ∀ t ψ, κ * √⟪ψ, Φ t ψ⟫ ≤ ‖d t ψ‖)
    (hG : ∀ t ψ, a * ‖d t ψ‖ ^ 2 ≤ ⟪G t ψ, d t ψ⟫)
    (hd : ∀ t ψ, HasDerivAt (fun s => d s ψ) (H t (d t ψ)) t)
    (hh : ∀ i, Continuous (h i)) (horth : ∀ i t ψ, ⟪h i t, d t ψ⟫ = 0)
    (hb : ∀ t, HasDerivAt b (H t (b t) + N t) t) (hNc : Continuous N) (hS : ∀ t, ‖b t‖ ≤ S)
    (hgauss : ∀ t ψ, |⟪b t, G t ψ⟫| ≤ y t * ‖d t ψ‖) (hy : ∀ t, y t ∈ Icc 0 Yb)
    (hp : ∀ t, HasDerivAt p (p' t) t) (hp'c : Continuous p')
    (hq : ∀ t, HasDerivAt (fun s => Φ s (p' s)) (p'' t) t)
    (hr : ∀ t, HasDerivAt (fun s => ⟪p s, Φ s (p s)⟫)
      (2 * ⟪p t, Φ t (p' t)⟫ + ⟪p t, Φ' t (p t)⟫) t)
    (hec : Continuous fun t => ⟪p t, Φ' t (p t)⟫)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hp''c : Continuous p'')
    (hdp : Continuous fun t => d t (p t)) (hGp : Continuous fun t => G t (p t))
    (hrow : ∀ t ψ, ⟪u t, d t ψ⟫ = -⟪Φ t (p' t), ψ⟫)
    (hrow' : ∀ t x, ⟪u' t + G t (p t) + f t - ∑ i, m i • h i t, x⟫ + ⟪u t, H t x⟫ = 0)
    (hp0 : Tendsto (fun t => ⟪p t, Φ t (p t)⟫) (cocompact ℝ) (𝓝 0))
    (hp'0 : Tendsto (fun t => ⟪p' t, Φ t (p' t)⟫) (cocompact ℝ) (𝓝 0))
    (hu0 : Tendsto (fun t => ‖u t‖) (cocompact ℝ) (𝓝 0))
    (hU : ∀ᶠ R in atTop,
      (∫ t in -R..R, ⟪u t, N t⟫) + ∑ i, m i * ∫ t in -R..R, ⟪b t, h i t⟫ ≤ U)
    (hA : 0 < A) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4)
    (hfc : Continuous f) (hfs : ∀ t, t ∉ Icc (t₀ - τ) (t₀ + τ) → f t = 0)
    (hfd : ∀ t φ, |⟪f t, d t φ⟫| ≤ δ * ‖d t φ‖) (hζ : 0 < ζ) :
    ∫ t in (t₀ - τ)..(t₀ + τ), ⟪b t, f t⟫ ≤
      U + Yb * ((2 / a + (4 + 2 * (Ω * max 1 (hi - lo))) / (a * κ) + 1) *
      (A * (δ ^ 2 * τ / a + ζ) + 1 / A) + 2 * ζ / (a * κ)) + ζ := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS t₀)
  have hY0 : 0 ≤ Yb := (hy t₀).1.trans (hy t₀).2
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun t => (hb t).continuousAt
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hineq := mul_sq_add_inner_le (g := fun t => ∑ i, m i • h i t) hG hd hq hu hrow hrow'
    fun t ψ => by simp [sum_inner, real_inner_smul_left, horth]
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hp t).continuousAt
  have hqc : Continuous fun t => Φ t (p' t) :=
    continuous_iff_continuousAt.2 fun t => (hq t).continuousAt
  have hW := eventually_integral_norm_le (Ω := Ω) (v := fun t => ⟪p' t, Φ t (p' t)⟫) (f := f)
    (c' := fun t => ⟪p t, p'' t⟫ + ⟪p' t, Φ t (p' t)⟫)
    (e := fun t => ⟪p t, Φ' t (p t)⟫) ha hκ hA hτ hτ1 (fun t => hκd t (p t)) hr
    (fun t => (hp t).inner ℝ (hq t)) ((hpc.inner hp''c).add (hp'c.inner hqc)) hec
    (hp'c.inner hqc) (fun t => hΦ0 t _) (fun t => hΦ0 t _)
    (fun t => sq_inner_le_of_weight (hΦ t) (hΦ0 t) _ _) (fun t => hΦ' t _) hσc hσ hlh hσ0 hdp
    (fun t => by linarith [hineq t]) hfs (fun t => hfd t (p t)) hfc hp0 hp'0 hζ
  obtain ⟨R, hRW, hRu, hR1, hRU⟩ := (hW.and
      (((((hu0.comp (tendsto_id.mono_right atTop_le_cocompact)).add
        (hu0.comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact))).const_mul
          S).eventually_lt_const (u := ζ) (by simpa using hζ)).and
        ((eventually_ge_atTop (|t₀| + 1)).and hU))).exists
  have hbf : Continuous fun t => ⟪b t, f t⟫ := hbc.inner hfc
  have hbh : ∀ i, Continuous fun t => m i * ⟪b t, h i t⟫ := fun i =>
    (hbc.inner (hh i)).const_mul _
  have hderiv : ∀ t, HasDerivAt (fun s => ⟪u s, b s⟫)
      (⟪u t, N t⟫ - ⟪b t, G t (p t)⟫ - ⟪b t, f t⟫ + ∑ i, m i * ⟪b t, h i t⟫) t := fun t => by
    refine ((hu t).inner ℝ (hb t)).congr_deriv ?_
    have h4 := hrow' t (b t)
    simp only [inner_sub_left, inner_add_left, sum_inner, real_inner_smul_left] at h4
    simp only [inner_add_right, real_inner_comm (b t)] at h4 ⊢
    linarith
  have hdc : Continuous fun t => ⟪u t, N t⟫ - ⟪b t, G t (p t)⟫ := (huc.inner hNc).sub
    (hbc.inner hGp)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
    (fun t _ => hderiv t) (((hdc.sub hbf).add (continuous_finsetSum _ fun i _ => hbh i)
      ).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add
      (f := fun t => ⟪u t, N t⟫ - ⟪b t, G t (p t)⟫ - ⟪b t, f t⟫)
      ((hdc.sub hbf).intervalIntegrable _ _)
      ((continuous_finsetSum _ fun i _ => hbh i).intervalIntegrable _ _),
    intervalIntegral.integral_sub (hdc.intervalIntegrable _ _) (hbf.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum fun i _ => (hbh i).intervalIntegrable _ _] at hint
  simp only [intervalIntegral.integral_const_mul] at hint
  have hl : -R ≤ t₀ - τ := by linarith [neg_abs_le t₀]
  have hr : t₀ + τ ≤ R := by linarith [le_abs_self t₀]
  have hmid : ∫ t in -R..R, ⟪b t, f t⟫ = ∫ t in (t₀ - τ)..(t₀ + τ), ⟪b t, f t⟫ := by
    rw [← integral_add_adjacent_intervals (hbf.intervalIntegrable (-R) (t₀ - τ))
        (hbf.intervalIntegrable _ R),
      ← integral_add_adjacent_intervals (hbf.intervalIntegrable (t₀ - τ) (t₀ + τ))
        (hbf.intervalIntegrable _ R)]
    have hz : ∀ {l r : ℝ}, l ≤ r → (∀ t ∈ Ioo l r, t ∉ Icc (t₀ - τ) (t₀ + τ)) →
        ∫ t in l..r, ⟪b t, f t⟫ = 0 := fun {l r} hlr h0 => by
      refine le_antisymm ?_ ?_
      · refine (intervalIntegral.integral_mono_on_of_le_Ioo hlr (hbf.intervalIntegrable _ _)
          (continuous_zero.intervalIntegrable _ _) fun t ht => ?_).trans_eq (by simp)
        simp [hfs t (h0 t ht)]
      · refine le_trans (le_of_eq (by simp)) (intervalIntegral.integral_mono_on_of_le_Ioo hlr
          (continuous_zero.intervalIntegrable _ _) (hbf.intervalIntegrable _ _) fun t ht => ?_)
        simp [hfs t (h0 t ht)]
    rw [hz hl fun t ht h' => ht.2.not_ge h'.1, hz hr fun t ht h' => ht.1.not_ge h'.2, zero_add,
      add_zero]
  have hbGp : Continuous fun t => ⟪b t, G t (p t)⟫ := hbc.inner hGp
  have hmain : (∫ t in -R..R, (⟪u t, N t⟫ - ⟪b t, G t (p t)⟫)) +
      ∑ i, m i * ∫ t in -R..R, ⟪b t, h i t⟫ ≤ U + Yb *
      ((2 / a + (4 + 2 * (Ω * max 1 (hi - lo))) / (a * κ) + 1) *
        (A * (δ ^ 2 * τ / a + ζ) + 1 / A) + 2 * ζ / (a * κ)) := by
    rw [intervalIntegral.integral_sub ((huc.inner hNc).intervalIntegrable _ _)
      (hbGp.intervalIntegrable _ _), sub_add_eq_add_sub, sub_eq_add_neg,
      ← intervalIntegral.integral_neg]
    refine add_le_add hRU ((intervalIntegral.integral_mono_on (g := fun t => Yb * ‖d t (p t)‖)
      (by linarith) (hbGp.neg.intervalIntegrable _ _)
      ((hdp.norm.const_mul _).intervalIntegrable _ _) fun t _ => ?_).trans ?_)
    · show -⟪b t, G t (p t)⟫ ≤ Yb * ‖d t (p t)‖
      have h2 := (abs_le.1 (hgauss t (p t))).1
      have h4 := mul_le_mul_of_nonneg_right (hy t).2 (norm_nonneg (d t (p t)))
      linarith
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hRW hY0
  have h1 := (abs_le.1 (abs_real_inner_le_norm (u R) (b R))).1
  have h2 := (abs_le.1 (abs_real_inner_le_norm (u (-R)) (b (-R)))).2
  have h3 := mul_le_mul_of_nonneg_left (hS R) (norm_nonneg (u R))
  have h4 := mul_le_mul_of_nonneg_left (hS (-R)) (norm_nonneg (u (-R)))
  simp only [Function.comp_def, id] at hRu
  linarith

/-- **The bound at one time.**  The adjoint solutions of test vectors which are nearly orthogonal
to the orbits show that `b` is controlled by the constraint, by `N` and by the pairings with the
test paths. -/
theorem norm_le_of_adjoint_pairing {lo hi E : ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (hΦ : ∀ t φ ψ, ⟪Φ t φ, ψ⟫ = ⟪φ, Φ t ψ⟫) (hΦ0 : ∀ t ψ, 0 ≤ ⟪ψ, Φ t ψ⟫)
    (hΦ' : ∀ t ψ, |⟪ψ, Φ' t ψ⟫| ≤ σ t * ⟪ψ, Φ t ψ⟫) (hσc : Continuous σ)
    (hσ : ∀ t, σ t ∈ Icc 0 Ω) (hlh : lo ≤ hi)
    (hσ0 : ∀ t, t ∉ Icc lo hi → σ t = 0)
    (hκd : ∀ t ψ, κ * √⟪ψ, Φ t ψ⟫ ≤ ‖d t ψ‖)
    (hG : ∀ t ψ, a * ‖d t ψ‖ ^ 2 ≤ ⟪G t ψ, d t ψ⟫)
    (hd : ∀ t ψ, HasDerivAt (fun s => d s ψ) (H t (d t ψ)) t)
    (hlip : ∀ t₀, ∃ L, 0 ≤ L ∧ ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ∀ ψ,
      ‖d t ψ - d t₀ ψ‖ ≤ L * |t - t₀| * ‖d t ψ‖)
    (hdecomp : ∀ t x, ∀ η > 0, ∃ ψ, ‖x - G t ψ‖ ≤ D * ‖x‖ ∧ ‖d t ψ‖ ≤ D * ‖x‖ ∧
      ∀ φ, |⟪x - G t ψ, d t φ⟫| ≤ η * ‖d t φ‖)
    (hh : ∀ i, Continuous (h i)) (horth : ∀ i t ψ, ⟪h i t, d t ψ⟫ = 0)
    (hadj : ∀ (ρ : ℝ → ℝ) (f : X) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (p p' p'' : ℝ → Y) (u u' : ℝ → X) (m : ι → ℝ),
        (∀ t, HasDerivAt p (p' t) t) ∧ (∀ t, HasDerivAt (fun s => Φ s (p' s)) (p'' t) t) ∧
        (∀ t, HasDerivAt (fun s => ⟪p s, Φ s (p s)⟫)
          (2 * ⟪p t, Φ t (p' t)⟫ + ⟪p t, Φ' t (p t)⟫) t) ∧
        (∀ t, HasDerivAt u (u' t) t) ∧ Continuous p' ∧ Continuous p'' ∧
        (Continuous fun t => ⟪p t, Φ' t (p t)⟫) ∧
        (Continuous fun t => d t (p t)) ∧ (Continuous fun t => G t (p t)) ∧
        (∀ t ψ, ⟪u t, d t ψ⟫ = -⟪Φ t (p' t), ψ⟫) ∧
        (∀ t x, ⟪u' t + G t (p t) + ρ t • f - ∑ i, m i • h i t, x⟫ + ⟪u t, H t x⟫ = 0) ∧
        Tendsto (fun t => ⟪p t, Φ t (p t)⟫) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ⟪p' t, Φ t (p' t)⟫) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖u t‖) (cocompact ℝ) (𝓝 0) ∧
        ∀ᶠ R in atTop, (∫ t in -R..R, ⟪u t, N t⟫) + ∑ i, m i * ∫ t in -R..R, ⟪b t, h i t⟫ ≤
          E * ∫ t in l..r, ‖ρ t • f‖)
    (hb : ∀ t, HasDerivAt b (H t (b t) + N t) t) (hNc : Continuous N) (hS : ∀ t, ‖b t‖ ≤ S)
    (hgauss : ∀ t ψ, |⟪b t, G t ψ⟫| ≤ y t * ‖d t ψ‖) (hy : ∀ t, y t ∈ Icc 0 Yb)
    (hE : 0 ≤ E) (hD : 0 ≤ D)
    (t₀ : ℝ) : ‖b t₀‖ ≤ D * y t₀ + D * E := by
  have hY0 : 0 ≤ Yb := (hy t₀).1.trans (hy t₀).2
  rcases eq_or_ne (b t₀) 0 with hx0 | hx0
  · rw [hx0, norm_zero]
    have := (hy t₀).1
    positivity
  set x := b t₀
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun t => (hb t).continuousAt
  obtain ⟨L, hL0, hL⟩ := hlip t₀
  set C := 1 + L + D * ‖x‖ * L
  set k₀ := 2 / a + (4 + 2 * (Ω * max 1 (hi - lo))) / (a * κ) + 1
  have hΩ0 : 0 ≤ Ω := (hσ t₀).1.trans (hσ t₀).2
  set K := Yb * (k₀ * (C ^ 2 / a + 2) + 2 / (a * κ)) + 1 with hK
  have hK0 : 0 < K := by positivity
  refine le_of_mul_le_mul_right (le_of_forall_pos_le_add fun ν hν => ?_) hxn
  obtain ⟨τ₀, hτ₀, hτb⟩ := Metric.continuousAt_iff.1 (hbc.continuousAt (x := t₀))
    (ν / (2 * (D * ‖x‖ + 1))) (by positivity)
  set s := min (1 / 2 : ℝ) (min (τ₀ / 2) (ν / (4 * K))) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (lt_min (half_pos hτ₀) (by positivity))
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hsτ : s ≤ τ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  set τ := s ^ 2 with hτdef
  have hτ0 : 0 < τ := pow_pos hs0 2
  have hτs : τ ≤ s / 2 := by nlinarith
  obtain ⟨ψ₀, hf₀, hψ₀, horth₀⟩ := hdecomp t₀ x τ hτ0
  set f₀ := x - G t₀ ψ₀
  obtain ⟨ρ, hρd, hρI, hρs, hρin⟩ := exists_cutoff t₀ hτ0
  have hρc : Continuous ρ := hρd.continuous
  have hfc : Continuous fun t => ρ t • f₀ := hρc.smul continuous_const
  obtain ⟨p, p', p'', u, u', m, hp, hq, hr, hu, hp'c, hp''c, hec, hdp, hGp, hrow, hrow', hp0,
    hp'0, hu0, huL⟩ := hadj ρ f₀ (t₀ - τ) (t₀ + τ) (by linarith) hρd hρs
  have hUe : ∫ t in (t₀ - τ)..(t₀ + τ), ‖ρ t • f₀‖ =
      (∫ t in (t₀ - τ)..(t₀ + τ), ρ t) * ‖f₀‖ := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun t _ => by
      simp [norm_smul, abs_of_nonneg (hρI _).1]
  have hup := integral_inner_le_of_adjoint ha hκ hΦ hΦ0 hΦ' hσc hσ hlh hσ0 hκd hG hd hh horth
    hb hNc hS hgauss hy hp hp'c hq hr hec hu hp''c hdp hGp hrow hrow' hp0 hp'0 hu0 huL
    (t₀ := t₀) (δ := C * τ ^ 2) (show 0 < 1 / s ^ 5 by positivity) hτ0.le (by linarith) hfc
    (fun t ht => by simp [hρs t ht])
    (abs_inner_cutoff_le hτ0.le (by linarith) hρI hρs hL0 hf₀ hL horth₀) (pow_pos hs0 10)
  have hlow := mul_inner_sub_le_integral_cutoff hbc hρc (fun t => (hρI t).1) hτ0.le f₀
    (ν := ν / (2 * (D * ‖x‖ + 1))) fun t ht => by
      have hdist : dist t t₀ < τ₀ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      have := hτb hdist
      rw [dist_eq_norm] at this
      exact this.le
  set mρ := ∫ t in (t₀ - τ)..(t₀ + τ), ρ t
  have hmρ : τ ^ 2 / 2 ≤ mρ := sq_div_two_le_integral_cutoff hρc (fun t => (hρI t).1) hτ0.le hρin
  have hmρ0 : 0 < mρ := lt_of_lt_of_le (by positivity) hmρ
  rw [hUe] at hup
  have herr : Yb * (k₀ * (1 / s ^ 5 * ((C * τ ^ 2) ^ 2 * τ / a + s ^ 10) + 1 / (1 / s ^ 5)) +
      2 * s ^ 10 / (a * κ)) + s ^ 10 ≤ mρ * (2 * K * s) := by
    have h1 : 1 / s ^ 5 * ((C * τ ^ 2) ^ 2 * τ / a + s ^ 10) + 1 / (1 / s ^ 5) =
        (C ^ 2 / a + 2) * s ^ 5 := by
      simp only [τ]
      field_simp
      ring
    have h2 : s ^ 10 ≤ s ^ 5 := pow_le_pow_of_le_one hs0.le (by linarith) (by norm_num)
    have h3 : 2 * s ^ 10 / (a * κ) ≤ 2 / (a * κ) * s ^ 5 := by
      rw [div_mul_eq_mul_div]
      gcongr
    calc _ ≤ Yb * (k₀ * ((C ^ 2 / a + 2) * s ^ 5) + 2 / (a * κ) * s ^ 5) + s ^ 5 := by
          rw [h1]; gcongr
      _ = τ ^ 2 / 2 * (2 * K * s) := by simp only [K, τ]; ring
      _ ≤ _ := by gcongr
  have hdiv : ⟪x, f₀⟫ ≤ E * ‖f₀‖ + ν / (2 * (D * ‖x‖ + 1)) * ‖f₀‖ + 2 * K * s := by
    refine le_of_mul_le_mul_left ?_ hmρ0
    linarith
  have hsν : 2 * K * s ≤ ν / 2 := by
    have h1 : s ≤ ν / (4 * K) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hνf : ν / (2 * (D * ‖x‖ + 1)) * ‖f₀‖ ≤ ν / 2 := by
    refine (mul_le_mul_of_nonneg_left hf₀ (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hsplit : ‖x‖ * ‖x‖ = ⟪x, G t₀ ψ₀⟫ + ⟪x, f₀⟫ := by
    rw [← inner_add_right, add_sub_cancel, real_inner_self_eq_norm_mul_norm]
  have hGψ : ⟪x, G t₀ ψ₀⟫ ≤ y t₀ * (D * ‖x‖) :=
    (le_abs_self _).trans ((hgauss t₀ ψ₀).trans (mul_le_mul_of_nonneg_left hψ₀ (hy t₀).1))
  have hεf := mul_le_mul_of_nonneg_left hf₀ hE
  linarith

/-- The bound at one time for a path orthogonal to the test paths: `b` is controlled by the
constraint and by `N`. -/
theorem norm_le_of_weightedAdjoint {lo hi E : ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (hΦ : ∀ t φ ψ, ⟪Φ t φ, ψ⟫ = ⟪φ, Φ t ψ⟫) (hΦ0 : ∀ t ψ, 0 ≤ ⟪ψ, Φ t ψ⟫)
    (hΦ' : ∀ t ψ, |⟪ψ, Φ' t ψ⟫| ≤ σ t * ⟪ψ, Φ t ψ⟫) (hσc : Continuous σ)
    (hσ : ∀ t, σ t ∈ Icc 0 Ω) (hlh : lo ≤ hi)
    (hσ0 : ∀ t, t ∉ Icc lo hi → σ t = 0)
    (hκd : ∀ t ψ, κ * √⟪ψ, Φ t ψ⟫ ≤ ‖d t ψ‖)
    (hG : ∀ t ψ, a * ‖d t ψ‖ ^ 2 ≤ ⟪G t ψ, d t ψ⟫)
    (hd : ∀ t ψ, HasDerivAt (fun s => d s ψ) (H t (d t ψ)) t)
    (hlip : ∀ t₀, ∃ L, 0 ≤ L ∧ ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ∀ ψ,
      ‖d t ψ - d t₀ ψ‖ ≤ L * |t - t₀| * ‖d t ψ‖)
    (hdecomp : ∀ t x, ∀ η > 0, ∃ ψ, ‖x - G t ψ‖ ≤ D * ‖x‖ ∧ ‖d t ψ‖ ≤ D * ‖x‖ ∧
      ∀ φ, |⟪x - G t ψ, d t φ⟫| ≤ η * ‖d t φ‖)
    (hh : ∀ i, Continuous (h i)) (horth : ∀ i t ψ, ⟪h i t, d t ψ⟫ = 0)
    (hadj : ∀ (ρ : ℝ → ℝ) (f : X) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (p p' p'' : ℝ → Y) (u u' : ℝ → X) (m : ι → ℝ),
        (∀ t, HasDerivAt p (p' t) t) ∧ (∀ t, HasDerivAt (fun s => Φ s (p' s)) (p'' t) t) ∧
        (∀ t, HasDerivAt (fun s => ⟪p s, Φ s (p s)⟫)
          (2 * ⟪p t, Φ t (p' t)⟫ + ⟪p t, Φ' t (p t)⟫) t) ∧
        (∀ t, HasDerivAt u (u' t) t) ∧ Continuous p' ∧ Continuous p'' ∧
        (Continuous fun t => ⟪p t, Φ' t (p t)⟫) ∧
        (Continuous fun t => d t (p t)) ∧ (Continuous fun t => G t (p t)) ∧
        (∀ t ψ, ⟪u t, d t ψ⟫ = -⟪Φ t (p' t), ψ⟫) ∧
        (∀ t x, ⟪u' t + G t (p t) + ρ t • f - ∑ i, m i • h i t, x⟫ + ⟪u t, H t x⟫ = 0) ∧
        Tendsto (fun t => ⟪p t, Φ t (p t)⟫) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ⟪p' t, Φ t (p' t)⟫) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖u t‖) (cocompact ℝ) (𝓝 0) ∧
        ∀ᶠ R in atTop, ∫ t in -R..R, ⟪u t, N t⟫ ≤ E * ∫ t in l..r, ‖ρ t • f‖)
    (hb : ∀ t, HasDerivAt b (H t (b t) + N t) t) (hNc : Continuous N) (hS : ∀ t, ‖b t‖ ≤ S)
    (hgauss : ∀ t ψ, |⟪b t, G t ψ⟫| ≤ y t * ‖d t ψ‖) (hy : ∀ t, y t ∈ Icc 0 Yb)
    (hphase : ∀ i, ∀ᶠ R in atTop, ∫ t in -R..R, ⟪b t, h i t⟫ = 0) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (t₀ : ℝ) : ‖b t₀‖ ≤ D * y t₀ + D * E := by
  refine norm_le_of_adjoint_pairing ha hκ hΦ hΦ0 hΦ' hσc hσ hlh hσ0 hκd hG hd hlip hdecomp hh
    horth (fun ρ f l r hlr hρ hρs => ?_) hb hNc hS hgauss hy hE hD t₀
  obtain ⟨p, p', p'', u, u', m, hp, hq, hr, hu, hp'c, hp''c, hec, hdp, hGp, hrow, hrow', hp0,
    hp'0, hu0, huL⟩ := hadj ρ f l r hlr hρ hρs
  refine ⟨p, p', p'', u, u', m, hp, hq, hr, hu, hp'c, hp''c, hec, hdp, hGp, hrow, hrow', hp0,
    hp'0, hu0, ?_⟩
  filter_upwards [huL, eventually_all.2 hphase] with R hR hR'
  simpa [hR'] using hR

omit [InnerProductSpace ℝ Y] in
/-- A pairing with a path that is small against `b`, of any values, is small with the integral of
the other factor. -/
theorem eventually_integral_inner_le {Z : Type*} [NormedAddCommGroup Z] {b : ℝ → Z}
    {u u' : ℝ → X} {U : ℝ} (hu : ∀ t, HasDerivAt u (u' t) t)
    (hNc : Continuous N) (hN : ∀ t, ‖N t‖ ≤ ε * ‖b t‖) (hε : 0 ≤ ε) (hS : ∀ t, ‖b t‖ ≤ S)
    (hU : ∀ R, 0 ≤ R → ∫ t in -R..R, ‖u t‖ ≤ c * U) :
    ∀ᶠ R in atTop, ∫ t in -R..R, ⟪u t, N t⟫ ≤ c * (ε * S) * U := by
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  filter_upwards [eventually_ge_atTop 0] with R hR
  refine (intervalIntegral.integral_mono_on (g := fun t => ε * S * ‖u t‖) (by linarith)
    ((huc.inner hNc).intervalIntegrable _ _) ((huc.norm.const_mul _).intervalIntegrable _ _)
    fun t _ => ?_).trans ?_
  · exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((hN t).trans
      (mul_le_mul_of_nonneg_left (hS t) hε)) (norm_nonneg _)).trans_eq (mul_comm _ _))
  · rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hU R hR)
      (mul_nonneg hε ((norm_nonneg _).trans (hS 0)))).trans_eq (by ring)

/-- The bound at one time for a weight that is constantly one. -/
theorem norm_le_of_adjoint (ha : 0 < a) (hκ : 0 < κ) (hκd : ∀ t ψ, κ * ‖ψ‖ ≤ ‖d t ψ‖)
    (hG : ∀ t ψ, a * ‖d t ψ‖ ^ 2 ≤ ⟪G t ψ, d t ψ⟫)
    (hd : ∀ t ψ, HasDerivAt (fun s => d s ψ) (H t (d t ψ)) t)
    (hlip : ∀ t₀, ∃ L, 0 ≤ L ∧ ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ∀ ψ,
      ‖d t ψ - d t₀ ψ‖ ≤ L * |t - t₀| * ‖d t ψ‖)
    (hdecomp : ∀ t x, ∀ η > 0, ∃ ψ, ‖x - G t ψ‖ ≤ D * ‖x‖ ∧ ‖d t ψ‖ ≤ D * ‖x‖ ∧
      ∀ φ, |⟪x - G t ψ, d t φ⟫| ≤ η * ‖d t φ‖)
    (hh : ∀ i, Continuous (h i)) (horth : ∀ i t ψ, ⟪h i t, d t ψ⟫ = 0)
    (hadj : ∀ (ρ : ℝ → ℝ) (f : X) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (p p' p'' : ℝ → Y) (u u' : ℝ → X) (m : ι → ℝ),
        (∀ t, HasDerivAt p (p' t) t) ∧ (∀ t, HasDerivAt p' (p'' t) t) ∧
        (∀ t, HasDerivAt u (u' t) t) ∧ Continuous p'' ∧
        (Continuous fun t => d t (p t)) ∧ (Continuous fun t => G t (p t)) ∧
        (∀ t ψ, ⟪u t, d t ψ⟫ = -⟪p' t, ψ⟫) ∧
        (∀ t x, ⟪u' t + G t (p t) + ρ t • f - ∑ i, m i • h i t, x⟫ + ⟪u t, H t x⟫ = 0) ∧
        Tendsto (fun t => ‖p t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖p' t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖u t‖) (cocompact ℝ) (𝓝 0) ∧
        ∀ R, 0 ≤ R → ∫ t in -R..R, ‖u t‖ ≤ c * ∫ t in l..r, ‖ρ t • f‖)
    (hb : ∀ t, HasDerivAt b (H t (b t) + N t) t) (hNc : Continuous N)
    (hN : ∀ t, ‖N t‖ ≤ ε * ‖b t‖) (hε : 0 ≤ ε) (hS : ∀ t, ‖b t‖ ≤ S)
    (hgauss : ∀ t ψ, |⟪b t, G t ψ⟫| ≤ y t * ‖d t ψ‖) (hy : ∀ t, y t ∈ Icc 0 Yb)
    (hphase : ∀ i, ∀ᶠ R in atTop, ∫ t in -R..R, ⟪b t, h i t⟫ = 0) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (t₀ : ℝ) : ‖b t₀‖ ≤ D * y t₀ + c * D * ε * S :=
  norm_le_of_weightedAdjoint (Φ := fun _ => LinearMap.id) (Φ' := fun _ => 0) (σ := fun _ => 0)
    (Ω := 0) (lo := 0) (hi := 1) (E := c * (ε * S)) ha hκ (fun _ _ _ => rfl)
    (fun _ _ => real_inner_self_nonneg)
    (fun t ψ => by simp) continuous_const (fun _ => by simp) zero_le_one (fun _ _ => rfl)
    (fun t ψ => by
      rw [LinearMap.id_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      exact hκd t ψ) hG hd hlip hdecomp hh horth
    (fun ρ f l r hlr hρ hρs => by
      obtain ⟨p, p', p'', u, u', m, hp, hp', hu, hp''c, hdp, hGp, hrow, hrow', hp0, hp'0, hu0,
        huL⟩ := hadj ρ f l r hlr hρ hρs
      refine ⟨p, p', p'', u, u', m, hp, by simpa using hp', fun t => ?_, hu,
        continuous_iff_continuousAt.2 fun t => (hp' t).continuousAt, hp''c,
        by simp [continuous_const], hdp, hGp, by simpa using hrow, hrow', ?_, ?_, hu0, ?_⟩
      · simpa [two_mul, real_inner_comm (p' t)] using (hp t).inner ℝ (hp t)
      · simpa [real_inner_self_eq_norm_sq] using hp0.pow 2
      · simpa [real_inner_self_eq_norm_sq] using hp'0.pow 2
      · exact eventually_integral_inner_le hu hNc hN hε hS huL)
    hb hNc hS hgauss hy hphase (mul_nonneg hc (mul_nonneg hε ((norm_nonneg _).trans (hS t₀)))) hD t₀
    |>.trans_eq (by ring)

omit [InnerProductSpace ℝ X] in
/-- **Uniqueness.**  A bounded path below a multiple of a quantity that grows from zero at an
integrable rate times the path, plus a small multiple of the supremum of the path, vanishes. -/
theorem eq_zero_of_bound {b : ℝ → X} {y y' μ m : ℝ → ℝ} {D K η : ℝ} (hD : 0 < D) (hη : 0 ≤ η)
    (hbdd : ∃ S, ∀ t, ‖b t‖ ≤ S)
    (hbound : ∀ S, (∀ t, ‖b t‖ ≤ S) → ∀ t, ‖b t‖ ≤ D * y t + η * S)
    (hyd : ∀ t, HasDerivAt y (y' t) t) (hy' : ∀ t, y' t ≤ μ t * ‖b t‖)
    (hμ : ∀ t, 0 ≤ μ t) (hm : ∀ t, HasDerivAt m (μ t) t) (hmI : ∀ t, m t ∈ Icc 0 K)
    (hy0 : Tendsto y atBot (𝓝 0)) (hsmall : η * Real.exp (D * K) < 1) (t : ℝ) : b t = 0 := by
  obtain ⟨S₀, hS₀⟩ := hbdd
  have hbd : BddAbove (range fun t => ‖b t‖) := ⟨S₀, forall_mem_range.2 hS₀⟩
  set S := ⨆ t, ‖b t‖
  have hS : ∀ t, ‖b t‖ ≤ S := fun t => le_ciSup hbd t
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS t)
  set z : ℝ → ℝ := fun t => (D * y t + η * S) * Real.exp (-D * m t)
  have hz : ∀ t, HasDerivAt z
      (D * (y' t - μ t * (D * y t + η * S)) * Real.exp (-D * m t)) t := fun t =>
    (((((hyd t).const_mul D).add_const _)).mul (((hm t).const_mul (-D)).exp)).congr_deriv (by ring)
  have hanti : Antitone z := antitone_of_deriv_nonpos (fun t => (hz t).differentiableAt) fun t => by
    rw [(hz t).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hD.le ?_)
      (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_left (hbound S hS t) (hμ t)
    linarith [hy' t]
  have hle : ∀ t, D * y t + η * S ≤ η * S * Real.exp (D * K) := fun t => by
    have hlim : Tendsto (fun s => |D * y s| + η * S) atBot (𝓝 (η * S)) := by
      simpa using ((hy0.const_mul D).abs).add_const (η * S)
    have h1 : z t ≤ η * S := ge_of_tendsto hlim ((eventually_le_atBot t).mono fun s hs => by
      refine (hanti hs).trans ?_
      refine le_trans ?_ (add_le_add (le_abs_self (D * y s)) le_rfl)
      have h0 : 0 ≤ D * y s + η * S := (norm_nonneg _).trans (hbound S hS s)
      refine mul_le_of_le_one_right h0 (Real.exp_le_one_iff.2 ?_)
      nlinarith [(hmI s).1])
    calc D * y t + η * S = z t * Real.exp (D * m t) := by
          simp only [z]
          rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ η * S * Real.exp (D * K) := by
          refine mul_le_mul h1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (mul_nonneg hη hS0)
          exact mul_le_mul_of_nonneg_left (hmI t).2 hD.le
  have hS' : S ≤ η * S * Real.exp (D * K) :=
    ciSup_le fun s => (hbound S hS s).trans (hle s)
  have hSz : S = 0 := by nlinarith
  exact norm_le_zero_iff.1 ((hS t).trans hSz.le)

end FarTopology.InstantonClosed

end
