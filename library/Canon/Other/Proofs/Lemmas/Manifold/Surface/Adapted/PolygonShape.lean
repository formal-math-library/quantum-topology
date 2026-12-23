import Canon.Other.Proofs.Lemmas.Manifold.FanMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation
import Canon.Other.Proofs.Manifold.Surface.CellDecomposition
import Mathlib.Topology.Order.IntermediateValue

/-!
# The standard polygon as a convex polygon with prescribed sides

A gauge of the plane gives a positive homeomorphism of the plane carrying the unit disc onto its
unit ball along rays. Followed by a change of angle it carries the standard polygon with `n` sides
onto a polygon with three or four corners around the origin, each side along a prescribed part of
the boundary in a prescribed parametrisation.

## Main results

* `Canon.exists_orderIso_of_pieces`: increasing pieces join to an increasing bijection of the line.
* `Canon.IsPlaneGauge.exists_homeomorph`: the homeomorphism along rays.
* `Canon.exists_polygonHomeomorph`: the polygon map.
-/

noncomputable section

open Complex Function Set Topology Filter Metric
open scoped Real ComplexConjugate

namespace Canon

/-- Continuous increasing pieces over the unit intervals from `0` to `n` whose values fit
together, the last `T` above the first, are those of an increasing bijection of the line which
moves the period `n` to the period `T`. -/
theorem exists_orderIso_of_pieces {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 < T) (g : ℕ → ℝ → ℝ)
    (hmono : ∀ i < n, StrictMonoOn (g i) (Icc 0 1))
    (hcont : ∀ i < n, ContinuousOn (g i) (Icc 0 1))
    (hlink : ∀ i, i + 1 < n → g i 1 = g (i + 1) 0) (hclose : g (n - 1) 1 = g 0 0 + T) :
    ∃ Φ : ℝ ≃o ℝ, (∀ x, Φ (x + n) = Φ x + T) ∧
      ∀ i < n, ∀ t ∈ Icc (0 : ℝ) 1, Φ (i + t) = g i t := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  let idx : ℤ → ℕ := fun m => (m % n).toNat
  have hidx : ∀ m, idx m < n := fun m => by
    have h1 := Int.emod_lt_of_pos m hn'
    have h2 := Int.emod_nonneg m hn'.ne'
    simp only [idx]; omega
  let G : ℤ → ℝ → ℝ := fun m t => g (idx m) t + T * (m / n : ℤ)
  have hG : ∀ m, StrictMonoOn (G m) (Icc 0 1) := fun m a ha b hb hab =>
    add_lt_add_left (hmono _ (hidx m) ha hb hab) _
  have hnext : ∀ m, G m 1 = G (m + 1) 0 := by
    intro m
    have h0 := Int.emod_add_mul_ediv m n
    have h1 := Int.emod_lt_of_pos m hn'
    have h2 := Int.emod_nonneg m hn'.ne'
    by_cases h : m % n + 1 < n
    · have e : (m + 1) % (n : ℤ) = m % n + 1 ∧ (m + 1) / (n : ℤ) = m / n :=
        ((Int.ediv_emod_unique hn').2 ⟨by linarith, by omega, h⟩).symm
      have hi : idx (m + 1) = idx m + 1 := by simp only [idx, e.1]; omega
      simp only [G, hi, e.2]
      rw [hlink _ (by simp only [idx]; omega)]
    · have e : (m + 1) % (n : ℤ) = 0 ∧ (m + 1) / (n : ℤ) = m / n + 1 :=
        ((Int.ediv_emod_unique hn').2
          ⟨by rw [mul_add, mul_one]; omega, le_rfl, hn'⟩).symm
      have hi : idx (m + 1) = 0 := by simp [idx, e.1]
      have hi' : idx m = n - 1 := by simp only [idx]; omega
      simp only [G, hi, hi', e.2, hclose]
      push_cast
      ring
  have hper : ∀ m t, G (m + n) t = G m t + T := by
    intro m t
    have e1 : (m + n) % (n : ℤ) = m % n := Int.add_emod_right m n
    have e2 : (m + n) / (n : ℤ) = m / n + 1 := by
      simpa using Int.add_mul_ediv_right m 1 hn'.ne'
    simp only [G, idx, e1, e2]
    push_cast
    ring
  let f : ℝ → ℝ := fun x => G ⌊x⌋ (Int.fract x)
  have hval : ∀ (m : ℤ) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → f (m + t) = G m t := by
    intro m t ht
    rcases ht.2.eq_or_lt with rfl | ht1
    · have h1 : ⌊(m : ℝ) + 1⌋ = m + 1 := by simp
      have h2 : Int.fract ((m : ℝ) + 1) = 0 := by simp
      simp only [f, h1, h2, hnext]
    · have h1 : ⌊(m : ℝ) + t⌋ = m := by
        rw [Int.floor_eq_iff]; constructor <;> linarith [ht.1]
      have h2 : Int.fract ((m : ℝ) + t) = t := by
        rw [Int.fract, h1]; ring
      simp only [f, h1, h2]
  let a : ℤ → ℝ := fun m => G m 0
  have ha : StrictMono a := strictMono_int_of_lt_succ fun m => by
    simp only [a, ← hnext]
    exact hG m (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  have hf : StrictMono f := by
    intro x y hxy
    have hx : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hy : Int.fract y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
    rcases (Int.floor_mono hxy.le).eq_or_lt with e | e
    · show G _ _ < G _ _
      rw [← e]
      exact hG _ hx hy (by rw [Int.fract, Int.fract, e]; linarith)
    · calc f x < G ⌊x⌋ 1 := hG _ hx (right_mem_Icc.2 zero_le_one) (Int.fract_lt_one x)
        _ = a (⌊x⌋ + 1) := hnext _
        _ ≤ a ⌊y⌋ := ha.monotone (by omega)
        _ ≤ f y := (hG _).monotoneOn (left_mem_Icc.2 zero_le_one) hy (Int.fract_nonneg y)
  have hfper : ∀ x, f (x + n) = f x + T := fun x => by
    simp only [f, Int.floor_add_natCast, Int.fract_add_natCast, hper]
  have hsurj : Surjective f := by
    intro y
    obtain ⟨k, hk⟩ := exists_int_gt ((y - f 0) / T)
    obtain ⟨l, hl⟩ := exists_int_lt ((y - f 0) / T)
    have hfk : ∀ j : ℤ, f ((j * n : ℤ) : ℝ) = f 0 + j * T := by
      intro j
      induction j using Int.induction_on with
      | zero => simp
      | succ i ih =>
        have := hfper (((i : ℤ) * n : ℤ) : ℝ)
        push_cast at this ih ⊢
        rw [add_mul, one_mul, this, ih]; ring
      | pred i ih =>
        have := hfper ((((-i : ℤ) - 1) * n : ℤ) : ℝ)
        push_cast at this ih ⊢
        rw [show ((-(i : ℝ) - 1) * n + n) = -(i : ℝ) * n by ring, ih] at this
        linarith
    obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd (P := fun m => a m ≤ y)
      ⟨k * n, fun m hm => by
        by_contra hc
        have h1 : f ((k * n : ℤ) : ℝ) ≤ a m := by
          have e := hval m (t := 0) (left_mem_Icc.2 zero_le_one)
          rw [add_zero] at e
          show _ ≤ G m 0
          rw [← e]
          exact hf.monotone (by exact_mod_cast (not_le.1 hc).le)
        rw [hfk] at h1
        rw [div_lt_iff₀ hT] at hk
        linarith⟩
      ⟨l * n, by
        show G _ 0 ≤ y
        rw [← hval _ (left_mem_Icc.2 zero_le_one), add_zero, hfk]
        rw [lt_div_iff₀ hT] at hl
        linarith⟩
    have hlt : y < a (m + 1) := not_le.1 fun h => by linarith [hmax _ h]
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one
      ((hcont _ (hidx m)).add continuousOn_const : ContinuousOn (G m) (Icc 0 1))
      ⟨hm, (hlt.le.trans_eq (hnext m).symm)⟩
    exact ⟨m + t, (hval m ht).trans he⟩
  refine ⟨StrictMono.orderIsoOfSurjective f hf hsurj, hfper, fun i hi t ht => ?_⟩
  have := hval i ht
  push_cast at this
  refine this.trans ?_
  have h1 : (i : ℤ) % (n : ℤ) = i := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (i : ℤ) / (n : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simp [G, idx, h1, h2]

/-- A gauge of the plane: continuous, positive off the origin and positively homogeneous. -/
structure IsPlaneGauge (N : ℂ → ℝ) : Prop where
  continuous : Continuous N
  pos : ∀ z, z ≠ 0 → 0 < N z
  smul : ∀ r : ℝ, 0 ≤ r → ∀ z : ℂ, N (r * z) = r * N z

/-- Multiplying each point by a positive number that depends on its direction only is injective. -/
theorem injective_direction_mul {a : ℂ → ℝ} (hpos : ∀ z, z ≠ 0 → 0 < a z)
    (hdir : ∀ r : ℝ, 0 < r → ∀ z, z ≠ 0 → a (r * z) = a z) :
    Injective fun z => (a z : ℂ) * z := by
  intro z w (e : (a z : ℂ) * z = a w * w)
  rcases eq_or_ne z 0 with rfl | hz
  · rcases eq_or_ne w 0 with rfl | hw
    · rfl
    · simp [hw, (hpos w hw).ne'] at e
  rcases eq_or_ne w 0 with rfl | hw
  · simp [hz, (hpos z hz).ne'] at e
  have hz' : (a z : ℂ) ≠ 0 := by exact_mod_cast (hpos z hz).ne'
  have hzw : z = (↑(a w / a z) : ℂ) * w := by
    push_cast
    field_simp
    linear_combination e
  have := hdir _ (div_pos (hpos w hw) (hpos z hz)) w hw
  rw [← hzw] at this
  rw [this, div_self (hpos w hw).ne', ofReal_one, one_mul] at hzw
  exact hzw

namespace IsPlaneGauge

variable {N : ℂ → ℝ}

/-- A gauge vanishes at the origin. -/
theorem map_zero (h : IsPlaneGauge N) : N 0 = 0 := by simpa using h.smul 0 le_rfl 0

/-- A gauge is bounded below by a multiple of the norm. -/
theorem exists_pos_mul_norm_le (h : IsPlaneGauge N) : ∃ c > 0, ∀ z, c * ‖z‖ ≤ N z := by
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) h.continuous.continuousOn
  have hu0 : u ≠ 0 := ne_of_mem_sphere hu one_ne_zero
  refine ⟨N u, h.pos u hu0, fun z => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp [h.map_zero]
  have hn : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 hz
  have hle : N u ≤ N ((↑(‖z‖⁻¹) : ℂ) * z) :=
    hmin (by simp [hn.ne'])
  rw [h.smul _ (by positivity)] at hle
  rw [inv_mul_eq_div, le_div_iff₀ hn] at hle
  exact hle

/-- The unit disc is carried onto the unit ball of a gauge along rays by a homeomorphism of the
plane that preserves orientation. -/
theorem exists_homeomorph (h : IsPlaneGauge N) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ z, G z = (↑(‖z‖ / N z) : ℂ) * z) ∧ (∀ z, N (G z) = ‖z‖) ∧
      ∀ p, IsPlaneOrientationPreservingAt G p := by
  obtain ⟨c, hc, hcle⟩ := h.exists_pos_mul_norm_le
  let G : ℂ → ℂ := fun z => (↑(‖z‖ / N z) : ℂ) * z
  let G' : ℂ → ℂ := fun w => (↑(N w / ‖w‖) : ℂ) * w
  have hG0 : ∀ z, N (G z) = ‖z‖ := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [G, h.map_zero]
    · show N _ = _
      rw [h.smul _ (div_nonneg (norm_nonneg _) (h.pos z hz).le), div_mul_cancel₀ _ (h.pos z hz).ne']
  have hcG : Continuous G := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, show G 0 = 0 by simp [G]]
      refine squeeze_zero_norm (a := fun z => c⁻¹ * ‖z‖) (fun z => ?_) ?_
      · rcases eq_or_ne z 0 with rfl | hz
        · simp [G]
        have hN := h.pos z hz
        have hle : ‖z‖ / N z ≤ c⁻¹ := by
          rw [div_le_iff₀ hN, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
          exact hcle z
        simp only [G, norm_mul, norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hN.le)]
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      · exact ((continuous_norm.const_mul c⁻¹).tendsto' _ _ (by simp))
    · exact (continuous_ofReal.continuousAt.comp (continuous_norm.continuousAt.div
        h.continuous.continuousAt (h.pos z hz).ne')).mul continuousAt_id
  have hcG' : Continuous G' := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, show G' 0 = 0 by simp [G']]
      refine squeeze_zero_norm (a := fun z => |N z|) (fun z => ?_) ?_
      · rcases eq_or_ne z 0 with rfl | hz
        · simp [G']
        simp [G', hz]
      · exact h.continuous.abs.tendsto' _ _ (by simp [h.map_zero])
    · exact (continuous_ofReal.continuousAt.comp (h.continuous.continuousAt.div
        continuous_norm.continuousAt (norm_ne_zero_iff.2 hz))).mul continuousAt_id
  have hleft : LeftInverse G' G := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [G, G']
    have hN := (h.pos z hz).ne'
    have hn := norm_ne_zero_iff.2 hz
    show (↑(N (G z) / ‖G z‖) : ℂ) * G z = z
    rw [hG0]
    simp only [G, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg z) (h.pos z hz).le)]
    rw [← mul_assoc, ← ofReal_mul]
    rw [show ‖z‖ / (‖z‖ / N z * ‖z‖) * (‖z‖ / N z) = 1 by field_simp, ofReal_one, one_mul]
  have hright : RightInverse G' G := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp [G, G']
    have hN := h.pos w hw
    have hn := norm_ne_zero_iff.2 hw
    show (↑(‖G' w‖ / N (G' w)) : ℂ) * G' w = w
    simp only [G', norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hN.le (norm_nonneg w))]
    rw [h.smul _ (div_nonneg hN.le (norm_nonneg w)), ← mul_assoc, ← ofReal_mul]
    rw [show N w / ‖w‖ * ‖w‖ / (N w / ‖w‖ * N w) * (N w / ‖w‖) = 1 by field_simp,
      ofReal_one, one_mul]
  refine ⟨⟨⟨G, G', hleft, hright⟩, hcG, hcG'⟩, fun z => rfl, hG0, fun p => ?_⟩
  refine isPlaneOrientationPreservingAt_of_isotopy
    (fun t z => ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * G z) ?_ (fun t ht => ?_) (by ext; simp)
    (by ext; simp) p
  · exact ((continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul continuous_snd).add
      ((continuous_ofReal.comp continuous_fst).mul (hcG.comp continuous_snd))
  · have he : (fun z => ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * G z) =
        fun z => (↑(1 - t + t * (‖z‖ / N z)) : ℂ) * z := by
      ext z; simp only [G]; push_cast; ring
    rw [he]
    refine injective_direction_mul (fun z hz => ?_) fun r hr z _ => ?_
    · have : (0 : ℝ) < ‖z‖ / N z := div_pos (norm_pos_iff.2 hz) (h.pos z hz)
      rcases ht.1.eq_or_lt with rfl | h0
      · simp
      · have := mul_pos h0 this
        linarith [ht.2]
    · rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le, h.smul r hr.le,
        mul_div_mul_left _ _ hr.ne']

end IsPlaneGauge

/-- Along a segment from `v` that turns anticlockwise around the origin the angle increases. -/
theorem exists_segmentAngle {v w : ℂ} {θ : ℝ} (hv : v = ‖v‖ * exp (θ * I))
    (h : 0 < (conj v * w).im) :
    ∃ L : ℝ → ℝ, ContinuousOn L (Icc 0 1) ∧ StrictMonoOn L (Icc 0 1) ∧ L 0 = θ ∧
      L 1 < θ + π ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        ((1 - t : ℝ) : ℂ) * v + (t : ℂ) * w =
          ‖((1 - t : ℝ) : ℂ) * v + (t : ℂ) * w‖ * exp (L t * I) := by
  let p : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * v + (t : ℂ) * w
  have hv0 : v ≠ 0 := fun e => by simp [e] at h
  have hq : ∀ t, conj v * p t = ((1 - t) * ‖v‖ ^ 2 : ℝ) + (t : ℂ) * (conj v * w) := fun t => by
    have e : conj v * v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, mul_conj']; norm_cast
    simp only [p, mul_add]
    rw [← mul_assoc, mul_comm (conj v) ((1 - t : ℝ) : ℂ), mul_assoc, e]
    push_cast
    ring
  have him : ∀ t, (conj v * p t).im = t * (conj v * w).im := fun t => by
    rw [hq]; simp [-ofReal_pow]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, conj v * p t ∈ slitPlane := fun t ht => by
    rw [mem_slitPlane_iff]
    rcases ht.1.eq_or_lt with rfl | h0
    · left; rw [hq]; simp only [sub_zero, one_mul, ofReal_zero, zero_mul, add_zero, ofReal_re]
      positivity
    · right; rw [him]; exact (mul_pos h0 h).ne'
  let L : ℝ → ℝ := fun t => θ + arg (conj v * p t)
  have hc : ContinuousOn L (Icc 0 1) := fun t ht =>
    (continuousAt_const.add (ContinuousAt.comp (f := fun t => conj v * p t)
      (continuousAt_arg (hmem t ht)) (by fun_prop))).continuousWithinAt
  have h0 : L 0 = θ := by
    simp only [L, hq]
    simp
    rw [← ofReal_pow, arg_ofReal_of_nonneg (sq_nonneg _)]
  have h1 : θ ≤ L 1 ∧ L 1 < θ + π := by
    have hi : 0 < (conj v * p 1).im := by rw [him, one_mul]; exact h
    have h3 := arg_nonneg_iff.2 hi.le
    have h4 := arg_lt_pi_iff.2 (Or.inr hi.ne')
    constructor <;> simp only [L] <;> linarith
  have hp0 : ∀ t ∈ Icc (0 : ℝ) 1, p t ≠ 0 := fun t ht e => by
    have := hmem t ht
    simp [e] at this
  have hexp : ∀ t ∈ Icc (0 : ℝ) 1, p t = ‖p t‖ * exp (L t * I) := fun t ht => by
    have e := norm_mul_exp_arg_mul_I (conj v * p t)
    rw [norm_mul, norm_conj] at e
    have hn : ((‖v‖ : ℂ)) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv0
    have hcj : conj v = ‖v‖ * exp (-(θ * I)) := by
      conv_lhs => rw [hv]
      rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
    rw [hcj] at e
    simp only [L, ofReal_add, add_mul, exp_add]
    rw [hcj]
    have hne : exp (θ * I) * exp (-(θ * I)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    push_cast at e
    calc p t = (exp (θ * I) * exp (-(θ * I))) * p t := by rw [hne, one_mul]
      _ = _ := by
        refine mul_left_cancel₀ hn ?_
        linear_combination -exp (θ * I) * e
  have hinj : InjOn L (Icc 0 1) := fun a ha b hb e => by
    have ea : p a * (‖p b‖ : ℂ) = p b * (‖p a‖ : ℂ) := by
      calc p a * (‖p b‖ : ℂ) = ‖p a‖ * exp (L a * I) * ‖p b‖ := by rw [← hexp a ha]
        _ = ‖p b‖ * exp (L b * I) * ‖p a‖ := by rw [e]; ring
        _ = p b * ‖p a‖ := by rw [← hexp b hb]
    have e' := congrArg (fun z => conj v * z) ea
    simp only [← mul_assoc, hq] at e'
    have e1 := congrArg Complex.im e'
    have e2 := congrArg Complex.re e'
    simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero,
      add_zero, zero_add] at e1 e2
    have hab : a * ‖p b‖ = b * ‖p a‖ :=
      mul_right_cancel₀ h.ne' (by rw [mul_im]; linear_combination e1)
    have hsq : (0 : ℝ) < ‖v‖ ^ 2 := by positivity
    have hnorm : ‖p b‖ = ‖p a‖ := by
      have h5 : (1 - a) * ‖p b‖ = (1 - b) * ‖p a‖ := mul_right_cancel₀ hsq.ne' (by
        linear_combination e2 - ((conj v).re * w.re - (conj v).im * w.im) * hab)
      linarith
    rw [hnorm] at hab
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 (hp0 a ha)) hab
  refine ⟨L, hc, ?_, h0, h1.2, hexp⟩
  exact hc.strictMonoOn_of_injOn_Icc zero_le_one (h0 ▸ h1.1) hinj

/-- The standard polygon with `n` sides is carried onto a polygon with at most four corners about
the origin, the unit ball of a gauge, by a homeomorphism of the plane that preserves orientation
and on the boundary follows a given increasing reparametrisation. -/
theorem exists_polygonHomeomorph {N : ℂ → ℝ} (hN : IsPlaneGauge N) {m n : ℕ} (hm : 0 < m)
    (hm4 : m ≤ 4) (hn : 0 < n) (v : ℕ → ℂ) (hvm : v m = v 0)
    (hcross : ∀ i < m, 0 < (conj (v i) * v (i + 1)).im)
    (hone : ∀ i < m, ∀ t ∈ Icc (0 : ℝ) 1,
      N (((1 - t : ℝ) : ℂ) * v i + (t : ℂ) * v (i + 1)) = 1)
    (P : ℝ ≃o ℝ) (hP : ∀ x, P (x + n) = P x + m) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ z, N (G z) = ‖z‖) ∧ (∀ p, IsPlaneOrientationPreservingAt G p) ∧
      ∀ (i : ℕ) (t : ℝ), ∀ k < m, ∀ u ∈ Icc (0 : ℝ) 1, P (i + t) = k + u →
        G (polygonSidePoint n i t) = ((1 - u : ℝ) : ℂ) * v k + (u : ℂ) * v (k + 1) := by
  classical
  -- the angles along the sides
  have hL : ∀ k ≤ m, ∀ θ : ℝ, v 0 = ‖v 0‖ * exp (θ * I) → ∃ L : ℕ → ℝ → ℝ,
      L 0 0 = θ ∧ (∀ i < k, ContinuousOn (L i) (Icc 0 1) ∧ StrictMonoOn (L i) (Icc 0 1) ∧
        L (i + 1) 0 = L i 1 ∧ L i 1 < L i 0 + π ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          ((1 - t : ℝ) : ℂ) * v i + (t : ℂ) * v (i + 1) =
            ‖((1 - t : ℝ) : ℂ) * v i + (t : ℂ) * v (i + 1)‖ * exp (L i t * I)) ∧
      v k = ‖v k‖ * exp (L k 0 * I) := by
    intro k hk θ hθ
    induction k with
    | zero => exact ⟨fun _ _ => θ, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), hθ⟩
    | succ k ih =>
      obtain ⟨L, h0, hL, hvk⟩ := ih (by omega)
      obtain ⟨l, lc, lm, l0, l1, le'⟩ := exists_segmentAngle hvk (hcross k (by omega))
      refine ⟨fun i => if i = k then l else if i = k + 1 then fun _ => l 1 else L i, ?_,
        fun i hi => ?_, ?_⟩
      · by_cases hk0 : 0 = k
        · subst hk0; simp [l0, h0]
        · simp [hk0, h0]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · obtain ⟨a, b, c, d, e⟩ := hL i hi
          have h2 : i ≠ k + 1 := by omega
          simp only [hi.ne, h2, if_false]
          refine ⟨a, b, ?_, d, e⟩
          by_cases h3 : i + 1 = k
          · simpa [h3, l0] using h3 ▸ c
          · simp [h3, c, hi.ne]
        · simp only [if_true]
          exact ⟨lc, lm, by simp, l0 ▸ l1, le'⟩
      · have := le' 1 (right_mem_Icc.2 zero_le_one)
        simpa using this
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, v 0 = ‖v 0‖ * exp (θ * I) :=
    ⟨arg (v 0), (norm_mul_exp_arg_mul_I _).symm⟩
  obtain ⟨L, hL0, hLs, hLm⟩ := hL m le_rfl θ hθ
  have hv0 : v 0 ≠ 0 := fun e => by
    have := hcross 0 hm
    simp [e] at this
  -- one turn
  have hturn : L m 0 = L 0 0 + 2 * π := by
    have hbound : ∀ j ≤ m, L 0 0 ≤ L j 0 ∧ L j 0 - L 0 0 ≤ j * π ∧
        (0 < j → L 0 0 < L j 0 ∧ L j 0 - L 0 0 < j * π) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        obtain ⟨a, b, -⟩ := ih (by omega)
        obtain ⟨-, hmono, hl, hp, -⟩ := hLs j (by omega)
        have := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
        push_cast
        exact ⟨by linarith, by linarith, fun _ => ⟨by linarith, by linarith⟩⟩
    obtain ⟨-, -, h3⟩ := hbound m le_rfl
    obtain ⟨hlo, hhi⟩ := h3 hm
    rw [hvm] at hLm
    have he : exp (L m 0 * I) = exp (L 0 0 * I) := by
      rw [hL0]
      exact mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 hv0) (hLm.symm.trans hθ)
    obtain ⟨j, hj⟩ := exp_eq_exp_iff_exists_int.1 he
    have hj' : L m 0 = L 0 0 + j * (2 * π) := by
      have := congrArg Complex.im hj
      simpa using this
    have hm' : (m : ℝ) ≤ 4 := by exact_mod_cast hm4
    have hj1 : (0 : ℝ) < j := by
      by_contra hc
      nlinarith [Real.pi_pos, not_lt.1 hc]
    have hj2 : (j : ℝ) < 2 := by
      by_contra hc
      nlinarith [Real.pi_pos, not_lt.1 hc]
    have : j = 1 := by
      have h1 : 0 < j := by exact_mod_cast hj1
      have h2 : j < 2 := by exact_mod_cast hj2
      omega
    simp [hj', this]
  obtain ⟨Λ, hΛper, hΛ⟩ := exists_orderIso_of_pieces hm Real.two_pi_pos L
    (fun i hi => (hLs i hi).2.1) (fun i hi => (hLs i hi).1)
    (fun i hi => (hLs i (by omega)).2.2.1.symm)
    (by
      have e := (hLs (m - 1) (by omega)).2.2.1
      rw [show m - 1 + 1 = m by omega] at e
      rw [← e, hturn])
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let φ : ℝ ≃o ℝ :=
    (OrderIso.mulRight₀ ((n : ℝ) / (2 * π)) (div_pos hnR Real.two_pi_pos)).trans (P.trans Λ)
  obtain ⟨f, hfn, hf, hfo⟩ := FanMap.exists_homeomorph_of_angleMap φ fun x => by
    simp only [φ, OrderIso.trans_apply, OrderIso.mulRight₀_apply]
    rw [show (x + 2 * π) * ((n : ℝ) / (2 * π)) = x * (n / (2 * π)) + n by field_simp,
      hP, hΛper]
  obtain ⟨G, hG, hGN, hGo⟩ := hN.exists_homeomorph
  refine ⟨f.trans G, fun z => by simp [hGN, hfn], fun p => ?_, fun i t k hk u hu hPi => ?_⟩
  · exact (SurfaceOrientation.IsPositiveAt.comp (o := SurfaceOrientation.plane)
      (SurfaceOrientation.isPositiveAt_plane G.continuous.continuousAt (hGo (f p))) (hfo p)
      f.continuous.continuousAt univ_mem G.continuous.continuousOn G.injective.injOn).preserves
  · have harg : φ (2 * π * ((i + t) / n)) = L k u := by
      simp only [φ, OrderIso.trans_apply, OrderIso.mulRight₀_apply]
      rw [show 2 * π * (((i : ℝ) + t) / n) * ((n : ℝ) / (2 * π)) = i + t by field_simp,
        hPi, hΛ k hk u hu]
    have hfv : f (polygonSidePoint n i t) = exp (L k u * I) := by
      have := hf 1 zero_le_one (2 * π * ((i + t) / n))
      rw [harg] at this
      simpa [polygonSidePoint] using this
    set p := ((1 - u : ℝ) : ℂ) * v k + (u : ℂ) * v (k + 1) with hp
    have hpL : p = ‖p‖ * exp (L k u * I) := (hLs k hk).2.2.2.2 u hu
    have hp0 : p ≠ 0 := fun e => by
      have := hone k hk u hu
      rw [← hp, e, hN.map_zero] at this
      exact zero_ne_one this
    have hN1 : N (exp (L k u * I)) * ‖p‖ = 1 := by
      rw [mul_comm, ← hN.smul _ (norm_nonneg p), ← hpL]
      exact hone k hk u hu
    show G (f _) = p
    rw [hfv, hG, norm_exp_ofReal_mul_I]
    conv_rhs => rw [hpL]
    rw [one_div, ← eq_inv_of_mul_eq_one_right hN1]

end Canon

end
