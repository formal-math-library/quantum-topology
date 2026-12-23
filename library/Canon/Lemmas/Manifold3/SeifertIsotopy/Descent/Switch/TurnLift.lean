/-
A continuous angle of the turning function over the unrolled middle level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BandLine
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Chart
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Coordinates

/-!
# The lifted turn

On the middle level the turning function has, over the plane less the slits, a continuous angle.
Over a strip of part `i` it rises by `m i` turns and it is a whole number of turns on the lines
between the strips. On each of the two sheets it goes on continuously to the slits.

## Main results

* `Manifold3.SeifertBlocks.exists_sheet_turn`: the angle on one sheet, slits included.
* `Manifold3.SeifertBlocks.exists_turn_lift`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace Manifold3.SeifertIsotopy.BandCoord

/-- On the level half of a period the rise is constant. -/
theorem rise_of_mem_level (i : Fin 3) (d : ℤ) {m : ℤ} {x : ℝ}
    (hx : x - (parity i : ℝ) / 2 - m ∈ Icc (1 / 2 : ℝ) 1) : rise i d x = d * (m + 1) := by
  rcases hx.2.eq_or_lt with h | h
  · have e : x - (parity i : ℝ) / 2 = ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
    rw [rise, e, Int.floor_intCast, Int.fract_intCast, mul_zero, min_eq_right zero_le_one]
    push_cast
    ring
  · have hf : ⌊x - (parity i : ℝ) / 2⌋ = m :=
      Int.floor_eq_iff.2 ⟨by linarith [hx.1], by linarith⟩
    rw [rise, Int.fract, hf, min_eq_left (by linarith [hx.1])]

end Manifold3.SeifertIsotopy.BandCoord

namespace Manifold3.SeifertBlocks

open SeifertIsotopy SeifertIsotopy.Blowup

/-- A point as a multiple of the exponential of its angle over another. -/
theorem eq_mul_exp_arg_add {v u : ℂ} (hu : u ≠ 0) :
    v = ((‖v / u‖ * ‖u‖ : ℝ) : ℂ) *
      Complex.exp (((Complex.arg u + Complex.arg (v / u) : ℝ) : ℂ) * Complex.I) := by
  have e1 := Complex.norm_mul_exp_arg_mul_I (v / u)
  have e2 := Complex.norm_mul_exp_arg_mul_I u
  conv_lhs => rw [← div_mul_cancel₀ v hu, ← e1]; arg 2; rw [← e2]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- Next to the disc of radius two the hub coordinates over the coordinates at the holes are
never negative. -/
theorem hub_div_mem_slitPlane {z : ℂ} (hz : z ∈ domain) (hn : ‖z‖ ≤ 2) :
    hubOne z / z ∈ Complex.slitPlane ∧
      hubTwo z / (((3 / 4 : ℝ) : ℂ) - z) ∈ Complex.slitPlane := by
  have hz0 : z ≠ 0 := fun h => hz.2 (Or.inl h)
  have hu : ((3 / 4 : ℝ) : ℂ) - z ≠ 0 := fun h => hz.2 (Or.inr (sub_eq_zero.1 h).symm)
  have key : ∀ (c : ℝ) (w : ℂ), 0 ≤ c → w ≠ 0 → (0 < c → w.im = 0 → 0 < w.re) →
      ((1 - c : ℝ) : ℂ) + (c : ℂ) * w⁻¹ ∈ Complex.slitPlane ∨ 1 < c := by
    intro c w c0 hw hpos
    rcases lt_or_ge 1 c with h | c1
    · exact Or.inr h
    refine Or.inl (Complex.mem_slitPlane_iff.2 ?_)
    rcases c0.eq_or_lt with h | h
    · simp [← h]
    by_cases him : w.im = 0
    · refine Or.inl ?_
      simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.inv_re]
      linarith [mul_pos h (div_pos (hpos h him) (Complex.normSq_pos.2 hw))]
    · refine Or.inr ?_
      simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.inv_im, zero_add]
      exact mul_ne_zero h.ne' (div_ne_zero (neg_ne_zero.2 him) (Complex.normSq_pos.2 hw).ne')
  constructor
  · have e : hubOne z / z =
        ((1 - hubCut (9 / 16) z : ℝ) : ℂ) + (hubCut (9 / 16) z : ℂ) * z⁻¹ := by
      rw [hubOne]
      field_simp
    rw [e]
    refine (key _ _ (hubCut_mem _ z).1 hz0 fun h him => ?_).resolve_right
      (not_lt.2 (hubCut_mem _ z).2)
    by_contra hneg
    have hre := abs_le.1 (Complex.abs_re_le_norm (z - ((9 / 16 : ℝ) : ℂ)))
    rw [Complex.sub_re, Complex.ofReal_re] at hre
    exact h.ne' (hubCut_of_ge (by linarith [hre.1, not_lt.1 hneg]))
  · have e : hubTwo z / (((3 / 4 : ℝ) : ℂ) - z) = ((1 - hubCut (3 / 16) z : ℝ) : ℂ) +
        (hubCut (3 / 16) z : ℂ) * (((3 / 4 : ℝ) : ℂ) - z)⁻¹ := by
      rw [hubTwo, Real.smoothTransition.zero_of_nonpos
        (show (‖z‖ ^ 2 - 4) / 5 ≤ 0 by nlinarith [norm_nonneg z]), sub_zero, mul_one]
      field_simp
    rw [e]
    refine (key _ _ (hubCut_mem _ z).1 hu fun h him => ?_).resolve_right
      (not_lt.2 (hubCut_mem _ z).2)
    by_contra hneg
    have hre := abs_le.1 (Complex.abs_re_le_norm (z - ((3 / 16 : ℝ) : ℂ)))
    rw [Complex.sub_re, Complex.ofReal_re] at hre
    rw [Complex.sub_re, Complex.ofReal_re] at hneg
    exact h.ne' (hubCut_of_ge (by linarith [hre.2, not_lt.1 hneg]))

/-- On the line through the saddle near the holes the two hub coordinates are `1`, so the angles
of the quotients cancel. -/
theorem hub_arg_middle {z : ℂ} (hre : z.re = 3 / 8) (him : |z.im| ≤ 3 / 20) :
    Complex.arg (((3 / 4 : ℝ) : ℂ) - z) = -Complex.arg z ∧
      Complex.arg (hubOne z / z) = -Complex.arg z ∧
      Complex.arg (hubTwo z / (((3 / 4 : ℝ) : ℂ) - z)) = Complex.arg z := by
  have hc : ∀ c : ℝ, |3 / 8 - c| ≤ 3 / 16 → hubCut c z = 1 := fun c hc => hubCut_of_le (by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, hre, sub_zero]
    obtain ⟨a1, a2⟩ := abs_le.1 him
    obtain ⟨b1, b2⟩ := abs_le.1 hc
    nlinarith)
  have h1 : hubOne z = 1 := by
    rw [hubOne, hc _ (by rw [abs_le]; constructor <;> norm_num)]
    simp
  have h2 : hubTwo z = 1 := by
    rw [hubTwo, hc _ (by rw [abs_le]; constructor <;> norm_num)]
    simp
  have hne : Complex.arg z ≠ π :=
    Complex.slitPlane_arg_ne_pi (Complex.mem_slitPlane_iff.2 (Or.inl (by linarith)))
  have hconj : ((3 / 4 : ℝ) : ℂ) - z = conj z := by
    apply Complex.ext
    · simp [hre]
      norm_num
    · simp
  have hi : Complex.arg z⁻¹ = -Complex.arg z := by rw [Complex.arg_inv, if_neg hne]
  refine ⟨by rw [hconj, Complex.arg_conj, if_neg hne], by rw [h1, one_div, hi], ?_⟩
  rw [h2, hconj, one_div, ← map_inv₀, Complex.arg_conj, hi, if_neg, neg_neg]
  intro h
  linarith [Complex.neg_pi_lt_arg z]

variable {ε : ℝ}

/-- A point of a sheet in the pants, with its place against the saddle. -/
theorem saddlePoint_sheet_spec (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hg : IsSaddleProfile (Sweep.profile ε)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {q : ℝ × ℝ}
    (hq : 0 ≤ σ * Real.sin (2 * π * q.1)) :
    let z := Sweep.saddlePoint (hg.sheet σ q)
    (z ∈ domain ∧ ‖z‖ ≤ 2) ∧ σ * (z.re - 3 / 8) ≤ 0 ∧
    (Real.sin (2 * π * q.1) * Real.cos (2 * π * q.1) = 0 →
      z.im = 0 ∨ (z.re = 3 / 8 ∧ |z.im| ≤ 3 / 20)) ∧
    ∃ R : ℝ, 0 < R ∧ z * (((3 / 4 : ℝ) : ℂ) - z) =
      (R : ℂ) * Complex.exp (((4 * π * q.1 : ℝ) : ℂ) * Complex.I) := by
  intro z
  set s := hg.sheet σ q with hs
  have hzre : z.re = 3 / 8 + 3 / 8 * s.re := by
    simp [z, ← hs, Sweep.saddlePoint, Sweep.saddle]
  have hzim : z.im = 3 / 8 * s.im := by simp [z, ← hs, Sweep.saddlePoint, Sweep.saddle]
  have hin : z ∈ domain := inPants_of_mem_surface hε hε' (c := Circle.exp (2 * π * q.2))
    (hg.sheet_mem hσ hq)
  have hsq : s ^ 2 = hg.radicand q := hg.sheet_sq (q := q) hσ hq
  set l := hg.radius (Circle.exp (2 * π * q.2)) (4 * π * q.1) with hl
  have hl8 : |l| ≤ 1 / 8 := by
    rw [hl, (hg.radius_spec (Circle.exp (2 * π * q.2)) (4 * π * q.1)).2, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _)
      ((Complex.abs_re_le_norm _).trans (Circle.norm_coe _).le)).trans ?_
    rw [abs_of_nonneg (hg.nonneg _), Sweep.profile]
    exact (mul_le_of_le_one_right hε.le (Real.smoothTransition.le_one _)).trans hε'
  have h1s : 1 - s ^ 2 =
      (Real.exp l : ℂ) * Complex.exp (((4 * π * q.1 : ℝ) : ℂ) * Complex.I) := by
    rw [hsq, IsSaddleProfile.radicand, sub_sub_cancel, IsSaddleProfile.value, ← hl,
      Complex.exp_add, Complex.ofReal_exp]
  have hR : Real.exp l ≤ 8 / 7 := by
    refine (Real.exp_le_exp.2 (abs_le.1 hl8).2).trans ?_
    refine (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans ?_
    norm_num
  have hprod : z * (((3 / 4 : ℝ) : ℂ) - z) = ((9 / 64 * Real.exp l : ℝ) : ℂ) *
      Complex.exp (((4 * π * q.1 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_mul, mul_assoc, ← h1s]
    simp only [z, ← hs, Sweep.saddlePoint, Sweep.saddle]
    push_cast
    ring
  have hn : ‖z‖ ≤ 2 := by
    by_contra hh
    have h := congrArg (fun w : ℂ => ‖w‖) hprod
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos l),
      abs_of_pos (show (0 : ℝ) < 9 / 64 by norm_num)] at h
    have h34 := norm_sub_norm_le z ((3 / 4 : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
      norm_sub_rev] at h34
    nlinarith [h]
  have hroot : 0 ≤ hg.rootRe q := Real.sqrt_nonneg _
  refine ⟨⟨hin, hn⟩, ?_, fun h => ?_,
    ⟨_, show (0 : ℝ) < 9 / 64 * Real.exp l by positivity, hprod⟩⟩
  · rw [hzre, show s.re = -σ * hg.rootRe q from rfl]
    rcases hσ with rfl | rfl <;> linarith
  · have him := congrArg Complex.im h1s
    have hre := congrArg Complex.re h1s
    have h4 : Real.sin (4 * π * q.1) = 0 := by
      rw [(IsSaddleProfile.four_pi q.1).1, mul_assoc, h, mul_zero]
    simp only [sq, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, h4, mul_zero,
      zero_sub, neg_eq_zero] at him
    rcases mul_eq_zero.1 (show s.re * s.im = 0 by linarith) with h0 | h0
    · refine Or.inr ⟨by rw [hzre, h0]; ring, ?_⟩
      simp only [sq, Complex.sub_re, Complex.one_re, Complex.mul_re, h0, mul_zero, zero_sub,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero,
        sub_neg_eq_add] at hre
      have hb : s.im ^ 2 ≤ 1 / 7 := by
        nlinarith [Real.cos_le_one (4 * π * q.1), Real.exp_pos l]
      rw [hzim, abs_le]
      constructor <;> nlinarith
    · exact Or.inl (by rw [hzim, h0, mul_zero])

/-- The angles of the quotients at a real point on either side of the saddle. -/
theorem hub_arg_real {z : ℂ} (hz : z ∈ domain) (hn : ‖z‖ ≤ 2) (him : z.im = 0) :
    Complex.arg (hubOne z / z) = 0 ∧ Complex.arg (hubTwo z / (((3 / 4 : ℝ) : ℂ) - z)) = 0 ∧
      (z.re ≤ 3 / 8 → Complex.arg (((3 / 4 : ℝ) : ℂ) - z) = 0) ∧
      (3 / 8 ≤ z.re → Complex.arg z = 0) := by
  have hreal : ∀ w : ℂ, w ∈ Complex.slitPlane → w.im = 0 → Complex.arg w = 0 := fun w hw hw0 =>
    Complex.arg_eq_zero_iff.2
      ⟨((Complex.mem_slitPlane_iff.1 hw).resolve_right (not_not.2 hw0)).le, hw0⟩
  have hzz : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  obtain ⟨h1, h2⟩ := hub_div_mem_slitPlane hz hn
  refine ⟨hreal _ h1 ?_, hreal _ h2 ?_, fun h => ?_, fun h => ?_⟩
  · rw [hzz]
    simp [hubOne]
  · rw [hzz, hubTwo]
    norm_cast
  · exact Complex.arg_eq_zero_iff.2 ⟨by simp; linarith, by simp [him]⟩
  · exact Complex.arg_eq_zero_iff.2 ⟨by linarith, him⟩

/-- **The angle of the turn on a sheet.** It is continuous up to the slits, and on the lines
`re = k/4` it is the sum of the rises. -/
theorem exists_sheet_turn (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hg : IsSaddleProfile (Sweep.profile ε)) (m : Fin 3 → ℤ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ T : ℝ × ℝ → ℝ, ContinuousOn T {q | 0 ≤ σ * Real.sin (2 * π * q.1)} ∧
      (∀ q : ℝ × ℝ, 0 ≤ σ * Real.sin (2 * π * q.1) →
        ∃ k : ℤ, Complex.arg (turnMap m (Sweep.saddlePoint (hg.sheet σ q))) =
          2 * π * T q + k * (2 * π)) ∧
      (∀ q : ℝ × ℝ, 0 ≤ σ * Real.sin (2 * π * q.1) →
        Real.sin (2 * π * q.1) * Real.cos (2 * π * q.1) = 0 →
        T q = BandCoord.rise 1 (m 1) q.1 + BandCoord.rise 2 (m 2) q.1) ∧
      ∀ q : ℝ × ℝ, ∀ a b : ℤ, T (q.1 + a, q.2 + b) = T q + ((m 1 + m 2) * a : ℤ) := by
  let P : ℝ × ℝ → ℂ := fun q => Sweep.saddlePoint (hg.sheet σ q)
  let U : ℂ → ℂ := fun z => ((3 / 4 : ℝ) : ℂ) - z
  let A : ℂ → ℝ := fun z => if σ = 1 then
      m 1 * (Complex.arg (hubOne z / z) - Complex.arg (U z)) +
        m 2 * (Complex.arg (U z) + Complex.arg (hubTwo z / U z))
    else m 1 * (Complex.arg z + Complex.arg (hubOne z / z)) +
      m 2 * (Complex.arg (hubTwo z / U z) - Complex.arg z)
  let R : ℝ → ℝ := fun x => BandCoord.rise 1 (m 1) x + BandCoord.rise 2 (m 2) x
  refine ⟨fun q => R q.1 + A (P q) / (2 * π), ?_, fun q hq => ?_, fun q hq h0 => ?_,
    fun q a b => ?_⟩
  · refine ((((BandCoord.continuous_rise _ _).add (BandCoord.continuous_rise _ _)).comp
      continuous_fst).continuousOn).add (ContinuousOn.div_const (fun q hq => ?_) _)
    obtain ⟨⟨hin, hn⟩, hside, -⟩ := saddlePoint_sheet_spec hε hε' hg hσ hq
    obtain ⟨h1, h2⟩ := hub_div_mem_slitPlane hin hn
    have hP : ContinuousAt P q :=
      (continuous_const.add (continuous_const.mul (hg.continuous_sheet σ))).continuousAt
    have hc₁ : Continuous hubOne := by
      unfold hubOne
      have := (contDiff_hubCut (9 / 16)).continuous
      fun_prop
    have hc₂ : Continuous hubTwo := by
      unfold hubTwo
      have := (contDiff_hubCut (3 / 16)).continuous
      have := Real.smoothTransition.continuous
      fun_prop
    have c1 : ContinuousAt (fun p => Complex.arg (hubOne (P p) / P p)) q :=
      (Complex.continuousAt_arg h1).comp (f := fun p => hubOne (P p) / P p)
        ((hc₁.continuousAt.comp hP).div hP fun h => hin.2 (Or.inl h))
    have c2 : ContinuousAt (fun p => Complex.arg (hubTwo (P p) / U (P p))) q :=
      (Complex.continuousAt_arg h2).comp (f := fun p => hubTwo (P p) / U (P p))
        ((hc₂.continuousAt.comp hP).div (continuousAt_const.sub hP)
          fun h => hin.2 (Or.inr (sub_eq_zero.1 h).symm))
    rcases hσ with rfl | rfl
    · have c3 : ContinuousAt (fun p => Complex.arg (U (P p))) q :=
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (by
          simp only [U, P, Complex.sub_re, Complex.ofReal_re]
          linarith)))).comp (f := fun p => U (P p)) (continuousAt_const.sub hP)
      refine ContinuousAt.continuousWithinAt ?_
      simp only [A, if_pos]
      exact (continuousAt_const.mul (c1.sub c3)).add (continuousAt_const.mul (c3.add c2))
    · have c3 : ContinuousAt (fun p => Complex.arg (P p)) q :=
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (by
          simp only [P]
          linarith)))).comp (f := P) hP
      refine ContinuousAt.continuousWithinAt ?_
      simp only [A, show ((-1 : ℝ) = 1) = False from eq_false (by norm_num), if_false]
      exact (continuousAt_const.mul (c3.add c1)).add (continuousAt_const.mul (c2.sub c3))
  · obtain ⟨⟨hin, -⟩, -, -, ρ, hρ, hprod⟩ := saddlePoint_sheet_spec hε hε' hg hσ hq
    change P q * U (P q) = _ at hprod
    have hz0 : P q ≠ 0 := fun h => hin.2 (Or.inl h)
    have hu : U (P q) ≠ 0 := fun h => hin.2 (Or.inr (sub_eq_zero.1 h).symm)
    have h1 := hubOne_ne_zero (z := P q) hin
    have h2 := hubTwo_ne_zero (z := P q) hin
    have other : ∀ v u w : ℂ, u ≠ 0 → w ≠ 0 →
        u * w = (ρ : ℂ) * Complex.exp (((4 * π * q.1 : ℝ) : ℂ) * Complex.I) →
        v = ((‖v / u‖ * (ρ / ‖w‖) : ℝ) : ℂ) * Complex.exp
          (((4 * π * q.1 - Complex.arg w + Complex.arg (v / u) : ℝ) : ℂ) * Complex.I) := by
      intro v u w hu hw huw
      have e1 := Complex.norm_mul_exp_arg_mul_I (v / u)
      have e2 := Complex.norm_mul_exp_arg_mul_I w
      have e : v = v / u * (u * w) / w := by field_simp
      conv_lhs => rw [e, huw, ← e1]; arg 2; rw [← e2]
      have hw' : (‖w‖ : ℂ) ≠ 0 := by simp [hw]
      push_cast
      rw [add_mul, sub_mul, Complex.exp_add, Complex.exp_sub]
      field_simp
    have turn : ∀ r₁ r₂ θ₁ θ₂ : ℝ, 0 < r₁ → 0 < r₂ →
        hubOne (P q) = (r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) →
        hubTwo (P q) = (r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) →
        ∃ k : ℤ, Complex.arg (turnMap m (P q)) = m 1 * θ₁ + m 2 * θ₂ + k * (2 * π) := by
      intro r₁ r₂ θ₁ θ₂ hr₁ hr₂ e1 e2
      refine exists_arg_eq (mul_pos (zpow_pos hr₁ (m 1)) (zpow_pos hr₂ (m 2))) ?_
      rw [turnMap, e1, e2, mul_zpow, mul_zpow, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
        mul_mul_mul_comm, ← Complex.exp_add]
      push_cast
      ring_nf
    set j := ⌊q.1⌋
    have hf : Real.sin (2 * π * q.1) = Real.sin (2 * π * Int.fract q.1) := by
      conv_lhs => rw [← Int.fract_add_floor q.1]
      rw [show 2 * π * (Int.fract q.1 + (⌊q.1⌋ : ℝ)) =
        2 * π * Int.fract q.1 + ⌊q.1⌋ * (2 * π) by ring, Real.sin_add_int_mul_two_pi]
    have hfr : Int.fract q.1 = q.1 - j := rfl
    have hf0 := Int.fract_nonneg q.1
    have hf1 := Int.fract_lt_one q.1
    have hpi := Real.pi_ne_zero
    show ∃ k : ℤ, _ = 2 * π * (R q.1 + A (P q) / (2 * π)) + _
    rcases hσ with rfl | rfl
    · rw [one_mul] at hq
      have hs := hf ▸ hq
      have hle : Int.fract q.1 ≤ 1 / 2 := by
        by_contra hh
        have := Real.sin_neg_of_neg_of_neg_pi_lt (x := 2 * π * Int.fract q.1 - 2 * π)
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        rw [Real.sin_sub_two_pi] at this
        linarith
      obtain ⟨k, hk⟩ := turn _ _ _ _
        (mul_pos (norm_pos_iff.2 (div_ne_zero h1 hz0)) (div_pos hρ (norm_pos_iff.2 hu)))
        (mul_pos (norm_pos_iff.2 (div_ne_zero h2 hu)) (norm_pos_iff.2 hu))
        (other _ _ _ hz0 hu hprod) (eq_mul_exp_arg_add hu)
      have hr1 : BandCoord.rise 1 (m 1) q.1 = m 1 * (2 * q.1 - j) := by
        rw [BandCoord.rise_of_mem 1 (m 1) (m := j) (by
          simp only [BandCoord.parity, if_true, Int.cast_zero, zero_div, sub_zero]
          constructor <;> linarith)]
        simp [BandCoord.parity]
        ring_nf
        simp
      have hr2 : BandCoord.rise 2 (m 2) q.1 = m 2 * j := by
        rw [BandCoord.rise_of_mem_level 2 (m 2) (m := j - 1) (by
          simp [BandCoord.parity]
          constructor <;> linarith)]
        push_cast
        ring
      refine ⟨k + (m 1 - m 2) * j, ?_⟩
      rw [hk]
      simp only [R, hr1, hr2, A, if_pos]
      push_cast
      field_simp
      ring
    · have hs : Real.sin (2 * π * Int.fract q.1) ≤ 0 := by linarith [hf]
      have hfr' : Int.fract q.1 = 0 ∨ 1 / 2 ≤ Int.fract q.1 := by
        refine or_iff_not_imp_left.2 fun hne => not_lt.1 fun hh => hs.not_gt ?_
        exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos
          (lt_of_le_of_ne hf0 (Ne.symm hne))) (by nlinarith [Real.pi_pos])
      obtain ⟨k, hk⟩ := turn _ _ _ _
        (mul_pos (norm_pos_iff.2 (div_ne_zero h1 hz0)) (norm_pos_iff.2 hz0))
        (mul_pos (norm_pos_iff.2 (div_ne_zero h2 hu)) (div_pos hρ (norm_pos_iff.2 hz0)))
        (eq_mul_exp_arg_add hz0) (other _ _ _ hu hz0 (by rw [mul_comm]; exact hprod))
      rcases hfr' with h0 | h0
      · have hr1 : BandCoord.rise 1 (m 1) q.1 = m 1 * j := by
          rw [BandCoord.rise_of_mem 1 (m 1) (m := j) (by
            simp only [BandCoord.parity, if_true, Int.cast_zero, zero_div, sub_zero]
            constructor <;> linarith)]
          simp only [BandCoord.parity, if_true, Int.cast_zero, zero_div, sub_zero]
          rw [show q.1 - (j : ℝ) = 0 by linarith]
          ring
        have hr2 : BandCoord.rise 2 (m 2) q.1 = m 2 * j := by
          rw [BandCoord.rise_of_mem_level 2 (m 2) (m := j - 1) (by
            simp [BandCoord.parity]
            constructor <;> linarith)]
          push_cast
          ring
        refine ⟨k + (m 2 - m 1) * j, ?_⟩
        rw [hk]
        simp only [R, A, show ((-1 : ℝ) = 1) = False from eq_false (by norm_num), if_false]
        rw [hr1, hr2, show q.1 = j by linarith]
        push_cast
        field_simp
        ring
      · have hr1 : BandCoord.rise 1 (m 1) q.1 = m 1 * (j + 1) := by
          rw [BandCoord.rise_of_mem_level 1 (m 1) (m := j) (by
            simp [BandCoord.parity]
            constructor <;> linarith)]
        have hr2 : BandCoord.rise 2 (m 2) q.1 = m 2 * (2 * q.1 - 1 - j) := by
          rw [BandCoord.rise_of_mem 2 (m 2) (m := j) (by
            simp [BandCoord.parity]
            constructor <;> linarith)]
          simp [BandCoord.parity]
          left
          ring
        refine ⟨k + (m 2 - m 1) * (j + 1), ?_⟩
        rw [hk]
        simp only [R, hr1, hr2, A, show ((-1 : ℝ) = 1) = False from eq_false (by norm_num),
          if_false]
        push_cast
        field_simp
        ring
  · obtain ⟨⟨hin, hn⟩, hside, hline, -⟩ := saddlePoint_sheet_spec hε hε' hg hσ hq
    have : A (P q) = 0 := by
      rcases hline h0 with h | ⟨h, h'⟩
      · obtain ⟨a1, a2, a3, a4⟩ := hub_arg_real hin hn h
        rcases hσ with rfl | rfl
        · simp only [A, if_pos, U, P, a1, a2, a3 (by linarith)]
          ring
        · simp only [A, show ((-1 : ℝ) = 1) = False from eq_false (by norm_num), if_false, U, P, a1,
            a2, a4 (by linarith)]
          ring
      · obtain ⟨a1, a2, a3⟩ := hub_arg_middle h h'
        simp only [A, U, P, a1, a2, a3]
        split_ifs <;> ring
    simp [this, R]
  · have hP : P (q.1 + a, q.2 + b) = P q := by
      have h := hg.sheet_add_half σ q (2 * a) b
      rw [show ((2 * a : ℤ) : ℝ) / 2 = a by push_cast; ring,
        (even_two_mul a).neg_one_zpow] at h
      simpa [P] using congrArg Sweep.saddlePoint h
    simp only [R, hP, BandCoord.rise_add_int]
    push_cast
    ring

/-- Where a turn moves the fibre coordinate only by whole numbers about the saddle, it keeps the
sheets, as the profile vanishes elsewhere. -/
theorem sheet_add_of_turn (hg : IsSaddleProfile (Sweep.profile ε)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {q : ℝ × ℝ} (hq : 0 ≤ σ * Real.sin (2 * π * q.1)) {t : ℝ}
    (ht : ‖Sweep.saddlePoint (hg.sheet σ q) - Sweep.saddle‖ ≤ 1 / 16 → ∃ k : ℤ, t = k) :
    hg.sheet σ (q.1, q.2 + t) = hg.sheet σ q := by
  set s := hg.sheet σ q with hs
  have hrad : hg.radicand (q.1, q.2 + t) = hg.radicand q := by
    rcases le_or_gt ‖Sweep.saddlePoint s - Sweep.saddle‖ (1 / 16) with h | h
    · obtain ⟨k, rfl⟩ := ht h
      simp only [IsSaddleProfile.radicand, show 2 * π * (q.2 + (k : ℝ)) =
        2 * π * q.2 + k * (2 * π) by ring, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    have h0 : Sweep.profile ε (s ^ 2) = 0 := by
      rw [Sweep.profile_sq, Sweep.saddleCut_of_le (by nlinarith), mul_zero]
    have hmem := hg.sheet_mem hσ hq
    rw [← hs] at hmem
    have hone : ‖1 - s ^ 2‖ = 1 := by
      have h' : ‖1 - s ^ 2‖ = Real.exp (Sweep.profile ε (s ^ 2) *
        (Circle.exp (2 * π * q.2) : ℂ).re) := hmem
      rw [h', h0, zero_mul, Real.exp_zero]
    have hmem' : ∀ c : Circle, (c, s) ∈ saddleSurface (Sweep.profile ε) := fun c => by
      show ‖1 - s ^ 2‖ = Real.exp (Sweep.profile ε (s ^ 2) * (c : ℂ).re)
      rw [hone, h0, zero_mul, Real.exp_zero]
    have hsq : s ^ 2 = hg.radicand q := hg.sheet_sq hσ hq
    have hdir : 1 - s ^ 2 = (‖1 - s ^ 2‖ : ℂ) * Complex.exp ((4 * π * q.1 : ℝ) * Complex.I) := by
      rw [hsq, IsSaddleProfile.radicand, sub_sub_cancel, IsSaddleProfile.value, Complex.exp_add,
        norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp, Complex.ofReal_re,
        Complex.ofReal_exp]
    have e := hg.eq_value (hmem' (Circle.exp (2 * π * (q.2 + t)))) hdir
    rw [IsSaddleProfile.radicand, ← e, sub_sub_cancel, hsq]
  simp only [hs, IsSaddleProfile.sheet, IsSaddleProfile.rootRe, IsSaddleProfile.rootIm, hrad]

/-- An angle of the turn is whole about the saddle. -/
theorem exists_int_of_turn {m : Fin 3 → ℤ} {z : ℂ} (hz : ‖z - Sweep.saddle‖ ≤ 1 / 16) {t : ℝ}
    (ht : ∃ k : ℤ, Complex.arg (turnMap m z) = 2 * π * t + k * (2 * π)) : ∃ k : ℤ, t = k := by
  obtain ⟨k, hk⟩ := ht
  rw [turnMap_saddle m hz, Complex.arg_one] at hk
  exact ⟨-k, by push_cast; nlinarith [Real.pi_pos]⟩

/-- **The lifted turn.** Over the plane less the slits the argument of the turning function on the
middle level has a continuous lift, which on the lines between the strips is the sum of the rises
and gains `m 1 + m 2` over a period. -/
theorem exists_turn_lift (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hg : IsSaddleProfile (Sweep.profile ε)) (m : Fin 3 → ℤ) :
    ∃ T : ℝ × ℝ → ℝ, ContinuousOn T slitsᶜ ∧
      (∀ q ∉ slits, ∃ k : ℤ, Complex.arg (turnMap m (Sweep.saddlePoint (hg.fullSheet q))) =
        2 * π * T q + k * (2 * π)) ∧
      (∀ q ∉ slits, ∀ k : ℤ, q.1 = k / 2 →
        T q = BandCoord.rise 1 (m 1) q.1 + BandCoord.rise 2 (m 2) q.1) ∧
      (∀ q ∉ slits, ∀ a b : ℤ, T (q.1 + a, q.2 + b) = T q + ((m 1 + m 2) * a : ℤ)) := by
  obtain ⟨T₁, hc₁, ht₁, hl₁, hp₁⟩ := exists_sheet_turn hε hε' hg m (σ := 1) (Or.inl rfl)
  obtain ⟨T₂, hc₂, ht₂, hl₂, hp₂⟩ := exists_sheet_turn hε hε' hg m (σ := -1) (Or.inr rfl)
  set T : ℝ × ℝ → ℝ := fun q => if 0 ≤ Real.sin (2 * π * q.1) then T₁ q else T₂ q
  have hcl : IsClosed {q : ℝ × ℝ | 0 ≤ Real.sin (2 * π * q.1)} :=
    isClosed_le continuous_const (by fun_prop)
  have hcl' : IsClosed {q : ℝ × ℝ | Real.sin (2 * π * q.1) ≤ 0} :=
    isClosed_le (by fun_prop) continuous_const
  refine ⟨T, ContinuousOn.if (fun q hq => ?_) (hc₁.mono fun q hq => ?_) (hc₂.mono fun q hq => ?_),
    fun q hq => ?_, fun q hq k hk => ?_, fun q _ a b => ?_⟩
  · have h : Real.sin (2 * π * q.1) = 0 :=
      ((frontier_le_subset_eq (f := fun _ : ℝ × ℝ => (0 : ℝ))
        (g := fun q : ℝ × ℝ => Real.sin (2 * π * q.1)) continuous_const (by fun_prop) hq.2 :) :
          (0 : ℝ) = _).symm
    rw [hl₁ q (by simp [h]) (by simp [h]), hl₂ q (by simp [h]) (by simp [h])]
  · simpa using hcl.closure_subset hq.2
  · have := hcl'.closure_subset (closure_mono (fun p hp => (not_le.1 hp).le) hq.2)
    simpa using this
  · simp only [T]
    split_ifs with h
    · rw [← hg.sheet_eq_fullSheet (σ := 1) (Or.inl rfl) (by simpa using h) hq]
      exact ht₁ q (by simpa using h)
    · rw [← hg.sheet_eq_fullSheet (σ := -1) (Or.inr rfl) (by linarith [not_le.1 h]) hq]
      exact ht₂ q (by linarith [not_le.1 h])
  · have h : Real.sin (2 * π * q.1) = 0 := by
      rw [hk, show 2 * π * ((k : ℝ) / 2) = k * π by ring, Real.sin_int_mul_pi]
    simp only [T, h, le_refl, if_true]
    exact hl₁ q (by simp [h]) (by simp [h])
  · simp only [T, show 2 * π * (q.1 + a) = 2 * π * q.1 + a * (2 * π) by ring,
      Real.sin_add_int_mul_two_pi]
    split_ifs
    exacts [hp₁ q a b, hp₂ q a b]

end Manifold3.SeifertBlocks

end
