/-
The bridge twist on the framed links of the model which cross the bridge once.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.ArmCrossing
import Canon.Lemmas.QuantumRep.InfiniteImage.BlockAnnuli
import Canon.Lemmas.QuantumRep.InfiniteImage.TwistSupport

/-!
# The bridge twist on the links crossing the bridge once

The bridge twist of the neighbourhood `handleNbhd hg ε` of the standard handlebody is the twist of
the arm about the disc in the plane `y = 0` between the holes `0` and `1`.  A round annulus about
the centre of the hole `0` or of the hole `1`, lifted to the upper sheet, crosses this disc once:
its core circle meets the support of the twist along one arc, on which the coordinate `y` is
strictly monotone and changes sign.  Hence the bridge twist multiplies by `-A³` the class of every
flat link of round annuli one of which is such an annulus while the others stay off the support
(`Surface.IsTwistArm.map_diffeomorph_mk_of_crossing`).  This gives the action of the bridge twist
on two of the three links of the block of the level `10`.

## Main statements

* `Surface.StandardModel.det_fderiv_bridgeChart_pos`: the chart of the bridge arm preserves the
  orientation.
* `Surface.StandardModel.exists_bridge_crossing_of_circle`: a circle about the centre of the hole
  `0` or `1` with radius between `ρ` and `2 ρ` crosses the bridge arm once.
* `Surface.StandardModel.map_bridgeTwist_mk_of_annuli`: the framing factor `-A³` for a family of
  annuli of the region one of which crosses the bridge.
* `Surface.StandardModel.map_bridgeTwist_mk_neck_hole`,
  `Surface.StandardModel.map_bridgeTwist_mk_holeAnnulus_one`: the bridge twist multiplies the
  classes of the links `u ∪ v₁` and `v₂` of the block by `-A³`.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.PlanarAnnuli

/-- The real part of a point of the core circle of the band of a round annulus about a point of
the real axis. -/
theorem re_annulusBand_core (c ρ₁ ρ₂ τ : ℝ) :
    (annulusBand (c : ℂ) ρ₁ ρ₂ (τ, 0)).re =
      c + (ρ₁ + ρ₂) / 2 * Real.cos (2 * Real.pi * τ) := by
  have hexp : CircleBand.curve τ = Complex.exp (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I) := by
    unfold CircleBand.curve
    push_cast
    rfl
  rw [annulusBand, hexp, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]
  unfold radius
  ring

/-- The imaginary part of a point of the core circle of the band of a round annulus about a point
of the real axis. -/
theorem im_annulusBand_core (c ρ₁ ρ₂ τ : ℝ) :
    (annulusBand (c : ℂ) ρ₁ ρ₂ (τ, 0)).im = (ρ₁ + ρ₂) / 2 * Real.sin (2 * Real.pi * τ) := by
  have hexp : CircleBand.curve τ = Complex.exp (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I) := by
    unfold CircleBand.curve
    push_cast
    rfl
  rw [annulusBand, hexp, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]
  unfold radius
  ring

end Skein.PlanarAnnuli

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli

variable {g : ℕ} {ε : ℝ} {R : Type*} [CommRing R]

/-- **The chart of the bridge arm preserves the orientation**: the determinant of its derivative
in the standard basis is positive on the two slabs of the plus chart. -/
theorem det_fderiv_bridgeChart_pos (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckSlab g ∪ bridgeSlab g) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ (bridgeChart g) q (EuclideanSpace.single j (1 : ℝ)) := by
  have key := det_fderiv_plusChart_pos hg hq
  have hf : fderiv ℝ (bridgeChart g) q =
      (coordCycle.toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        (fderiv ℝ (plusChart g) q) :=
    coordCycle.toContinuousLinearEquiv.comp_fderiv
  have e0 : ∀ p : EuclideanSpace ℝ (Fin 3), coordCycle p 0 = p 1 := fun _ => rfl
  have e1 : ∀ p : EuclideanSpace ℝ (Fin 3), coordCycle p 1 = p 2 := fun _ => rfl
  have e2 : ∀ p : EuclideanSpace ℝ (Fin 3), coordCycle p 2 = p 0 := fun _ => rfl
  rw [Module.Basis.det_apply, Matrix.det_fin_three] at key ⊢
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr] at key ⊢
  rw [hf]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, e0, e1, e2]
  linarith

/-- **A window of the circle.**  For `0 ≤ s₀ < s₁ < s₂ < 1` there are parameters
`0 < σ < T < 1/4` with `sin (2πσ) = s₁` such that `cos (2πx) > 0` and `|sin (2πx)| ≤ s₂` for
`|x| ≤ T`, while every `x` with `cos (2πx) > 0` and `|sin (2πx)| ≤ s₀` lies, modulo the period
`1`, strictly between `-σ` and `σ`. -/
theorem exists_sin_window {s₀ s₁ s₂ : ℝ} (h0 : 0 ≤ s₀) (h1 : s₀ < s₁) (h2 : s₁ < s₂)
    (h3 : s₂ < 1) :
    ∃ σ T : ℝ, 0 < σ ∧ σ < T ∧ T < 1 / 4 ∧
      (∀ x : ℝ, |x| ≤ T →
        0 < Real.cos (2 * Real.pi * x) ∧ |Real.sin (2 * Real.pi * x)| ≤ s₂) ∧
      Real.sin (2 * Real.pi * σ) = s₁ ∧
      ∀ x : ℝ, 0 < Real.cos (2 * Real.pi * x) → |Real.sin (2 * Real.pi * x)| ≤ s₀ →
        ∃ k : ℤ, x + k ∈ Ioo (-σ) σ := by
  have hπ := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hσ0 : 0 < Real.arcsin s₁ := Real.arcsin_pos.2 (by linarith)
  have hσT : Real.arcsin s₁ < Real.arcsin s₂ := Real.arcsin_lt_arcsin (by linarith) h2 h3.le
  have hT : Real.arcsin s₂ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 h3
  have hs₁ : Real.sin (Real.arcsin s₁) = s₁ := Real.sin_arcsin (by linarith) (by linarith)
  have hs₂ : Real.sin (Real.arcsin s₂) = s₂ := Real.sin_arcsin (by linarith) h3.le
  refine ⟨Real.arcsin s₁ / (2 * Real.pi), Real.arcsin s₂ / (2 * Real.pi), by positivity,
    div_lt_div_of_pos_right hσT h2π, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ h2π]
    linarith
  · intro x hx
    have hx' : |2 * Real.pi * x| ≤ Real.arcsin s₂ := by
      rw [abs_mul, abs_of_pos h2π]
      calc 2 * Real.pi * |x| ≤ 2 * Real.pi * (Real.arcsin s₂ / (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hx h2π.le
        _ = Real.arcsin s₂ := mul_div_cancel₀ _ h2π.ne'
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx'
    refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, abs_le.2 ⟨?_, ?_⟩⟩
    · rw [← hs₂, ← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hx1
    · rw [← hs₂]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hx2
  · rw [mul_div_cancel₀ _ h2π.ne']
    exact hs₁
  · intro x hc hs
    refine ⟨-round x, ?_⟩
    set y : ℝ := x - round x with hy
    have hyabs : |y| ≤ 1 / 2 := abs_sub_round x
    have hcy : Real.cos (2 * Real.pi * y) = Real.cos (2 * Real.pi * x) := by
      rw [hy, mul_sub, show 2 * Real.pi * (round x : ℝ) = (round x : ℝ) * (2 * Real.pi) by ring]
      exact Real.cos_sub_int_mul_two_pi _ _
    have hsy : Real.sin (2 * Real.pi * y) = Real.sin (2 * Real.pi * x) := by
      rw [hy, mul_sub, show 2 * Real.pi * (round x : ℝ) = (round x : ℝ) * (2 * Real.pi) by ring]
      exact Real.sin_sub_int_mul_two_pi _ _
    rw [← hcy] at hc
    rw [← hsy] at hs
    obtain ⟨hy1, hy2⟩ := abs_le.1 hyabs
    obtain ⟨hs1, hs2⟩ := abs_le.1 hs
    have hlt : 2 * Real.pi * y < Real.pi / 2 := by
      by_contra hcon
      exact absurd (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hcon) (by nlinarith))
        (not_le.2 hc)
    have hgt : -(Real.pi / 2) < 2 * Real.pi * y := by
      by_contra hcon
      have hneg := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -(2 * Real.pi * y))
        (by linarith [not_lt.1 hcon]) (by nlinarith)
      rw [Real.cos_neg] at hneg
      exact absurd hneg (not_le.2 hc)
    have hup : 2 * Real.pi * y < Real.arcsin s₁ := by
      by_contra hcon
      have hle := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hlt.le (not_lt.1 hcon)
      rw [hs₁] at hle
      linarith
    have hlo : -Real.arcsin s₁ < 2 * Real.pi * y := by
      by_contra hcon
      have hle := Real.sin_le_sin_of_le_of_le_pi_div_two hgt.le (by linarith) (not_lt.1 hcon)
      rw [Real.sin_neg, hs₁] at hle
      linarith
    have hcast : x + ((-round x : ℤ) : ℝ) = y := by
      rw [hy]
      push_cast
      ring
    rw [hcast]
    constructor
    · rw [← neg_div, div_lt_iff₀ h2π]
      linarith
    · rw [lt_div_iff₀ h2π]
      linarith

/-- **A circle about the centre of a hole crosses the bridge once.**  Let `W` run round the
circle of radius `r`, with `ρ < r < 2 ρ`, about the point at the distance `3 ρ` from `x₀` on the
real axis, on the left (`ς = 1`, the centre of the hole `0`) or on the right (`ς = -1`, the
centre of the hole `1`), the parameter `τc` being the one of the point nearest to `x₀`, and let
the profile be positive on the circle.  There is a window `τ₁ < σ₁ < σ₂ < τ₂` of the parameter,
shorter than the period, along which the lift of the circle to the upper sheet lies in the solid
cylinder about the bridge disc and the first coordinate of the chart of the bridge arm has a
derivative of the sign `ς`; this coordinate changes sign between `σ₁` and `σ₂`, and the lifted
circle meets the support of the bridge twist only at parameters between `σ₁` and `σ₂` modulo
the period. -/
theorem exists_bridge_crossing_of_circle (hg : 2 ≤ g) (hε : 0 < ε) {ς τc r : ℝ} (hς : |ς| = 1)
    (hr1 : holeRadius g < r) (hr2 : r < 2 * holeRadius g) {W : ℝ → ℂ}
    (hre : ∀ τ, (W τ).re = neckCentre g - ς * (3 * holeRadius g) +
      ς * (r * Real.cos (2 * Real.pi * (τ - τc))))
    (him : ∀ τ, (W τ).im = ς * (r * Real.sin (2 * Real.pi * (τ - τc))))
    (hpos : ∀ τ, 0 < profile g (W τ).re (W τ).im) :
    ∃ τ₁ σ₁ σ₂ τ₂ : ℝ, τ₁ < σ₁ ∧ σ₁ < σ₂ ∧ σ₂ < τ₂ ∧ τ₂ - τ₁ < 1 ∧
      (∀ τ ∈ Icc τ₁ τ₂, sheet g 1 (W τ) ∈ bridgeCore g ε) ∧
      (∀ τ ∈ Icc τ₁ τ₂, 0 < ς * deriv (fun τ => bridgeChart g (sheet g 1 (W τ)) 0) τ) ∧
      ς * bridgeChart g (sheet g 1 (W σ₁)) 0 < 0 ∧
      0 < ς * bridgeChart g (sheet g 1 (W σ₂)) 0 ∧
      ∀ τ, sheet g 1 (W τ) ∈ bridgeBand g → ∃ m : ℤ, τ + m ∈ Ioo σ₁ σ₂ := by
  obtain ⟨hg0, -, e3, e6, e12⟩ := twist_consts hg
  obtain ⟨-, -, e9, -, e89, -⟩ := cutoff_consts g
  have hρdef : holeRadius g = 1 / (g : ℝ) / 3 := e3
  set ρ : ℝ := holeRadius g with hρ
  have hρ0 : 0 < ρ := by
    rw [hρdef]
    positivity
  have hr0 : 0 < r := by linarith
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hςς : ς * ς = 1 := by rw [← abs_mul_abs_self, hς, one_mul]
  -- the constants of the model in terms of `ρ`
  have c9 : 1 / (9 * (g : ℝ)) = ρ / 3 := by
    rw [e9, hρdef]
    ring
  have c12 : 1 / (12 * (g : ℝ)) = ρ / 4 := by
    rw [e12, hρdef]
    ring
  have c6 : 1 / (6 * (g : ℝ)) = ρ / 2 := by
    rw [e6, hρdef]
    ring
  have c1 : 1 / (g : ℝ) = 3 * ρ := by
    rw [hρdef]
    ring
  have c89 : 8 / (9 * (g : ℝ)) = 8 / 3 * ρ := by
    rw [e89, hρdef]
    ring
  -- the window of the circle
  obtain ⟨σ, T, hσ0, hσT, hT4, hwin, hsinσ, hmod⟩ := exists_sin_window
    (s₀ := ρ / 4 / r) (s₁ := 13 / 48 * ρ / r) (s₂ := 7 / 24 * ρ / r) (by positivity)
    (by rw [div_lt_div_iff_of_pos_right hr0]; linarith)
    (by rw [div_lt_div_iff_of_pos_right hr0]; linarith)
    (by rw [div_lt_one hr0]; linarith)
  -- the coordinates of the lifted circle
  have hq0 : ∀ τ, sheet g 1 (W τ) 0 = (W τ).re := fun τ => by simp [sheet]
  have hq1 : ∀ τ, sheet g 1 (W τ) 1 = (W τ).im := fun τ => by simp [sheet]
  have habs0 : ∀ τ, |sheet g 1 (W τ) 0 - neckCentre g| =
      |r * Real.cos (2 * Real.pi * (τ - τc)) - 3 * ρ| := by
    intro τ
    rw [hq0, hre, show neckCentre g - ς * (3 * ρ) + ς * (r * Real.cos (2 * Real.pi * (τ - τc))) -
      neckCentre g = ς * (r * Real.cos (2 * Real.pi * (τ - τc)) - 3 * ρ) by ring, abs_mul, hς,
      one_mul]
  have habs1 : ∀ τ, |sheet g 1 (W τ) 1| = r * |Real.sin (2 * Real.pi * (τ - τc))| := by
    intro τ
    rw [hq1, him, abs_mul, hς, one_mul, abs_mul, abs_of_pos hr0]
  -- the window lies in the solid cylinder
  have hwindow : ∀ τ, |τ - τc| ≤ T →
      |sheet g 1 (W τ) 1| < ρ / 3 ∧ |sheet g 1 (W τ) 0 - neckCentre g| < 3 * ρ := by
    intro τ hτ
    obtain ⟨hcos, hsin⟩ := hwin (τ - τc) hτ
    constructor
    · rw [habs1]
      calc r * |Real.sin (2 * Real.pi * (τ - τc))| ≤ r * (7 / 24 * ρ / r) :=
            mul_le_mul_of_nonneg_left hsin hr0.le
        _ = 7 / 24 * ρ := mul_div_cancel₀ _ hr0.ne'
        _ < ρ / 3 := by linarith
    · rw [habs0, abs_lt]
      have hc1 := Real.cos_le_one (2 * Real.pi * (τ - τc))
      have hc2 : 0 < r * Real.cos (2 * Real.pi * (τ - τc)) := mul_pos hr0 hcos
      have hc3 : r * Real.cos (2 * Real.pi * (τ - τc)) ≤ r := by nlinarith
      constructor <;> linarith
  have hslab : ∀ τ, |τ - τc| ≤ T → sheet g 1 (W τ) ∈ bridgeSlab g := by
    intro τ hτ
    obtain ⟨h1, h2⟩ := hwindow τ hτ
    refine ⟨?_, ?_⟩
    · show |sheet g 1 (W τ) 1| < 1 / (6 * (g : ℝ))
      rw [c6]
      linarith
    · show |sheet g 1 (W τ) 0 - neckCentre g| < 1 / (g : ℝ)
      rw [c1]
      exact h2
  have hval : ∀ τ, sheet g 1 (W τ) ∈ bridgeSlab g →
      bridgeChart g (sheet g 1 (W τ)) 0 = ς * (r * Real.sin (2 * Real.pi * (τ - τc))) := by
    intro τ hτ
    show coordCycle (plusChart g (sheet g 1 (W τ))) 0 = _
    rw [coordCycle_apply_zero, plusChart_apply_one_of_mem_bridgeSlab hg hτ, hq1, him]
  have hIcc : ∀ τ, τ ∈ Icc (τc - T) (τc + T) → |τ - τc| ≤ T := fun τ hτ =>
    abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine ⟨τc - T, τc - σ, τc + σ, τc + T, by linarith, by linarith, by linarith, by linarith,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    have hτ' := hIcc τ hτ
    obtain ⟨h1, h2⟩ := hwindow τ hτ'
    have hnorm : ‖plusChart g (sheet g 1 (W τ))‖ ^ 2 = 4 :=
      (mem_standard_iff_norm_plusChart hg (Or.inr (hslab τ hτ'))).1
        (sheet_mem_carrier (one_pow 2) (hpos τ).le)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show |sheet g 1 (W τ) 1| < 1 / (9 * (g : ℝ))
      rw [c9]
      exact h1
    · show |sheet g 1 (W τ) 0 - neckCentre g| < 1 / (g : ℝ)
      rw [c1]
      exact h2
    · show ‖plusChart g (sheet g 1 (W τ))‖ ^ 2 < 4 + ε
      rw [hnorm]
      linarith
  · intro τ hτ
    have hτ' := hIcc τ hτ
    obtain ⟨hcos, -⟩ := hwin (τ - τc) hτ'
    obtain ⟨h1, h2⟩ := hwindow τ hτ'
    have hc1 : Continuous fun τ' : ℝ => r * |Real.sin (2 * Real.pi * (τ' - τc))| := by fun_prop
    have hc2 : Continuous fun τ' : ℝ => |r * Real.cos (2 * Real.pi * (τ' - τc)) - 3 * ρ| := by
      fun_prop
    have hS : IsOpen {τ' : ℝ | r * |Real.sin (2 * Real.pi * (τ' - τc))| < ρ / 2 ∧
        |r * Real.cos (2 * Real.pi * (τ' - τc)) - 3 * ρ| < 3 * ρ} :=
      (isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const)
    have hτS : τ ∈ {τ' : ℝ | r * |Real.sin (2 * Real.pi * (τ' - τc))| < ρ / 2 ∧
        |r * Real.cos (2 * Real.pi * (τ' - τc)) - 3 * ρ| < 3 * ρ} := by
      rw [habs1] at h1
      rw [habs0] at h2
      exact ⟨by linarith, h2⟩
    have hev : (fun τ' => bridgeChart g (sheet g 1 (W τ')) 0) =ᶠ[𝓝 τ]
        fun τ' => ς * (r * Real.sin (2 * Real.pi * (τ' - τc))) := by
      filter_upwards [hS.mem_nhds hτS] with τ' hτ''
      refine hval τ' ⟨?_, ?_⟩
      · show |sheet g 1 (W τ') 1| < 1 / (6 * (g : ℝ))
        rw [habs1, c6]
        exact hτ''.1
      · show |sheet g 1 (W τ') 0 - neckCentre g| < 1 / (g : ℝ)
        rw [habs0, c1]
        exact hτ''.2
    have hder : HasDerivAt (fun τ' => ς * (r * Real.sin (2 * Real.pi * (τ' - τc))))
        (ς * (r * (Real.cos (2 * Real.pi * (τ - τc)) * (2 * Real.pi * 1)))) τ :=
      (((Real.hasDerivAt_sin _).comp τ
        (((hasDerivAt_id τ).sub_const τc).const_mul (2 * Real.pi))).const_mul r).const_mul ς
    rw [hev.deriv_eq, hder.deriv, show ς * (ς * (r * (Real.cos (2 * Real.pi * (τ - τc)) *
      (2 * Real.pi * 1)))) = ς * ς * (r * Real.cos (2 * Real.pi * (τ - τc)) * (2 * Real.pi)) by
      ring, hςς, one_mul]
    exact mul_pos (mul_pos hr0 hcos) h2π
  · have hσ' : |τc - σ - τc| ≤ T := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hσ0]
      exact hσT.le
    rw [hval _ (hslab _ hσ'), sub_sub_cancel_left, mul_neg, Real.sin_neg, hsinσ,
      show ς * (ς * (r * -(13 / 48 * ρ / r))) = ς * ς * -(r * (13 / 48 * ρ / r)) by ring, hςς,
      mul_div_cancel₀ _ hr0.ne']
    linarith
  · have hσ' : |τc + σ - τc| ≤ T := by
      rw [add_sub_cancel_left, abs_of_pos hσ0]
      exact hσT.le
    rw [hval _ (hslab _ hσ'), add_sub_cancel_left, hsinσ,
      show ς * (ς * (r * (13 / 48 * ρ / r))) = ς * ς * (r * (13 / 48 * ρ / r)) by ring, hςς,
      mul_div_cancel₀ _ hr0.ne']
    linarith
  · intro τ hτ
    have h1 : |sheet g 1 (W τ) 1| ≤ 1 / (12 * (g : ℝ)) := hτ.1
    have h2 : |sheet g 1 (W τ) 0 - neckCentre g| ≤ 8 / (9 * (g : ℝ)) := hτ.2
    rw [habs1, c12] at h1
    rw [habs0, c89] at h2
    have hcos : 0 < Real.cos (2 * Real.pi * (τ - τc)) := by
      by_contra hcon
      have hle : r * Real.cos (2 * Real.pi * (τ - τc)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hr0.le (not_lt.1 hcon)
      linarith [(abs_le.1 h2).1]
    have hsin : |Real.sin (2 * Real.pi * (τ - τc))| ≤ ρ / 4 / r := by
      rw [le_div_iff₀ hr0]
      linarith
    obtain ⟨m, hm⟩ := hmod (τ - τc) hcos hsin
    exact ⟨m, by linarith [hm.1], by linarith [hm.2]⟩

/-- **The bridge twist on annuli one of which crosses the bridge.**  Let a framed link `N` of the
neighbourhood of the standard handlebody be the lift to the upper sheet of a family of round
annuli of the region.  Suppose that the annulus `i₀` is an annulus about the centre of the hole
`0` or of the hole `1` whose middle radius lies between `ρ` and `2 ρ`, and that the lifts of the
other annuli do not meet the support of the bridge twist.  Then the bridge twist multiplies the
class of `N` in the Kauffman bracket skein module by `-A³`. -/
theorem map_bridgeTwist_mk_of_annuli (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    (A : Rˣ) {n : ℕ} {c : Fin n → ℂ} {ρ₁ ρ₂ : Fin n → ℝ} (h : AnnuliInRegion g c ρ₁ ρ₂)
    (i₀ : Fin n) {k : ℕ} (hk : k = 0 ∨ k = 1) (hc : c i₀ = (holeCentre g k : ℂ))
    (hlo : 2 * holeRadius g < ρ₁ i₀ + ρ₂ i₀) (hhi : ρ₁ i₀ + ρ₂ i₀ < 4 * holeRadius g)
    (hoff : ∀ i, i ≠ i₀ → ∀ w : ℂ, ρ₁ i ≤ ‖w - c i‖ → ‖w - c i‖ ≤ ρ₂ i →
      sheet g 1 w ∉ bridgeBand g)
    {N : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hN : Subtype.val '' (N : Set (handleNbhd hg ε)) =
      sheet g 1 '' {w | ∃ i, ρ₁ i ≤ ‖w - c i‖ ∧ ‖w - c i‖ ≤ ρ₂ i}) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (bridgeTwist hg hε hε')
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N) =
      (-(A : R) ^ 3) •
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N := by
  have hg0 : 0 < g := by omega
  -- the bands of the link
  have hmem : ∀ (i : Fin n) (p : ℝ × ℝ),
      sheetBand g (clampBand (annulusBand (c i) (ρ₁ i) (ρ₂ i))) p ∈ handleNbhd hg ε := fun i p =>
    standard_subset_handleSet hg hε
      (sheet_mem_carrier (one_pow 2) (mem_sheetRegion.1 (h.clampBand_mem i p)).le)
  have hbE : IsBandFamily (𝓡 3)
      fun i => sheetBand g (clampBand (annulusBand (c i) (ρ₁ i) (ρ₂ i))) :=
    isBandFamily_sheetBand h.isBandFamily_clampBand h.clampBand_mem
  set b : Fin n → ℝ × ℝ → handleNbhd hg ε := fun i p =>
    ⟨sheetBand g (clampBand (annulusBand (c i) (ρ₁ i) (ρ₂ i))) p, hmem i p⟩ with hbdef
  have hb : IsBandFamily (𝓡 3) b := IsBandFamily.of_subtype_val (U := handleNbhd hg ε) hbE
  have hL : (N : Set (handleNbhd hg ε)) = bandSet b := by
    apply Subtype.val_injective.image_injective
    rw [hN, ← h.bandSet_clampBand, ← bandSet_sheetBand]
    exact bandSet_comp Subtype.val b
  have hcore : ∀ (i : Fin n) (τ : ℝ), (b i (τ, 0) : EuclideanSpace ℝ (Fin 3)) =
      sheet g 1 (annulusBand (c i) (ρ₁ i) (ρ₂ i) (τ, 0)) := by
    intro i τ
    show sheet g 1 (clampBand (annulusBand (c i) (ρ₁ i) (ρ₂ i)) (τ, 0)) = _
    rw [clampBand_apply_of_abs_le _ _ (by simp)]
  -- the core of the band `i₀` crosses the bridge once
  have hposW : ∀ τ : ℝ, 0 < profile g (annulusBand (c i₀) (ρ₁ i₀) (ρ₂ i₀) (τ, 0)).re
      (annulusBand (c i₀) (ρ₁ i₀) (ρ₂ i₀) (τ, 0)).im := by
    intro τ
    have h1 := mem_sheetRegion.1 (h.clampBand_mem i₀ (τ, 0))
    rwa [clampBand_apply_of_abs_le _ _ (by simp)] at h1
  have hcross : ∃ ς τc : ℝ, |ς| = 1 ∧
      (∀ τ, (annulusBand (c i₀) (ρ₁ i₀) (ρ₂ i₀) (τ, 0)).re =
        neckCentre g - ς * (3 * holeRadius g) +
          ς * ((ρ₁ i₀ + ρ₂ i₀) / 2 * Real.cos (2 * Real.pi * (τ - τc)))) ∧
      ∀ τ, (annulusBand (c i₀) (ρ₁ i₀) (ρ₂ i₀) (τ, 0)).im =
        ς * ((ρ₁ i₀ + ρ₂ i₀) / 2 * Real.sin (2 * Real.pi * (τ - τc))) := by
    rcases hk with rfl | rfl
    · refine ⟨1, 0, by simp, fun τ => ?_, fun τ => ?_⟩
      · rw [hc, re_annulusBand_core, holeCentre_zero hg0, sub_zero]
        ring
      · rw [hc, im_annulusBand_core, sub_zero, one_mul]
    · refine ⟨-1, 1 / 2, by simp, fun τ => ?_, fun τ => ?_⟩
      · rw [hc, re_annulusBand_core, holeCentre_one hg0,
          show 2 * Real.pi * (τ - 1 / 2) = 2 * Real.pi * τ - Real.pi by ring, Real.cos_sub_pi]
        ring
      · rw [hc, im_annulusBand_core,
          show 2 * Real.pi * (τ - 1 / 2) = 2 * Real.pi * τ - Real.pi by ring, Real.sin_sub_pi]
        ring
  obtain ⟨ς, τc, hς, hre, him⟩ := hcross
  obtain ⟨τ₁, σ₁, σ₂, τ₂, h1, h2, h3, hlt, hD, hy', hσ₁, hσ₂, hband⟩ :=
    exists_bridge_crossing_of_circle hg hε hς (r := (ρ₁ i₀ + ρ₂ i₀) / 2) (by linarith)
      (by linarith) hre him hposW
  have hfun : (fun τ : ℝ => bridgeChart g (b i₀ (τ, 0)) 0) =
      fun τ => bridgeChart g (sheet g 1 (annulusBand (c i₀) (ρ₁ i₀) (ρ₂ i₀) (τ, 0))) 0 := by
    funext τ
    rw [hcore]
  refine (isTwistArm_bridge hg hε hε').map_diffeomorph_mk_of_crossing (isOpen_handleSet hg ε)
    (fun q hq => det_fderiv_bridgeChart_pos hg (Or.inr (bridgeCore_subset_bridgeSlab hg ε hq)))
    R A hb hL i₀ h1 h2 h3 hlt (fun τ hτ => ?_) hς (fun τ hτ => ?_) ?_ ?_ (fun i τ hi => ?_)
  · rw [hcore]
    exact hD τ hτ
  · rw [hfun]
    exact hy' τ hτ
  · rw [hcore]
    exact hσ₁
  · rw [hcore]
    exact hσ₂
  · rw [hcore] at hi
    by_cases hii : i = i₀
    · subst hii
      exact ⟨rfl, hband τ hi⟩
    · exfalso
      have hr := radius_mem (t := 0) (by simp) (h.lt i).le
      have hnorm : ‖annulusBand (c i) (ρ₁ i) (ρ₂ i) (τ, 0) - c i‖ = radius (ρ₁ i) (ρ₂ i) 0 := by
        rw [norm_annulusBand_sub, abs_of_pos (lt_of_lt_of_le (h.pos i) hr.1)]
      exact hoff i hii _ (hnorm ▸ hr.1) (hnorm ▸ hr.2) hi

/-- **The bridge twist on `u ∪ v₁`.**  The bridge twist multiplies by `-A³` the class of a framed
link of the neighbourhood which is the lift to the upper sheet of the annulus round the holes `0`
and `1` together with the annulus between the radii `6/5 ρ` and `7/5 ρ` about the hole `0`. -/
theorem map_bridgeTwist_mk_neck_hole (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    (A : Rˣ) {N : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hN : Subtype.val '' (N : Set (handleNbhd hg ε)) =
      sheet g 1 '' (neckAnnulus g ∪ holeAnnulus g 0 (6 / 5) (7 / 5))) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (bridgeTwist hg hε hε')
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N) =
      (-(A : R) ^ 3) •
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  refine map_bridgeTwist_mk_of_annuli hg hε hε' A (annuliInRegion_neck_hole hg)
    (Fin.natAdd 1 (0 : Fin 1)) (k := 0) (Or.inl rfl) ?_ ?_ ?_ (fun i => ?_) ?_
  · rw [Fin.append_right]
  · rw [Fin.append_right, Fin.append_right]
    linarith
  · rw [Fin.append_right, Fin.append_right]
    linarith
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro _ w hw1 hw2
      simp only [Fin.append_left] at hw1 hw2
      exact sheet_notMem_bridgeBand_of_mem_neckAnnulus hg ⟨hw1, hw2⟩
    · intro hj
      exact absurd (congrArg (Fin.natAdd 1) (Subsingleton.elim j 0)) hj
  · refine hN.trans (congrArg (fun T => sheet g 1 '' T) ?_)
    rw [setOf_exists_append]
    ext w
    simp only [neckAnnulus, holeAnnulus, mem_union, mem_ofPred_eq, exists_const]

/-- **The bridge twist on `v₂`.**  The bridge twist multiplies by `-A³` the class of a framed
link of the neighbourhood which is the lift to the upper sheet of the annulus between the radii
`6/5 ρ` and `7/5 ρ` about the hole `1`. -/
theorem map_bridgeTwist_mk_holeAnnulus_one (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    (A : Rˣ) {N : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hN : Subtype.val '' (N : Set (handleNbhd hg ε)) =
      sheet g 1 '' holeAnnulus g 1 (6 / 5) (7 / 5)) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (bridgeTwist hg hε hε')
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N) =
      (-(A : R) ^ 3) •
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  refine map_bridgeTwist_mk_of_annuli hg hε hε' A
    (annuliInRegion_holeAnnulus (⟨1, by omega⟩ : Fin g) (a := 6 / 5) (b := 7 / 5) (by norm_num)
      (by norm_num) (by norm_num)) 0 (k := 1) (Or.inr rfl) rfl (by linarith) (by linarith)
    (fun i hi => absurd (Subsingleton.elim i 0) hi) ?_
  refine hN.trans (congrArg (fun T => sheet g 1 '' T) ?_)
  ext w
  simp only [holeAnnulus, mem_ofPred_eq, exists_const]

end Surface.StandardModel
