import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.EdgeRegular
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.GlueWidth
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# A sheet turned by one copy and glued to a function

The sheet map is turned by the profile of the chosen sides, and from a weight `|φ - 1|² height` of
`ε - η` up to `ε` this turn passes into one that brings it to one exactly at the zeros of a
function. Off the sheet and above the scale of the profile the value is `exp (2 i K)` for a convex
combination `K` of the slope gap and the arctangent of the function, and `K` has absolute value less
than `π`.

## Main definitions

* `Canon.Sutured.Piece.gluedShift`
* `Canon.Sutured.Piece.gluedMap`

## Main results

* `Canon.Sutured.Piece.gluedMap_eq_one_iff`
* `Canon.Sutured.Piece.mfderiv_im_gluedMap`
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon.Sutured

/-- The weight that climbs from zero at `ε - η` to one at `ε`. -/
def glueWeight (ε η t : ℝ) : ℝ :=
  smoothTransition ((t - (ε - η)) / η)

variable {ε η t : ℝ}

theorem glueWeight_mem_Icc (ε η t : ℝ) : glueWeight ε η t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem contDiff_glueWeight (ε η : ℝ) : ContDiff ℝ ∞ (glueWeight ε η) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const η)

theorem glueWeight_of_le (hη : 0 < η) (ht : t ≤ ε - η) : glueWeight ε η t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hη.le)

theorem glueWeight_of_ge (hη : 0 < η) (ht : ε ≤ t) : glueWeight ε η t = 1 :=
  smoothTransition.one_of_one_le (by rw [le_div_iff₀ hη]; linarith)

theorem deriv_glueWeight_of_ge (hη : 0 < η) (ht : ε ≤ t) : deriv (glueWeight ε η) t = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => by
    rw [glueWeight_of_ge hη ht]
    exact (glueWeight_mem_Icc ε η s).2)

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {P : Piece N} {φ : N → ℂ} {g o : N → ℝ} {w : ℝ} {x : N}

/-- The shift profile, passing from weight `ε - η` to `ε` into the turn that brings the sheet map to
one at the zeros of `g`. -/
def gluedShift (P : Piece N) (φ : N → ℂ) (g o : N → ℝ) (w ε η : ℝ) (x : N) : ℝ :=
  if 0 < P.cutHeight φ 0 x then
    sideProfile (o x) w (P.sign x) (P.height x) + glueWeight ε η (P.cutHeight φ 0 x) *
      (1 + arctan (g x) / π - sheetTurn (φ x) - sideProfile (o x) w (P.sign x) (P.height x))
  else sideProfile (o x) w (P.sign x) (P.height x)

/-- The glued map. -/
def gluedMap (P : Piece N) (φ : N → ℂ) (g o : N → ℝ) (w ε η : ℝ) (x : N) : ℂ :=
  φ x * (Circle.exp (2 * π * P.gluedShift φ g o w ε η x) : ℂ)

/-- The combination of the slope gap and the arctangent of the glued function. -/
def gluedGap (P : Piece N) (φ : N → ℂ) (g : N → ℝ) (ε η : ℝ) (x : N) : ℝ :=
  (1 - glueWeight ε η (P.cutHeight φ 0 x)) * P.slopeGap φ x +
    glueWeight ε η (P.cutHeight φ 0 x) * arctan (g x)

theorem gluedShift_of_le (hη : 0 < η) (hx : P.cutHeight φ 0 x ≤ ε - η) :
    P.gluedShift φ g o w ε η x = sideProfile (o x) w (P.sign x) (P.height x) := by
  unfold gluedShift
  split_ifs
  · rw [glueWeight_of_le hη hx, zero_mul, add_zero]
  · rfl

theorem gluedMap_of_le (hη : 0 < η) (hx : P.cutHeight φ 0 x ≤ ε - η) :
    P.gluedMap φ g o w ε η x = P.shiftedMap φ o w x := by
  rw [gluedMap, shiftedMap, gluedShift_of_le hη hx]

theorem contMDiff_gluedShift (hφ : P.IsSheet φ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (ho : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ o) (hw : 0 < w)
    (hη : η ∈ Ioo 0 ε) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (P.gluedShift φ g o w ε η) := by
  have hF := contMDiff_cutHeight (P := P) hφ.contMDiff 0
  have hB : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => sideProfile (o y) w (P.sign y) (P.height y) :=
    ContMDiff.comp (g := fun p : ℝ × ℝ × ℝ => sideProfile p.1 w p.2.1 p.2.2)
      (f := fun y => (o y, P.sign y, P.height y)) (contDiff_sideProfile hw).contMDiff
      (ho.prodMk_space (P.contMDiff_sign.prodMk_space P.isCompactSide.contMDiff))
  intro x
  rcases lt_or_ge (0 : ℝ) (P.cutHeight φ 0 x) with hx | hx
  · have hO := hφ.mem_offSheet_of_cutHeight hx
    have hq : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => sheetTurn (φ y)) x :=
      (contDiffAt_sheetTurn hO.2).contMDiffAt.comp x (hφ.contMDiff x)
    refine ((hB x).add (((contDiff_glueWeight ε η).contMDiff.contMDiffAt.comp x (hF x)).mul
      ((((contMDiffAt_const (c := (1 : ℝ))).add
        ((contDiff_arctan.contMDiff.contMDiffAt.comp x (hg x)).div_const
        π)).sub hq).sub (hB x)))).congr_of_eventuallyEq ?_
    filter_upwards [hF.continuous.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact if_pos hy
  · refine (hB x).congr_of_eventuallyEq ?_
    filter_upwards [hF.continuous.continuousAt.eventually
      (gt_mem_nhds (hx.trans_lt (sub_pos.2 hη.2)))] with y hy
    exact gluedShift_of_le hη.1 hy.le

theorem contMDiff_gluedMap (hφ : P.IsSheet φ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (ho : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ o) (hw : 0 < w)
    (hη : η ∈ Ioo 0 ε) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (P.gluedMap φ g o w ε η) := by
  have hc : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1 * Complex.exp ((p.2 : ℂ) * Complex.I) :=
    contDiff_fst.mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
  exact (hc.contMDiff.comp (hφ.contMDiff.prodMk_space
    ((contMDiff_const (c := 2 * π)).mul (contMDiff_gluedShift hφ hg ho hw hη)))).congr fun y => by
      simp [gluedMap, Circle.coe_exp]

theorem abs_gluedGap_lt (x : N) : |P.gluedGap φ g ε η x| < π := by
  obtain ⟨h0, h1⟩ := glueWeight_mem_Icc ε η (P.cutHeight φ 0 x)
  have hD := abs_lt.1 (P.abs_slopeGap_lt (φ := φ) x)
  have hG : -π < arctan (g x) ∧ arctan (g x) < π :=
    ⟨by linarith [neg_pi_div_two_lt_arctan (g x), pi_pos],
      by linarith [arctan_lt_pi_div_two (g x), pi_pos]⟩
  rw [gluedGap, abs_lt]
  rcases h0.eq_or_lt with h | h
  · simp [← h, hD.1, hD.2]
  · constructor <;> nlinarith

/-- Off the sheet and above the scale of the profile the glued map is `exp (2 i K)`. -/
theorem gluedMap_eq_exp (hφ : P.IsSheet φ) (hw : 0 < w) (hx : x ∈ P.offSheet φ)
    (hh : w ≤ P.height x) :
    P.gluedMap φ g o w ε η x = (Circle.exp (2 * P.gluedGap φ g ε η x) : ℂ) := by
  have h1 := ne_one_of_mem_offSheet hx
  have hF : 0 < P.cutHeight φ 0 x := by
    simp only [cutHeight, sub_zero]
    exact mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 h1)) hx.1
  have hD := sheetTurn_add_cutAngle_sub_one (φ x) (P.sign x) (P.height x)
  conv_lhs => rw [gluedMap, ← exp_sheetTurn (hφ.norm_eq_one x hx.1.le) h1, ← Circle.coe_mul,
    ← Circle.exp_add, gluedShift, if_pos hF, sideProfile_of_ge hw hh]
  congr 1
  refine Circle.exp_eq_exp.2 ⟨1, ?_⟩
  rw [gluedGap, slopeGap, ← hD]
  push_cast
  field_simp
  ring

/-- There the glued map is one exactly at the zeros of `K`. -/
theorem gluedMap_eq_one_iff (hφ : P.IsSheet φ) (hw : 0 < w) (hx : x ∈ P.offSheet φ)
    (hh : w ≤ P.height x) : P.gluedMap φ g o w ε η x = 1 ↔ P.gluedGap φ g ε η x = 0 := by
  rw [gluedMap_eq_exp hφ hw hx hh, Circle.coe_eq_one, Circle.exp_eq_one]
  refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨0, by simp [h]⟩⟩
  have hK := abs_lt.1 (P.abs_gluedGap_lt (φ := φ) (g := g) (ε := ε) (η := η) x)
  have hn' : P.gluedGap φ g ε η x = n * π := by linarith
  have h1 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith) pi_pos.le
  have h2 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right (by linarith) pi_pos.le
  have : n = 0 := by
    have h3 : n < 1 := by exact_mod_cast h1
    have h4 : -1 < n := by exact_mod_cast h2
    omega
  simp [hn', this]

variable [IsManifold (𝓡 3) ∞ N]

/-- At a zero, along a vector that does not change the weight, the imaginary part changes by twice
the combination of the changes of the gap and the arctangent. -/
theorem mfderiv_im_gluedMap (hφ : P.IsSheet φ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (ho : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ o) (hw : 0 < w)
    (hη : η ∈ Ioo 0 ε) (hx : x ∈ P.offSheet φ) (hh : w < P.height x)
    (h0 : P.gluedGap φ g ε η x = 0) {v : TangentSpace (𝓡 3) x}
    (hv : deriv (glueWeight ε η) (P.cutHeight φ 0 x) *
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.cutHeight φ 0) x v) = 0) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (P.gluedMap φ g o w ε η y).im) x v) =
      2 * ((1 - glueWeight ε η (P.cutHeight φ 0 x)) *
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.slopeGap φ) x v) +
        glueWeight ε η (P.cutHeight φ 0 x) *
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => arctan (g y)) x v)) := by
  obtain ⟨c, hc0, hcc, hc⟩ := exists_curve_hasDerivAt x v
  have hO := (isOpen_offSheet (P := P) hφ.contMDiff.continuous).mem_nhds hx
  have hF := hc _ ((contMDiff_cutHeight (P := P) hφ.contMDiff 0 x).mdifferentiableAt (by simp))
  have hD := hc _ (((contMDiffOn_slopeGap hφ.contMDiff).contMDiffAt hO).mdifferentiableAt
    (by simp) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (P.slopeGap φ) x)
  have hG := hc (fun y => arctan (g y))
    (((contDiff_arctan.contMDiff.comp hg) x).mdifferentiableAt (by simp))
  have hm := (((contDiff_glueWeight ε η).differentiable (by simp)) _).hasDerivAt.comp (0 : ℝ) hF
  have hK := ((hm.const_sub 1).mul hD).add (hm.mul hG)
  have him := hc (fun y => (P.gluedMap φ g o w ε η y).im)
    (((Complex.imCLM.contDiff.contMDiff.comp (contMDiff_gluedMap hφ hg ho hw hη))
      x).mdifferentiableAt
      (by simp))
  have hev : (fun y => (P.gluedMap φ g o w ε η y).im) ∘ c =ᶠ[𝓝 0]
      fun t => Real.sin (2 * P.gluedGap φ g ε η (c t)) := by
    have : ∀ᶠ y in 𝓝 (c 0), y ∈ P.offSheet φ ∧ w < P.height y := by
      rw [hc0]
      exact (eventually_mem_set.2 hO).and (P.continuous_height.continuousAt.eventually
        (lt_mem_nhds hh))
    refine (hcc.eventually this).mono fun t ht => ?_
    rw [comp_apply, gluedMap_eq_exp hφ hw ht.1 ht.2.le, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im]
  have hsin : HasDerivAt ((fun y => (P.gluedMap φ g o w ε η y).im) ∘ c) _ 0 :=
    ((hK.const_mul 2).sin).congr_of_eventuallyEq hev
  rw [him.unique hsin]
  simp only [comp_apply, Pi.add_apply, Pi.mul_apply, hc0]
  rw [show (1 - glueWeight ε η (P.cutHeight φ 0 x)) * P.slopeGap φ x +
      glueWeight ε η (P.cutHeight φ 0 x) * arctan (g x) = 0 from h0, mul_zero, Real.cos_zero,
    hv]
  ring

end Piece

end Canon.Sutured

end
