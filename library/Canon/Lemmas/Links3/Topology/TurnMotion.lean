import Canon.Manifold.CompactIsotopy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Turning the plane about a point

For a smooth function `f` with `f r = 0` for large `r` there is a compactly supported isotopy of the
plane that turns the circle of radius `r` about the point `c` by the angle `f (r ^ 2)`.

## Main definitions

* `Published3.turnDiffeo c g`: the diffeomorphism that turns the circle of radius `r` about `c` by
  the angle `g (r ^ 2)`.
* `Published3.turnStage c f`: the isotopy that ends at the time `1` with the diffeomorphism of `f`.
* `Published3.halfTurnStage c`: the isotopy that turns the disc of radius `1` about `c` by half a
  turn.
-/

open scoped Manifold ContDiff
open Complex

noncomputable section

namespace Published3

/-- Turning a vector by an angle keeps its length. -/
theorem norm_turn (θ : ℝ) (z : ℂ) : ‖exp (θ * I) * z‖ = ‖z‖ := by
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]

/-- Turning by an angle that depends smoothly on the time and on the distance is smooth. -/
theorem contDiff_turn (c : ℂ) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => c + exp (g (p.1, ‖p.2 - c‖ ^ 2) * I) * (p.2 - c) :=
  have h : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2 - c := contDiff_snd.sub contDiff_const
  contDiff_const.add (((ofRealCLM.contDiff.comp (hg.comp (contDiff_fst.prodMk
    ((contDiff_norm_sq ℝ).comp h)))).mul contDiff_const).cexp.mul h)

/-- The diffeomorphism of the plane that turns the circle of radius `r` about the point `c` by the
angle `g (r ^ 2)`. -/
def turnDiffeo (c : ℂ) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toFun z := c + exp (g (‖z - c‖ ^ 2) * I) * (z - c)
  invFun z := c + exp ((-g (‖z - c‖ ^ 2) : ℝ) * I) * (z - c)
  left_inv z := by
    beta_reduce
    rw [add_sub_cancel_left, norm_turn, ← mul_assoc, ← exp_add]
    simp
  right_inv z := by
    beta_reduce
    rw [add_sub_cancel_left, norm_turn, ← mul_assoc, ← exp_add]
    simp
  contMDiff_toFun := ((contDiff_turn c (g := fun p => g p.2) (hg.comp contDiff_snd)).comp
    (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)).contMDiff
  contMDiff_invFun := ((contDiff_turn c (g := fun p => -g p.2) (hg.comp contDiff_snd).neg).comp
    (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)).contMDiff

@[simp] theorem turnDiffeo_apply (c : ℂ) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (z : ℂ) :
    turnDiffeo c g hg z = c + exp (g (‖z - c‖ ^ 2) * I) * (z - c) := rfl

/-- The diffeomorphisms of the plane that turn the circle of radius `r` about the point `c` by an
angle that grows from `0` at the time `0` to `f (r ^ 2)` at the time `1`. -/
def turnStage (c : ℂ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (t : ℝ) : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
  turnDiffeo c (fun r => Real.smoothTransition t * f r) (contDiff_const.mul hf)

/-- The circles do not turn before the time `0`. -/
theorem turnStage_of_le_zero (c : ℂ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (t : ℝ) (ht : t ≤ 0) :
    turnStage c f hf t = Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞ := by
  ext z
  simp [turnStage, Real.smoothTransition.zero_of_nonpos ht]

/-- The circles do not turn after the time `1`. -/
theorem turnStage_of_one_le (c : ℂ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (t : ℝ) (ht : 1 ≤ t) :
    turnStage c f hf t = turnStage c f hf 1 := by
  ext z
  simp [turnStage, Real.smoothTransition.one_of_one_le ht]

/-- Turning the circles is an isotopy with compact support, if `f` vanishes from `R` on. -/
theorem isCompactlySupportedIsotopy_turnStage (c : ℂ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (R : ℝ)
    (hR : ∀ r, R ≤ r → f r = 0) :
    Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, ℂ) (turnStage c f hf) := by
  refine ⟨?_, turnStage_of_le_zero c f hf 0 le_rfl, Metric.closedBall c (Real.sqrt R),
    isCompact_closedBall c _, fun t z hz => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_turn c (g := fun p => Real.smoothTransition p.1 * f p.2)
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hf.comp contDiff_snd))).contMDiff
  · have h : R ≤ ‖z - c‖ ^ 2 := by
      rw [mem_closedBall_iff_norm, not_le] at hz
      exact (Real.sqrt_lt' ((Real.sqrt_nonneg R).trans_lt hz)).1 hz |>.le
    simp [turnStage, hR _ h]

/-- The isotopy of the plane that turns the disc of radius `1` about the point `c` by half a turn
and fixes the points whose distance from `c` has a square of at least `2`. -/
def halfTurnStage (c : ℂ) : ℝ → ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
  turnStage c (fun r => Real.pi * Real.smoothTransition (2 - r))
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))

/-- The half turn is a compactly supported isotopy. -/
theorem isCompactlySupportedIsotopy_halfTurnStage (c : ℂ) :
    Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, ℂ) (halfTurnStage c) :=
  isCompactlySupportedIsotopy_turnStage c _ _ 2 fun r hr => by
    simp [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hr)]

/-- The half turn has not begun before the time `0`. -/
theorem halfTurnStage_of_le_zero (c : ℂ) (t : ℝ) (ht : t ≤ 0) :
    halfTurnStage c t = Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞ :=
  turnStage_of_le_zero c _ _ t ht

/-- The half turn is over after the time `1`. -/
theorem halfTurnStage_of_one_le (c : ℂ) (t : ℝ) (ht : 1 ≤ t) :
    halfTurnStage c t = halfTurnStage c 1 :=
  turnStage_of_one_le c _ _ t ht

/-- During the half turn the points near `c` move along circles about `c`. -/
theorem halfTurnStage_apply (c z : ℂ) (h : ‖z - c‖ ≤ 1) (t : ℝ) : halfTurnStage c t z =
    c + exp ((Real.smoothTransition t * Real.pi : ℝ) * I) * (z - c) := by
  have h1 : Real.smoothTransition (2 - ‖z - c‖ ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg (z - c)])
  change c + exp ((Real.smoothTransition t *
    (Real.pi * Real.smoothTransition (2 - ‖z - c‖ ^ 2)) : ℝ) * I) * (z - c) = _
  rw [h1, mul_one]

/-- The half turn takes the points near `c` to the opposite points. -/
theorem halfTurnStage_one_apply (c z : ℂ) (h : ‖z - c‖ ≤ 1) :
    halfTurnStage c 1 z = 2 * c - z := by
  rw [halfTurnStage_apply c z h, Real.smoothTransition.one_of_one_le le_rfl, one_mul, exp_pi_mul_I]
  ring

/-- The half turn fixes the points far from `c`. -/
theorem halfTurnStage_apply_far (c z : ℂ) (h : 2 ≤ ‖z - c‖) (t : ℝ) : halfTurnStage c t z = z := by
  have h1 : Real.smoothTransition (2 - ‖z - c‖ ^ 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by nlinarith)
  change c + exp ((Real.smoothTransition t *
    (Real.pi * Real.smoothTransition (2 - ‖z - c‖ ^ 2)) : ℝ) * I) * (z - c) = _
  simp [h1]

end Published3
