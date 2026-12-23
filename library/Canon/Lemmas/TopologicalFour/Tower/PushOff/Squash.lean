/-
Squashing the fibres of a tube over a patch.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Squashed fibres

`squash ρ β` is a family of regular embeddings of a Euclidean space fixing the origin: the
identity for `β = 0` and a map into the ball of radius `ρ` for `β = 1`.  With a bump for `β` it
thins a tube over a patch and leaves it alone elsewhere.

## Main results

* `TopologicalFour.PushOff.squash`: the family.
* `TopologicalFour.PushOff.injective_fderiv_squash`: it gives immersions of base times fibre.
-/

open Set Function
open scoped ContDiff Topology

noncomputable section

namespace TopologicalFour.PushOff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The squashing of the fibre by the amount `β`: the scale goes from `1` to `ρ` while the space
is folded into the unit ball. -/
def squash (ρ β : ℝ) (w : V) : V := ((1 - β + β * ρ) * (√(1 + β * ‖w‖ ^ 2))⁻¹) • w

/-- A left inverse of the squashing. -/
def unsquash (ρ β : ℝ) (v : V) : V :=
  (√(1 - β * ‖(1 - β + β * ρ)⁻¹ • v‖ ^ 2))⁻¹ • (1 - β + β * ρ)⁻¹ • v

variable {ρ β : ℝ}

theorem squash_amount_zero (w : V) : squash ρ 0 w = w := by simp [squash]

theorem squash_zero : squash ρ β (0 : V) = 0 := by simp [squash]

theorem scale_pos (hρ : 0 < ρ) (hβ : β ∈ Icc (0 : ℝ) 1) : 0 < 1 - β + β * ρ := by
  rcases hβ.2.lt_or_eq with h | h
  · nlinarith [mul_nonneg hβ.1 hρ.le]
  · rw [h]; linarith

theorem contDiffAt_squash {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : E → ℝ}
    {f : E → V} {x : E} (hb : ContDiffAt ℝ ∞ b x) (hf : ContDiffAt ℝ ∞ f x) (h0 : 0 ≤ b x) :
    ContDiffAt ℝ ∞ (fun y => squash ρ (b y) (f y)) x := by
  have hpos : 0 < 1 + b x * ‖f x‖ ^ 2 := by positivity
  exact (((contDiffAt_const.sub hb).add (hb.mul contDiffAt_const)).mul
    (((contDiffAt_const.add (hb.mul (hf.norm_sq ℝ))).sqrt hpos.ne').inv
      (Real.sqrt_pos.2 hpos).ne')).smul hf

/-- At full amount the values have norm below `ρ`. -/
theorem norm_squash_one_lt (hρ : 0 < ρ) (w : V) : ‖squash ρ 1 w‖ < ρ := by
  have hpos : 0 < √(1 + ‖w‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  simp only [squash, sub_self, zero_add, one_mul, norm_smul, norm_mul, norm_inv, Real.norm_eq_abs,
    abs_of_pos hρ, abs_of_pos hpos, mul_assoc]
  refine mul_lt_of_lt_one_right hρ ?_
  rw [inv_mul_lt_one₀ hpos]
  calc ‖w‖ = √(‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w)).symm
    _ < √(1 + ‖w‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

/-- The values stay inside the unit ball scaled by the amount. -/
theorem amount_mul_norm_sq_lt (hρ : 0 < ρ) (hβ : β ∈ Icc (0 : ℝ) 1) (w : V) :
    β * ‖(1 - β + β * ρ)⁻¹ • squash ρ β w‖ ^ 2 < 1 ∧
      (√(1 - β * ‖(1 - β + β * ρ)⁻¹ • squash ρ β w‖ ^ 2))⁻¹ = √(1 + β * ‖w‖ ^ 2) := by
  have hc := scale_pos hρ hβ
  have hp : 0 < 1 + β * ‖w‖ ^ 2 := by nlinarith [mul_nonneg hβ.1 (sq_nonneg ‖w‖)]
  have he : β * ‖(1 - β + β * ρ)⁻¹ • squash ρ β w‖ ^ 2 =
      1 - (1 + β * ‖w‖ ^ 2)⁻¹ := by
    rw [squash, smul_smul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hp.le]
    field_simp
    ring
  refine ⟨by rw [he]; linarith [inv_pos.2 hp], ?_⟩
  rw [he, sub_sub_cancel, Real.sqrt_inv, inv_inv]

/-- The squashing is undone by `unsquash`. -/
theorem unsquash_squash (hρ : 0 < ρ) (hβ : β ∈ Icc (0 : ℝ) 1) (w : V) :
    unsquash ρ β (squash ρ β w) = w := by
  have hc := scale_pos hρ hβ
  have hp : 0 < 1 + β * ‖w‖ ^ 2 := by nlinarith [mul_nonneg hβ.1 (sq_nonneg ‖w‖)]
  rw [unsquash, (amount_mul_norm_sq_lt hρ hβ w).2, squash, smul_smul, smul_smul]
  convert one_smul ℝ w using 2
  field_simp [(Real.sqrt_pos.2 hp).ne']

/-- Each squashing is injective. -/
theorem injective_squash (hρ : 0 < ρ) (hβ : β ∈ Icc (0 : ℝ) 1) : Injective (squash ρ β (V := V)) :=
  LeftInverse.injective (g := unsquash ρ β) (unsquash_squash hρ hβ)

/-- **Base times fibre is immersed**: with any smooth amount the map `(u, w) ↦ (u, squash w)` has
injective differential. -/
theorem injective_fderiv_squash {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hρ : 0 < ρ)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (hb' : ∀ u, b u ∈ Icc (0 : ℝ) 1) (p : E × V) :
    Injective (fderiv ℝ (fun q : E × V => (q.1, squash ρ (b q.1) q.2)) p) := by
  set f : E × V → E × V := fun q => (q.1, squash ρ (b q.1) q.2)
  let k : E × V → E × V := fun q => (q.1, unsquash ρ (b q.1) q.2)
  have hf : DifferentiableAt ℝ f p :=
    (contDiffAt_fst.prodMk (contDiffAt_squash (hb.contDiffAt.comp p contDiffAt_fst) contDiffAt_snd
      (hb' _).1)).differentiableAt (n := ∞) (by simp)
  have hc := scale_pos hρ (hb' p.1)
  have hlt := sub_pos.2 (amount_mul_norm_sq_lt hρ (hb' p.1) p.2).1
  have hk : DifferentiableAt ℝ k (f p) := by
    have hbq : ContDiffAt ℝ ∞ (fun q : E × V => b q.1) (f p) :=
      hb.contDiffAt.comp _ contDiffAt_fst
    have hs : ContDiffAt ℝ ∞ (fun q : E × V => (1 - b q.1 + b q.1 * ρ)⁻¹ • q.2) (f p) :=
      (((contDiffAt_const.sub hbq).add (hbq.mul contDiffAt_const)).inv hc.ne').smul contDiffAt_snd
    exact (contDiffAt_fst.prodMk ((((contDiffAt_const.sub (hbq.mul (hs.norm_sq ℝ))).sqrt
      hlt.ne').inv (Real.sqrt_pos.2 hlt).ne').smul hs)).differentiableAt (n := ∞) (by simp)
  have hid : k ∘ f = id := funext fun q =>
    Prod.ext rfl (unsquash_squash hρ (hb' q.1) q.2)
  intro v w h
  have := fderiv_comp p hk hf
  rw [hid, fderiv_id] at this
  have h' := DFunLike.congr_fun this (v - w)
  rw [ContinuousLinearMap.comp_apply, map_sub (fderiv ℝ f p), h, sub_self, map_zero] at h'
  exact sub_eq_zero.1 (by simpa using h')

end TopologicalFour.PushOff
