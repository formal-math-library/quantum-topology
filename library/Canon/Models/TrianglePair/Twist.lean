import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open Real
open scoped ContDiff

namespace TrianglePair

/-- The rotation by `β` of the plane vector `v` about the origin. -/
noncomputable def rot2 (β : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1 * cos β - v.2 * sin β, v.1 * sin β + v.2 * cos β)

/-- The rotation by `β` of the plane factor of `(ℝ × ℝ) × ℝ`; it keeps the height. -/
noncomputable def rotXY (β : ℝ) (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := (rot2 β p.1, p.2)

/-- A rotation keeps `x² + y²`. -/
lemma rot2_sq (β : ℝ) (v : ℝ × ℝ) :
    (rot2 β v).1 ^ 2 + (rot2 β v).2 ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
  simp only [rot2]
  linear_combination (v.1 ^ 2 + v.2 ^ 2) * sin_sq_add_cos_sq β

/-- Rotations compose by adding angles. -/
lemma rot2_rot2 (β γ : ℝ) (v : ℝ × ℝ) : rot2 β (rot2 γ v) = rot2 (β + γ) v := by
  simp only [rot2, cos_add, sin_add, Prod.mk.injEq]
  exact ⟨by ring, by ring⟩

/-- The rotation by `0` is the identity. -/
lemma rot2_zero (v : ℝ × ℝ) : rot2 0 v = v := by
  simp only [rot2, cos_zero, sin_zero, mul_one, mul_zero, sub_zero, zero_add]

/-- `rotXY` keeps `x² + y²`. -/
lemma rotXY_sq (β : ℝ) (p : (ℝ × ℝ) × ℝ) :
    (rotXY β p).1.1 ^ 2 + (rotXY β p).1.2 ^ 2 = p.1.1 ^ 2 + p.1.2 ^ 2 :=
  rot2_sq β p.1

/-- `rotXY` keeps the height. -/
lemma rotXY_snd (β : ℝ) (p : (ℝ × ℝ) × ℝ) : (rotXY β p).2 = p.2 := rfl

/-- `rotXY` composes by adding angles. -/
lemma rotXY_rotXY (β γ : ℝ) (p : (ℝ × ℝ) × ℝ) : rotXY β (rotXY γ p) = rotXY (β + γ) p := by
  simp only [rotXY, rot2_rot2]

/-- `rotXY 0` is the identity. -/
lemma rotXY_zero (p : (ℝ × ℝ) × ℝ) : rotXY 0 p = p := by
  simp only [rotXY, rot2_zero]

/-- `rotXY` is jointly continuous in the angle and the point. -/
lemma continuous_rotXY : Continuous (fun q : ℝ × ((ℝ × ℝ) × ℝ) => rotXY q.1 q.2) := by
  unfold rotXY rot2; fun_prop

/-- The radial cut-off `A(u)`: `1` for `u ≤ 49/100`, `0` for `u ≥ 81/100`. -/
noncomputable def radialCut (u : ℝ) : ℝ := smoothTransition ((81 / 100 - u) * (25 / 8))

/-- The height cut-off `B(z)`: `0` for `z ≤ 1`, `1` for `z ≥ 2`. -/
noncomputable def heightCut (z : ℝ) : ℝ := smoothTransition (z - 1)

/-- The twisting angle `A(x² + y²) B(z)`. -/
noncomputable def twistAngle (p : (ℝ × ℝ) × ℝ) : ℝ :=
  radialCut (p.1.1 ^ 2 + p.1.2 ^ 2) * heightCut p.2

/-- The twisting angle is invariant under `rotXY`. -/
lemma twistAngle_rotXY (β : ℝ) (p : (ℝ × ℝ) × ℝ) : twistAngle (rotXY β p) = twistAngle p := by
  rw [twistAngle, twistAngle, rotXY_sq, rotXY_snd]

/-- `radialCut` is smooth. -/
lemma contDiff_radialCut : ContDiff ℝ ∞ radialCut := by
  have h : ContDiff ℝ ∞ (fun u : ℝ => (81 / 100 - u) * (25 / 8)) := by fun_prop
  exact smoothTransition.contDiff.comp h

/-- The twisting angle is continuous. -/
lemma continuous_twistAngle : Continuous twistAngle := by
  unfold twistAngle heightCut
  have := contDiff_radialCut.continuous
  have := smoothTransition.continuous
  fun_prop

/-- `A(u) = 0` for `u ≥ 81/100`. -/
lemma radialCut_of_le {u : ℝ} (h : 81 / 100 ≤ u) : radialCut u = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith)

/-- `A(u) = 1` for `u ≤ 49/100`. -/
lemma radialCut_of_le_one {u : ℝ} (h : u ≤ 49 / 100) : radialCut u = 1 :=
  smoothTransition.one_of_one_le (by nlinarith)

/-- `B(z) = 0` for `z ≤ 1`. -/
lemma heightCut_of_le {z : ℝ} (h : z ≤ 1) : heightCut z = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- `B(z) = 1` for `z ≥ 2`. -/
lemma heightCut_of_ge {z : ℝ} (h : 2 ≤ z) : heightCut z = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The twisting angle lies in `[0, 1]`. -/
lemma twistAngle_mem (p : (ℝ × ℝ) × ℝ) : 0 ≤ twistAngle p ∧ twistAngle p ≤ 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)⟩

/-- The twisting angle vanishes where `x² + y² ≥ 81/100`. -/
lemma twistAngle_of_le {p : (ℝ × ℝ) × ℝ} (h : 81 / 100 ≤ p.1.1 ^ 2 + p.1.2 ^ 2) :
    twistAngle p = 0 := by
  rw [twistAngle, radialCut_of_le h, zero_mul]

/-- The twisting angle vanishes at heights `z ≤ 1`. -/
lemma twistAngle_of_height_le {p : (ℝ × ℝ) × ℝ} (h : p.2 ≤ 1) : twistAngle p = 0 := by
  rw [twistAngle, heightCut_of_le h, mul_zero]

/-- The twisting angle is `1` at height `≥ 2` inside `x² + y² ≤ 49/100`. -/
lemma twistAngle_of_core {p : (ℝ × ℝ) × ℝ} (h : p.1.1 ^ 2 + p.1.2 ^ 2 ≤ 49 / 100)
    (hz : 2 ≤ p.2) : twistAngle p = 1 := by
  rw [twistAngle, radialCut_of_le_one h, heightCut_of_ge hz, one_mul]

/-- The twist `p ↦ rot(s A B)(p)`, a homeomorphism with inverse `p ↦ rot(-s A B)(p)`. -/
noncomputable def twist (s : ℝ) : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) where
  toFun p := rotXY (s * twistAngle p) p
  invFun p := rotXY (-s * twistAngle p) p
  left_inv p := by
    simp only [twistAngle_rotXY, rotXY_rotXY]
    rw [show -s * twistAngle p + s * twistAngle p = 0 by ring, rotXY_zero]
  right_inv p := by
    simp only [twistAngle_rotXY, rotXY_rotXY]
    rw [show s * twistAngle p + -s * twistAngle p = 0 by ring, rotXY_zero]
  continuous_toFun := continuous_rotXY.comp ((continuous_const.mul continuous_twistAngle).prodMk
    continuous_id)
  continuous_invFun := continuous_rotXY.comp ((continuous_const.mul continuous_twistAngle).prodMk
    continuous_id)

/-- The twist by its defining formula. -/
lemma twist_apply (s : ℝ) (p : (ℝ × ℝ) × ℝ) : twist s p = rotXY (s * twistAngle p) p := rfl

/-- Twists compose by adding their parameters. -/
lemma twist_twist (s r : ℝ) (p : (ℝ × ℝ) × ℝ) : twist s (twist r p) = twist (s + r) p := by
  simp only [twist_apply, twistAngle_rotXY, rotXY_rotXY, add_mul]

/-- The twist by `0` is the identity. -/
lemma twist_zero (p : (ℝ × ℝ) × ℝ) : twist 0 p = p := by
  rw [twist_apply, zero_mul, rotXY_zero]

/-- The twist fixes every point where its angle vanishes. -/
lemma twist_of_angle {s : ℝ} {p : (ℝ × ℝ) × ℝ} (h : twistAngle p = 0) : twist s p = p := by
  rw [twist_apply, h, mul_zero, rotXY_zero]

/-- The twist keeps `x² + y²`. -/
lemma twist_sq (s : ℝ) (p : (ℝ × ℝ) × ℝ) :
    (twist s p).1.1 ^ 2 + (twist s p).1.2 ^ 2 = p.1.1 ^ 2 + p.1.2 ^ 2 :=
  rotXY_sq _ p

/-- The twist keeps the height. -/
lemma twist_snd (s : ℝ) (p : (ℝ × ℝ) × ℝ) : (twist s p).2 = p.2 := rfl

/-- The twists form a jointly continuous family. -/
lemma continuous_twist_family (c : ℝ) :
    Continuous (fun q : ℝ × ((ℝ × ℝ) × ℝ) => twist (q.1 * c) q.2) :=
  continuous_rotXY.comp (((continuous_fst.mul continuous_const).mul
    (continuous_twistAngle.comp continuous_snd)).prodMk continuous_snd)

/-- The twisting angle is smooth. -/
lemma contDiff_twistAngle : ContDiff ℝ ∞ twistAngle := by
  unfold twistAngle heightCut
  have := contDiff_radialCut
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  fun_prop

/-- Every twist is smooth. -/
lemma contDiff_twist (s : ℝ) : ContDiff ℝ ∞ (twist s) := by
  have := contDiff_twistAngle
  change ContDiff ℝ ∞ fun p => rotXY (s * twistAngle p) p
  unfold rotXY rot2
  fun_prop

/-- A twist is injective. -/
lemma twist_injective (s : ℝ) : Function.Injective (twist s) := (twist s).injective

/-- Two points at one height with the same twisted projection have the same projection. -/
lemma twist_fst_inj {s : ℝ} {p p' : (ℝ × ℝ) × ℝ} (hz : p.2 = p'.2)
    (h : (twist s p).1 = (twist s p').1) : p = p' :=
  twist_injective s (Prod.ext h (by rw [twist_snd, twist_snd, hz]))

/-- The turning angle `θ₀ = arcsin (7/25)`. -/
noncomputable def turnAngle : ℝ := arcsin (7 / 25)

/-- `sin θ₀ = 7/25`. -/
lemma sin_turnAngle : sin turnAngle = 7 / 25 := sin_arcsin (by norm_num) (by norm_num)

/-- `cos θ₀ = 24/25`. -/
lemma cos_turnAngle : cos turnAngle = 24 / 25 := by
  rw [turnAngle, cos_arcsin, show (1 : ℝ) - (7 / 25) ^ 2 = (24 / 25) ^ 2 by norm_num,
    sqrt_sq (by norm_num)]

/-- `0 < θ₀`. -/
lemma turnAngle_pos : 0 < turnAngle := arcsin_pos.2 (by norm_num)

/-- `θ₀ < π / 2`. -/
lemma turnAngle_lt : turnAngle < π / 2 := arcsin_lt_pi_div_two.2 (by norm_num)

/-- The velocity of a curve turned by an angle `g(x² + y²)` about the origin vanishes only where
the curve's own velocity does: the turn keeps `x² + y²`, so a zero velocity is tangent to the
circle about the origin, which kills the angular term. -/
lemma turned_deriv_ne_zero {q : ℝ → ℝ × ℝ} {q' : ℝ × ℝ} {g : ℝ → ℝ} {g' t : ℝ}
    (hq : HasDerivAt q q' t) (hg : HasDerivAt g g' ((q t).1 ^ 2 + (q t).2 ^ 2))
    (hq' : q' ≠ 0) : deriv (fun t => rot2 (g ((q t).1 ^ 2 + (q t).2 ^ 2)) (q t)) t ≠ 0 := by
  have hx : HasDerivAt (fun t => (q t).1) q'.1 t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q t)).comp_hasDerivAt t hq
  have hy : HasDerivAt (fun t => (q t).2) q'.2 t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q t)).comp_hasDerivAt t hq
  have hu : HasDerivAt (fun t => (q t).1 ^ 2 + (q t).2 ^ 2)
      (2 * (q t).1 * q'.1 + 2 * (q t).2 * q'.2) t := by
    refine HasDerivAt.congr_deriv ((hx.pow 2).add (hy.pow 2)) ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_comm]
  set w := g' * (2 * (q t).1 * q'.1 + 2 * (q t).2 * q'.2) with hw
  have hb : HasDerivAt (fun t => g ((q t).1 ^ 2 + (q t).2 ^ 2)) w t := hg.comp t hu
  set β := g ((q t).1 ^ 2 + (q t).2 ^ 2) with hβ
  have hr : HasDerivAt (fun t => rot2 (g ((q t).1 ^ 2 + (q t).2 ^ 2)) (q t))
      (q'.1 * cos β - (q t).1 * sin β * w - (q'.2 * sin β + (q t).2 * cos β * w),
        q'.1 * sin β + (q t).1 * cos β * w + (q'.2 * cos β - (q t).2 * sin β * w)) t := by
    unfold rot2
    refine HasDerivAt.congr_deriv (HasDerivAt.prodMk ((hx.mul hb.cos).sub (hy.mul hb.sin))
      ((hx.mul hb.sin).add (hy.mul hb.cos))) ?_
    simp only [Prod.mk.injEq]
    exact ⟨by ring, by ring⟩
  rw [hr.deriv]
  intro h0
  have e1 := congrArg Prod.fst h0
  have e2 := congrArg Prod.snd h0
  simp only [Prod.fst_zero, Prod.snd_zero] at e1 e2
  have hcs := sin_sq_add_cos_sq β
  have hin : (q t).1 * q'.1 + (q t).2 * q'.2 = 0 := by
    linear_combination ((q t).1 * cos β - (q t).2 * sin β) * e1 +
      ((q t).1 * sin β + (q t).2 * cos β) * e2 - ((q t).1 * q'.1 + (q t).2 * q'.2) * hcs
  have hw0 : w = 0 := by rw [hw]; linear_combination 2 * g' * hin
  rw [hw0] at e1 e2
  apply hq'
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_zero, Prod.snd_zero]
  · linear_combination cos β * e1 + sin β * e2 - q'.1 * hcs
  · linear_combination -sin β * e1 + cos β * e2 - q'.2 * hcs

end TrianglePair
